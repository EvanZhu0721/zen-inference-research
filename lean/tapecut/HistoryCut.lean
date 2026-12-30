import Paid
import Coins

/-!
# From a fixed private tape to a labelled query tree

A strategy sees the chronological transcript, including repeated reads. Only the
compiled tree reuses answers. Its leaf stores the complete source transcript
as well as the output. All claims about outputs are restricted to the promise.
-/

namespace HistoryCut

variable {X Q Y : Type}

abbrev History (Q : Type) := List (Q × Bool)
abbrev Strategy (Q Y : Type) := History Q → Y ⊕ Q

/-- Starting after prefix `h`, make exactly the reads in the suffix `t` and
return `y`. The strategy never receives the input or the oracle as an argument. -/
inductive Runs (s : Strategy Q Y) (a : Q → Bool) : History Q → History Q → Y → Prop
  | done {h y} (finish : s h = .inl y) : Runs s a h [] y
  | ask {h q t y} (query : s h = .inr q)
      (next : Runs s a (h ++ [(q, a q)]) t y) :
      Runs s a h ((q, a q) :: t) y

def Halts (s : Strategy Q Y) (a : Q → Bool) : Prop :=
  ∃ t y, Runs s a [] t y

variable {s : Strategy Q Y} {a : Q → Bool} {h t : History Q} {y : Y}

/-- Determinism includes all the rereads, even those that change no answer. -/
theorem Runs.unique {u : History Q} {z : Y}
    (r : Runs s a h t y) (r' : Runs s a h u z) : t = u ∧ y = z := by
  induction r generalizing u z with
  | done finish =>
    cases r' with
    | done other => exact ⟨rfl, Sum.inl.inj (finish.symm.trans other)⟩
    | ask other _ => cases finish.symm.trans other
  | ask query _ ih =>
    cases r' with
    | done other => cases query.symm.trans other
    | ask other next =>
      cases Sum.inr.inj (query.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih next
      exact ⟨rfl, rfl⟩

/-- A bound is derived separately for this strategy on this finite promise.
The index type may be empty and different indices may name the same oracle. -/
theorem common_fuel [Finite X] (bit : X → Q → Bool)
    (halts : ∀ x, Halts s (bit x)) :
    ∃ n : ℕ, ∀ x t y, Runs s (bit x) [] t y → t.length < n := by
  letI := Fintype.ofFinite X
  unfold Halts at halts
  choose trace answer run using halts
  refine ⟨Finset.univ.sup (fun x => (trace x).length) + 1, ?_⟩
  intro x t y r
  rw [(r.unique (run x)).1]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (trace i).length) (Finset.mem_univ x))

/-- The leaf can recover the entire source observation, including repetitions. -/
structure Cut (Q Y : Type) where
  tree : M3Paid.Tree Q
  record : tree.Leaf → History Q × Y

def Cut.label (C : Cut Q Y) (l : C.tree.Leaf) : Y := (C.record l).2

private def finish (h : History Q) (y : Y) : Cut Q Y :=
  ⟨.stop, fun _ => (h, y)⟩

private def fork (q : Q) (l r : Cut Q Y) : Cut Q Y :=
  ⟨.ask q l.tree r.tree, Sum.elim l.record r.record⟩

variable [DecidableEq Q]

/-- Distinct physical addresses in a source transcript. -/
def seen (h : History Q) : Finset Q := (h.map Prod.fst).toFinset

theorem mem_seen {q : Q} : q ∈ seen h ↔ ∃ b, (q, b) ∈ h := by
  simp only [seen, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨q', b⟩, mem, rfl⟩
    exact ⟨b, mem⟩
  · rintro ⟨b, mem⟩
    exact ⟨(q, b), mem, rfl⟩

@[simp] theorem seen_snoc (h : History Q) (q : Q) (b : Bool) :
    seen (h ++ [(q, b)]) = insert q (seen h) := by
  ext p
  simp [seen, or_comm]

/-- The chronological prefix is also the cache. -/
def Consistent (a : Q → Bool) (h : History Q) : Prop :=
  ∀ q b, (q, b) ∈ h → b = a q

theorem Consistent.snoc (ok : Consistent a h) (q : Q) :
    Consistent a (h ++ [(q, a q)]) := by
  intro p b mem
  rcases List.mem_append.mp mem with old | last
  · exact ok p b old
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp last)
    rfl

/-- For a known address, membership of its true pair recovers the bit. -/
theorem Consistent.recall (ok : Consistent a h) {q : Q} (known : q ∈ seen h) :
    decide ((q, true) ∈ h) = a q := by
  obtain ⟨b, mem⟩ := mem_seen.mp known
  rw [ok q b mem] at mem
  cases e : a q with
  | false =>
    have absent : (q, true) ∉ h := fun m => Bool.noConfusion ((ok q true m).trans e)
    simp [absent]
  | true =>
    rw [e] at mem
    simp [mem]

/-- Fuel counts calls of the strategy. A timeout only supplies a leaf for
branches outside the guarantee. Cached answers still extend the history. -/
def cut (s : Strategy Q Y) (fallback : Y) : ℕ → History Q → Cut Q Y
  | 0, h => finish h fallback
  | n + 1, h =>
    match s h with
    | .inl y => finish h y
    | .inr q =>
      if q ∈ seen h then
        cut s fallback n (h ++ [(q, decide ((q, true) ∈ h))])
      else
        fork q (cut s fallback n (h ++ [(q, false)]))
               (cut s fallback n (h ++ [(q, true)]))

/-- No address repeats on any syntactic path, including off-promise paths. -/
def ReadOnce : M3Paid.Tree Q → Finset Q → Prop
  | .stop, _ => True
  | .ask q l r, prior =>
    q ∉ prior ∧ ReadOnce l (insert q prior) ∧ ReadOnce r (insert q prior)

theorem cut_readOnce (s : Strategy Q Y) (fallback : Y) (n : ℕ) (h : History Q) :
    ReadOnce (cut s fallback n h).tree (seen h) := by
  induction n generalizing h with
  | zero => exact True.intro
  | succ n ih =>
    rw [cut]
    cases s h with
    | inl _ => exact True.intro
    | inr q =>
      by_cases known : q ∈ seen h
      · simp only [if_pos known]
        simpa only [seen_snoc, Finset.insert_eq_of_mem known] using
          ih (h ++ [(q, decide ((q, true) ∈ h))])
      · simp only [if_neg known, fork, ReadOnce]
        exact ⟨known, by simpa only [seen_snoc] using ih (h ++ [(q, false)]),
          by simpa only [seen_snoc] using ih (h ++ [(q, true)])⟩

/-- The prefix has already been paid for. The remaining tree pays exactly
the increment, for every real fee schedule on addresses. -/
def Cut.Matches (C : Cut Q Y) (a : Q → Bool) (h t : History Q) (y : Y) : Prop :=
  C.record (C.tree.run a) = (h ++ t, y) ∧
  ∀ fee : Q → ℝ, C.tree.work a fee + (∑ q ∈ seen h, fee q) =
    ∑ q ∈ seen (h ++ t), fee q

/-- Simulation along a single actual run, from any consistent prefix. -/
theorem Runs.matches_cut (r : Runs s a h t y) (fallback : Y) {n : ℕ}
    (ok : Consistent a h) (enough : t.length < n) :
    (cut s fallback n h).Matches a h t y := by
  induction r generalizing n with
  | done stop =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ enough).elim
    | succ n =>
      rw [cut, stop]
      simp [finish, Cut.Matches, M3Paid.Tree.work]
  | @ask h q t y query _ ih =>
    cases n with
    | zero => exact (Nat.not_lt_zero _ enough).elim
    | succ n =>
      have step := ih (n := n) (ok.snoc q) (Nat.succ_lt_succ_iff.mp enough)
      rw [cut, query]
      by_cases known : q ∈ seen h
      · simp only [if_pos known, ok.recall known]
        simpa only [Cut.Matches, seen_snoc, Finset.insert_eq_of_mem known,
          List.append_assoc, List.singleton_append] using step
      · simp only [if_neg known]
        simp only [Cut.Matches, seen_snoc, Finset.sum_insert known,
          List.append_assoc, List.singleton_append] at step
        cases e : a q <;> rw [e] at step <;>
          simp [Cut.Matches, fork, M3Paid.Tree.run, M3Paid.Tree.work, e,
            add_assoc, add_left_comm] at step ⊢ <;> exact step

/-- All promises are checked on one tree. The first field also rules out
vacuous agreement on a divergent promised input. -/
structure Faithful (C : Cut Q Y) (s : Strategy Q Y) (bit : X → Q → Bool) : Prop where
  terminates : ∀ x, Halts s (bit x)
  readOnce : ReadOnce C.tree ∅
  records : ∀ x {t y}, Runs s (bit x) [] t y →
    C.record (C.tree.run (bit x)) = (t, y)
  work : ∀ x {t y}, Runs s (bit x) [] t y → ∀ fee : Q → ℝ,
    C.tree.work (bit x) fee = ∑ q ∈ seen t, fee q

/-- The strategy need only halt pointwise on the finite promise. No bound
on its number of reads is part of the hypothesis. -/
theorem compile [Finite X] [Nonempty Y] (s : Strategy Q Y) (bit : X → Q → Bool)
    (halts : ∀ x, Halts s (bit x)) : ∃ C : Cut Q Y, Faithful C s bit := by
  obtain ⟨n, enough⟩ := common_fuel bit halts
  obtain ⟨fallback⟩ := ‹Nonempty Y›
  let C := cut s fallback n []
  have sim (x : X) {t : History Q} {y : Y} (r : Runs s (bit x) [] t y) :
      C.Matches (bit x) [] t y :=
    r.matches_cut fallback (by simp [Consistent]) (enough x t y r)
  refine ⟨C, halts, cut_readOnce s fallback n [], ?_, ?_⟩
  · intro x t y r
    exact (sim x r).1
  · intro x t y r fee
    simpa [seen] using (sim x r).2 fee

variable {C : Cut Q Y} {bit : X → Q → Bool}

/-- Unit fees count distinct addresses, including ones whose answers were
already forced by the promise when the source first asked them. -/
theorem Faithful.result (hc : Faithful C s bit) (x : X) (r : Runs s (bit x) [] t y) :
    C.label (C.tree.run (bit x)) = y ∧ C.tree.probes (bit x) = ((seen t).card : ℝ) := by
  refine ⟨congrArg Prod.snd (hc.records x r), ?_⟩
  simpa [M3Paid.Tree.probes] using hc.work x r (fun _ => 1)

/-- The distinction between total reads and distinct addresses is one-sided. -/
theorem distinct_le_length (t : History Q) : (seen t).card ≤ t.length := by
  simpa only [List.length_map] using List.toFinset_card_le (t.map Prod.fst)

/-- Output and cost interface using exactly the tree and leaf types of
`M3Coins.Protocol.labelled`. Both conclusions hold for every actual run. -/
theorem toTree [Finite X] [Nonempty Y] (s : Strategy Q Y) (bit : X → Q → Bool)
    (halts : ∀ x, Halts s (bit x)) :
    ∃ (T : M3Paid.Tree Q) (label : T.Leaf → Y), ∀ x t y, Runs s (bit x) [] t y →
      label (T.run (bit x)) = y ∧ T.probes (bit x) = ((seen t).card : ℝ) := by
  obtain ⟨C, hc⟩ := compile s bit halts
  exact ⟨C.tree, C.label, fun x _ _ r => hc.result x r⟩

/-- Realize a specified table of outputs and natural costs from source runs.
No tree, uniform fuel, or global termination certificate is required. -/
theorem realize [Finite X] [Nonempty Y] (s : Strategy Q Y) (bit : X → Q → Bool)
    (out : X → Y) (cost : X → ℕ)
    (spec : ∀ x, ∃ t, Runs s (bit x) [] t (out x) ∧ (seen t).card = cost x) :
    ∃ (T : M3Paid.Tree Q) (label : T.Leaf → Y), ∀ x,
      label (T.run (bit x)) = out x ∧ T.probes (bit x) = (cost x : ℝ) := by
  have halts (x : X) : Halts s (bit x) := by
    obtain ⟨t, r, _⟩ := spec x
    exact ⟨t, out x, r⟩
  obtain ⟨T, label, correct⟩ := toTree s bit halts
  refine ⟨T, label, fun x => ?_⟩
  obtain ⟨t, r, bill⟩ := spec x
  rw [← bill]
  exact correct x t _ r

/-- The full oracle domain is itself a finite promise when Q is finite. -/
theorem all_oracles [Finite Q] [Nonempty Y] (s : Strategy Q Y)
    (halts : ∀ a, Halts s a) : ∃ C : Cut Q Y, Faithful C s (fun a : Q → Bool => a) :=
  compile s (fun a : Q → Bool => a) halts

section Transcripts

theorem Runs.replies (r : Runs s a h t y) : Consistent a t := by
  induction r with
  | done => simp [Consistent]
  | ask _ _ ih =>
    intro p b mem
    rcases List.mem_cons.mp mem with head | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj head
      rfl
    · exact ih p b tail

/-- Charge one on addresses where the two oracles disagree. A zero bill
ensures the same terminal, even if other leaves have identical labels. -/
private theorem zero_mismatch (a b : Q → Bool) (T : M3Paid.Tree Q) :
    0 ≤ T.work a (fun q => if a q = b q then 0 else 1) ∧
    (T.work a (fun q => if a q = b q then 0 else 1) = 0 → T.run a = T.run b) := by
  induction T with
  | stop => simp [M3Paid.Tree.work, M3Paid.Tree.run]
  | ask q l r il ir =>
    cases ha : a q <;> cases hb : b q <;>
      simp [M3Paid.Tree.work, M3Paid.Tree.run, ha, hb]
    · exact ⟨il.1, fun h => congrArg Sum.inl (il.2 h)⟩
    · have pos := add_pos_of_pos_of_nonneg zero_lt_one il.1
      exact ⟨pos.le, pos.ne'⟩
    · have pos := add_pos_of_pos_of_nonneg zero_lt_one ir.1
      exact ⟨pos.le, pos.ne'⟩
    · exact ⟨ir.1, fun h => congrArg Sum.inr (ir.2 h)⟩

/-- The tree and the source induce exactly the same transcript partition
of the promise, in both directions. -/
theorem Faithful.same_leaf_iff (hc : Faithful C s bit) {x x' : X}
    {t' : History Q} {y' : Y}
    (r : Runs s (bit x) [] t y) (r' : Runs s (bit x') [] t' y') :
    C.tree.run (bit x) = C.tree.run (bit x') ↔ t = t' := by
  constructor
  · intro same
    have eq := congrArg C.record same
    rw [hc.records x r, hc.records x' r'] at eq
    exact (Prod.mk.inj eq).1
  · rintro rfl
    apply (zero_mismatch (bit x) (bit x') C.tree).2
    rw [hc.work x r]
    apply Finset.sum_eq_zero
    intro q mem
    obtain ⟨b, m⟩ := mem_seen.mp mem
    exact if_pos ((r.replies q b m).symm.trans (r'.replies q b m))

end Transcripts

section Profiles

variable [Fintype Q]

/-- One fixed tape gives a finite observation table when X, Q and Y are
finite. The raw transcripts in `Runs` have no such length constraint. -/
abbrev Profile (X Q Y : Type) [Fintype Q] := X → Y × Fin (Fintype.card Q + 1)

theorem finite_profiles [Finite X] [Finite Y] : Finite (Profile X Q Y) := by
  classical
  infer_instance

def Describes (s : Strategy Q Y) (bit : X → Q → Bool) (p : Profile X Q Y) : Prop :=
  ∀ x, ∃ t, Runs s (bit x) [] t (p x).1 ∧ (seen t).card = (p x).2.val

/-- A table is determined by the runs, independently of the choice of tree.
Uniqueness does not require a finite input type. -/
theorem profile (s : Strategy Q Y) (bit : X → Q → Bool)
    (halts : ∀ x, Halts s (bit x)) : ∃! p, Describes s bit p := by
  unfold Halts at halts
  choose trace out run using halts
  let p : Profile X Q Y := fun x =>
    (out x, ⟨(seen (trace x)).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)
  refine ⟨p, fun x => ⟨trace x, run x, rfl⟩, ?_⟩
  intro p' hp'
  funext x
  obtain ⟨t, r, cost⟩ := hp' x
  obtain ⟨ht, hy⟩ := r.unique (run x)
  exact Prod.ext hy (Fin.ext (cost.symm.trans (congrArg (fun u => (seen u).card) ht)))

/-- A representative strategy suffices to realize the entire table. -/
theorem Describes.toTree [Finite X] [Nonempty Y] {p : Profile X Q Y}
    (hp : Describes s bit p) :
    ∃ (T : M3Paid.Tree Q) (label : T.Leaf → Y), ∀ x,
      label (T.run (bit x)) = (p x).1 ∧ T.probes (bit x) = ((p x).2.val : ℝ) :=
  realize s bit (fun x => (p x).1) (fun x => (p x).2.val) hp

end Profiles

namespace Reread

/-- A family of strategies over one address, with the tape fixing the limit. -/
def waitFor (limit : ℕ) : Strategy Unit Bool := fun h =>
  if h.length < limit then .inr () else .inl true

theorem run (a : Unit → Bool) (n : ℕ) (h : History Unit) :
    Runs (waitFor (h.length + n)) a h (List.replicate n ((), a ())) true := by
  induction n generalizing h with
  | zero => exact .done (by simp [waitFor])
  | succ n ih =>
    rw [List.replicate_succ]
    refine .ask (by simp [waitFor]) ?_
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using ih (h ++ [((), a ())])

/-- There is no bound on source reads across all halting tapes, even on
one address with exactly one distinct read on every input. -/
theorem arbitrary_delay (m : ℕ) :
    ∃ s : Strategy Unit Bool, ∀ a, ∃ t, Runs s a [] t true ∧
      t.length = m + 1 ∧ (seen t).card = 1 := by
  refine ⟨waitFor (m + 1), fun a => ⟨List.replicate (m + 1) ((), a ()), ?_, ?_, ?_⟩⟩
  · simpa using run a (m + 1) []
  · exact List.length_replicate ..
  · have all : seen (List.replicate (m + 1) ((), a ())) = {()} := by
      ext u
      cases u
      rw [List.replicate_succ]
      simp [seen]
    rw [all, Finset.card_singleton]

end Reread

#print axioms Runs.unique
#print axioms common_fuel
#print axioms cut_readOnce
#print axioms Runs.matches_cut
#print axioms compile
#print axioms Faithful.result
#print axioms all_oracles
#print axioms toTree
#print axioms realize
#print axioms distinct_le_length
#print axioms finite_profiles
#print axioms profile
#print axioms Describes.toTree
#print axioms Faithful.same_leaf_iff
#print axioms Reread.arbitrary_delay

end HistoryCut
