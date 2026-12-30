import MarkPrices
import PriorPrice
import PriorPriceCost

/-!
# Sharpness on the cube with free choice of unit-cost queries

The source objects are ordinary binary decision trees. The target experiment
forgets the coordinate labels, retaining every answer slot, fee and leaf mass.
All images below use the same pair of input laws for the entire tree family.
-/

noncomputable section
namespace CubeAlignment

open Finset MarkPrices
open PriorPriceCost.Tree (Cuts Family leaf)

abbrev Experiment := PriorPriceCost.Tree

variable {n : ℕ} {w : ℕ → ℝ} {p q : ℝ}

/-- Legal queries see only the n-bit restriction of a word. -/
theorem run_congr {t : Tree} (ht : t.legal n) {x y : Word}
    (hxy : ∀ i < n, x i = y i) : t.run x = t.run y := by
  induction t with
  | stop => rfl
  | ask i a b ha hb =>
    obtain ⟨hi, h₀, h₁⟩ := ht
    rw [Tree.run, Tree.run, hxy i hi, ha h₀, hb h₁]

def extend (x : Fin n → Bool) : Word := fun i => if h : i < n then x ⟨i, h⟩ else false

theorem run_from_cube {t : Tree} (ht : t.legal n) (x : Word) :
    t.run x = t.run (extend (n := n) (fun i => x i)) := by
  apply run_congr ht
  intro i hi
  simp [extend, hi]

theorem factor_eq (n : ℕ) (p q : ℝ) : factor n p q = PriorPrice.A n p q := by
  unfold factor PriorPrice.A root PriorPrice.root
  split
  · rfl
  · ring

theorem R_eq (p q x : ℝ) : PriorPriceCost.R p q x = PriorPrice.R p q x := by
  unfold PriorPriceCost.R PriorPrice.R PriorPrice.mix
  rw [add_comm _ p, add_comm _ q]

theorem residual_eq_grid (n : ℕ) (hq : q ≤ 1) :
    residual (witness n q) = PriorPrice.grid n q := by
  funext i
  rcases hq.eq_or_lt with e | lt
  · subst q
    simp [witness, PriorPrice.grid, uniform_partition]
  · have he := geometric_step n i lt
    simp only [witness, if_neg lt.ne, PriorPrice.grid, MarkPrices.residual]
    apply (eq_div_iff (sub_ne_zero.mpr lt.ne')).mpr
    unfold step at he
    change _ = root n q ^ i - q
    rw [← he]
    ring

theorem witness_eq_width (n : ℕ) (hq : q ≤ 1) :
    witness n q = PriorPrice.width (PriorPrice.grid n q) := by
  funext i
  rw [← residual_eq_grid n hq, PriorPrice.width, drop_eq_weight]

/-- Subprobabilities at an arbitrary history. No conditioning, including at
impossible histories. The index set records the surviving marked inputs. -/
structure Pool where
  s : Finset ℕ
  weight : ℕ → ℝ
  nonneg : ∀ j ∈ s, 0 ≤ weight j
  atom : ℝ
  atom_nonneg : 0 ≤ atom

namespace Pool

def start (hw : Law n w) : Pool :=
  ⟨range n, w, fun j hj => hw.nonneg j (mem_range.mp hj), 1, zero_le_one⟩

def no (d : Pool) (i : ℕ) : Pool :=
  ⟨d.s.filter (i ≠ ·), d.weight, fun j hj => d.nonneg j (mem_filter.mp hj).1,
   d.atom, d.atom_nonneg⟩

def yes (d : Pool) (i : ℕ) : Pool :=
  ⟨d.s.filter (i = ·), d.weight, fun j hj => d.nonneg j (mem_filter.mp hj).1,
   0, le_rfl⟩

def masses (d : Pool) : PriorPriceCost.Weights
  | false => ∑ j ∈ d.s, d.weight j
  | true => d.atom

theorem masses_nonneg (d : Pool) : ∀ b, 0 ≤ d.masses b
  | false => sum_nonneg d.nonneg
  | true => d.atom_nonneg

theorem split_mass (d : Pool) (i : ℕ) (b : Bool) :
    (d.no i).masses b + (d.yes i).masses b = d.masses b := by
  cases b
  · simp only [masses, no, yes, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j <;> simp [h]
  · exact add_zero _

end Pool

def pair (a b : Experiment) (i : Fin 2) : Experiment :=
  if i = 0 then a else b

def fork (a b : Experiment) : Experiment :=
  .ask 1 1 zero_le_one (pair a b)

theorem fork_mass (a b : Experiment) (z : Bool) :
    (fork a b).mass z = a.mass z + b.mass z := by
  exact Fin.sum_univ_two (fun i => (pair a b i).mass z)

private lemma slots (i : Fin 2) : i = 0 ∨ i = 1 := by omega

theorem fork_depth (a b : Experiment) :
    (fork a b).depth = 1 + max a.depth b.depth := by
  rw [fork, PriorPriceCost.Tree.depth, Nat.add_comm]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases slots i with h | h
    · subst i
      exact le_max_left _ _
    · subst i
      exact le_max_right _ _
  · apply max_le
    · exact Finset.le_sup (f := fun i => (pair a b i).depth) (mem_univ 0)
    · exact Finset.le_sup (f := fun i => (pair a b i).depth) (mem_univ 1)

theorem fork_cost (a b : Experiment) (p : ℝ) :
    (fork a b).cost p = PriorPriceCost.mix p (fork a b).mass + (a.cost p + b.cost p) := by
  rw [fork, PriorPriceCost.Tree.cost_ask, one_mul, Fin.sum_univ_two]
  rfl

theorem fork_gain (a b : Experiment) : (fork a b).gain = a.gain + b.gain := by
  rw [fork, PriorPriceCost.Tree.gain, PriorPriceCost.Tree.leaves, Fin.sum_univ_two]
  rfl

/-- Slot 0 is the negative answer. Both slots exist even if one has no mass. -/
def encode : Tree → Pool → Experiment
  | .stop, d => leaf d.masses d.masses_nonneg
  | .ask i a b, d => fork (encode a (d.no i)) (encode b (d.yes i))

theorem encode_mass (t : Tree) (d : Pool) : (encode t d).mass = d.masses := by
  induction t generalizing d with
  | stop => rfl
  | ask i a b ha hb =>
    funext z
    rw [encode, fork_mass, ha, hb, d.split_mass]

theorem encode_depth (t : Tree) (d : Pool) : (encode t d).depth = t.depth := by
  induction t generalizing d with
  | stop => rfl
  | ask i a b ha hb => rw [encode, fork_depth, ha, hb, Tree.depth]

/-- Unit charges on the actual transcripts, split by input law. -/
def work (d : Pool) (t : Tree) (p : ℝ) : ℝ :=
  (1 - p) * (∑ j ∈ d.s, d.weight j * (t.run (marked j)).length) +
    p * (d.atom * (t.run blank).length)

theorem work_ask (i : ℕ) (a b : Tree) (d : Pool) (p : ℝ) :
    work d (.ask i a b) p = PriorPriceCost.mix p d.masses +
      (work (d.no i) a p + work (d.yes i) b p) := by
  have split :
      (∑ j ∈ d.s, d.weight j * ((Tree.ask i a b).run (marked j)).length) =
        (∑ j ∈ d.s, d.weight j) +
          ((∑ j ∈ (d.no i).s, d.weight j * (a.run (marked j)).length) +
           (∑ j ∈ (d.yes i).s, d.weight j * (b.run (marked j)).length)) := by
    simp only [Pool.no, Pool.yes, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j <;> simp [Tree.run, marked, h] <;> ring
  unfold work PriorPriceCost.mix
  rw [split]
  simp only [Pool.masses, Pool.no, Pool.yes, Tree.run, blank, Bool.false_eq_true,
    if_false, List.length_cons, Nat.cast_add, Nat.cast_one]
  ring

theorem encode_cost (t : Tree) (d : Pool) (p : ℝ) :
    (encode t d).cost p = work d t p := by
  induction t generalizing d with
  | stop =>
    simp [encode, PriorPriceCost.Tree.cost, PriorPriceCost.Tree.leaves, work, Tree.run]
  | ask i a b ha hb =>
    have h := encode_mass (.ask i a b) d
    rw [encode] at h
    rw [encode, fork_cost, h, ha, hb, work_ask]

/-- Among the answers in a subtree only the all-negative continuation
can carry any of side one's mass. -/
def miss (d : Pool) (t : Tree) : ℝ :=
  ∑ j ∈ d.s, if j ∈ t.path then 0 else d.weight j

theorem miss_nonneg (d : Pool) (t : Tree) : 0 ≤ miss d t := by
  apply sum_nonneg
  intro j hj
  split
  · exact le_rfl
  · exact d.nonneg j hj

theorem miss_ask (d : Pool) (i : ℕ) (a b : Tree) :
    miss d (.ask i a b) = miss (d.no i) a := by
  simp only [miss, Tree.path, List.mem_cons, Pool.no, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem encode_gain (t : Tree) (d : Pool) :
    (encode t d).gain = max (d.atom - miss d t) 0 := by
  induction t generalizing d with
  | stop =>
    simp [encode, PriorPriceCost.Tree.gain, PriorPriceCost.Tree.leaves, Pool.masses,
      miss, Tree.path]
  | ask i a b ha hb =>
    rw [encode, fork_gain, ha, hb, miss_ask]
    have h : (d.yes i).atom - miss (d.yes i) b ≤ 0 :=
      sub_nonpos.mpr (miss_nonneg _ _)
    rw [max_eq_right h, add_zero]
    rfl

def cube (hw : Law n w) (t : Tree) : Experiment := encode t (.start hw)

theorem cube_normal (hw : Law n w) (t : Tree) : (cube hw t).Normal := by
  intro b
  rw [cube, encode_mass]
  cases b
  · exact hw.total
  · rfl

theorem cube_depth (hw : Law n w) (t : Tree) : (cube hw t).depth = t.depth :=
  encode_depth _ _

theorem cube_cost (hw : Law n w) (t : Tree) (p : ℝ) :
    (cube hw t).cost p = cost n w p t := by
  rw [cube, encode_cost]
  simp only [work, Pool.start, one_mul, cost]

theorem miss_add_seen (hw : Law n w) (t : Tree) :
    miss (.start hw) t + seen n w t.path = 1 := by
  simp only [miss, Pool.start, seen, sum_filter, ← sum_add_distrib]
  refine Eq.trans ?_ hw.total
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j ∈ t.path <;> simp [h]

/-- The half-L1 distance on leaf occurrences equals the supremum over
events of labelled query/answer traces, including when positions repeat. -/
theorem cube_tv (hw : Law n w) (t : Tree) : (cube hw t).tv = tv n w t := by
  rw [PriorPriceCost.Tree.tv_eq_gain (cube_normal hw t), cube, encode_gain, tv_eq_seen hw]
  have h := miss_add_seen hw t
  have hs : 0 ≤ seen n w t.path :=
    sum_nonneg fun j hj => hw.nonneg j (mem_range.mp (mem_filter.mp hj).1)
  change max (1 - miss (.start hw) t) 0 = _
  rw [show 1 - miss (.start hw) t = seen n w t.path by linarith, max_eq_left hs]

/-- A physical cut can stop or retain the same coordinate and cut both
children. It can never substitute another coordinate. -/
inductive Trim : Tree → Tree → Prop
  | stop (t : Tree) : Trim t .stop
  | keep {i : ℕ} {a b u v : Tree} (l : Trim a u) (r : Trim b v) :
      Trim (.ask i a b) (.ask i u v)

theorem Trim.valid {t r : Tree} (h : Trim t r) (ht : t.legal n) :
    r.legal n ∧ r.depth ≤ t.depth := by
  induction h with
  | stop => exact ⟨trivial, Nat.zero_le _⟩
  | keep _ _ left right =>
    obtain ⟨hi, ha, hb⟩ := ht
    obtain ⟨hu, h₁⟩ := left ha
    obtain ⟨hv, h₂⟩ := right hb
    exact ⟨⟨hi, hu, hv⟩, Nat.add_le_add_left (max_le_max h₁ h₂) 1⟩

private theorem stop_cut (t : Tree) (d : Pool) :
    encode .stop d = leaf (encode t d).mass (encode t d).mass_nonneg := by
  simp only [encode, encode_mass]

theorem Trim.cuts {t r : Tree} (h : Trim t r) (d : Pool) :
    Cuts (encode t d) (encode r d) := by
  induction h generalizing d with
  | stop t =>
    rw [stop_cut t]
    exact .stop _
  | @keep i _ _ _ _ _ _ ha hb =>
    rw [encode, encode]
    apply Cuts.keep
    intro j
    rcases slots j with rfl | rfl
    · exact ha (d.no i)
    · exact hb (d.yes i)

private theorem fork_cut {a b z : Experiment} (h : Cuts (fork a b) z) :
    z = leaf (fork a b).mass (fork a b).mass_nonneg ∨
      ∃ u v, Cuts a u ∧ Cuts b v ∧ fork u v = z := by
  unfold fork at h
  cases h with
  | stop => exact .inl rfl
  | @keep _ _ _ _ f sub =>
    refine .inr ⟨f 0, f 1, sub 0, sub 1, ?_⟩
    unfold fork
    congr 1
    funext i
    rcases slots i with rfl | rfl <;> rfl

/-- Equality of cut sets for a fixed source tree. This does not assert
that the encoding is injective on labelled trees. -/
theorem cuts_iff (t : Tree) (d : Pool) (z : Experiment) :
    Cuts (encode t d) z ↔ ∃ r, Trim t r ∧ encode r d = z := by
  constructor
  · intro h
    induction t generalizing d z with
    | stop =>
      rw [encode] at h
      cases h
      exact ⟨.stop, .stop _, rfl⟩
    | ask i a b ha hb =>
      rw [encode] at h
      rcases fork_cut h with e | ⟨u, v, hu, hv, rfl⟩
      · refine ⟨.stop, .stop _, ?_⟩
        rw [stop_cut (.ask i a b), encode, e]
      · obtain ⟨l, hl, rfl⟩ := ha _ _ hu
        obtain ⟨r, hr, rfl⟩ := hb _ _ hv
        exact ⟨.ask i l r, .keep hl hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact hr.cuts d

/-- The whole family, including paid repeats, unused coordinates and
arbitrary decisions after a positive answer. -/
def family (hw : Law n w) : Family n where
  trees := {z | ∃ t : Tree, t.legal n ∧ t.depth ≤ n ∧ cube hw t = z}
  normal := by
    rintro _ ⟨t, _, _, rfl⟩
    exact cube_normal hw t
  depth_le := by
    rintro _ ⟨t, _, hd, rfl⟩
    exact (cube_depth hw t).le.trans hd
  closed := by
    rintro _ ⟨t, ht, hd, rfl⟩ z hz
    obtain ⟨r, hr, e⟩ := (cuts_iff t (.start hw) z).mp hz
    obtain ⟨legal, depth⟩ := hr.valid ht
    exact ⟨r, legal, depth.trans hd, e⟩
  informative := by
    obtain ⟨ht, hd⟩ := ordered_valid (le_refl n)
    refine ⟨cube hw (ordered n), ⟨_, ht, hd.le, rfl⟩, ?_⟩
    rw [cube_tv, (ordered_values hw 0 (le_refl n)).1, hw.total]
    exact zero_lt_one

theorem ratios_eq (hw : Law n w) (p : ℝ) :
    (family hw).ratios p = prices n w p := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, ht, hd, rfl⟩, hv, e⟩
    rw [cube_tv] at hv e
    rw [cube_cost] at e
    exact ⟨t, ht, hd, hv, e⟩
  · rintro ⟨t, ht, hd, hv, e⟩
    refine ⟨cube hw t, ⟨_, ht, hd, rfl⟩, ?_, ?_⟩
    · rwa [cube_tv]
    · rwa [cube_cost, cube_tv]

theorem price_eq (hw : Law n w) (p : ℝ) :
    (family hw).price p = V n w p := congrArg sInf (ratios_eq hw p)

/-! ## From a partition to a price -/

open PriorPriceCost (Priors)

def sharpLaw (hn : 0 < n) (h : Priors p q) : Law n (witness n q) :=
  (witness_spec hn (h.hp.trans_lt h.hpq) h.hq).1

/-- The coefficient is computed from the physical distribution's own
remaining mass. The witness depends on the higher prior alone. -/
theorem partition_value (hn : 0 < n) (h : Priors p q) :
    PriorPrice.cost n p q (MarkPrices.residual (witness n q)) =
      PriorPrice.A n p q := by
  rw [residual_eq_grid n h.hq, PriorPrice.grid_cost hn h.hp h.hpq h.hq]

/-- Each term in the partition sum is a normalized charge on the
corresponding physical query, with the actual optimum as denominator. -/
theorem step_identity (hn : 0 < n) (h : Priors p q) {i : ℕ} (hi : i < n) :
    step (witness n q) p i =
      (family (sharpLaw hn h)).price q *
        (PriorPriceCost.R p q (PriorPrice.grid n q i) * witness n q i) := by
  have hq := h.hp.trans_lt h.hpq
  obtain ⟨hw, hr, hf⟩ := witness_spec hn hq h.hq
  have hv := (value_pair hw hr hf h.hp h.hpq.le h.hq).2
  have hd := (PriorPrice.grid_descending hn hq h.hq).mix_pos hq h.hq hi.le
  have he (r : ℝ) :
      step (witness n q) r i = PriorPrice.mix r (PriorPrice.grid n q i) := by
    rw [← residual_eq_grid n h.hq]
    unfold step PriorPrice.mix MarkPrices.residual
    ring
  rw [price_eq, hv, R_eq, PriorPrice.R, mul_left_comm, ← hf i hi, he q,
    div_mul_cancel₀ _ hd.ne', he p]

/-- Both infima are attained on the same full scan. This lemma also works
when the allowed family is smaller but still contains the full scan. -/
theorem restricted_minimum (hw : Law n w) (hr : Ranked n w)
    {D : ℝ} (hf : Flat n w q D) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (G : Family n) (sub : G.trees ⊆ (family hw).trees)
    (full : cube hw (ordered n) ∈ G.trees) :
    IsLeast (G.ratios p) (bill w p n) := by
  obtain ⟨ht, hc⟩ := ordered_values hw p (le_refl n)
  constructor
  · refine ⟨_, full, ?_, ?_⟩
    · rw [cube_tv, ht, hw.total]
      exact zero_lt_one
    · rw [cube_cost, cube_tv, ht, hw.total, div_one, hc]
  · rintro x ⟨t, ht', hv, he⟩
    apply (minimum_full hw hr hf hp hpq hq).2
    rw [← ratios_eq hw]
    exact ⟨t, sub ht', hv, he⟩

theorem full_member (hw : Law n w) :
    cube hw (ordered n) ∈ (family hw).trees :=
  ⟨_, (ordered_valid (le_refl n)).1, (ordered_valid (le_refl n)).2.le, rfl⟩

/-- Sharpness in the exact Family interface. No path inequality is assumed. -/
theorem sharpness (hn : 0 < n) (h : Priors p q) :
    let F := family (sharpLaw hn h)
    0 < F.price q ∧
    F.price p = PriorPrice.A n p q * F.price q ∧
    ∀ B : ℝ, PriorPrice.A n p q < B → F.price p < B * F.price q := by
  dsimp only
  rw [price_eq, price_eq, ← factor_eq]
  exact (sharp hn h.hp h.hpq h.hq).2

/-- Prices in the two branches of the book's formula. -/
theorem value_formula (hn : 0 < n) (h : Priors p q) :
    let F := family (sharpLaw hn h)
    let D := if q = 1 then (n : ℝ) else (1 - q) / (1 - PriorPrice.root n q)
    F.price q = D ∧ F.price p = PriorPrice.A n p q * D := by
  obtain ⟨hw, hr, hf⟩ := witness_spec hn (h.hp.trans_lt h.hpq) h.hq
  have he := (price_eq hw q).trans (value_pair hw hr hf h.hp h.hpq.le h.hq).2
  exact ⟨he, (sharpness hn h).2.1.trans (congrArg (PriorPrice.A n p q * ·) he)⟩

/-- The ratio of the two actual infima is the minimum over partitions. -/
theorem price_ratio_minimum (hn : 0 < n) (h : Priors p q) :
    let F := family (sharpLaw hn h)
    IsLeast {x : ℝ | ∃ z, PriorPrice.Descending n z ∧ PriorPrice.cost n p q z = x}
      (F.price p / F.price q) := by
  obtain ⟨pos, eq, _⟩ := sharpness hn h
  dsimp only
  rw [eq, mul_div_cancel_right₀ _ pos.ne']
  exact PriorPrice.partition_minimum hn h.hp h.hpq h.hq

/-- Equality also holds for any pruning-closed restriction containing
the ordered full scan. No closure under permutation is needed here. -/
theorem restricted_sharpness (hn : 0 < n) (h : Priors p q) (G : Family n)
    (sub : G.trees ⊆ (family (sharpLaw hn h)).trees)
    (full : cube (sharpLaw hn h) (ordered n) ∈ G.trees) :
    0 < G.price q ∧ G.price p = PriorPrice.A n p q * G.price q := by
  obtain ⟨hw, hr, hf⟩ := witness_spec hn (h.hp.trans_lt h.hpq) h.hq
  have eq (r : ℝ) (hr₀ : 0 ≤ r) (hrq : r ≤ q) :
      G.price r = (family hw).price r := by
    rw [price_eq]
    exact (restricted_minimum hw hr hf hr₀ hrq h.hq G sub full).csInf_eq.trans
      (minimum_full hw hr hf hr₀ hrq h.hq).csInf_eq.symm
  rw [eq _ (h.hp.trans h.hpq.le) le_rfl, eq _ h.hp h.hpq.le]
  exact ⟨(sharpness hn h).1, (sharpness hn h).2.1⟩

/-- The cube itself refutes any strict improvement over A. -/
theorem no_improvement (hn : 0 < n) (h : Priors p q) {B : ℝ}
    (hb : PriorPrice.A n p q < B) :
    ¬ ∀ G : Family n, B * G.price q ≤ G.price p := by
  intro bound
  exact (not_lt_of_ge (bound _)) ((sharpness hn h).2.2 B hb)

/-- A path guarantee above the partition minimum is already impossible
on the physical witness, via the cost module's reduction. -/
theorem no_path_improvement (hn : 0 < n) (h : Priors p q) {B : ℝ}
    (hb : PriorPrice.A n p q < B) :
    ¬ PriorPriceCost.Tree.PathBound n p q B :=
  fun path => no_improvement hn h hb (fun G => G.price_comparison h path)

/-! ## All cuts of the extremizing tree -/

theorem trim_scan (l : List ℕ) {r : Tree} (h : Trim (.scan l) r) :
    ∃ k ≤ l.length, r = .scan (l.take k) := by
  induction l generalizing r with
  | nil =>
    rw [Tree.scan] at h
    cases h
    exact ⟨0, le_rfl, rfl⟩
  | cons i l ih =>
    rw [Tree.scan] at h
    cases h with
    | stop => exact ⟨0, Nat.zero_le _, rfl⟩
    | keep left right =>
      cases right
      obtain ⟨k, hk, rfl⟩ := ih left
      exact ⟨k + 1, Nat.succ_le_succ hk, rfl⟩

theorem take_trim (l : List ℕ) (k : ℕ) : Trim (.scan l) (.scan (l.take k)) := by
  induction l generalizing k with
  | nil => simp only [List.take_nil, Tree.scan]; exact .stop _
  | cons i l ih =>
    cases k with
    | zero => exact .stop _
    | succ k => exact .keep (ih k) (.stop _)

/-- A cut may have zero TV. All cuts, including that one, are prefixes.
The maximum prefix length here is the scan length, independently of n. -/
theorem scan_cuts (hw : Law n w) (l : List ℕ) (z : Experiment) :
    Cuts (cube hw (.scan l)) z ↔
      ∃ k ≤ l.length, z = cube hw (.scan (l.take k)) := by
  rw [cube, cuts_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨k, hk, rfl⟩ := trim_scan l hr
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨_, take_trim l k, rfl⟩

theorem cuts_ordered (hw : Law n w) (m : ℕ) (z : Experiment) :
    Cuts (cube hw (ordered m)) z ↔ ∃ k ≤ m, z = cube hw (ordered k) := by
  rw [ordered, scan_cuts, List.length_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [List.take_range, min_eq_left hk]
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [List.take_range, min_eq_left hk, ordered]⟩

theorem cut_price (hw : Law n w) {D : ℝ} (hf : Flat n w q D)
    {z : Experiment} (hz : Cuts (cube hw (ordered n)) z) :
    z.cost q = D * z.tv := by
  obtain ⟨k, hk, rfl⟩ := (cuts_ordered hw n z).mp hz
  obtain ⟨ht, hc⟩ := ordered_values hw q hk
  rw [cube_cost, cube_tv, ht, hc, flat_bill hf hk]

/-! ## Equality for the common uniform draw -/

open PriorPriceCost (cap mix R)
open PriorPriceCost.Tree (prune prune_cuts)

/-- After k negative replies the surviving marked mass is the miss
probability for the truncated list. This includes k = length. -/
theorem blank_address (l : List ℕ) (d : Pool) {k : ℕ} (hk : k ≤ l.length) :
    ∃ u, (encode (.scan l) d).atAddr (List.replicate k 0) = some u ∧
      u.mass true = d.atom ∧ u.mass false = miss d (.scan (l.take k)) := by
  induction k generalizing l d with
  | zero =>
    refine ⟨encode (.scan l) d, ?_, ?_, ?_⟩
    · simp [PriorPriceCost.Tree.atAddr]
    · rw [encode_mass]; rfl
    · simp [encode_mass, Pool.masses, miss, Tree.scan, Tree.path]
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons i l =>
      obtain ⟨u, hu, ht, hf⟩ := ih l (d.no i) (Nat.le_of_succ_le_succ hk)
      refine ⟨u, ?_, ht, ?_⟩
      · exact hu
      · rw [List.take_succ_cons, Tree.scan, miss_ask, hf]

/-- Read the coordinates directly from the cost module's tree. The
address at depth n is a leaf with cap zero, not a further query. -/
theorem grid_at_address (hn : 0 < n) (h : Priors p q) {k : ℕ} (hk : k ≤ n) :
    let t := cube (sharpLaw hn h) (ordered n)
    ∃ u, t.atAddr (List.replicate k 0) = some u ∧ u.mass true = 1 ∧
      u.mass false = PriorPrice.grid n q k ∧ cap u.mass = PriorPrice.grid n q k := by
  let hw := sharpLaw hn h
  obtain ⟨u, addr, ht, hf⟩ := blank_address (List.range n) (.start hw)
    (k := k) (by rwa [List.length_range])
  rw [List.take_range, min_eq_left hk] at hf
  change u.mass true = 1 at ht
  have e : u.mass false = PriorPrice.grid n q k := by
    have hm := miss_add_seen hw (ordered k)
    rw [ordered, Tree.path_scan, seen_range hk] at hm
    rw [hf, ← residual_eq_grid n h.hq, MarkPrices.residual]
    exact eq_sub_of_add_eq hm
  refine ⟨u, addr, ht, e, ?_⟩
  have le := ((PriorPrice.grid_descending hn (h.hp.trans_lt h.hpq) h.hq).bounds hk).2
  simp [cap, ht, e, min_eq_right le]

private theorem fork_bill (a c : Experiment) (p q b : ℝ) :
    (fork a c).bill p q b =
      let d := min b (R p q (cap (fork a c).mass))
      d * mix q (fork a c).mass + (a.bill p q d + c.bill p q d) := by
  rw [fork, PriorPriceCost.Tree.bill]
  dsimp only
  rw [one_mul, Fin.sum_univ_two]
  rfl

theorem Pool.no_le (d : Pool) (i : ℕ) : (d.no i).masses false ≤ d.masses false :=
  (le_add_of_nonneg_right ((d.yes i).masses_nonneg false)).trans_eq
    (d.split_mass i false)

theorem Pool.cap_eq (d : Pool) (ha : d.atom = 1) (hm : d.masses false ≤ 1) :
    cap d.masses = d.masses false := by
  have he : d.masses true = 1 := ha
  simp only [cap, he, one_ne_zero, if_false, div_one, min_eq_right hm]

/-- On a scan the only continuing branch keeps all the blank mass and
can only lose marked mass. The running minimum is therefore the current
threshold, and the expected charge at each query exactly covers its p-cost. -/
theorem scan_bill (h : Priors p q) (l : List ℕ) (d : Pool) (b : ℝ)
    (ha : d.atom = 1) (hm : d.masses false ≤ 1) (hb : R p q (d.masses false) ≤ b) :
    (encode (.scan l) d).bill p q b = (encode (.scan l) d).cost p := by
  induction l generalizing d b with
  | nil =>
    simp [Tree.scan, encode, PriorPriceCost.Tree.bill, PriorPriceCost.Tree.cost,
      PriorPriceCost.Tree.leaves]
  | cons i l ih =>
    have he := encode_mass (.ask i (.scan l) .stop) d
    rw [encode] at he
    have hm' := (d.no_le i).trans hm
    have ht := h.R_mono ⟨(d.no i).masses_nonneg false, hm'⟩
      ⟨d.masses_nonneg false, hm⟩ (d.no_le i)
    have fee : R p q (d.masses false) * mix q d.masses = mix p d.masses := by
      have one : d.masses true = 1 := ha
      simp only [R, mix, one, mul_one]
      exact div_mul_cancel₀ _ (h.den_pos (d.masses_nonneg false)).ne'
    rw [Tree.scan, encode, fork_bill, fork_cost]
    dsimp only
    rw [he, d.cap_eq ha hm, min_eq_right hb, fee, ih (d.no i) _ ha hm' ht]
    simp [encode, PriorPriceCost.Tree.bill, PriorPriceCost.Tree.cost, PriorPriceCost.Tree.leaves]

open MeasureTheory

/-- For any scanning order (even with repeats), expected q-cost after the
specified random pruning equals the original p-cost. -/
theorem mean_cost_eq (hw : Law n w) (h : Priors p q) (l : List ℕ) :
    let t := cube hw (.scan l)
    (∫ u in Set.Ioc (0 : ℝ) 1, (prune p q u t).cost q) = t.cost p := by
  dsimp only
  rw [(PriorPriceCost.Tree.cost_area h _ zero_le_one).value]
  apply scan_bill h l (.start hw) 1 rfl hw.total.le
  exact (h.R_mem ⟨(Pool.start hw).masses_nonneg false, hw.total.le⟩).2

/-- On the full scan every realized cut, including early termination,
has its variation paid at exactly the optimal q-price. -/
theorem full_scan (hn : 0 < n) (h : Priors p q) :
    let hw := sharpLaw hn h
    let F := family hw
    let t := cube hw (ordered n)
    t ∈ F.trees ∧ t.depth = n ∧ t.tv = 1 ∧ t.cost p = F.price p ∧
    ∀ z, Cuts t z → z.cost q = F.price q * z.tv := by
  dsimp only
  obtain ⟨hw, hr, hf⟩ := witness_spec hn (h.hp.trans_lt h.hpq) h.hq
  obtain ⟨ht, hc⟩ := full_attains hn h.hp h.hpq h.hq
  refine ⟨full_member _, ?_, ?_, ?_, ?_⟩
  · rw [cube_depth, (ordered_valid (le_refl n)).2]
  · rwa [cube_tv]
  · rwa [cube_cost, price_eq]
  · rw [price_eq, (value_pair hw hr hf h.hp h.hpq.le h.hq).2]
    exact fun _ hz => cut_price hw hf hz

/-- The actual common-U pruning realizes the partition minimum. This
computes both integrals using cost equality and pointwise prefix prices,
without invoking a general path lower bound. -/
theorem pruning_equalities (hn : 0 < n) (h : Priors p q) :
    let t := cube (sharpLaw hn h) (ordered n)
    PriorPriceCost.Area 1 (fun u => (prune p q u t).cost q) (t.cost p) ∧
    PriorPriceCost.Area 1 (fun u => (prune p q u t).tv) (PriorPrice.A n p q) := by
  let hw := sharpLaw hn h
  let F := family hw
  let t := cube hw (ordered n)
  have hc : (∫ u in Set.Ioc (0 : ℝ) 1, (prune p q u t).cost q) = t.cost p :=
    mean_cost_eq hw h (List.range n)
  refine ⟨⟨(PriorPriceCost.Tree.cost_area h t zero_le_one).integrable, hc⟩,
    (PriorPriceCost.Tree.tv_area h (cube_normal hw (ordered n)) zero_le_one).integrable, ?_⟩
  obtain ⟨_, _, _, hcost, hcut⟩ := full_scan hn h
  have he : (fun u => (prune p q u t).cost q) = fun u => F.price q * (prune p q u t).tv :=
    funext fun u => hcut _ (prune_cuts p q u t)
  obtain ⟨hpos, hsharp, _⟩ := sharpness hn h
  have hc' : t.cost p = F.price q * PriorPrice.A n p q :=
    hcost.trans (hsharp.trans (mul_comm _ _))
  rw [he, integral_mul_left, hc'] at hc
  exact mul_left_cancel₀ hpos.ne' hc

/-! ## A forced order can destroy equality -/

theorem cuts_refl (z : Experiment) : Cuts z z := by
  induction z with
  | leaf _ _ => exact .stop _
  | ask _ _ _ _ ih => exact .keep ih

theorem cuts_trans {t u z : Experiment} (h : Cuts t u) (g : Cuts u z) : Cuts t z := by
  induction g generalizing t with
  | stop =>
    simp only [h.mass_eq]
    exact .stop _
  | keep _ ih =>
    cases h with
    | keep hs => exact .keep fun i => ih i (hs i)

/-- Generate a family from one informative tree by closing under cuts. -/
def below (F : Family n) (t : Experiment) (ht : t ∈ F.trees) (hv : 0 < t.tv) :
    Family n where
  trees := {z | Cuts t z}
  normal := fun z hz => F.normal z (F.closed t ht z hz)
  depth_le := fun z hz => F.depth_le z (F.closed t ht z hz)
  closed := fun _ hu _ hz => cuts_trans hu hz
  informative := ⟨t, cuts_refl t, hv⟩

/-- The good order alone suffices. The set contains exactly its prefixes. -/
theorem prefixes_attain (hn : 0 < n) (h : Priors p q) :
    let hw := sharpLaw hn h
    ∃ G : Family n,
      (∀ z, z ∈ G.trees ↔ ∃ k ≤ n, z = cube hw (ordered k)) ∧
      0 < G.price q ∧ G.price p = PriorPrice.A n p q * G.price q := by
  let hw := sharpLaw hn h
  let t := cube hw (ordered n)
  have hv : 0 < t.tv := zero_lt_one.trans_eq (full_scan hn h).2.2.1.symm
  let G := below (family hw) t (full_member hw) hv
  refine ⟨G, cuts_ordered hw n, restricted_sharpness hn h G ?_ (cuts_refl t)⟩
  exact fun z hz => (family hw).closed t (full_member hw) z hz

namespace Two

theorem total (hw : Law 2 w) : w 0 + w 1 = 1 := by
  simpa [mass, sum_range_succ] using hw.total

theorem reverse_tv (hw : Law 2 w) : (cube hw (.scan [1, 0])).tv = 1 := by
  rw [cube_tv, tv_eq_seen hw, Tree.path_scan, seen, sum_filter]
  simpa [sum_range_succ] using total hw

theorem reverse_cost (hw : Law 2 w) (r : ℝ) :
    (cube hw (.scan [1, 0])).cost r = 2 - (1 - r) * w 1 := by
  rw [cube_cost, scan_cost hw]
  simp [sum_range_succ, seen, sum_filter]

theorem reverse_mem (hw : Law 2 w) : cube hw (.scan [1, 0]) ∈ (family hw).trees := by
  refine ⟨_, Tree.legal_scan ?_, ?_, rfl⟩ <;> simp

def reverseFamily (hw : Law 2 w) : Family 2 :=
  below (family hw) (cube hw (.scan [1, 0])) (reverse_mem hw)
    (by rw [reverse_tv]; exact zero_lt_one)

theorem reverse_price (hw : Law 2 w) (hl : w 1 ≤ w 0) {r : ℝ} (hr : r ≤ 1) :
    (reverseFamily hw).price r = 2 - (1 - r) * w 1 := by
  have least : IsLeast ((reverseFamily hw).ratios r) (2 - (1 - r) * w 1) := by
    constructor
    · refine ⟨cube hw (.scan [1, 0]), cuts_refl _, ?_, ?_⟩
      · rw [reverse_tv]; exact zero_lt_one
      · rw [reverse_cost, reverse_tv, div_one]
    · rintro _ ⟨z, hz, hv, rfl⟩
      apply (le_div_iff hv).mpr
      obtain ⟨k, hk, rfl⟩ := (scan_cuts hw [1, 0] z).mp hz
      change k ≤ 2 at hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · simp [cube_tv, tv_eq_seen hw, seen] at hv
      · change _ * (cube hw (.scan [1])).tv ≤ (cube hw (.scan [1])).cost r
        have htv : (cube hw (.scan [1])).tv = w 1 := by
          simp [cube_tv, tv_eq_seen hw, seen, sum_filter, sum_range_succ]
        have hc : (cube hw (.scan [1])).cost r = 1 := by
          simp [cube_cost, scan_cost hw, sum_range_succ, seen]
        rw [htv, hc]
        have hn := hw.nonneg 1 (by decide)
        exact (mul_le_mul_of_nonneg_right
          (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hr) hn)) hn).trans
          (by linarith [total hw])
      · change _ * (cube hw (.scan [1, 0])).tv ≤ (cube hw (.scan [1, 0])).cost r
        rw [reverse_tv, reverse_cost, mul_one]
  exact least.csInf_eq

theorem forward_price (h : Priors p q) {r : ℝ} (hr : 0 ≤ r) (hrq : r ≤ q) :
    (family (sharpLaw (by decide : 0 < 2) h)).price r =
      2 - (1 - r) * witness 2 q 0 := by
  obtain ⟨hw, hl, hf⟩ := witness_spec (by decide : 0 < 2) (h.hp.trans_lt h.hpq) h.hq
  rw [price_eq, (value_pair hw hl hf hr hrq h.hq).1]
  simp [bill, step, mass, sum_range_succ]

/-- The same two input laws, unit fees, both distinct bits, maximum depth
two, and all cuts. Changing only the available order breaks equality for
every interior higher prior. -/
theorem forced_order_gap (h : Priors p q) (hq : q < 1) :
    let hw := sharpLaw (by decide : 0 < 2) h
    let G := reverseFamily hw
    G.trees ⊆ (family hw).trees ∧
    cube hw (.scan [1, 0]) ∈ G.trees ∧ (cube hw (.scan [1, 0])).depth = 2 ∧
    PriorPrice.A 2 p q * G.price q < G.price p := by
  have hn : 0 < 2 := by decide
  let hw := sharpLaw hn h
  have lt : witness 2 q 1 < witness 2 q 0 := by
    rw [witness_eq_width 2 h.hq]
    exact PriorPrice.grid_width_strictAnti hn (h.hp.trans_lt h.hpq) hq zero_lt_one
  refine ⟨fun z hz => (family hw).closed _ (reverse_mem hw) z hz, cuts_refl _, ?_, ?_⟩
  · rw [cube_depth, Tree.depth_scan]; rfl
  · obtain ⟨pos, eq, _⟩ := sharpness hn h
    apply (mul_lt_mul_right pos).mp
    rw [mul_right_comm, ← eq, reverse_price hw lt.le h.hq,
      reverse_price hw lt.le (h.hpq.le.trans h.hq), forward_price h h.hp h.hpq.le,
      forward_price h (h.hp.trans h.hpq.le) le_rfl]
    linarith only [mul_pos (sub_pos.mpr h.hpq) (sub_pos.mpr lt)]

end Two

#print axioms run_from_cube
#print axioms factor_eq
#print axioms R_eq
#print axioms residual_eq_grid
#print axioms witness_eq_width
#print axioms cube_depth
#print axioms cube_cost
#print axioms cube_tv
#print axioms cuts_iff
#print axioms ratios_eq
#print axioms price_eq
#print axioms step_identity
#print axioms sharpness
#print axioms value_formula
#print axioms price_ratio_minimum
#print axioms restricted_sharpness
#print axioms no_improvement
#print axioms no_path_improvement
#print axioms grid_at_address
#print axioms full_scan
#print axioms mean_cost_eq
#print axioms pruning_equalities
#print axioms prefixes_attain
#print axioms Two.forced_order_gap

end CubeAlignment
end
