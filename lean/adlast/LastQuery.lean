import Adaptive

/-!
The binary last-query example in §5 of "The cost of answering before the first query".
An address is an element of Q. Every address stores one Bool, and true means yes.
The target below is specified by Hamming weight independently of the realizing trees.
-/

open Finset SquareFlow
noncomputable section
namespace PrivateRead.LastQuery

variable {Q A Y : Type} [Fintype Q] [DecidableEq Q]
local notation "r" => (Fintype.card Q : ℝ)
local notation "d" => (Fintype.card Q - 1 : ℕ)

section Bounds

variable {P : (Q → A) → Y → ℝ} {D : Draw (Tree Q A Y)}

/-- A change in the mass of a chosen answer costs a read of the changed address.
The neighbor and the answer may both depend on that address. -/
theorem neighbor_bound (hD : Exact P D) (x : Q → A) (z : Q → Q → A) (y : Q → Y)
    (hz : ∀ i j, j ≠ i → x j = z i j) :
    (∑ i, P x (y i)) ≤ (∑ i, P (z i) (y i)) + expected D x := by
  have step (i : Q) :
      P x (y i) ≤ P (z i) (y i) + D.mean (fun T => if i ∈ T.seen x then 1 else 0) := by
    rw [← hD, ← hD, ← Draw.mean_add]
    apply Draw.mean_mono
    intro T
    by_cases hi : i ∈ T.seen x
    · rw [if_pos hi]
      unfold hit
      split_ifs <;> norm_num
    · have ha := (T.agree x (z i) (fun j hj => hz i j (by
        intro e
        exact hi (e ▸ hj)))).1
      rw [if_neg hi, add_zero, ha]
  have h := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_add_distrib, Draw.mean_sum D (fun T i => if i ∈ T.seen x then 1 else 0)] at h
  simpa only [sum_boole, filter_mem_eq_inter, univ_inter, expected, Tree.reads] using h

private theorem mean_scale {X : Type} (M : Draw X) (c : ℝ) (f : X → ℝ) :
    M.mean (fun t => c * f t) = c * M.mean f := by
  simp only [Draw.mean, mul_sum, mul_left_comm]

/-- The last read is worth at most one extra unit above the budget for
nonempty paths. Immediate paths cannot reach the last read. -/
theorem read_budget (D : Draw (Tree Q A Y)) (x : Q → A) (hr : 1 ≤ Fintype.card Q) :
    expected D x + (r - 1) * immediate D ≤ r - 1 + tail D d x ∧
    tail D d x + immediate D ≤ 1 := by
  have cast : (d : ℝ) = r - 1 := by rw [Nat.cast_sub hr, Nat.cast_one]
  constructor
  · unfold expected immediate tail
    rw [← mean_scale, ← Draw.mean_add]
    have upper := D.mean_add (fun _ => r - 1) (fun T => if d < T.reads x then 1 else 0)
    rw [Draw.mean_const] at upper
    refine le_trans ?_ upper.le
    apply Draw.mean_mono
    intro T
    cases T with
    | stop y => simp [Tree.free, Tree.reads, Tree.seen]
    | ask i k =>
      simp only [Tree.free, mul_zero, add_zero]
      split
      · rw [sub_add_cancel]
        exact_mod_cast (card_le_univ ((Tree.ask i k).seen x))
      · rename_i h
        rw [add_zero, ← cast]
        exact_mod_cast (le_of_not_gt h)
  · unfold tail immediate
    rw [← Draw.mean_add]
    refine le_trans ?_ (D.mean_const 1).le
    apply Draw.mean_mono
    intro T
    cases T with
    | stop y => simp [Tree.free, Tree.reads, Tree.seen]
    | ask i k => simp only [Tree.free, add_zero]; split <;> norm_num

end Bounds

section Binary

def origin : Q → Bool := fun _ => false
def spike (i : Q) : Q → Bool := fun j => decide (j = i)
def ones (x : Q → Bool) : Finset Q := univ.filter (fun i => x i = true)

/-- The four rows of the table at weights 0, 1, 2 and at least 3. -/
def yes (x : Q → Bool) : ℝ :=
  if (ones x).card = 1 then 1 / r else
  if (ones x).card = 2 then (r - 2) / r else 1

def target (x : Q → Bool) (y : Bool) : ℝ := if y then yes x else 1 - yes x

theorem origin_yes : target (origin : Q → Bool) true = 1 := by
  simp [target, yes, ones, origin]

theorem spike_yes (i : Q) : target (spike i) true = 1 / r := by
  have h : ones (spike i) = {i} := by ext j; simp [ones, spike]
  simp [target, yes, h]

private theorem size_pos (hr : 3 ≤ Fintype.card Q) : 0 < r := by
  exact_mod_cast (show 0 < Fintype.card Q by omega)

theorem yes_floor (hr : 3 ≤ Fintype.card Q) (x : Q → Bool) : 1 / r ≤ yes x := by
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := size_pos hr
  unfold yes
  split
  · exact le_rfl
  split
  · exact div_le_div_of_nonneg_right (by linarith) hp.le
  · exact (div_le_one hp).mpr (by linarith)

theorem yes_ceiling (hr : 3 ≤ Fintype.card Q) (x : Q → Bool) : yes x ≤ 1 := by
  have h3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  unfold yes
  split
  · exact (div_le_one (size_pos hr)).mpr (by linarith)
  split
  · exact (div_le_one (size_pos hr)).mpr (by linarith)
  · exact le_rfl

/-- The two minima need not occur at the same input. Their sum is h. -/
theorem answer_minima (hr : 3 ≤ Fintype.card Q) :
    IsLeast (Set.range (fun x : Q → Bool => target x true)) (1 / r) ∧
    IsLeast (Set.range (fun x : Q → Bool => target x false)) 0 := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  constructor
  · refine ⟨⟨spike i, spike_yes i⟩, ?_⟩
    rintro t ⟨x, rfl⟩
    exact yes_floor hr x
  · refine ⟨⟨origin, ?_⟩, ?_⟩
    · change 1 - yes (origin : Q → Bool) = 0
      rw [show yes (origin : Q → Bool) = 1 from origin_yes, sub_self]
    · rintro t ⟨x, rfl⟩
      exact sub_nonneg.mpr (yes_ceiling hr x)

variable {D : Draw (Tree Q Bool Bool)}

/-- The origin contributes r copies of probability one on the left of
neighbor_bound, while the r singleton probabilities sum to one. -/
theorem origin_expected (hr : 3 ≤ Fintype.card Q) (hD : Exact target D) :
    r - 1 ≤ expected D origin := by
  have h := neighbor_bound hD origin spike (fun _ => true)
    (fun i j hji => by simp [origin, spike, hji])
  simp only [origin_yes, spike_yes, sum_const, card_univ, nsmul_eq_mul,
    mul_one, mul_div_cancel₀ _ (size_pos hr).ne'] at h
  linarith

/-- The bound on the mean leaves a deficit of (r - 1)b after immediate
answers. Only paths reaching the last read can make up that deficit. -/
theorem origin_constraints (hr : 3 ≤ Fintype.card Q) (hD : Exact target D) :
    0 ≤ immediate D ∧ immediate D ≤ 1 / r ∧
    (r - 1) * immediate D ≤ tail D d origin ∧ r - 1 ≤ expected D origin := by
  have he := origin_expected hr hD
  obtain ⟨hc, ht⟩ := read_budget D origin (by omega)
  refine ⟨?_, ?_, ?_, he⟩
  · unfold immediate
    refine le_trans (D.mean_const 0).ge ?_
    apply Draw.mean_mono
    intro T
    cases T <;> simp [Tree.free]
  · apply (le_div_iff (size_pos hr)).mpr
    linarith
  · linarith

end Binary

section Scan

/-- Query the listed coordinates. Reconstruct an input with the default
value a outside the list, then evaluate the prescribed function. -/
def scanList (a : A) : List Q → ((Q → A) → Y) → Tree Q A Y
  | [], f => .stop (f (fun _ => a))
  | i :: l, f => .ask i (fun v => scanList a l (fun z => f (Function.update z i v)))

theorem scanList_seen (a : A) (l : List Q) (f : (Q → A) → Y) (x : Q → A) :
    (scanList a l f).seen x = l.toFinset := by
  induction l generalizing f with
  | nil => simp [scanList, Tree.seen]
  | cons i l ih => simp [scanList, Tree.seen, ih]

theorem scanList_answer (a : A) (l : List Q) (f : (Q → A) → Y) (x : Q → A) :
    (scanList a l f).answer x = f (fun j => if j ∈ l then x j else a) := by
  induction l generalizing f with
  | nil => simp [scanList, Tree.answer]
  | cons i l ih =>
    rw [scanList, Tree.answer, ih]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [Function.update, h]

def scan (a : A) (s : Finset Q) (f : (Q → A) → Y) : Tree Q A Y := scanList a s.toList f

theorem scan_reads (a : A) (s : Finset Q) (f : (Q → A) → Y) (x : Q → A) :
    (scan a s f).reads x = s.card := by
  simp [scan, Tree.reads, scanList_seen]

theorem scan_free (a : A) (s : Finset Q) (f : (Q → A) → Y) (hs : 0 < s.card) :
    (scan a s f).free = 0 := by
  have h := scan_reads a s f (fun _ => a)
  cases he : scan a s f with
  | stop y =>
    rw [he] at h
    simp [Tree.reads, Tree.seen] at h
    omega
  | ask i k => rfl

theorem scan_answer (a : A) (s : Finset Q) (f : (Q → A) → Y)
    (hf : ∀ x z, (∀ i ∈ s, x i = z i) → f x = f z) (x : Q → A) :
    (scan a s f).answer x = f x := by
  rw [scan, scanList_answer]
  apply hf
  intro i hi
  simp [hi]

end Scan

section Omissions

/-- Seed i means that address i is omitted. -/
def vote (x : Q → Bool) (i : Q) : Bool := decide (((ones x).erase i).card ≠ 1)

def omit (i : Q) : Tree Q Bool Bool := scan false (univ.erase i) (fun x => vote x i)

theorem omit_answer (i : Q) (x : Q → Bool) : (omit i).answer x = vote x i := by
  apply scan_answer
  intro u v huv
  have he : (ones u).erase i = (ones v).erase i := by
    ext j
    by_cases hji : j = i
    · subst j; simp
    · simp [ones, hji, huv j (by simp [hji])]
  simp only [vote, he]

theorem omit_reads (i : Q) (x : Q → Bool) : (omit i).reads x = d := by
  rw [omit, scan_reads, card_erase_of_mem (mem_univ i), card_univ]

theorem omit_free (hr : 3 ≤ Fintype.card Q) (i : Q) : (omit i).free = 0 := by
  apply scan_free
  rw [card_erase_of_mem (mem_univ i), card_univ]
  omega

private theorem count_mem (s : Finset Q) :
    (∑ i : Q, if i ∈ s then (1 : ℝ) else 0) = (s.card : ℝ) := by
  rw [sum_boole, filter_mem_eq_inter, univ_inter]

/-- Count the successful omissions. With one set bit it must be omitted,
with two set bits neither can be omitted, and otherwise all seeds work. -/
theorem vote_count (hr : 3 ≤ Fintype.card Q) (x : Q → Bool) :
    (∑ i : Q, hit true (vote x i)) = r * yes x := by
  have hp := (size_pos hr).ne'
  unfold yes
  split
  next h1 =>
    rw [mul_div_cancel₀ _ hp]
    calc
      _ = ∑ i : Q, if i ∈ ones x then (1 : ℝ) else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ ones x
        · simp [vote, hit, hi, card_erase_of_mem hi, h1]
        · simp [vote, hit, hi, erase_eq_of_not_mem hi, h1]
      _ = 1 := by rw [count_mem, h1, Nat.cast_one]
  next h1 =>
    split
    next h2 =>
      rw [mul_div_cancel₀ _ hp]
      calc
        _ = ∑ i : Q, (1 - if i ∈ ones x then (1 : ℝ) else 0) := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ ones x
          · simp [vote, hit, hi, card_erase_of_mem hi, h2]
          · simp [vote, hit, hi, erase_eq_of_not_mem hi, h2]
        _ = r - 2 := by rw [sum_sub_distrib, count_mem, h2]; simp
    next h2 =>
      calc
        _ = ∑ _ : Q, (1 : ℝ) := by
          apply sum_congr rfl
          intro i _
          have he : ((ones x).erase i).card ≠ 1 := by
            by_cases hi : i ∈ ones x
            · rw [card_erase_of_mem hi]; omega
            · rw [erase_eq_of_not_mem hi]; exact h1
          simp [vote, he, hit]
        _ = r * 1 := by simp

theorem vote_mass (hr : 3 ≤ Fintype.card Q) (x : Q → Bool) (y : Bool) :
    (∑ i : Q, hit y (vote x i)) = r * target x y := by
  cases y with
  | true => exact vote_count hr x
  | false =>
    have comp (v : Bool) : hit false v = 1 - hit true v := by cases v <;> simp [hit]
    simp_rw [comp]
    rw [sum_sub_distrib, vote_count hr]
    simp [target, mul_sub]

theorem good_omission (hr : 3 ≤ Fintype.card Q) (x : Q → Bool) :
    ∃ i : Q, vote x i = true := by
  by_contra h
  have bad (i : Q) : hit true (vote x i) = 0 := by
    have hv : vote x i ≠ true := fun hi => h ⟨i, hi⟩
    simp [hit, Ne.symm hv]
  have hc := vote_count hr x
  simp only [bad, sum_const_zero] at hc
  exact (mul_pos (size_pos hr)
    (lt_of_lt_of_le (div_pos zero_lt_one (size_pos hr)) (yes_floor hr x))).ne hc

end Omissions

section Promotion

/-- Reserve seed a for a constant yes. The other seeds can read everything,
so they can compute the input-dependent transposition locally. -/
def front (a : Q) (w : (Q → Bool) → Q) (i : Q) : Tree Q Bool Bool :=
  if i = a then .stop true
  else scan false univ (fun x => vote x (Equiv.swap a (w x) i))

theorem front_answer (a : Q) (w : (Q → Bool) → Q) (hw : ∀ x, vote x (w x) = true)
    (i : Q) (x : Q → Bool) :
    (front a w i).answer x = vote x (Equiv.swap a (w x) i) := by
  unfold front
  split
  next h => subst i; rw [Equiv.swap_apply_left, hw]; rfl
  next =>
    rw [scan, scanList_answer]
    simp

theorem front_mass (hr : 3 ≤ Fintype.card Q) (a : Q) (w : (Q → Bool) → Q)
    (hw : ∀ x, vote x (w x) = true) (x : Q → Bool) (y : Bool) :
    (∑ i : Q, hit y ((front a w i).answer x)) = r * target x y := by
  simp_rw [front_answer a w hw]
  exact (Equiv.sum_comp (Equiv.swap a (w x)) (fun i => hit y (vote x i))).trans (vote_mass hr x y)

theorem front_free (hr : 3 ≤ Fintype.card Q) (a : Q) (w : (Q → Bool) → Q) (i : Q) :
    (front a w i).free = if i = a then 1 else 0 := by
  unfold front
  split
  · rfl
  · apply scan_free; rw [card_univ]; omega

theorem front_reads (a : Q) (w : (Q → Bool) → Q) (i : Q) (x : Q → Bool) :
    (front a w i).reads x = if i = a then 0 else Fintype.card Q := by
  unfold front
  split
  · simp [Tree.reads, Tree.seen]
  · rw [scan_reads, card_univ]

/-- For each i, put mass b on its front tree and the remaining 1/r - b
on its omission tree. The entire seed is drawn before the first query. -/
def policy (hr : 3 ≤ Fintype.card Q) (a : Q) (w : (Q → Bool) → Q)
    (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1 / r) : Draw (Tree Q Bool Bool) where
  Seed := Bool × Q
  law := {
    prob := fun p => if p.1 then b else 1 / r - b
    nonneg := by
      intro p
      simp only
      split
      · exact hb
      · exact sub_nonneg.mpr hu
    mass := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [if_true, Bool.false_eq_true, if_false, sum_const, card_univ, nsmul_eq_mul]
      rw [← mul_add, add_sub_cancel, mul_div_cancel₀ _ (size_pos hr).ne'] }
  decode := fun p => if p.1 then front a w p.2 else omit p.2

variable (hr : 3 ≤ Fintype.card Q) (a : Q) (w : (Q → Bool) → Q)
  (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1 / (Fintype.card Q : ℝ))

theorem policy_mean (f : Tree Q Bool Bool → ℝ) :
    (policy hr a w b hb hu).mean f =
      b * (∑ i, f (front a w i)) + (1 / r - b) * ∑ i : Q, f (omit i) := by
  unfold Draw.mean policy
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [mul_sum]

theorem policy_exact (hw : ∀ x, vote x (w x) = true) : Exact target (policy hr a w b hb hu) := by
  intro x y
  rw [policy_mean, front_mass hr a w hw]
  simp_rw [omit_answer, vote_mass hr]
  rw [← add_mul, add_sub_cancel, ← mul_assoc, div_mul_cancel₀ _ (size_pos hr).ne', one_mul]

theorem policy_immediate : immediate (policy hr a w b hb hu) = b := by
  rw [immediate, policy_mean]
  simp [front_free hr, omit_free hr]

theorem policy_tail (x : Q → Bool) : tail (policy hr a w b hb hu) d x = (r - 1) * b := by
  rw [tail, policy_mean]
  have cost (i : Q) :
      (if d < (front a w i).reads x then (1 : ℝ) else 0) =
        1 - (if i = a then 1 else 0) := by
    rw [front_reads]
    by_cases hi : i = a
    · simp [hi]
    · simp [hi, show d < Fintype.card Q by omega]
  simp_rw [cost, omit_reads]
  simp [sum_sub_distrib, mul_comm]

theorem policy_expected (x : Q → Bool) : expected (policy hr a w b hb hu) x = r - 1 := by
  rw [expected, policy_mean]
  have cost (i : Q) :
      ((front a w i).reads x : ℝ) = r - (if i = a then r else 0) := by
    rw [front_reads]
    by_cases hi : i = a <;> simp [hi]
  simp_rw [cost, omit_reads]
  rw [sum_sub_distrib, sum_const, Fintype.sum_ite_eq', sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ Fintype.card Q by omega), Nat.cast_one]
  calc
    _ = (1 / r * r) * (r - 1) := by ring
    _ = r - 1 := by rw [div_mul_cancel₀ _ (size_pos hr).ne', one_mul]

end Promotion

/-- The same finite tape realizes both bounds, simultaneously at every input. -/
theorem attain (hr : 3 ≤ Fintype.card Q) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1 / r) :
    ∃ D : Draw (Tree Q Bool Bool), Exact target D ∧ immediate D = b ∧
      (∀ x, tail D d x = (r - 1) * b) ∧ (∀ x, expected D x = r - 1) := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Q by omega)
  choose w hw using good_omission hr
  exact ⟨policy hr a w b hb hu, policy_exact hr a w b hb hu hw,
    policy_immediate hr a w b hb hu, policy_tail hr a w b hb hu, policy_expected hr a w b hb hu⟩

/-- Exact feasibility for two *simultaneous* worst-input budgets, at fixed
zero-query mass b. Together with origin_constraints this also gives the
same optima if only the origin is charged. -/
theorem joint_feasible (hr : 3 ≤ Fintype.card Q) (b t c : ℝ) :
    (∃ D : Draw (Tree Q Bool Bool), Exact target D ∧ immediate D = b ∧
      (∀ x, tail D d x ≤ t) ∧ (∀ x, expected D x ≤ c)) ↔
    0 ≤ b ∧ b ≤ 1 / r ∧ (r - 1) * b ≤ t ∧ r - 1 ≤ c := by
  constructor
  · rintro ⟨D, hD, rfl, ht, hc⟩
    obtain ⟨hl, hu, hlast, he⟩ := origin_constraints hr hD
    exact ⟨hl, hu, hlast.trans (ht origin), he.trans (hc origin)⟩
  · rintro ⟨hl, hu, ht, hc⟩
    obtain ⟨D, hD, hi, hlast, he⟩ := attain hr b hl hu
    exact ⟨D, hD, hi, fun x => (hlast x).le.trans ht, fun x => (he x).le.trans hc⟩

/-- Pairs of actual costs, ordered coordinatewise. The constraint on the
immediate mass is equality. -/
def originCosts (I : Type) [Fintype I] [DecidableEq I] (b : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ D : Draw (Tree I Bool Bool), Exact target D ∧ immediate D = b ∧
    (tail D (Fintype.card I - 1) origin, expected D origin) = p}

theorem origin_least (hr : 3 ≤ Fintype.card Q) (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1 / r) :
    IsLeast (originCosts Q b) ((r - 1) * b, r - 1) := by
  obtain ⟨D, hD, hi, ht, he⟩ := attain hr b hb hu
  refine ⟨⟨D, hD, hi, by rw [ht, he]⟩, ?_⟩
  rintro p ⟨M, hM, hm, rfl⟩
  obtain ⟨_, _, hl, hc⟩ := origin_constraints hr hM
  rw [hm] at hl
  exact ⟨hl, hc⟩

/-- Coordinatewise minima of (probability of three reads, mean reads)
at the two endpoints, plus the universal expectation bound. -/
theorem three_bits :
    (∀ D : Draw (Tree (Fin 3) Bool Bool), Exact target D → 2 ≤ expected D origin) ∧
    IsLeast (originCosts (Fin 3) 0) (0, 2) ∧
    IsLeast (originCosts (Fin 3) (1 / 3)) (2 / 3, 2) := by
  have h : 3 ≤ Fintype.card (Fin 3) := by simp
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    have he := origin_expected h hD
    norm_num at he
    exact he
  · have hl := origin_least h 0 le_rfl (by norm_num)
    norm_num at hl
    exact hl
  · have hl := origin_least h (1 / 3) (by norm_num) (by norm_num)
    norm_num at hl
    exact hl

#print axioms neighbor_bound
#print axioms read_budget
#print axioms answer_minima
#print axioms origin_expected
#print axioms origin_constraints
#print axioms vote_mass
#print axioms policy_exact
#print axioms attain
#print axioms joint_feasible
#print axioms origin_least
#print axioms three_bits

end PrivateRead.LastQuery
