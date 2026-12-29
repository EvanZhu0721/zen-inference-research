import Repeated
import Mathlib.Algebra.BigOperators.Fin

/-!
# Repeated reports by a finite reflection identity

The state of a word is its largest switch likelihood together with its
all-b likelihood. Prepending a letter scales both coordinates and lifts
the first to at least the second. We move this maximum through a sum
over cuts using a four-term identity, with no likelihood ratios.
-/

open Finset
noncomputable section
namespace Switch.Repeat.Reflected

/-- Two ways of placing the maximum on either side of a cut. The two
pairs of arguments coincide up to order, even at ties or zero products. -/
theorem four_terms (f : ℝ → ℝ → ℝ) {p q u v : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v) :
    f (max p q * max u v) (q * v) + f (max (p * u) (q * v)) (q * v) =
    f (max (max p q * u) (q * v)) (q * v) + f (max (p * max u v) (q * v)) (q * v) := by
  rcases le_total p q with h | h
  · rw [max_eq_right h, mul_max_of_nonneg u v hq, mul_max_of_nonneg u v hp,
      max_assoc, max_eq_right (mul_le_mul_of_nonneg_right h hv)]
  · rw [max_eq_left h, mul_max_of_nonneg u v hp, max_assoc,
      max_eq_left (mul_le_mul_of_nonneg_right h hv), add_comm]

variable {Z : Type}

/-- The first coordinate uses exactly the candidates of `R`. -/
def height (a b : Z → ℝ) (n : ℕ) (w : Fin n → Z) : ℝ :=
  peak fun t : Fin (n+1) => law a b n t.val w

lemma height_zero (a b : Z → ℝ) (w : Fin 0 → Z) : height a b 0 w = 1 := by
  obtain ⟨i, hi⟩ := atPeak (fun t : Fin 1 => law a b 0 t.val w)
  unfold height
  rw [hi]
  simp [law]

lemma iid_succ (a : Z → ℝ) (n : ℕ) (w : Fin (n+1) → Z) :
    iid a (n+1) w = a (w 0) * iid a n (fun i => w i.succ) := by
  exact Fin.prod_univ_succ (fun i => a (w i))

/-- The zero switch uses only b. All positive switches use the same
a-factor at the first letter, which can be pulled out of their maximum. -/
theorem height_succ {a : Z → ℝ} (b : Z → ℝ) (ha : ∀ z, 0 ≤ a z)
    (n : ℕ) (w : Fin (n+1) → Z) :
    height a b (n+1) w =
      max (a (w 0) * height a b n (fun i => w i.succ))
          (b (w 0) * iid b n (fun i => w i.succ)) := by
  let g := fun t : Fin (n+2) => law a b (n+1) t.val w
  let h := fun t : Fin (n+1) => law a b n t.val (fun i => w i.succ)
  have hz : g 0 = b (w 0) * iid b n (fun i => w i.succ) := by
    rw [← iid_succ]
    simp [g, law, iid]
  have hs (i : Fin (n+1)) : g i.succ = a (w 0) * h i := by
    simp [g, h, law, Fin.prod_univ_succ]
  change peak g = max (a (w 0) * peak h) _
  apply le_antisymm
  · apply peak_le
    intro t
    cases t using Fin.cases with
    | zero => rw [hz]; exact le_max_right _ _
    | succ i =>
      rw [hs]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (below h i) (ha _))
  · apply max_le
    · obtain ⟨i, hi⟩ := atPeak h
      rw [hi, ← hs]
      exact below g i.succ
    · rw [← hz]
      exact below g 0

variable [Fintype Z]

lemma sum_words (n : ℕ) (f : Z → (Fin n → Z) → ℝ) :
    (∑ w : Fin (n+1) → Z, f (w 0) (fun i => w i.succ)) =
      ∑ w : Fin n → Z, ∑ z, f z w := by
  calc
    _ = ∑ s : Z × (Fin n → Z), f s.1 s.2 :=
      (Equiv.piFinSucc n Z).sum_comp (fun s => f s.1 s.2)
    _ = _ := by rw [Fintype.sum_prod_type, sum_comm]

/-- Sum a test over the two ordinary product likelihoods. -/
def block (a b : Z → ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ w : Fin n → Z, f (iid a n w) (iid b n w)

/-- Sum a test over the reflected state. -/
def walk (a b : Z → ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∑ w : Fin n → Z, f (height a b n w) (iid b n w)

def step (a b : Z → ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∑ z, f (max (a z * x) (b z * y)) (b z * y)

lemma block_zero (a b : Z → ℝ) (f : ℝ → ℝ → ℝ) : block a b 0 f = f 1 1 := by
  rw [block, Fintype.sum_unique]
  simp [iid]

lemma walk_zero (a b : Z → ℝ) (f : ℝ → ℝ → ℝ) : walk a b 0 f = f 1 1 := by
  rw [walk, Fintype.sum_unique, height_zero]
  simp [iid]

lemma block_succ (a b : Z → ℝ) (k : ℕ) (f : ℝ → ℝ → ℝ) :
    block a b (k+1) f = block a b k fun p q => ∑ z, f (a z * p) (b z * q) := by
  unfold block
  simp only [iid_succ]
  exact sum_words k (fun z w => f (a z * iid a k w) (b z * iid b k w))

lemma walk_succ {a : Z → ℝ} (b : Z → ℝ) (ha : ∀ z, 0 ≤ a z)
    (m : ℕ) (f : ℝ → ℝ → ℝ) :
    walk a b (m+1) f = walk a b m (step a b f) := by
  unfold walk step
  simp only [height_succ b ha, iid_succ]
  exact sum_words m (fun z w => f (max (a z * height a b m w) (b z * iid b m w))
    (b z * iid b m w))

/-- The block of length k is reflected before multiplying by the walk state. -/
def marked (a b : Z → ℝ) (k m : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  block a b k fun p q => walk a b m fun x y => f (max p q * x) (q * y)

/-- Here the reflection takes place after multiplication. -/
def joined (a b : Z → ℝ) (k m : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  block a b k fun p q => walk a b m fun x y => f (max (p * x) (q * y)) (q * y)

lemma marked_end (a b : Z → ℝ) (k : ℕ) (f : ℝ → ℝ → ℝ) :
    marked a b k 0 f = joined a b k 0 f := by
  simp only [marked, joined, walk_zero, mul_one]

lemma joined_one {a : Z → ℝ} (b : Z → ℝ) (ha : ∀ z, 0 ≤ a z)
    (m : ℕ) (f : ℝ → ℝ → ℝ) : joined a b 1 m f = walk a b (m+1) f := by
  rw [joined, block_succ, block_zero, walk_succ b ha]
  simp only [mul_one, walk, step]
  rw [sum_comm]

variable {a b : Z → ℝ}

/-- Move one letter between the pieces. After exchanging two finite sums,
each triple (block, suffix, letter) contributes the four terms above. -/
theorem move_cut (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (k m : ℕ) (f : ℝ → ℝ → ℝ) :
    marked a b k (m+1) f + joined a b (k+1) m f =
    marked a b k m (step a b f) + joined a b k (m+1) f := by
  simp only [marked, joined, walk_succ b ha, block_succ]
  unfold block
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  simp only [walk, step]
  rw [sum_comm (s := univ (α := Z)) (t := univ (α := Fin m → Z)),
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have hp : 0 ≤ iid a k w := prod_nonneg fun i _ => ha (w i)
  have hq : 0 ≤ iid b k w := prod_nonneg fun i _ => hb (w i)
  have hy : 0 ≤ iid b m s := prod_nonneg fun i _ => hb (s i)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    four_terms f (u := a z * height a b m s) hp hq (mul_nonneg (hb z) hy)

/-- Sweep the cut from left to right. The joined terms at interior cuts
cancel, leaving one boundary term for the initial block of length i. -/
theorem sweep (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (n i : ℕ) (f : ℝ → ℝ → ℝ) :
    (∑ j ∈ range (n+1), marked a b (j+i) (n-j) f) =
    (∑ j ∈ range n, marked a b (j+i) (n-(j+1)) (step a b f)) + joined a b i n f := by
  induction n generalizing i with
  | zero => simp [marked_end]
  | succ n ih =>
    conv_lhs => rw [sum_range_succ']
    conv_rhs => lhs; rw [sum_range_succ']
    have shift (j : ℕ) : j + 1 + i = j + (i + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    simp only [shift, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.zero_add]
    rw [ih (i+1), add_assoc, add_comm (joined a b (i+1) n f), move_cut ha hb, add_assoc]

/-- Finite distributional recurrence. No normalization or regularity of
the test function is required. Each summand uses two independent words. -/
theorem walk_rec (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    (n : ℕ) (f : ℝ → ℝ → ℝ) :
    ((n : ℝ) + 1) * walk a b (n+1) f =
      ∑ k ∈ range (n+1), marked a b (k+1) (n-k) f := by
  induction n generalizing f with
  | zero => simp [marked_end, joined_one b ha]
  | succ n ih =>
    rw [sweep ha hb (n+1) 1 f, joined_one b ha]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [← ih (step a b f), ← walk_succ b ha (n+1), Nat.cast_succ, add_mul, one_mul]

/-- For the first coordinate the sum over the two words factors. -/
lemma marked_first (a b : Z → ℝ) (k m : ℕ) :
    marked a b k m (fun x _ => x) = block a b k max * R a b m := by
  simp only [marked, block, walk, R, height, ← mul_sum, ← sum_mul]

/-- The scalar recurrence before normalization. -/
theorem envelope_rec (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z) (n : ℕ) :
    ((n : ℝ) + 1) * R a b (n+1) =
      ∑ k ∈ range (n+1), block a b (k+1) max * R a b (n-k) := by
  have h := walk_rec ha hb n (fun x _ => x)
  simp only [marked_first] at h
  exact h

/-- Sum of the pointwise larger product likelihood. Only the second row
needs unit mass for this algebraic identity with the frozen definition of v. -/
lemma block_max (a : Z → ℝ) (hb : ∑ z, b z = 1) (k : ℕ) :
    block a b k max = 1 + v a b k := by
  have total : ∑ w : Fin k → Z, iid b k w = 1 := by
    unfold iid
    rw [← Fintype.prod_sum (fun _ : Fin k => b)]
    simp [hb]
  have split_max (p q : ℝ) : max p q = q + max (p - q) 0 := by
    rcases le_total p q with h | h
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  calc
    _ = ∑ w : Fin k → Z, (iid b k w + max (iid a k w - iid b k w) 0) :=
      sum_congr rfl (fun _ _ => split_max _ _)
    _ = _ := by rw [sum_add_distrib, total]; rfl

/-- Chapter 3, Proposition 5, equation (18), on the closed simplices. -/
theorem repeated_rec (ha : Prob a) (hb : Prob b) : Rec (v a b) (R a b) := by
  constructor
  · exact walk_zero a b (fun x _ => x)
  · intro n
    rw [envelope_rec ha.nn hb.nn n]
    simp only [block_max a hb.total]

#print axioms walk_rec
#print axioms envelope_rec
#print axioms repeated_rec

end Switch.Repeat.Reflected
