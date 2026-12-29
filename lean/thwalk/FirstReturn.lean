import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-!
# The first-return sampler in Chapter 7, Theorem 3

A word is indexed by rank until it is shuffled, and by label afterwards.
We work in corrected coordinates. Every sum is finite, including the average
over private permutations. See `binomial_hit_min` for the pointwise identity.
-/

noncomputable section
open Finset
open scoped Classical
namespace FirstReturn

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ}

def step (s : Bool) : ℤ := if s then 1 else -1

def opposite (w : Word n) : Word n := fun i => !(w i)

@[simp] theorem opposite_twice (w : Word n) : opposite (opposite w) = w := by
  funext i
  simp [opposite]

@[simp] theorem step_not (b : Bool) : step (!b) = -step b := by
  cases b <;> simp [step]

def total (w : Word n) : ℤ := ∑ i, step (w i)

@[simp] theorem total_opposite (w : Word n) : total (opposite w) = -total w := by
  simp [total, opposite, sum_neg_distrib]

def front (n t : ℕ) := univ.filter (fun i : Fin n => i.val < t)

@[simp] theorem mem_front {t : ℕ} {i : Fin n} : i ∈ front n t ↔ i.val < t := by
  simp [front]

theorem front_succ {t : ℕ} (ht : t < n) :
    front n (t+1) = insert (⟨t, ht⟩ : Fin n) (front n t) := by
  ext i
  simp only [mem_insert, mem_front, Fin.ext_iff]
  omega

theorem card_front {t : ℕ} (ht : t ≤ n) : (front n t).card = t := by
  induction t with
  | zero => simp [front]
  | succ t ih =>
    rw [front_succ ht, card_insert_of_not_mem (by simp), ih (by omega)]

def height (w : Word n) (t : ℕ) : ℤ := ∑ i ∈ front n t, step (w i)

@[simp] theorem height_end (w : Word n) : height w n = total w := by
  have e : front n n = univ := by ext i; simp [i.isLt]
  rw [height, e, total]

theorem height_succ (w : Word n) {t : ℕ} (ht : t < n) :
    height w (t+1) = step (w ⟨t, ht⟩) + height w t := by
  unfold height
  rw [front_succ ht, sum_insert (by simp)]

def Forced (A : Finset (Fin n)) (w : Word n) : Prop := ∀ i ∈ A, w i = true

def Return (h : ℕ) (w : Word n) (t : ℕ) : Prop :=
  h ≤ t ∧ t ≤ n ∧ height w t = 0

def Hit (h : ℕ) (w : Word n) : Prop := ∃ t, Return h w t

/-- The fallback on a miss leaves an empty suffix. -/
def stop (h : ℕ) (w : Word n) : ℕ :=
  if e : Hit h w then Nat.find e else n

variable {h t : ℕ} {w : Word n}

theorem stop_spec (e : Hit h w) : Return h w (stop h w) := by
  rw [stop, dif_pos e]
  exact Nat.find_spec e

theorem stop_le (r : Return h w t) : stop h w ≤ t := by
  have e : Hit h w := ⟨t, r⟩
  rw [stop, dif_pos e]
  exact Nat.find_min' e r

theorem empty_hit (w : Word n) : Hit 0 w ∧ stop 0 w = 0 := by
  have r : Return 0 w 0 := by simp [Return, height, front]
  exact ⟨⟨0, r⟩, Nat.eq_zero_of_le_zero (stop_le r)⟩

theorem end_hit (hh : h ≤ n) (e : total w = 0) : Hit h w :=
  ⟨n, hh, le_rfl, by rwa [height_end]⟩

/-- On a miss the walk stays strictly above zero throughout the free part. -/
theorem miss_positive (hw : Forced (front n h) w) (miss : ¬Hit h w)
    (lo : h ≤ t) (hi : t ≤ n) : 0 < height w t := by
  have nz : ∀ k, h ≤ k → k ≤ n → height w k ≠ 0 :=
    fun k hk kn eq => miss ⟨k, hk, kn, eq⟩
  induction t with
  | zero =>
    have z := nz 0 lo hi
    simp [height, front] at z
  | succ t ih =>
    have z := nz (t+1) lo hi
    by_cases ht : h ≤ t
    · have p := ih ht (by omega)
      have s := height_succ w hi
      have u : -1 ≤ step (w ⟨t, hi⟩) := by unfold step; split <;> omega
      omega
    · have he : t+1 = h := by omega
      rw [he, height, sum_congr rfl (fun i hi => congrArg step (hw i hi))]
      simp [step, card_front (show h ≤ n by omega)]
      omega

theorem miss_total (hh : h ≤ n) (hw : Forced (front n h) w) (miss : ¬Hit h w) :
    0 < total w := by
  simpa only [height_end] using miss_positive hw miss hh le_rfl


/-! ## A transformation that preserves the first return

A mask can depend on the private label order. A true bit requests a sign
change, applied only beyond the stopping time. The all-true mask is the
reflection used to reverse the total.
-/

def toggle (t : ℕ) (mask w : Word n) : Word n :=
  fun i => if i.val < t ∨ mask i = false then w i else !(w i)

@[simp] theorem toggle_twice (t : ℕ) (mask w : Word n) :
    toggle t mask (toggle t mask w) = w := by
  funext i
  unfold toggle
  split <;> simp

theorem toggle_before (mask w : Word n) {k : ℕ} (le : k ≤ t) :
    height (toggle t mask w) k = height w k := by
  apply sum_congr rfl
  intro i hi
  rw [toggle, if_pos (Or.inl (lt_of_lt_of_le (mem_front.mp hi) le))]

def change (h : ℕ) (mask w : Word n) := toggle (stop h w) mask w

theorem unchanged_on_miss (mask : Word n) (e : ¬Hit h w) : change h mask w = w := by
  funext i
  simp [change, stop, e, toggle, i.isLt]

theorem change_stop (h : ℕ) (mask w : Word n) :
    stop h (change h mask w) = stop h w ∧ (Hit h (change h mask w) ↔ Hit h w) := by
  by_cases e : Hit h w
  · have r := stop_spec e
    have r' : Return h (change h mask w) (stop h w) :=
      ⟨r.1, r.2.1, (toggle_before mask w le_rfl).trans r.2.2⟩
    have e' : Hit h (change h mask w) := ⟨_, r'⟩
    have le := stop_le r'
    have s := stop_spec e'
    exact ⟨le_antisymm le (stop_le ⟨s.1, s.2.1,
      (toggle_before mask w le).symm.trans s.2.2⟩), iff_of_true e' e⟩
  · rw [unchanged_on_miss mask e]
    exact ⟨rfl, Iff.rfl⟩

theorem change_forced (h : ℕ) (mask w : Word n) :
    Forced (front n h) (change h mask w) ↔ Forced (front n h) w := by
  by_cases e : Hit h w
  · have le := (stop_spec e).1
    have eq : ∀ i ∈ front n h, change h mask w i = w i := by
      intro i hi
      rw [change, toggle, if_pos (Or.inl (lt_of_lt_of_le (mem_front.mp hi) le))]
    exact ⟨fun a i hi => (eq i hi).symm.trans (a i hi),
      fun a i hi => (eq i hi).trans (a i hi)⟩
  · rw [unchanged_on_miss mask e]

theorem change_twice (h : ℕ) (mask w : Word n) : change h mask (change h mask w) = w := by
  rw [change, (change_stop h mask w).1]
  exact toggle_twice _ _ _

def changeEquiv (h : ℕ) (mask : Word n) : Equiv.Perm (Word n) :=
  ⟨change h mask, change h mask, change_twice h mask, change_twice h mask⟩

def reflect (h : ℕ) (w : Word n) := change h (fun _ => true) w

theorem toggle_total (w : Word n) (t : ℕ) :
    total (toggle t (fun _ => true) w) = 2 * height w t - total w := by
  unfold total height front
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < t
  · simp [toggle, hi]; ring
  · simp [toggle, hi]

theorem reflect_total (e : Hit h w) : total (reflect h w) = -total w := by
  rw [reflect, change, toggle_total, (stop_spec e).2.2, mul_zero, zero_sub]

/-! ## From equal totals to equal label probabilities -/

def plus (w : Word n) := univ.filter (fun i => w i = true)

theorem sum_steps (A : Finset (Fin n)) (w : Word n) :
    (∑ i ∈ A, step (w i)) =
      2 * ((A.filter fun i => w i = true).card : ℤ) - A.card := by
  have b (i : Fin n) : step (w i) = 2 * (if w i then 1 else 0) - 1 := by
    cases w i <;> decide
  simp_rw [b]
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  simp

theorem balanced_stop (e : Hit h w) :
    stop h w = 2 * ((front n (stop h w)).filter fun i => w i = true).card := by
  obtain ⟨_, le, z⟩ := stop_spec e
  rw [height, sum_steps, card_front le] at z
  omega

theorem total_count (w : Word n) : total w = 2 * (plus w).card - (n : ℤ) := by
  simpa only [total, plus, card_univ, Fintype.card_fin] using sum_steps univ w

/-- Extend a bijection of the two marked sets across their complements. -/
theorem transport {A B : Finset (Fin n)} (e : A.card = B.card) :
    ∃ σ : Order n, ∀ i, σ i ∈ B ↔ i ∈ A := by
  let f : {i // i ∈ A} ≃ {i // i ∈ B} := Finset.equivOfCardEq e
  refine ⟨f.extendSubtype, fun i => ⟨?_, f.extendSubtype_mem i⟩⟩
  exact fun hi => by_contra fun no => f.extendSubtype_not_mem i no hi

theorem same_total {u v : Word n} (e : total u = total v) :
    ∃ σ : Order n, u ∘ σ = v := by
  rw [total_count, total_count] at e
  obtain ⟨σ, hs⟩ := transport (show (plus v).card = (plus u).card by omega)
  refine ⟨σ, ?_⟩
  funext i
  have a := hs i
  simp [plus] at a
  simpa [Function.comp] using a


def point (u x : Word n) : ℝ := if u = x then 1 else 0

def shuffle (w x : Word n) : ℝ :=
  (∑ σ : Order n, point (w ∘ σ) x) / Fintype.card (Order n)

theorem shuffle_nonneg (w x : Word n) : 0 ≤ shuffle w x := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact sum_nonneg fun σ _ => by unfold point; split <;> simp

theorem total_order (σ : Order n) (w : Word n) : total (w ∘ σ) = total w :=
  Equiv.sum_comp σ (fun i => step (w i))

theorem shuffle_zero {x : Word n} (e : total w ≠ total x) : shuffle w x = 0 := by
  unfold shuffle
  rw [sum_eq_zero, zero_div]
  intro σ _
  exact if_neg fun eq => e ((total_order σ w).symm.trans (congrArg total eq))

theorem shuffle_equal {u v : Word n} (e : total u = total v) (x : Word n) :
    shuffle u x = shuffle v x := by
  obtain ⟨τ, rfl⟩ := same_total e
  unfold shuffle
  congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Order n => point (u ∘ σ) x)).symm

theorem shuffle_opposite (w x : Word n) :
    shuffle (opposite w) (opposite x) = shuffle w x := by
  have inj : Function.Injective (@opposite n) :=
    Function.LeftInverse.injective opposite_twice
  unfold shuffle
  congr 1
  apply sum_congr rfl
  intro σ _
  change point (opposite (w ∘ σ)) (opposite x) = _
  simp only [point, inj.eq_iff]

theorem reflected_shuffle (e : Hit h w) (x : Word n) :
    shuffle (reflect h w) (opposite x) = shuffle w x := by
  rw [shuffle_equal ((reflect_total e).trans (total_opposite w).symm), shuffle_opposite]

/-! ## A fixed number of forced signs

Each legal completion has mass (1/2)^(n-h). The event is tested on ranks
before the permutation is applied. Theorems using the walk require h ≤ n.
-/

def fixed (h : ℕ) (E : Word n → Prop) (x : Word n) : ℝ :=
  (1/2 : ℝ)^(n-h) * ∑ w : Word n,
    if Forced (front n h) w ∧ E w then shuffle w x else 0

def full (h : ℕ) (x : Word n) := fixed h (fun _ => True) x
def hits (h : ℕ) (x : Word n) := fixed h (Hit h) x
def misses (h : ℕ) (x : Word n) := fixed h (fun w => ¬Hit h w) x

theorem fixed_nonneg (h : ℕ) (E : Word n → Prop) (x : Word n) :
    0 ≤ fixed h E x := by
  apply mul_nonneg (pow_nonneg (by norm_num) _)
  apply sum_nonneg
  intro w _
  split
  · exact shuffle_nonneg _ _
  · exact le_rfl

theorem fixed_split (h : ℕ) (x : Word n) : full h x = hits h x + misses h x := by
  unfold full hits misses fixed
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro w _
  by_cases e : Hit h w <;> simp [e]

/-- Symmetry also holds on any selected collection of first-return times. -/
theorem hit_slice (h : ℕ) (E : ℕ → Prop) (x : Word n) :
    fixed h (fun w => Hit h w ∧ E (stop h w)) x =
    fixed h (fun w => Hit h w ∧ E (stop h w)) (opposite x) := by
  unfold fixed
  congr 1
  apply Fintype.sum_equiv (changeEquiv h (fun _ => true))
  intro w
  let m : Word n := fun _ => true
  have eq : (changeEquiv h (fun _ => true)) w = change h m w := rfl
  simp only [eq, change_forced, (change_stop h m w).1, (change_stop h m w).2]
  split
  · rename_i a
    exact (reflected_shuffle a.2.1 x).symm
  · rfl

theorem hits_symmetric (h : ℕ) (x : Word n) : hits h x = hits h (opposite x) := by
  simpa only [and_true, hits] using hit_slice h (fun _ => True) x

theorem misses_zero (hh : h ≤ n) {x : Word n} (hx : total x ≤ 0) : misses h x = 0 := by
  unfold misses fixed
  rw [sum_eq_zero, mul_zero]
  intro w _
  split
  · rename_i a
    exact shuffle_zero (ne_of_gt (lt_of_le_of_lt hx (miss_total hh a.1 a.2)))
  · rfl


/-! ## The projection onto the common sublaw

The same side vanishes for every forced count at a given output. This is
what lets an arbitrary nonnegative mixture retain the pointwise minimum.
-/

theorem separated_min (s : ℤ) {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (za : s ≤ 0 → a = 0) (zb : -s ≤ 0 → b = 0) :
    c = min (c + a) (c + b) := by
  by_cases hs : s ≤ 0
  · rw [za hs, add_zero, min_eq_left (le_add_of_nonneg_right hb)]
  · rw [zb (by omega), add_zero, min_eq_right (le_add_of_nonneg_right ha)]

theorem fixed_min (hh : h ≤ n) (x : Word n) :
    hits h x = min (full h x) (full h (opposite x)) := by
  rw [fixed_split, fixed_split, ← hits_symmetric h x]
  apply separated_min (total x) (fixed_nonneg _ _ _) (fixed_nonneg _ _ _)
  · exact misses_zero hh
  · intro hx
    exact misses_zero hh (by rwa [total_opposite])

def mix (p : ℕ → ℝ) (f : ℕ → Word n → ℝ) (x : Word n) : ℝ :=
  ∑ k ∈ range (n+1), p k * f k x

theorem mix_split (p : ℕ → ℝ) (x : Word n) :
    mix p full x = mix p hits x + mix p misses x := by
  simp only [mix, fixed_split, mul_add, sum_add_distrib]

theorem mix_symmetric (p : ℕ → ℝ) (x : Word n) :
    mix p hits x = mix p hits (opposite x) := by
  apply sum_congr rfl
  intro k _
  rw [hits_symmetric k x]

theorem mix_misses_zero (p : ℕ → ℝ) {x : Word n} (hx : total x ≤ 0) :
    mix p misses x = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [misses_zero (Nat.le_of_lt_succ (mem_range.mp hk)) hx, mul_zero]

theorem mix_misses_nonneg {p : ℕ → ℝ} (hp : ∀ k ≤ n, 0 ≤ p k) (x : Word n) :
    0 ≤ mix p misses x := by
  apply sum_nonneg
  exact fun k hk => mul_nonneg (hp k (Nat.le_of_lt_succ (mem_range.mp hk)))
    (fixed_nonneg _ _ _)

theorem mixture_min {p : ℕ → ℝ} (hp : ∀ k ≤ n, 0 ≤ p k) (x : Word n) :
    mix p hits x = min (mix p full x) (mix p full (opposite x)) := by
  rw [mix_split, mix_split, ← mix_symmetric p x]
  apply separated_min (total x) (mix_misses_nonneg hp _) (mix_misses_nonneg hp _)
  · exact mix_misses_zero p
  · intro hx
    exact mix_misses_zero p (by rwa [total_opposite])

/-- The negative face reverses only misses. -/
theorem reverse_only_misses (p : ℕ → ℝ) (x : Word n) :
    mix p hits x + mix p misses (opposite x) = mix p full (opposite x) := by
  rw [mix_split, mix_symmetric p x]


/-! ## Recovering the product law from binomial mixing

Expand each independent coordinate into a forced mark of weight b or
a particular fair outcome of weight (1-b)/2. These identities are
polynomial, so no division by b or by 1-b is needed at the endpoints.
-/

def binomial (n : ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * (b^k * (1-b)^(n-k))

def target (b : ℝ) (x : Word n) : ℝ :=
  ∏ i, ((1 + b * (step (x i) : ℝ)) / 2)

theorem target_formula (b : ℝ) (x : Word n) :
    target b x = (2^n : ℝ)⁻¹ * ∏ i, (1 + b * (step (x i) : ℝ)) := by
  rw [target, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_eq_mul_inv, mul_comm]

theorem target_opposite (b : ℝ) (x : Word n) :
    target b (opposite x) = target (-b) x := by
  simp [target, opposite]

theorem target_reorder (b : ℝ) (σ : Order n) (x : Word n) :
    target b (x ∘ σ) = target b x :=
  Equiv.prod_comp σ (fun i => (1 + b * (step (x i) : ℝ)) / 2)

def marked (b : ℝ) (A : Finset (Fin n)) (w : Word n) : ℝ :=
  if Forced A w then b^A.card * ((1-b)/2)^(n-A.card) else 0

theorem marked_factor (b : ℝ) (A : Finset (Fin n)) (w : Word n) :
    (∏ i ∈ A, if w i then b else 0) *
      (∏ _i ∈ univ \ A, (1-b)/2) = marked b A w := by
  rw [prod_const, card_sdiff (subset_univ A), card_univ, Fintype.card_fin]
  unfold marked
  split
  · rename_i hw
    have eq : (∏ i ∈ A, if w i then b else 0) = ∏ _i ∈ A, b := by
      apply prod_congr rfl
      exact fun i hi => if_pos (hw i hi)
    rw [eq, prod_const]
  · rename_i hw
    unfold Forced at hw
    push_neg at hw
    obtain ⟨i, hi, no⟩ := hw
    rw [prod_eq_zero (f := fun j => if w j then b else 0) hi (if_neg no), zero_mul]

theorem target_expand (b : ℝ) (w : Word n) :
    target b w = ∑ A ∈ (univ : Finset (Fin n)).powerset, marked b A w := by
  calc
    _ = ∏ i, ((if w i then b else 0) + (1-b)/2) := by
      apply prod_congr rfl
      intro i _
      cases w i <;> simp [step] <;> ring
    _ = _ := by
      rw [prod_add (fun i => if w i then b else 0) (fun _ => (1-b)/2)]
      exact sum_congr rfl (fun A _ => marked_factor b A w)

/-- Precomposing words with a permutation of the coordinates. -/
def reorder (σ : Order n) : Equiv.Perm (Word n) :=
  σ.symm.arrowCongr (Equiv.refl Bool)

theorem card_order_pos (n : ℕ) : 0 < (Fintype.card (Order n) : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem shuffle_preserves (f : Word n → ℝ)
    (hf : ∀ (σ : Order n) (w : Word n), f (w ∘ σ) = f w) (x : Word n) :
    (∑ w, f w * shuffle w x) = f x := by
  have one (σ : Order n) : (∑ w, f w * point (w ∘ σ) x) = f x := by
    calc
      _ = ∑ w, f w * point w x := by
        apply Fintype.sum_equiv (reorder σ)
        intro w
        change _ = f (w ∘ σ) * point (w ∘ σ) x
        rw [hf]
      _ = _ := by simp [point]
  unfold shuffle
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp_rw [one]
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ (card_order_pos n).ne']


theorem forced_reorder {A B : Finset (Fin n)} {σ : Order n}
    (hs : ∀ i, σ i ∈ B ↔ i ∈ A) (w : Word n) :
    Forced B w ↔ Forced A (w ∘ σ) := by
  constructor
  · exact fun e i hi => e (σ i) ((hs i).mpr hi)
  · intro e j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact e i ((hs i).mp hj)

/-- The projection of one specified mark set, including its probability
of being selected. Only its cardinality survives shuffling. -/
theorem marked_shuffle (b : ℝ) (A : Finset (Fin n)) (hc : A.card = h) (x : Word n) :
    (∑ w, marked b A w * shuffle w x) =
    (b^h * (1-b)^(n-h)) * full h x := by
  have hn : h ≤ n := by simpa [hc] using card_le_univ A
  obtain ⟨σ, hs⟩ := transport ((card_front hn).trans hc.symm)
  unfold full fixed
  rw [← mul_assoc, mul_sum]
  apply Fintype.sum_equiv (reorder σ)
  intro w
  have eq : reorder σ w = w ∘ σ := rfl
  simp only [eq, marked, forced_reorder hs, hc, and_true,
    shuffle_equal (total_order σ w) x]
  split
  · rw [show (1-b)/2 = (1-b) * (1/2) by ring, mul_pow]
    simp only [mul_assoc]
  · simp

theorem binomial_full (b : ℝ) (x : Word n) :
    mix (binomial n b) full x = target b x := by
  calc
    _ = ∑ A ∈ (univ : Finset (Fin n)).powerset,
          ∑ w, marked b A w * shuffle w x := by
      rw [sum_powerset, card_univ, Fintype.card_fin]
      apply sum_congr rfl
      intro k _
      symm
      calc
        _ = ∑ _A ∈ powersetCard k (univ : Finset (Fin n)),
              (b^k * (1-b)^(n-k)) * full k x := by
          exact sum_congr rfl fun A hA => marked_shuffle b A (mem_powersetCard.mp hA).2 x
        _ = _ := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin,
              nsmul_eq_mul, binomial]
          simp only [mul_assoc]
    _ = ∑ w, target b w * shuffle w x := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [target_expand, sum_mul]
    _ = _ := shuffle_preserves (target b) (target_reorder b) x

/-- The common no-read mass is the pointwise minimum in Chapter 7. -/
theorem binomial_hit_min {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1) (x : Word n) :
    mix (binomial n b) hits x = min (target b x) (target (-b) x) := by
  have hp : ∀ k ≤ n, 0 ≤ binomial n b k := fun k _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg lo k)
      (pow_nonneg (sub_nonneg.mpr hi) _))
  rw [mixture_min hp, binomial_full, binomial_full, target_opposite]

theorem binomial_face_negative (b : ℝ) (x : Word n) :
    mix (binomial n b) hits x + mix (binomial n b) misses (opposite x) =
    target (-b) x := by
  rw [reverse_only_misses, binomial_full, target_opposite]


/-! ## Correcting the actual output on both branches

The procedure queries only the prefix. In particular, its output beyond
the stopping time is the raw fair bit, even for negative table entries.
Here σ maps a label to its rank in the private order.
-/

def timesSign (a s : Bool) : Bool := if a then s else !s

theorem step_timesSign (a s : Bool) : step (timesSign a s) = step a * step s := by
  cases a <;> cases s <;> decide

def correct (a y : Word n) : Word n := fun i => timesSign (a i) (y i)

def outputOnHit (a : Word n) (h : ℕ) (σ : Order n) (w : Word n) : Word n :=
  fun i => if (σ i).val < stop h w then timesSign (a i) (w (σ i)) else w (σ i)

def maskFor (a : Word n) (σ : Order n) : Word n := fun r => !(a (σ.symm r))

theorem corrected_output (a : Word n) (h : ℕ) (σ : Order n) (w : Word n) :
    correct a (outputOnHit a h σ w) = change h (maskFor a σ) w ∘ σ := by
  funext i
  by_cases hi : (σ i).val < stop h w <;> cases e : a i <;>
    simp [correct, outputOnHit, timesSign, Function.comp, change, toggle, maskFor, hi, e]

def actualHits (a : Word n) (h : ℕ) (x : Word n) : ℝ :=
  (1/2 : ℝ)^(n-h) * ((∑ σ : Order n, ∑ w : Word n,
    if Forced (front n h) w ∧ Hit h w then
      point (correct a (outputOnHit a h σ w)) x else 0) / Fintype.card (Order n))

/-- Each order is held fixed during the change of variables on fair tails. -/
theorem actual_hits_eq (a : Word n) (h : ℕ) (x : Word n) : actualHits a h x = hits h x := by
  have one (σ : Order n) :
      (∑ w : Word n, if Forced (front n h) w ∧ Hit h w then
        point (correct a (outputOnHit a h σ w)) x else 0) =
      ∑ w : Word n, if Forced (front n h) w ∧ Hit h w then point (w ∘ σ) x else 0 := by
    apply Fintype.sum_equiv (changeEquiv h (maskFor a σ))
    intro w
    have eq : changeEquiv h (maskFor a σ) w = change h (maskFor a σ) w := rfl
    simp only [corrected_output, eq, change_forced, (change_stop h (maskFor a σ) w).2]
  unfold actualHits hits fixed
  simp_rw [one]
  rw [sum_comm, sum_div]
  congr 1
  apply sum_congr rfl
  intro w _
  by_cases e : Forced (front n h) w ∧ Hit h w
  · simp only [if_pos e, shuffle]
  · simp [e]

theorem actual_binomial_hit_min (a : Word n) {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1)
    (x : Word n) :
    mix (binomial n b) (actualHits a) x = min (target b x) (target (-b) x) := by
  have eq : actualHits a = @hits n := funext fun h => funext (actual_hits_eq a h)
  rw [eq, binomial_hit_min lo hi]

/-- On a miss the card reveals both the face and the table. -/
def outputOnMiss (a : Word n) (face : Bool) (σ : Order n) (w : Word n) : Word n :=
  fun i => timesSign face (timesSign (a i) (w (σ i)))

theorem read_point (a : Word n) (face : Bool) (σ : Order n) (w x : Word n) :
    point (correct a (outputOnMiss a face σ w)) x =
    point (w ∘ σ) (if face then x else opposite x) := by
  have eq : correct a (outputOnMiss a face σ w) =
      if face then w ∘ σ else opposite (w ∘ σ) := by
    funext i
    cases face <;> cases e : a i <;>
      simp [correct, outputOnMiss, timesSign, opposite, e]
  have rev : opposite (w ∘ σ) = x ↔ w ∘ σ = opposite x := by
    constructor <;> intro e <;> simpa using congrArg opposite e
  rw [eq]
  cases face <;> simp [point, rev]

def actualMisses (a : Word n) (face : Bool) (h : ℕ) (x : Word n) : ℝ :=
  (1/2 : ℝ)^(n-h) * ∑ w : Word n,
    if Forced (front n h) w ∧ ¬Hit h w then
      (∑ σ : Order n, point (correct a (outputOnMiss a face σ w)) x) /
        Fintype.card (Order n)
    else 0

theorem actual_misses_eq (a : Word n) (face : Bool) (h : ℕ) (x : Word n) :
    actualMisses a face h x = misses h (if face then x else opposite x) := by
  unfold actualMisses misses fixed shuffle
  congr 1
  apply sum_congr rfl
  intro w _
  by_cases e : Forced (front n h) w ∧ ¬Hit h w <;> simp [read_point, e]

/-- Both branches together, with the table and face fixed before sampling. -/
theorem sampler_law (a : Word n) (face : Bool) (b : ℝ) (x : Word n) :
    mix (binomial n b) (actualHits a) x + mix (binomial n b) (actualMisses a face) x =
    target (b * (step face : ℝ)) x := by
  have hitEq : actualHits a = @hits n := funext fun h => funext (actual_hits_eq a h)
  have readEq : mix (binomial n b) (actualMisses a face) x =
      mix (binomial n b) misses (if face then x else opposite x) := by
    simp only [mix, actual_misses_eq]
  rw [hitEq, readEq]
  cases face
  · simpa [step] using binomial_face_negative b x
  · simpa [step] using (mix_split (binomial n b) x).symm.trans (binomial_full b x)

/-! ## Checks on the measures -/

theorem shuffle_mass (w : Word n) : (∑ x, shuffle w x) = 1 := by
  unfold shuffle
  rw [← sum_div, sum_comm]
  simp [point, (card_order_pos n).ne']

theorem legal_count (A : Finset (Fin n)) :
    (∑ w : Word n, if Forced A w then (1 : ℝ) else 0) = 2^(n-A.card) := by
  let f (i : Fin n) (s : Bool) : ℝ := if i ∈ A → s = true then 1 else 0
  have row (i : Fin n) : (∑ s, f i s) = if i ∉ A then 2 else 1 := by
    by_cases e : i ∈ A <;> norm_num [f, e, Fintype.sum_bool]
  calc
    _ = ∑ w : Word n, ∏ i, f i (w i) := by
      apply sum_congr rfl
      intro w _
      split
      · rename_i e
        exact (prod_eq_one fun i _ => if_pos (e i)).symm
      · rename_i e
        unfold Forced at e
        push_neg at e
        obtain ⟨i, hi, no⟩ := e
        symm
        exact prod_eq_zero (mem_univ i) (if_neg (fun a => no (a hi)))
    _ = ∏ i, ∑ s, f i s := (Fintype.prod_sum f).symm
    _ = _ := by
      simp_rw [row]
      rw [← prod_filter]
      have e : (univ.filter fun i => i ∉ A) = univ \ A := by ext; simp
      rw [e, prod_const, card_sdiff (subset_univ A), card_univ, Fintype.card_fin]

theorem fixed_mass (hh : h ≤ n) : (∑ x : Word n, full h x) = 1 := by
  unfold full fixed
  rw [← mul_sum, sum_comm]
  simp only [and_true]
  have inner (w : Word n) :
      (∑ x, if Forced (front n h) w then shuffle w x else 0) =
      if Forced (front n h) w then 1 else 0 := by
    by_cases e : Forced (front n h) w <;> simp [e, shuffle_mass]
  simp_rw [inner]
  rw [legal_count, card_front hh, ← mul_pow]
  norm_num


theorem binomial_mass (n : ℕ) (b : ℝ) :
    (∑ k ∈ range (n+1), binomial n b k) = 1 := by
  calc
    _ = (b + (1-b))^n := by
      rw [add_pow]
      apply sum_congr rfl
      intro k _
      rw [binomial, mul_comm]
    _ = _ := by rw [add_sub_cancel, one_pow]

theorem target_mass (b : ℝ) (n : ℕ) : (∑ x : Word n, target b x) = 1 := by
  simp_rw [← binomial_full, mix]
  rw [sum_comm, ← binomial_mass n b]
  apply sum_congr rfl
  intro k hk
  rw [← mul_sum, fixed_mass (Nat.le_of_lt_succ (mem_range.mp hk)), mul_one]

theorem private_read_mass {b : ℝ} (lo : 0 ≤ b) (hi : b ≤ 1) (n : ℕ) :
    (∑ x : Word n, mix (binomial n b) misses x) =
    1 - ∑ x : Word n, min (target b x) (target (-b) x) := by
  rw [eq_sub_iff_add_eq, add_comm, ← sum_add_distrib, ← target_mass b n]
  apply sum_congr rfl
  intro x _
  rw [← binomial_hit_min lo hi, ← mix_split, binomial_full]

/-! ## Exact support

Sorting all pluses first gives a witness for every admissible majority.
This also distinguishes a fixed h from a nondegenerate binomial mixture.
-/

def sortedWord (n k : ℕ) : Word n := fun i => decide (i.val < k)

theorem sorted_height (k : ℕ) (ht : t ≤ n) :
    height (sortedWord n k) t = 2 * (min t k : ℕ) - (t : ℤ) := by
  have e : (front n t).filter (fun i => sortedWord n k i = true) = front n (min t k) := by
    ext i
    simp [sortedWord, lt_min_iff]
  rw [height, sum_steps, e, card_front ((min_le_left t k).trans ht), card_front ht]

theorem sorted_same (x : Word n) : total (sortedWord n (plus x).card) = total x := by
  have le : (plus x).card ≤ n := by simpa using card_le_univ (plus x)
  rw [← height_end, sorted_height _ le_rfl, min_eq_right le, total_count]

theorem sorted_forced {k : ℕ} (hk : h ≤ k) :
    Forced (front n h) (sortedWord n k) := by
  intro i hi
  exact decide_eq_true (lt_of_lt_of_le (mem_front.mp hi) hk)

theorem sorted_miss (x : Word n) (hp : 0 < h) (hx : 0 < total x) :
    ¬ Hit h (sortedWord n (plus x).card) := by
  rintro ⟨t, ht, tn, z⟩
  rw [sorted_height _ tn] at z
  rw [total_count] at hx
  omega

theorem shuffle_pos {u x : Word n} (e : total u = total x) : 0 < shuffle u x := by
  obtain ⟨σ, eq⟩ := same_total e
  apply div_pos _ (card_order_pos n)
  apply sum_pos'
  · intro τ _
    unfold point
    split <;> simp
  · exact ⟨σ, mem_univ _, by simp [point, eq]⟩

theorem misses_pos_iff (hh : h ≤ n) (x : Word n) :
    0 < misses h x ↔ 0 < h ∧ h ≤ (plus x).card ∧ 0 < total x := by
  constructor
  · intro pos
    by_contra no
    have z : misses h x = 0 := by
      unfold misses fixed
      rw [sum_eq_zero, mul_zero]
      intro w _
      split
      · rename_i e
        apply shuffle_zero
        intro eq
        have hp : h ≠ 0 := fun zh => e.2 (zh.symm ▸ (empty_hit w).1)
        have sub : front n h ⊆ plus w := by
          intro i hi
          exact mem_filter.mpr ⟨mem_univ _, e.1 i hi⟩
        have le := card_le_card sub
        rw [card_front hh] at le
        have same : (plus w).card = (plus x).card := by
          rw [total_count, total_count] at eq
          omega
        exact no ⟨Nat.pos_of_ne_zero hp, same ▸ le, eq ▸ miss_total hh e.1 e.2⟩
      · rfl
    exact pos.ne' z
  · rintro ⟨hp, hk, hx⟩
    apply mul_pos (pow_pos (by norm_num) _)
    apply sum_pos'
    · intro w _
      split
      · exact shuffle_nonneg _ _
      · exact le_rfl
    · refine ⟨sortedWord n (plus x).card, mem_univ _, ?_⟩
      rw [if_pos (And.intro (sorted_forced hk) (sorted_miss x hp hx))]
      exact shuffle_pos (sorted_same x)

theorem binomial_misses_pos_iff {b : ℝ} (lo : 0 < b) (hi : b < 1) (x : Word n) :
    0 < mix (binomial n b) misses x ↔ 0 < total x := by
  constructor
  · exact fun e => lt_of_not_ge fun hx => e.ne' (mix_misses_zero _ hx)
  · intro hx
    have hc := total_count x
    have le := card_le_univ (plus x)
    rw [Fintype.card_fin] at le
    have hn : 1 ≤ n := by omega
    apply sum_pos'
    · intro k _
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg lo.le k) (pow_nonneg (sub_nonneg.mpr hi.le) _)))
        (fixed_nonneg _ _ _)
    · refine ⟨1, mem_range.mpr (by omega), mul_pos ?_ ?_⟩
      · exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hn))
          (mul_pos (pow_pos lo 1) (pow_pos (sub_pos.mpr hi) _))
      · exact (misses_pos_iff hn x).mpr ⟨by decide, by omega, hx⟩


/-! ## A failure without the private shuffle -/

def rankHits (h : ℕ) (w : Word n) : ℝ :=
  if Forced (front n h) w ∧ Hit h w then (1/2 : ℝ)^(n-h) else 0

/-- For every feasible positive initial block, keeping rank order breaks
sign symmetry. The witness starts with h pluses and is negative thereafter. -/
theorem rank_obstruction (hp : 0 < h) (he : 2*h ≤ n) :
    ∃ w : Word n, stop h w = 2*h ∧ 0 < rankHits h w ∧ rankHits h (opposite w) = 0 := by
  let u := sortedWord n h
  have r : Return h u (2*h) := by
    refine ⟨by omega, he, ?_⟩
    rw [sorted_height _ he, min_eq_right (show h ≤ 2*h by omega)]
    omega
  have e : Hit h u := ⟨_, r⟩
  have f : Forced (front n h) u := sorted_forced le_rfl
  have no : ¬Forced (front n h) (opposite u) := by
    intro a
    let i : Fin n := ⟨0, by omega⟩
    have mem : i ∈ front n h := mem_front.mpr hp
    have bad := a i mem
    simp [opposite, f i mem] at bad
  refine ⟨u, ?_, ?_, ?_⟩
  · obtain ⟨lo, hi, z⟩ := stop_spec e
    change height (sortedWord n h) (stop h u) = 0 at z
    rw [sorted_height _ hi, min_eq_right lo] at z
    omega
  · rw [rankHits, if_pos ⟨f, e⟩]
    exact pow_pos (by norm_num) _
  · simp [rankHits, no]

end FirstReturn
end

#print axioms FirstReturn.change_twice
#print axioms FirstReturn.reflect_total
#print axioms FirstReturn.balanced_stop
#print axioms FirstReturn.hit_slice
#print axioms FirstReturn.miss_total
#print axioms FirstReturn.misses_pos_iff
#print axioms FirstReturn.fixed_min
#print axioms FirstReturn.mixture_min
#print axioms FirstReturn.binomial_full
#print axioms FirstReturn.target_formula
#print axioms FirstReturn.binomial_hit_min
#print axioms FirstReturn.binomial_face_negative
#print axioms FirstReturn.actual_binomial_hit_min
#print axioms FirstReturn.sampler_law
#print axioms FirstReturn.fixed_mass
#print axioms FirstReturn.target_mass
#print axioms FirstReturn.private_read_mass
#print axioms FirstReturn.binomial_misses_pos_iff
#print axioms FirstReturn.rank_obstruction
