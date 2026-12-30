import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith

/-!
# Parity under adaptive disclosure

The sample space is a finite table of independent bits. A history fixes some
coordinates of the table. A decision may reveal a batch of coordinates, name
the next digit, or stop and supply an order for the remaining crossings.
At a crossing the continuation may inspect the *entire* named digit.

The statistic counts crossings through the first odd digit, capped at `d`.
It includes the completion after a stop. The price of actual probes is a
separate quantity.
-/

noncomputable section
open Finset
namespace GroupParity

variable {I D : Type*} [DecidableEq I] [Fintype I]

/-! ## The law after a partial observation -/

/-- At a free coordinate use a Bernoulli law. Else use the recorded value. -/
def coord (b : ℝ) (u : Finset I) (h : I → Bool) (i : I) (v : Bool) : ℝ :=
  if i ∈ u then (if v then b else 1 - b) else (if v = h i then 1 else 0)

/-- Only the values of the record outside the free set `u` matter. -/
def mass (b : ℝ) (u : Finset I) (h x : I → Bool) : ℝ :=
  ∏ i, coord b u h i (x i)

def mean (b : ℝ) (u : Finset I) (h : I → Bool) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ x, mass b u h x * f x

variable {b : ℝ} {u s : Finset I} {h : I → Bool}

theorem mass_nonneg (hb : 0 ≤ b) (hb' : b ≤ 1) (u : Finset I) (h x : I → Bool) :
    0 ≤ mass b u h x := by
  apply prod_nonneg
  intro i _
  unfold coord
  split_ifs <;> first | exact hb | exact sub_nonneg.mpr hb' | exact le_rfl | exact zero_le_one

theorem coord_sum (b : ℝ) (u : Finset I) (h : I → Bool) (i : I) :
    ∑ v, coord b u h i v = 1 := by
  rw [Fintype.sum_bool]
  by_cases hi : i ∈ u
  · simp [coord, hi]
  · cases e : h i <;> simp [coord, hi, e]

theorem mass_sum (b : ℝ) (u : Finset I) (h : I → Bool) :
    ∑ x, mass b u h x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (coord b u h)]
  exact prod_eq_one fun i _ => coord_sum b u h i

@[simp] theorem mean_const (b : ℝ) (u : Finset I) (h : I → Bool) (c : ℝ) :
    mean b u h (fun _ => c) = c := by
  rw [mean, ← sum_mul, mass_sum, one_mul]

theorem mean_mono (hb : 0 ≤ b) (hb' : b ≤ 1) (u : Finset I) (h : I → Bool)
    {f g : (I → Bool) → ℝ} (le : ∀ x, f x ≤ g x) :
    mean b u h f ≤ mean b u h g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (le x) (mass_nonneg hb hb' u h x)

theorem mean_affine (b : ℝ) (u : Finset I) (h : I → Bool) (f : (I → Bool) → ℝ)
    (a c : ℝ) :
    mean b u h (fun x => a + f x * c) = a + mean b u h f * c := by
  simp only [mean, mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, mass_sum, one_mul]

/-- Redrawing the remaining free coordinates leaves the distribution unchanged. -/
theorem resample (b : ℝ) (u s : Finset I) (h : I → Bool) (f : (I → Bool) → ℝ) :
    mean b u h (fun y => mean b (u \ s) y f) = mean b u h f := by
  unfold mean
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_mul]
  congr 1
  let k (i : I) (v : Bool) := coord b u h i v *
    (if i ∈ u \ s then (if x i then b else 1 - b) else (if x i = v then 1 else 0))
  have hk (i : I) : ∑ v, k i v = coord b u h i (x i) := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ u \ s
    · have hui := (mem_sdiff.mp hi).1
      cases e : x i <;> simp only [k, if_pos hi] <;> simp [coord, hui, e] <;> ring
    · cases e : x i <;> simp only [k, if_neg hi] <;> simp [e]
  unfold mass
  simp only [← prod_mul_distrib]
  change (∑ y : I → Bool, ∏ i, k i (y i)) = _
  rw [← Fintype.prod_sum k]
  exact prod_congr rfl fun i _ => hk i

/-- A branch receives exactly the bits in its query. -/
def view (s : Finset I) (x : I → Bool) : ↥s → Bool := fun i => x i.val

theorem view_fixed {x : I → Bool} (hx : mass b (u \ s) h x ≠ 0) :
    view s x = view s h := by
  funext i
  change x i.val = h i.val
  by_contra hne
  apply hx
  apply prod_eq_zero (mem_univ i.val)
  have hi : i.val ∉ u \ s := fun hi => (mem_sdiff.mp hi).2 i.property
  simp [coord, hi, hne]

/-- The continuation can depend on the actual replies to a whole batch.
The new record is used only outside the new free set. -/
theorem reveal (b : ℝ) (u s : Finset I) (h : I → Bool)
    (f : (↥s → Bool) → (I → Bool) → ℝ) :
    mean b u h (fun x => f (view s x) x) =
      mean b u h (fun y => mean b (u \ s) y (f (view s y))) := by
  rw [← resample b u s h (fun x => f (view s x) x)]
  apply congrArg (mean b u h)
  funext y
  apply sum_congr rfl
  intro x _
  by_cases hx : mass b (u \ s) y x = 0
  · simp [hx]
  · simp only [view_fixed hx]

/-- The weighting after disclosure agrees with conditioning the original
product law on the observed coordinates. The identity also holds for cells
of probability zero, without taking a quotient. -/
theorem cylinder (b : ℝ) (s : Finset I) (h v : I → Bool) (f : (I → Bool) → ℝ) :
    mean b univ h (fun x => if view s x = view s v then f x else 0) =
      mean b univ h (fun x => if view s x = view s v then 1 else 0) *
        mean b (univ \ s) v f := by
  classical
  let g (r : ↥s → Bool) (x : I → Bool) := if r = view s v then f x else 0
  rw [reveal b univ s h g]
  unfold mean
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro y _
  by_cases hy : view s y = view s v
  · have he : mass b (univ \ s) y = mass b (univ \ s) v := by
      funext x
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s
      · have hi' : y i = v i := congrFun hy ⟨i, hi⟩
        simp [coord, hi, hi']
      · simp [coord, hi]
    simp [g, hy, he]
  · simp [g, hy]

/-! ## A digit at a fixed history -/

def ones (s : Finset I) (x : I → Bool) : ℕ :=
  (s.filter fun i => x i = true).card

/-- Parity zero is the event that the number of ones is even. -/
def zeroDigit (s : Finset I) (x : I → Bool) : ℝ :=
  if Even (ones s x) then 1 else 0

theorem zeroDigit_view {x y : I → Bool} (eq : view s x = view s y) :
    zeroDigit s x = zeroDigit s y := by
  have he : ones s x = ones s y := by
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    rw [show x i = y i from congrFun eq ⟨i, hi⟩]
  rw [zeroDigit, zeroDigit, he]

private def sign (v : Bool) : ℝ := if v then -1 else 1

private theorem sign_prod (s : Finset I) (x : I → Bool) :
    ∏ i ∈ s, sign (x i) = (-1 : ℝ) ^ ones s x := by
  unfold ones sign
  rw [← prod_filter (fun i => x i = true) (fun _ => (-1 : ℝ)), prod_const]

private theorem parity_character (s : Finset I) (x : I → Bool) :
    ∏ i, (if i ∈ s then sign (x i) else 1) = -1 + zeroDigit s x * 2 := by
  rw [prod_ite_mem, univ_inter, sign_prod, zeroDigit]
  by_cases he : Even (ones s x)
  · rw [if_pos he, he.neg_one_pow]
    norm_num
  · rw [if_neg he, (Nat.odd_iff_not_even.mpr he).neg_one_pow]
    norm_num

/-- Each free bit contributes its signed bias. Recorded ones reverse the sign. -/
theorem parity_formula (b : ℝ) (u s : Finset I) (h : I → Bool) :
    2 * mean b u h (zeroDigit s) - 1 =
      (1 - 2 * b) ^ (s ∩ u).card * (-1 : ℝ) ^ ones (s \ u) h := by
  let k (i : I) (v : Bool) := coord b u h i v * (if i ∈ s then sign v else 1)
  have hk (i : I) : ∑ v, k i v =
      if i ∈ s then (if i ∈ u then 1 - 2 * b else sign (h i)) else 1 := by
    by_cases hs : i ∈ s
    · rw [Fintype.sum_bool]
      by_cases hu : i ∈ u
      · simp [k, coord, sign, hs, hu]
        ring
      · cases e : h i <;> simp [k, coord, sign, hs, hu, e]
    · simpa [k, hs] using coord_sum b u h i
  have hsd : (s.filter fun i => i ∉ u) = s \ u := by ext; simp
  calc
    _ = mean b u h (fun x => -1 + zeroDigit s x * 2) := by rw [mean_affine]; ring
    _ = ∑ x : I → Bool, ∏ i, k i (x i) := by
      unfold mean mass
      apply sum_congr rfl
      intro x _
      simp only [k, prod_mul_distrib, parity_character]
    _ = ∏ i, ∑ v, k i v := (Fintype.prod_sum k).symm
    _ = _ := by
      simp only [hk]
      rw [prod_ite_mem, univ_inter, prod_ite, filter_mem_eq_inter, prod_const, hsd, sign_prod]

/-- Exact distance from a fair coin, including the case of no free bits. -/
theorem parity_bias (b : ℝ) (u s : Finset I) (h : I → Bool) :
    |mean b u h (zeroDigit s) - 1 / 2| = |1 - 2 * b| ^ (s ∩ u).card / 2 := by
  rw [show mean b u h (zeroDigit s) - 1 / 2 =
      (2 * mean b u h (zeroDigit s) - 1) / 2 by ring, parity_formula,
    abs_div, abs_mul, abs_neg_one_pow, mul_one, ← pow_abs]
  norm_num

theorem unresolved_bias (hb : 0 ≤ b) (hb' : b ≤ 1) {q : ℕ}
    (free : q ≤ (s ∩ u).card) (h : I → Bool) :
    |mean b u h (zeroDigit s) - 1 / 2| ≤ |1 - 2 * b| ^ q / 2 := by
  rw [parity_bias]
  have hle : |1 - 2 * b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) hle free) (by norm_num)

/-! ## Independence at a fixed record -/

private def mix (s : Finset I) (x y : I → Bool) (i : I) : Bool :=
  if i ∈ s then x i else y i

/-- In two independent copies, exchange all coordinates outside a digit. -/
private def swapOutside (s : Finset I) : Equiv.Perm ((I → Bool) × (I → Bool)) :=
  let swap := fun p : (I → Bool) × (I → Bool) => (mix s p.1 p.2, mix s p.2 p.1)
  have inv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ s <;> simp [swap, mix, hi]
  ⟨swap, swap, inv, inv⟩

private theorem mix_mass (b : ℝ) (u s : Finset I) (h x y : I → Bool) :
    mass b u h (mix s x y) * mass b u h (mix s y x) = mass b u h x * mass b u h y := by
  unfold mass
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [mix, hi, mul_comm]

private theorem factor (b : ℝ) (u s : Finset I) (h : I → Bool) (f g : (I → Bool) → ℝ)
    (hf : ∀ x y, f (mix s x y) = f x) (hg : ∀ x y, g (mix s x y) = g y) :
    mean b u h (fun x => f x * g x) = mean b u h f * mean b u h g := by
  let k (p : (I → Bool) × (I → Bool)) :=
    mass b u h p.1 * mass b u h p.2 * (f p.1 * g p.1)
  have lhs : mean b u h (fun x => f x * g x) = ∑ p, k p := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    simp only [k, ← sum_mul, ← mul_sum, mass_sum, mul_one]
  rw [lhs, ← Equiv.sum_comp (swapOutside s) k, Fintype.sum_prod_type, mean, mean, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [k, swapOutside, Equiv.coe_fn_mk, mix_mass, hf, hg]
  ring

/-- Indicator of the requested parity, with true denoting odd. -/
def digitEvent (s : Finset I) (odd : Bool) (x : I → Bool) : ℝ :=
  if odd then 1 - zeroDigit s x else zeroDigit s x

/-- Joint probability of an arbitrary pattern on disjoint digits. This
factorization is conditional on one record, even after partial observations
in every digit. -/
theorem joint_parities [DecidableEq D] (b : ℝ) (u : Finset I) (h : I → Bool)
    (B : D → Finset I) (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (target : D → Bool) (live : Finset D) :
    mean b u h (fun x => ∏ a ∈ live, digitEvent (B a) (target a) x) =
      ∏ a ∈ live, mean b u h (digitEvent (B a) (target a)) := by
  induction live using Finset.induction_on with
  | empty => simp
  | @insert a rest ha ih =>
    simp only [prod_insert ha]
    rw [← ih]
    apply factor b u (B a) h (digitEvent (B a) (target a))
      (fun x => ∏ c ∈ rest, digitEvent (B c) (target c) x)
    · intro x y
      have eq : view (B a) (mix (B a) x y) = view (B a) x := by
        funext i
        exact if_pos i.property
      simp only [digitEvent, zeroDigit_view eq]
    · intro x y
      apply prod_congr rfl
      intro c hc
      have ne : c ≠ a := fun he => ha (he ▸ hc)
      have eq : view (B c) (mix (B a) x y) = view (B c) y := by
        funext i
        exact if_neg (disjoint_left.mp (sep c a ne) i.property)
      simp only [digitEvent, zeroDigit_view eq]

/-! ## Crossing orders and stopping -/

variable [DecidableEq D] {B : D → Finset I} {q d : ℕ} {live : Finset D}

/-- Every digit still eligible for selection has at least q free bits. -/
def Protected (B : D → Finset I) (q : ℕ) (u : Finset I) (live : Finset D) : Prop :=
  ∀ a ∈ live, q ≤ (B a ∩ u).card

/-- An inductive description of the orders produced by finite decision trees.
Only the first d entries are used. A batch can touch many live digits, subject
to the reserve of q bits in each. Naming a digit removes it and makes its full
contents available to the branch. All subsequent decisions can use earlier
answers through the choice of continuation. -/
inductive Strategy (B : D → Finset I) (q : ℕ) :
    Finset I → Finset D → ℕ → ((I → Bool) → List D) → Prop
  | done {u live order} : Strategy B q u live 0 order
  | inspect {u live d} {s : Finset I} {k : (↥s → Bool) → (I → Bool) → List D}
      (keep : Protected B q (u \ s) live)
      (next : ∀ v, Strategy B q (u \ s) live d (k v)) :
      Strategy B q u live d (fun x => k (view s x) x)
  | cross {u live d} {a : D} {k : (↥(B a) → Bool) → (I → Bool) → List D}
      (active : a ∈ live)
      (next : ∀ v, Strategy B q (u \ B a) (live.erase a) d (k v)) :
      Strategy B q u live (d + 1) (fun x => a :: k (view (B a) x) x)

variable {order : (I → Bool) → List D}

/-- At a stop, complete the order with any fixed list of distinct live digits.
The list may be chosen separately at every leaf. -/
theorem Strategy.stop {l : List D} (distinct : l.Nodup)
    (available : ∀ a ∈ l, a ∈ live) (enough : d ≤ l.length) :
    Strategy B q u live d (fun _ => l) := by
  induction d generalizing u live l with
  | zero => exact .done
  | succ d ih =>
    cases l with
    | nil => simp at enough
    | cons a l =>
      rcases List.nodup_cons.mp distinct with ⟨absent, tail⟩
      refine Strategy.cross (k := fun _ _ => l) (available a (by simp)) (fun _ => ?_)
      apply ih tail _ (Nat.le_of_succ_le_succ enough)
      intro i hi
      exact mem_erase.mpr ⟨fun he => absent (he ▸ hi), available i (by simp [hi])⟩

theorem Strategy.stop_now (enough : d ≤ live.card) :
    Strategy B q u live d (fun _ => live.toList) :=
  Strategy.stop live.nodup_toList (by simp) (by simpa using enough)

/-- The relevant prefix really consists of d distinct live digits. -/
theorem Strategy.prefix (pol : Strategy B q u live d order) (x : I → Bool) :
    d ≤ (order x).length ∧ ((order x).take d).Nodup ∧
      ∀ a ∈ (order x).take d, a ∈ live := by
  induction pol with
  | done => simp
  | @inspect _ _ _ s _ _ _ ih => exact ih (view s x)
  | @cross u live d a k active _ ih =>
    obtain ⟨hlen, hd, hm⟩ := ih (view (B a) x)
    simp only [List.length_cons, List.take_succ_cons, List.nodup_cons, Nat.succ_le_succ_iff]
    refine ⟨hlen, ⟨fun h => (mem_erase.mp (hm a h)).1 rfl, hd⟩, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact active
    · exact (mem_erase.mp (hm i hi)).2

/-- Count the first odd digit itself. An all-even prefix costs the cap. -/
def count (B : D → Finset I) (x : I → Bool) : ℕ → List D → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, a :: l => if Even (ones (B a) x) then 1 + count B x n l else 1

def Z (B : D → Finset I) (d : ℕ) (order : (I → Bool) → List D) (x : I → Bool) : ℝ :=
  count B x d (order x)

theorem Z_cross (B : D → Finset I) (d : ℕ) (a : D)
    (k : (↥(B a) → Bool) → (I → Bool) → List D) (x : I → Bool) :
    Z B (d + 1) (fun y => a :: k (view (B a) y) y) x =
      1 + Z B d (k (view (B a) x)) x * zeroDigit (B a) x := by
  by_cases he : Even (ones (B a) x) <;> simp [Z, count, zeroDigit, he]

theorem mean_cross (b : ℝ) (u : Finset I) (h : I → Bool) (B : D → Finset I)
    (d : ℕ) (a : D) (k : (↥(B a) → Bool) → (I → Bool) → List D) :
    mean b u h (Z B (d + 1) (fun y => a :: k (view (B a) y) y)) =
      mean b u h (fun y =>
        1 + mean b (u \ B a) y (Z B d (k (view (B a) y))) * zeroDigit (B a) y) := by
  rw [← resample b u (B a) h (Z B (d + 1) _)]
  apply congrArg (mean b u h)
  funext y
  rw [← mean_affine]
  apply sum_congr rfl
  intro x _
  by_cases hx : mass b (u \ B a) y x = 0
  · simp [hx]
  · simp only [Z_cross, view_fixed hx, zeroDigit_view (view_fixed hx)]

/-! ## Truncated geometric bounds -/

def geometric (r : ℝ) (d : ℕ) : ℝ := ∑ j ∈ range d, r ^ j

theorem geometric_succ (r : ℝ) (d : ℕ) :
    geometric r (d + 1) = 1 + geometric r d * r := by
  rw [geometric, sum_range_succ', geometric, pow_zero, add_comm]
  simp only [pow_succ, sum_mul]

theorem geometric_nonneg {r : ℝ} (hr : 0 ≤ r) (d : ℕ) :
    0 ≤ geometric r d := sum_nonneg fun _ _ => pow_nonneg hr _

/-- Full disclosure of a crossed digit spends no other digit's reserve. -/
theorem Protected.after_cross (free : Protected B q u live)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (a : D) :
    Protected B q (u \ B a) (live.erase a) := by
  intro i hi
  obtain ⟨hne, hm⟩ := mem_erase.mp hi
  refine le_trans (free i hm) (card_le_card ?_)
  intro j hj
  obtain ⟨hji, hju⟩ := mem_inter.mp hj
  exact mem_inter.mpr ⟨hji, mem_sdiff.mpr ⟨hju, disjoint_left.mp (sep i a hne) hji⟩⟩

/-- Two-sided bounds for every adaptive crossing order. The only tolerance
is the residual bias of a parity with q free coordinates. -/
theorem adaptive_bounds (hb : 0 ≤ b) (hb' : b ≤ 1)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {ε : ℝ} (tol : |1 - 2 * b| ^ q / 2 ≤ ε) (small : ε ≤ 1 / 2)
    (pol : Strategy B q u live d order) (free : Protected B q u live) (h : I → Bool) :
    geometric (1 / 2 - ε) d ≤ mean b u h (Z B d order) ∧
    mean b u h (Z B d order) ≤ geometric (1 / 2 + ε) d := by
  induction pol generalizing h with
  | done => simp [geometric, Z, count, mean]
  | @inspect u _ d s k keep _ ih =>
    change geometric _ d ≤ mean b u h (fun x => Z B d (k (view s x)) x) ∧
      mean b u h (fun x => Z B d (k (view s x)) x) ≤ geometric _ d
    rw [reveal b u s h (fun v => Z B d (k v))]
    constructor
    · exact (mean_const b u h _).symm.le.trans
        (mean_mono hb hb' u h (fun y => (ih (view s y) keep y).1))
    · exact (mean_mono hb hb' u h (fun y => (ih (view s y) keep y).2)).trans
        (mean_const b u h _).le
  | @cross u _ d a k active _ ih =>
    have more := free.after_cross sep a
    have cont := fun y => ih (view (B a) y) more y
    have bias := (unresolved_bias hb hb' (free a active) h).trans tol
    have eps : 0 ≤ ε := (abs_nonneg _).trans bias
    have hlo : 1 / 2 - ε ≤ mean b u h (zeroDigit (B a)) := by
      linarith only [(abs_le.mp bias).1]
    have hhi : mean b u h (zeroDigit (B a)) ≤ 1 / 2 + ε := by
      linarith only [(abs_le.mp bias).2]
    have pos (y : I → Bool) : 0 ≤ zeroDigit (B a) y := by
      unfold zeroDigit
      split <;> norm_num
    have step (c : ℝ) :
        mean b u h (fun y => 1 + c * zeroDigit (B a) y) =
          1 + c * mean b u h (zeroDigit (B a)) := by
      simpa only [mul_comm c] using mean_affine b u h (zeroDigit (B a)) 1 c
    rw [mean_cross, geometric_succ, geometric_succ]
    constructor
    · have nn := geometric_nonneg (sub_nonneg.mpr small) d
      refine (add_le_add_left (mul_le_mul_of_nonneg_left hlo nn) 1).trans ?_
      rw [← step]
      exact mean_mono hb hb' u h fun y =>
        add_le_add_left (mul_le_mul_of_nonneg_right (cont y).1 (pos y)) 1
    · have nn := geometric_nonneg (show 0 ≤ 1 / 2 + ε by linarith) d
      refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hhi nn) 1)
      rw [← step]
      exact mean_mono hb hb' u h fun y =>
        add_le_add_left (mul_le_mul_of_nonneg_right (cont y).2 (pos y)) 1

/-- A finite error bound with explicit constants, valid even at d = 0. -/
theorem geometric_lower {ε : ℝ} (pos : 0 ≤ ε) (small : ε ≤ 1 / 2) (d : ℕ) :
    2 - 2 * (1 / 2 : ℝ) ^ d - 4 * ε ≤ geometric (1 / 2 - ε) d := by
  induction d with
  | zero =>
    simp only [geometric, range_zero, sum_empty, pow_zero]
    linarith
  | succ d ih =>
    rw [geometric_succ, pow_succ]
    have h1 := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr small)
    have h2 := mul_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) d) pos
    linarith only [h1, h2, sq_nonneg ε]

/-- Equation (4), with a tolerance on the signed bias as in the text.
For the sharper half-tolerance bound use adaptive_bounds directly. -/
theorem equation_four (hb : 0 ≤ b) (hb' : b ≤ 1)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {ε : ℝ} (tol : |1 - 2 * b| ^ q ≤ ε) (small : ε ≤ 1 / 2)
    (pol : Strategy B q u live d order) (free : Protected B q u live) (h : I → Bool) :
    2 - 2 * (1 / 2 : ℝ) ^ d - 4 * ε ≤ (∑ j ∈ range d, (1 / 2 - ε) ^ j) ∧
    (∑ j ∈ range d, (1 / 2 - ε) ^ j) ≤ mean b u h (Z B d order) := by
  have pos := (pow_nonneg (abs_nonneg (1 - 2 * b)) q).trans tol
  exact ⟨geometric_lower pos small d,
    (adaptive_bounds hb hb' sep (by linarith : |1 - 2 * b| ^ q / 2 ≤ ε) small pol free h).1⟩

/-- With fair bits and a positive reserve, no adaptive policy changes the mean. -/
theorem fair_exact (hq : 0 < q) (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (pol : Strategy B q u live d order) (free : Protected B q u live) (h : I → Bool) :
    mean (1 / 2) u h (Z B d order) = ∑ j ∈ range d, (1 / 2 : ℝ) ^ j := by
  have tol : |1 - 2 * (1 / 2 : ℝ)| ^ q / 2 ≤ 0 := by
    norm_num [zero_pow hq.ne']
  obtain ⟨lo, hi⟩ := adaptive_bounds (by norm_num) (by norm_num) sep tol
    (by norm_num) pol free h
  simpa [geometric] using le_antisymm hi (by simpa using lo)

private theorem geometric_identity (r : ℝ) (d : ℕ) :
    (1 - r) * geometric r d = 1 - r ^ d := by
  induction d with
  | zero => simp [geometric]
  | succ d ih =>
    rw [geometric_succ, pow_succ]
    linarith only [congrArg (fun z : ℝ => z * r) ih]

private theorem geometric_gap {δ : ℝ} (pos : 0 ≤ δ) (small : δ ≤ 1) (d : ℕ) :
    (1 - δ ^ 2) * (geometric (1 / 2 + δ / 2) d - geometric (1 / 2 - δ / 2) d)
      ≤ 4 * δ := by
  let lo := 1 / 2 - δ / 2
  let hi := 1 / 2 + δ / 2
  have hl : 0 ≤ lo := by dsimp [lo]; linarith
  have le : lo ≤ hi := by dsimp [lo, hi]; linarith
  have tails : (1 - δ) * lo ^ d ≤ (1 + δ) * hi ^ d :=
    mul_le_mul (by linarith) (pow_le_pow_left hl le d) (pow_nonneg hl d) (by linarith)
  calc
    _ = 2 * (1 + δ) * ((1 - hi) * geometric hi d) -
        2 * (1 - δ) * ((1 - lo) * geometric lo d) := by dsimp [lo, hi]; ring
    _ ≤ _ := by rw [geometric_identity, geometric_identity]; linarith only [tails]

/-- Uniform limit on the advantage of changing the policy, including any
amount of parallel partial disclosure. For signed tolerance δ below one the
gain in expected crossings is at most 4δ / (1 - δ²), independently of d. -/
theorem policy_gap (hb : 0 ≤ b) (hb' : b ≤ 1)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {δ : ℝ} (tol : |1 - 2 * b| ^ q ≤ δ) (small : δ < 1)
    {other : (I → Bool) → List D} (first : Strategy B q u live d order)
    (second : Strategy B q u live d other) (free : Protected B q u live) (h : I → Bool) :
    |mean b u h (Z B d order) - mean b u h (Z B d other)| ≤ 4 * δ / (1 - δ ^ 2) := by
  have pos := (pow_nonneg (abs_nonneg (1 - 2 * b)) q).trans tol
  have he : |1 - 2 * b| ^ q / 2 ≤ δ / 2 := by linarith
  have hs : δ / 2 ≤ 1 / 2 := by linarith
  obtain ⟨l₁, u₁⟩ := adaptive_bounds hb hb' sep he hs first free h
  obtain ⟨l₂, u₂⟩ := adaptive_bounds hb hb' sep he hs second free h
  have den : 0 < 1 - δ ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr small) (show 0 < 1 + δ by linarith)]
  refine le_trans (b := geometric (1 / 2 + δ / 2) d - geometric (1 / 2 - δ / 2) d)
    (abs_le.mpr ⟨by linarith only [l₁, u₂], by linarith only [l₂, u₁]⟩) ?_
  rw [le_div_iff den, mul_comm]
  exact geometric_gap pos small.le d

/-! ## From individual probes to crossing orders

The tree below has no legality premise on the next query. Repeated probes
and probes outside the selected array are allowed. For a live digit the
free set records precisely the coordinates that still need to be read.
A crossed digit may be removed from the free set in its entirety, since
further reads of that digit cannot cause another crossing.
-/

inductive ProbeTree (I : Type*) where
  | stop
  | read (i : I) (next : Bool → ProbeTree I)

/-- A deterministic tree's reply sequence also determines its queries. -/
def ProbeTree.replies : ProbeTree I → (I → Bool) → List Bool
  | .stop, _ => []
  | .read i next, x => x i :: (next (x i)).replies x

def ProbeTree.seen : ProbeTree I → (I → Bool) → Finset I
  | .stop, _ => ∅
  | .read i next, x => insert i ((next (x i)).seen x)

/-- A stopped history is precisely a cylinder, including repeated probes. -/
theorem ProbeTree.history (tree : ProbeTree I) (h x : I → Bool) :
    tree.replies x = tree.replies h ↔ view (tree.seen h) x = view (tree.seen h) h := by
  have pointwise (s : Finset I) :
      view s x = view s h ↔ ∀ i ∈ s, x i = h i :=
    ⟨fun e i hi => congrFun e ⟨i, hi⟩, fun e => funext fun i => e i i.property⟩
  induction tree with
  | stop => simp [replies, seen, pointwise]
  | read i next ih =>
    simp only [replies, List.cons.injEq, seen, pointwise, forall_mem_insert]
    constructor
    · rintro ⟨eq, tail⟩
      rw [eq] at tail
      exact ⟨eq, (pointwise _).mp ((ih (h i)).mp tail)⟩
    · rintro ⟨eq, tail⟩
      exact ⟨eq, by rw [eq]; exact (ih (h i)).mpr ((pointwise _).mpr tail)⟩

/-- Multiply by the probability of the history to avoid division.
The continuation statistic can be any real function of the whole table. -/
theorem ProbeTree.condition (tree : ProbeTree I) (b : ℝ) (h v : I → Bool)
    (f : (I → Bool) → ℝ) :
    mean b univ h (fun x => if tree.replies x = tree.replies v then f x else 0) =
      mean b univ h (fun x => if tree.replies x = tree.replies v then 1 else 0) *
        mean b (univ \ tree.seen v) v f := by
  simpa only [← tree.history] using cylinder b (tree.seen v) h v f

/-- Test for the threshold after a query, using only the remaining indices. -/
def Hits (B : D → Finset I) (q : ℕ) (u : Finset I) (live : Finset D) (i : I) (a : D) :
    Prop := a ∈ live ∧ (B a ∩ (u \ {i})).card ≤ q

theorem hits_iff (fresh : Protected B (q + 1) u live) (i : I) (a : D) :
    Hits B q u live i a ↔
      a ∈ live ∧ i ∈ B a ∩ u ∧ (B a ∩ u).card = q + 1 := by
  have eq : B a ∩ (u \ {i}) = (B a ∩ u).erase i := by
    ext j
    simp only [mem_inter, mem_sdiff, mem_singleton, mem_erase]
    tauto
  rw [Hits, eq]
  constructor
  · rintro ⟨ha, hs⟩
    have size := fresh a ha
    by_cases hi : i ∈ B a ∩ u
    · have := card_erase_add_one hi
      exact ⟨ha, hi, by omega⟩
    · rw [erase_eq_of_not_mem hi] at hs
      omega
  · rintro ⟨ha, hi, size⟩
    have := card_erase_add_one hi
    exact ⟨ha, by omega⟩

theorem hits_unique (fresh : Protected B (q + 1) u live)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)) {i : I} {a c : D}
    (ha : Hits B q u live i a) (hc : Hits B q u live i c) : a = c := by
  by_contra ne
  exact disjoint_left.mp (sep a c ne)
    (mem_inter.mp ((hits_iff fresh i a).mp ha).2.1).1
    (mem_inter.mp ((hits_iff fresh i c).mp hc).2.1).1

open Classical in
/-- Record each first crossing in chronological order. At any leaf append
a fixed enumeration of the surviving digits. The branch itself sees only
the answer to the single query, even at a crossing. -/
def ProbeTree.crossings (B : D → Finset I) (q : ℕ) :
    ProbeTree I → Finset I → Finset D → (I → Bool) → List D
  | .stop, _, live => fun _ => live.toList
  | .read i next, u, live =>
    if hit : ∃ a, Hits B q u live i a then
      fun x => hit.choose ::
        (next (x i)).crossings B q (u \ B hit.choose) (live.erase hit.choose) x
    else
      fun x => (next (x i)).crossings B q (u \ {i}) live x

theorem ProbeTree.valid (tree : ProbeTree I)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (fresh : Protected B (q + 1) u live) (enough : d ≤ live.card) :
    Strategy B q u live d (tree.crossings B q u live) := by
  induction tree generalizing u live d with
  | stop => exact Strategy.stop_now enough
  | read i next ih =>
    rw [ProbeTree.crossings]
    by_cases hit : ∃ a, Hits B q u live i a
    · rw [dif_pos hit]
      obtain ⟨ha, hi, _⟩ := (hits_iff fresh i hit.choose).mp hit.choose_spec
      cases d with
      | zero => exact .done
      | succ d =>
        refine Strategy.cross (a := hit.choose)
          (k := fun r => (next (r ⟨i, (mem_inter.mp hi).1⟩)).crossings B q
            (u \ B hit.choose) (live.erase hit.choose)) ha (fun r => ?_)
        apply ih _ (fresh.after_cross sep hit.choose)
        rw [card_erase_of_mem ha]
        omega
    · rw [dif_neg hit]
      have keep : Protected B (q + 1) (u \ {i}) live := by
        intro a ha
        exact Nat.lt_of_not_ge fun le => hit ⟨a, ha, le⟩
      refine Strategy.inspect (s := {i})
        (k := fun r => (next (r ⟨i, mem_singleton_self _⟩)).crossings B q (u \ {i}) live)
        (fun a ha => (Nat.le_succ q).trans (keep a ha)) (fun r => ?_)
      exact ih _ keep enough

/-- No hypothesis on the behavior of the tree, including its stopping rule.
The strict initial reserve says that no digit has yet been reached. -/
theorem ProbeTree.equation_four (tree : ProbeTree I) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {ε : ℝ} (tol : |1 - 2 * b| ^ q ≤ ε) (small : ε ≤ 1 / 2)
    (fresh : Protected B (q + 1) u live) (enough : d ≤ live.card) (h : I → Bool) :
    2 - 2 * (1 / 2 : ℝ) ^ d - 4 * ε ≤ (∑ j ∈ range d, (1 / 2 - ε) ^ j) ∧
    (∑ j ∈ range d, (1 / 2 - ε) ^ j) ≤
      mean b u h (Z B d (tree.crossings B q u live)) :=
  GroupParity.equation_four hb hb' sep tol small (tree.valid sep fresh enough)
    (fun a ha => (Nat.le_succ q).trans (fresh a ha)) h

/-! ## What the bound does not say

For biased bits a partial observation can strictly improve the order.
Inspect one bit of the first digit. If it is one, put that digit first.
Otherwise put the other digit first.
-/

def chooseFirst (i : I) (a c : D) (x : I → Bool) : List D :=
  if x i then [a, c] else [c, a]

/-- One query can precede both crossings, even with a strict reserve. -/
theorem chooseFirst_valid {a c : D} (ne : a ≠ c) (i : I)
    (large : ∀ j ∈ ({a, c} : Finset D), q + 1 < (B j).card) :
    Strategy B q univ {a, c} 2 (chooseFirst i a c) := by
  refine Strategy.inspect (s := {i})
    (k := fun r _ => if r ⟨i, mem_singleton_self _⟩ then [a, c] else [c, a]) ?_ ?_
  · intro j hj
    have eq : B j ∩ (univ \ {i}) = (B j).erase i := by
      ext
      simp [and_comm]
    rw [eq]
    have h := large j hj
    by_cases hi : i ∈ B j
    · have := card_erase_add_one hi
      omega
    · rw [erase_eq_of_not_mem hi]
      omega
  · intro r
    by_cases hr : r ⟨i, mem_singleton_self _⟩ = true
    · simp only [if_pos hr]
      apply Strategy.stop <;> simp [ne]
    · simp only [if_neg hr]
      apply Strategy.stop <;> simp [Ne.symm ne]

private theorem mean_two (b : ℝ) (u : Finset I) (h : I → Bool)
    (B : D → Finset I) (a c : D) :
    mean b u h (Z B 2 (fun _ => [a, c])) = 1 + mean b u h (zeroDigit (B a)) := by
  have eq : Z B 2 (fun _ => [a, c]) = fun x => 1 + zeroDigit (B a) x * 1 := by
    funext x
    by_cases ha : Even (ones (B a) x) <;> by_cases hc : Even (ones (B c) x) <;>
      norm_num [Z, count, zeroDigit, ha, hc]
  rw [eq, mean_affine, mul_one]

private theorem one_seen {s t : Finset I} {i : I} (hs : i ∈ s) (ht : i ∉ t)
    (hb : b < 1 / 2) (x : I → Bool) (hx : x i = true) :
    mean b (univ \ {i}) x (zeroDigit s) < mean b (univ \ {i}) x (zeroDigit t) := by
  have es : s \ (univ \ {i}) = {i} := by
    ext j
    by_cases eq : j = i <;> simp [eq, hs]
  have et : t \ (univ \ {i}) = ∅ := by
    ext j
    by_cases eq : j = i <;> simp [eq, ht]
  have h₁ := parity_formula b (univ \ {i}) s x
  have h₂ := parity_formula b (univ \ {i}) t x
  have one : ({i} : Finset I).filter (fun j => x j = true) = {i} := by
    ext j
    by_cases he : j = i <;> simp [he, hx]
  simp [es, et, ones, one] at h₁ h₂
  have pos : 0 < 1 - 2 * b := by linarith
  linarith only [h₁, h₂, pow_pos pos (s ∩ (univ \ {i})).card,
    pow_pos pos (t ∩ (univ \ {i})).card]

/-- For equal widths and bias below one half, the one-query rule strictly
beats both fixed orders. The comparison concerns the completed count Z. -/
theorem partial_gain {a c : D} {i : I}
    (hi : i ∈ B a) (out : i ∉ B c) (width : (B a).card = (B c).card)
    (hb : 0 < b) (hb' : b < 1 / 2) (h : I → Bool) :
    mean b univ h (Z B 2 (chooseFirst i a c)) < mean b univ h (Z B 2 (fun _ => [c, a])) ∧
    mean b univ h (Z B 2 (fun _ => [c, a])) = mean b univ h (Z B 2 (fun _ => [a, c])) := by
  constructor
  · let f (r : ↥({i} : Finset I) → Bool) := Z B 2
      (fun _ => if r ⟨i, mem_singleton_self _⟩ then [a, c] else [c, a])
    change mean b univ h (fun x => f (view {i} x) x) < _
    rw [reveal b univ {i} h f, ← resample b univ {i} h (Z B 2 (fun _ => [c, a]))]
    apply sum_lt_sum
    · intro x _
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg hb.le (by linarith) _ _ _)
      change mean b (univ \ {i}) x (Z B 2 (fun _ => if x i then [a, c] else [c, a])) ≤ _
      cases hx : x i
      · exact le_rfl
      · simp only [if_true, mean_two]
        exact add_le_add_left (one_seen hi out hb' x hx).le 1
    · refine ⟨fun _ => true, mem_univ _, mul_lt_mul_of_pos_left ?_ ?_⟩
      · exact (show mean b (univ \ {i}) (fun _ => true) (Z B 2 (fun _ => [a, c])) <
          mean b (univ \ {i}) (fun _ => true) (Z B 2 (fun _ => [c, a])) by
          rw [mean_two, mean_two]
          exact add_lt_add_left (one_seen hi out hb' _ rfl) 1)
      · exact prod_pos fun j _ => by simpa [coord] using hb
  · rw [mean_two, mean_two]
    have ha := parity_formula b univ (B a) h
    have hc := parity_formula b univ (B c) h
    have empty (s : Finset I) : s \ univ = ∅ := by ext; simp
    simp [width, ones, empty] at ha hc
    linarith

/-! ## Kernel dependency checks -/

#print axioms cylinder
#print axioms reveal
#print axioms parity_formula
#print axioms parity_bias
#print axioms unresolved_bias
#print axioms joint_parities
#print axioms Strategy.stop
#print axioms Strategy.prefix
#print axioms adaptive_bounds
#print axioms equation_four
#print axioms fair_exact
#print axioms policy_gap
#print axioms ProbeTree.history
#print axioms ProbeTree.condition
#print axioms hits_iff
#print axioms hits_unique
#print axioms ProbeTree.valid
#print axioms ProbeTree.equation_four
#print axioms chooseFirst_valid
#print axioms partial_gain

end GroupParity
