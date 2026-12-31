import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The all-heads endpoint of a finite Bernstein table

Lengths and counts run from 0 through m. A length measure for one answer
has total mass q m, so its first moment already includes the probability
of that answer. All costs and inequalities below are exact over ℝ.
-/

open Finset
noncomputable section
namespace CoinEnds

/-- Equation (40), used for k ≤ m and n ≤ m. -/
def alpha (m k n : ℕ) : ℝ := (k.choose n : ℝ) / m.choose n

variable {m k n i j : ℕ}

/-- Change from choosing heads in the prefix to placing all tails outside it. -/
theorem alpha_tails (hk : k ≤ m) (hn : n ≤ m) :
    alpha m k n = ((m - n).choose (m - k) : ℝ) / m.choose k := by
  have h : k.choose n * m.choose k = (m - n).choose (m - k) * m.choose n := by
    by_cases hnk : n ≤ k
    · rw [Nat.mul_comm, Nat.choose_mul hk hnk,
          ← Nat.choose_symm (show k - n ≤ m - n by omega),
          show m - n - (k - n) = m - k by omega, Nat.mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < n),
          Nat.choose_eq_zero_of_lt (by omega : m - n < m - k), zero_mul, zero_mul]
  unfold alpha
  apply (div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'
    (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne').mpr
  exact_mod_cast h

theorem alpha_self (hn : n ≤ m) : alpha m m n = 1 :=
  div_self (Nat.cast_pos.mpr (Nat.choose_pos hn)).ne'

theorem alpha_last (hk : k < m) : alpha m k m = 0 := by
  simp [alpha, Nat.choose_eq_zero_of_lt hk]

theorem alpha_nonneg (m k n : ℕ) : 0 ≤ alpha m k n :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Pascal's identity counts exactly the placements with a tail at position n+1.
This formula also applies after the last possible all-heads prefix. -/
theorem alpha_drop (hk : k < m) (hn : n < m) :
    alpha m k n - alpha m k (n+1) =
      ((m - (n+1)).choose (m-k-1) : ℝ) / m.choose k := by
  rw [alpha_tails hk.le hn.le, alpha_tails hk.le hn, ← sub_div]
  have h : (m - n).choose (m - k) =
      (m - (n+1)).choose (m-k-1) + (m - (n+1)).choose (m-k) := by
    have hp := Nat.choose_succ_succ' (m - (n+1)) (m-k-1)
    rwa [show m - (n+1) + 1 = m - n by omega,
         show m-k-1+1 = m-k by omega] at hp
  rw [h, Nat.cast_add, add_sub_cancel_right]

/-- Monotonicity of the *actual* forward differences on the natural grid. -/
theorem alpha_diff_mono (hk : k ≤ m) (hij : i ≤ j) (hj : j < m) :
    alpha m k (i+1) - alpha m k i ≤ alpha m k (j+1) - alpha m k j := by
  rcases hk.eq_or_lt with rfl | hk
  · rw [alpha_self (by omega), alpha_self (by omega), alpha_self hj, alpha_self hj.le]
  have h : alpha m k j - alpha m k (j+1) ≤ alpha m k i - alpha m k (i+1) := by
    rw [alpha_drop hk hj, alpha_drop hk (by omega)]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))) (Nat.cast_nonneg _)
  linarith only [h]

/-! ## Supporting lines on the integer grid

At the right endpoint take a horizontal line. This is a lower support
for decreasing convex data, and allows m = 0 without a fictitious length.
-/

def dropAt (m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ := f i - f (min (i+1) m)

def DecreasingConvex (m : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ m → dropAt m f j ≤ dropAt m f i

theorem dropAt_last (m : ℕ) (f : ℕ → ℝ) : dropAt m f m = 0 := by
  simp [dropAt]

theorem dropAt_step {f : ℕ → ℝ} (hi : i < m) :
    dropAt m f i = f i - f (i+1) := by
  rw [dropAt, min_eq_left (show i+1 ≤ m from hi)]

theorem alpha_convex (hk : k ≤ m) : DecreasingConvex m (alpha m k) := by
  intro i j hij hj
  rcases hj.eq_or_lt with rfl | hj
  · rw [dropAt_last]
    rcases hij.eq_or_lt with rfl | hi
    · rw [dropAt_last]
    rw [dropAt_step hi]
    rcases hk.eq_or_lt with rfl | hk
    · rw [alpha_self hi.le, alpha_self hi, sub_self]
    rw [alpha_drop hk hi]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [dropAt_step hj, dropAt_step (hij.trans_lt hj)]
  linarith only [alpha_diff_mono hk hij hj]

def line (m : ℕ) (f : ℕ → ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  f i + ((i : ℝ) - s) * dropAt m f i

def interp (m : ℕ) (f : ℕ → ℝ) (s : ℝ) : ℝ := line m f ⌊s⌋₊ s

variable {f : ℕ → ℝ} {s : ℝ}

theorem line_step (m : ℕ) (f : ℕ → ℝ) (i n : ℕ) :
    line m f i ((n+1 : ℕ) : ℝ) = line m f i n - dropAt m f i := by
  unfold line
  rw [Nat.cast_add, Nat.cast_one]
  ring

theorem line_le_grid (hf : DecreasingConvex m f) (hi : i ≤ m) (hn : n ≤ m) :
    line m f i n ≤ f n := by
  rcases le_total i n with h | h
  · induction n, h using Nat.le_induction with
    | base => simp [line]
    | succ n h ih =>
      have hd := hf h (Nat.le_of_succ_le hn)
      rw [dropAt_step hn] at hd
      rw [line_step]
      linarith only [hd, ih (Nat.le_of_succ_le hn)]
  · clear hn
    induction h using Nat.decreasingInduction with
    | self => simp [line]
    | of_succ n h ih =>
      have hd := hf h.le hi
      rw [dropAt_step (h.trans_le hi)] at hd
      rw [line_step] at ih
      linarith only [hd, ih]

theorem floor_le_deadline (hs : s ≤ m) : ⌊s⌋₊ ≤ m := by
  simpa using Nat.floor_mono hs

theorem interp_nat (m : ℕ) (f : ℕ → ℝ) (n : ℕ) : interp m f n = f n := by
  simp [interp, line]

theorem interp_weights (m : ℕ) (f : ℕ → ℝ) (s : ℝ) :
    interp m f s =
      (1 - (s - ⌊s⌋₊)) * f ⌊s⌋₊ + (s - ⌊s⌋₊) * f (min (⌊s⌋₊+1) m) := by
  unfold interp line dropAt
  ring


/-! ## Finite length measures and the two adjacent lengths -/

abbrev Weights := ℕ → ℝ

def Nonnegative (m : ℕ) (w : Weights) : Prop := ∀ n ≤ m, 0 ≤ w n

def mass (m : ℕ) (w : Weights) : ℝ := ∑ n ∈ range (m+1), w n

def value (m : ℕ) (w : Weights) (f : ℕ → ℝ) : ℝ :=
  ∑ n ∈ range (m+1), w n * f n

def moment (m : ℕ) (w : Weights) : ℝ := value m w (fun n => n)

def mean (m : ℕ) (w : Weights) : ℝ := moment m w / mass m w

def Adjacent (m : ℕ) (w : Weights) : Prop :=
  ∃ i ≤ m, ∀ n, w n ≠ 0 → n ≤ m ∧ (n = i ∨ n = i+1)

variable {w : Weights} {p : ℝ}

theorem mass_nonneg (hw : Nonnegative m w) : 0 ≤ mass m w :=
  sum_nonneg fun n hn => hw n (mem_range_succ_iff.mp hn)

theorem value_mono {g : ℕ → ℝ} (hw : Nonnegative m w) (hfg : ∀ n ≤ m, f n ≤ g n) :
    value m w f ≤ value m w g := by
  apply sum_le_sum
  intro n hn
  have h := mem_range_succ_iff.mp hn
  exact mul_le_mul_of_nonneg_left (hfg n h) (hw n h)

theorem moment_bounds (hw : Nonnegative m w) :
    0 ≤ moment m w ∧ moment m w ≤ mass m w * m := by
  constructor
  · exact sum_nonneg fun n hn =>
      mul_nonneg (hw n (mem_range_succ_iff.mp hn)) (Nat.cast_nonneg _)
  · unfold mass
    rw [sum_mul]
    exact value_mono (g := fun _ => m) hw fun n hn => Nat.cast_le.mpr hn

theorem mean_bounds (hw : Nonnegative m w) : 0 ≤ mean m w ∧ mean m w ≤ m := by
  obtain ⟨hl, hu⟩ := moment_bounds hw
  have hp := mass_nonneg hw
  refine ⟨div_nonneg hl hp, ?_⟩
  unfold mean
  rcases hp.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact Nat.cast_nonneg _
  · rw [div_le_iff h, mul_comm]
    exact hu

/-- Includes zero total mass, where the first moment vanishes as well. -/
theorem mass_mul_mean (hw : Nonnegative m w) :
    mass m w * mean m w = moment m w := by
  unfold mean
  rcases (mass_nonneg hw).eq_or_lt with h | h
  · obtain ⟨hl, hu⟩ := moment_bounds hw
    rw [← h, zero_mul] at hu ⊢
    exact hl.antisymm hu
  · exact mul_div_cancel₀ _ h.ne'

/-- A direct construction. At s = m the two indices coincide. -/
def twoPoint (m : ℕ) (p s : ℝ) (n : ℕ) : ℝ :=
  (if n = ⌊s⌋₊ then p * (1 - (s - ⌊s⌋₊)) else 0) +
  (if n = min (⌊s⌋₊+1) m then p * (s - ⌊s⌋₊) else 0)

theorem twoPoint_nonneg (m : ℕ) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    Nonnegative m (twoPoint m p s) := by
  intro n _
  have hl := sub_nonneg.mpr (Nat.floor_le hs)
  have hu : 0 ≤ 1 - (s - ⌊s⌋₊) := by linarith only [Nat.lt_floor_add_one s]
  unfold twoPoint
  apply add_nonneg
  · split
    · exact mul_nonneg hp hu
    · exact le_rfl
  · split
    · exact mul_nonneg hp hl
    · exact le_rfl

theorem twoPoint_adjacent (p : ℝ) (hs : s ≤ m) : Adjacent m (twoPoint m p s) := by
  have hi := floor_le_deadline hs
  refine ⟨⌊s⌋₊, hi, ?_⟩
  intro n hn
  by_cases h : n = ⌊s⌋₊
  · exact ⟨h ▸ hi, Or.inl h⟩
  by_cases h' : n = min (⌊s⌋₊+1) m
  · omega
  · simp [twoPoint, h, h'] at hn

theorem twoPoint_integer (m n : ℕ) (p : ℝ) :
    twoPoint m p n = fun j => if j = n then p else 0 := by
  funext j
  simp [twoPoint]

theorem twoPoint_zero (m : ℕ) (s : ℝ) : twoPoint m 0 s = fun _ => 0 := by
  funext j
  simp [twoPoint]

theorem value_twoPoint (f : ℕ → ℝ) (p : ℝ) (hs : s ≤ m) :
    value m (twoPoint m p s) f = p * interp m f s := by
  have hi : ⌊s⌋₊ ∈ range (m+1) := mem_range_succ_iff.mpr (floor_le_deadline hs)
  have hj : min (⌊s⌋₊+1) m ∈ range (m+1) := mem_range_succ_iff.mpr (min_le_right _ _)
  rw [interp_weights]
  simp only [value, twoPoint, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    if_pos hi, if_pos hj]
  ring

theorem mass_twoPoint (p : ℝ) (hs : s ≤ m) : mass m (twoPoint m p s) = p := by
  simpa [value, mass, interp, line, dropAt] using value_twoPoint (fun _ => 1) p hs

theorem moment_twoPoint (p : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ m) : moment m (twoPoint m p s) = p * s := by
  rw [moment, value_twoPoint _ _ hs]
  congr 1
  rcases (floor_le_deadline hs).eq_or_lt with h | h
  · have hsm : s = m := hs.antisymm (by
      simpa [h] using Nat.floor_le hs0)
    rw [hsm, interp_nat]
  · rw [interp, line, dropAt_step h, Nat.cast_add, Nat.cast_one]
    ring


/-! ## A sharp finite Jensen inequality and simultaneous compression -/

theorem support_bound (hf : DecreasingConvex m f) (hi : i ≤ m)
    (hw : Nonnegative m w) (he : mass m w * s = moment m w) :
    mass m w * line m f i s ≤ value m w f := by
  calc
    mass m w * line m f i s = value m w (fun n => line m f i n) := by
      simp only [value, line, mul_add, ← mul_assoc, mul_sub, sum_add_distrib,
        ← sum_mul, sum_sub_distrib]
      simp only [mass, moment, value] at he
      unfold mass
      rw [he]
    _ ≤ value m w f := value_mono hw (fun _ hn => line_le_grid hf hi hn)

theorem line_le_interp (hf : DecreasingConvex m f) (hi : i ≤ m)
    (hl : 0 ≤ s) (hu : s ≤ m) : line m f i s ≤ interp m f s := by
  have he : mass m (twoPoint m 1 s) * s = moment m (twoPoint m 1 s) := by
    rw [mass_twoPoint _ hu, moment_twoPoint _ hl hu]
  have h := support_bound hf hi (twoPoint_nonneg m zero_le_one hl) he
  rwa [mass_twoPoint _ hu, value_twoPoint _ _ hu, one_mul, one_mul] at h

theorem finite_jensen (hf : DecreasingConvex m f) (hw : Nonnegative m w) :
    mass m w * interp m f (mean m w) ≤ value m w f :=
  support_bound hf (floor_le_deadline (mean_bounds hw).2) hw (mass_mul_mean hw)

/-- The same new measure works simultaneously for every row k, without
requiring any prescribed capacities or positive total mass. -/
theorem compress (hw : Nonnegative m w) :
    ∃ v : Weights, Nonnegative m v ∧ Adjacent m v ∧ mass m v = mass m w ∧
      moment m v = moment m w ∧ mean m v = mean m w ∧
      ∀ k ≤ m, value m v (alpha m k) ≤ value m w (alpha m k) := by
  obtain ⟨hl, hu⟩ := mean_bounds hw
  let v := twoPoint m (mass m w) (mean m w)
  have hm : mass m v = mass m w := mass_twoPoint _ hu
  have ht : moment m v = moment m w :=
    (moment_twoPoint _ hl hu).trans (mass_mul_mean hw)
  refine ⟨v, twoPoint_nonneg _ (mass_nonneg hw) hl, twoPoint_adjacent _ hu,
    hm, ht, by unfold mean; rw [hm, ht], ?_⟩
  intro k hk
  exact (value_twoPoint _ _ hu).le.trans (finite_jensen (alpha_convex hk) hw)

/-- One column of the table. q k is the probability of this answer in row k. -/
def Feasible (m : ℕ) (q : ℕ → ℝ) (w : Weights) : Prop :=
  Nonnegative m w ∧ mass m w = q m ∧ ∀ k ≤ m, value m w (alpha m k) ≤ q k

variable {q : ℕ → ℝ}

theorem compress_feasible (hw : Feasible m q w) :
    ∃ v : Weights, Feasible m q v ∧ Adjacent m v ∧
      mass m v = mass m w ∧ moment m v = moment m w ∧ mean m v = mean m w ∧
      ∀ k ≤ m, value m v (alpha m k) ≤ value m w (alpha m k) := by
  obtain ⟨v, hv, ha, hm, ht, hs, hd⟩ := compress hw.1
  exact ⟨v, ⟨hv, hm.trans hw.2.1, fun k hk => (hd k hk).trans (hw.2.2 k hk)⟩,
    ha, hm, ht, hs, hd⟩

/-! ## The least feasible location for a single answer

Every supporting line contributes a scalar lower bound. The right
endpoint is feasible, so a horizontal line cannot be an obstruction.
The finite maximum also handles a zero column mass.
-/


/-- The set minimized over in the definition of r_y. -/
def Allowed (m : ℕ) (q : ℕ → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ m ∧ ∀ k ≤ m, q m * interp m (alpha m k) s ≤ q k

theorem allowed_last (hq : Nonnegative m q) : Allowed m q m := by
  refine ⟨Nat.cast_nonneg _, le_rfl, ?_⟩
  intro k hk
  rw [interp_nat]
  rcases hk.eq_or_lt with rfl | hk
  · rw [alpha_self le_rfl, mul_one]
  · rw [alpha_last hk, mul_zero]
    exact hq k hk.le

theorem feasible_mean (hw : Feasible m q w) : Allowed m q (mean m w) := by
  obtain ⟨hl, hu⟩ := mean_bounds hw.1
  refine ⟨hl, hu, ?_⟩
  intro k hk
  rw [← hw.2.1]
  exact (finite_jensen (alpha_convex hk) hw.1).trans (hw.2.2 k hk)

theorem feasible_twoPoint (hp : 0 ≤ q m) (hs : Allowed m q s) :
    Feasible m q (twoPoint m (q m) s) := by
  refine ⟨twoPoint_nonneg m hp hs.1, mass_twoPoint _ hs.2.1, ?_⟩
  intro k hk
  rw [value_twoPoint _ _ hs.2.1]
  exact hs.2.2 k hk

/-- The signed excess at s = 0, divided by the rate of decrease.
For rate zero, division returns zero. The next lemma justifies that case. -/
def cut (m : ℕ) (q : ℕ → ℝ) (k i : ℕ) : ℝ :=
  (q m * line m (alpha m k) i 0 - q k) / (q m * dropAt m (alpha m k) i)

theorem cut_le_iff (hq : Nonnegative m q) (hk : k ≤ m) (hi : i ≤ m) (hs : 0 ≤ s) :
    cut m q k i ≤ s ↔ q m * line m (alpha m k) i s ≤ q k := by
  have hd : 0 ≤ dropAt m (alpha m k) i := by
    rw [← dropAt_last m (alpha m k)]
    exact alpha_convex hk hi le_rfl
  have H (x : ℝ) : q m * line m (alpha m k) i x =
      q m * line m (alpha m k) i 0 - x * (q m * dropAt m (alpha m k) i) := by
    unfold line
    ring
  unfold cut
  rw [H s]
  rcases (mul_nonneg (hq m le_rfl) hd).eq_or_lt with hz | hp
  · have hend := (allowed_last hq).2.2 k hk
    rw [interp_nat] at hend
    have he := (mul_le_mul_of_nonneg_left (line_le_grid (alpha_convex hk) hi le_rfl)
        (hq m le_rfl)).trans hend
    rw [H m, ← hz, mul_zero, sub_zero] at he
    rw [← hz, div_zero, mul_zero, sub_zero]
    exact iff_of_true hs he
  · rw [div_le_iff hp]
    constructor <;> intro h <;> linarith only [h]

def gridMax (m : ℕ) (g : ℕ → ℝ) : ℝ :=
  (range (m+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero m)) g

theorem gridMax_le_iff {g : ℕ → ℝ} :
    gridMax m g ≤ s ↔ ∀ i ≤ m, g i ≤ s := by
  simp only [gridMax, sup'_le_iff, mem_range_succ_iff]

/-- An explicit finite formula for r_y, including the zero-mass convention. -/
def radius (m : ℕ) (q : ℕ → ℝ) : ℝ :=
  max 0 (gridMax m fun k => gridMax m (cut m q k))

theorem allowed_iff (hq : Nonnegative m q) :
    Allowed m q s ↔ radius m q ≤ s ∧ s ≤ m := by
  simp only [radius, max_le_iff, gridMax_le_iff]
  constructor
  · rintro ⟨hl, hu, hqk⟩
    refine ⟨⟨hl, ?_⟩, hu⟩
    intro k hk i hi
    apply (cut_le_iff hq hk hi hl).mpr
    exact (mul_le_mul_of_nonneg_left (line_le_interp (alpha_convex hk) hi hl hu)
      (hq m le_rfl)).trans (hqk k hk)
  · rintro ⟨⟨hl, hb⟩, hu⟩
    refine ⟨hl, hu, ?_⟩
    intro k hk
    have hi := floor_le_deadline hu
    exact (cut_le_iff hq hk hi hl).mp (hb k hk _ hi)

theorem radius_isLeast (hq : Nonnegative m q) :
    IsLeast {s | Allowed m q s} (radius m q) := by
  have hr := ((allowed_iff hq).mp (allowed_last hq)).1
  exact ⟨(allowed_iff hq).mpr ⟨le_rfl, hr⟩, fun _ hs => ((allowed_iff hq).mp hs).1⟩

theorem radius_zero (hq : Nonnegative m q) (hz : q m = 0) : radius m q = 0 := by
  have h : Allowed m q 0 := by
    refine ⟨le_rfl, Nat.cast_nonneg _, ?_⟩
    intro k hk
    rw [hz, zero_mul]
    exact hq k hk
  exact ((radius_isLeast hq).2 h).antisymm (radius_isLeast hq).1.1

theorem column_bound (hq : Nonnegative m q) (hw : Feasible m q w) :
    q m * radius m q ≤ moment m w := by
  have hr : radius m q ≤ mean m w := (radius_isLeast hq).2 (feasible_mean hw)
  rw [← mass_mul_mean hw.1, hw.2.1]
  exact mul_le_mul_of_nonneg_left hr (hq m le_rfl)

def optimal (m : ℕ) (q : ℕ → ℝ) : Weights := twoPoint m (q m) (radius m q)

theorem column_optimal (hq : Nonnegative m q) :
    Feasible m q (optimal m q) ∧ Adjacent m (optimal m q) ∧
    moment m (optimal m q) = q m * radius m q := by
  have hr : Allowed m q (radius m q) := (radius_isLeast hq).1
  exact ⟨feasible_twoPoint (hq m le_rfl) hr, twoPoint_adjacent _ hr.2.1,
    moment_twoPoint _ hr.1 hr.2.1⟩

/-! ## Boundary checks independent of the finite maximum formula -/

/-- A zero row blocks every prefix that can still reach that row.
This uses the actual individual weights, including possible mass at n = k. -/
theorem zero_row (hw : Feasible m q w) (hk : k ≤ m) (hz : q k = 0) (hn : n ≤ k) :
    w n = 0 := by
  have hpos : 0 < alpha m k n :=
    div_pos (Nat.cast_pos.mpr (Nat.choose_pos hn))
      (Nat.cast_pos.mpr (Nat.choose_pos (hn.trans hk)))
  have hnn : ∀ i ∈ range (m+1), 0 ≤ w i * alpha m k i :=
    fun i hi => mul_nonneg (hw.1 i (mem_range_succ_iff.mp hi)) (alpha_nonneg _ _ _)
  have he : value m w (alpha m k) = 0 :=
    ((hw.2.2 k hk).trans_eq hz).antisymm (sum_nonneg hnn)
  have h := (sum_eq_zero_iff_of_nonneg hnn).mp he n (mem_range_succ_iff.mpr (hn.trans hk))
  exact (mul_eq_zero.mp h).resolve_right hpos.ne'

/-- At deadline one the cost of the column is exactly its positive
increase between the two rows. The proof also covers q 1 = 0. -/
theorem one_toss (hq : Nonnegative 1 q) : q 1 * radius 1 q = max 0 (q 1 - q 0) := by
  have h₀ := hq 0 (by decide)
  have h₁ := hq 1 le_rfl
  have row₀ (v : Weights) : value 1 v (alpha 1 0) = v 0 := by
    simp [value, sum_range_succ, alpha]
  have row₁ (v : Weights) : value 1 v (alpha 1 1) = mass 1 v := by
    simp [value, sum_range_succ, alpha, mass]
  have cost₁ (v : Weights) : moment 1 v = v 1 := by
    simp [moment, value, sum_range_succ]
  apply le_antisymm
  · let v : Weights := fun n => if n = 0 then min (q 0) (q 1) else max 0 (q 1 - q 0)
    have hm : mass 1 v = q 1 := by
      simp [mass, sum_range_succ, v]
      rcases le_total (q 0) (q 1) with h | h
      · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h), add_sub_cancel]
      · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), add_zero]
    have hv : Feasible 1 q v := by
      refine ⟨?_, hm, ?_⟩
      · intro n _
        dsimp only [v]
        split
        · exact le_min h₀ h₁
        · exact le_max_left _ _
      · intro k hk
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        · rw [row₀]
          exact min_le_left _ _
        · rw [row₁, hm]
    simpa [cost₁, v] using column_bound hq hv
  · obtain ⟨hv, _, hc⟩ := column_optimal hq
    have hm := hv.2.1
    have he := hv.2.2 0 (by decide)
    rw [row₀] at he
    simp only [mass, sum_range_succ, sum_range_zero, zero_add] at hm
    rw [← hc, cost₁]
    exact max_le (hv.1 1 le_rfl) (by linarith only [hm, he])

/-! ## Finite words and the necessity of the prefix inequalities

A word is the set of its zero-based tail positions. All words with k
heads form a row. A rule records the probability of stopping at n with
answer y on a complete word. Agreement up to n forces the same entry.
-/

abbrev Word := Finset ℕ

def row (m k : ℕ) : Finset Word := powersetCard (m-k) (range m)

theorem row_size (hk : k ≤ m) : (row m k).card = m.choose k := by
  rw [row, card_powersetCard, card_range, Nat.choose_symm hk]

theorem row_last (m : ℕ) : row m m = {∅} := by
  ext t
  simp [row, mem_powersetCard]

theorem prefix_count (hk : k ≤ m) (hn : n ≤ m) :
    (((row m k).filter fun t => Disjoint t (range n)).card : ℝ) =
      (m.choose k : ℝ) * alpha m k n := by
  have he : ((row m k).filter fun t => Disjoint t (range n)) =
      powersetCard (m-k) (range m \ range n) := by
    ext t
    simp only [row, mem_filter, mem_powersetCard, subset_sdiff]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  rw [he, card_powersetCard, card_sdiff (range_mono hn), card_range, card_range,
    alpha_tails hk hn, mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne']

/-- Only the portion of w that accepts an all-heads prefix on this word. -/
def early (w : Weights) (t : Word) (n : ℕ) : ℝ :=
  if Disjoint t (range n) then w n else 0

theorem early_empty (w : Weights) : early w ∅ = w := by
  funext n
  simp [early]

theorem early_nonneg (hw : Nonnegative m w) (t : Word) : Nonnegative m (early w t) := by
  intro n hn
  unfold early
  split
  · exact hw n hn
  · exact le_rfl

theorem early_row_sum (hk : k ≤ m) (w : Weights) :
    ∑ t ∈ row m k, mass m (early w t) = (m.choose k : ℝ) * value m w (alpha m k) := by
  unfold mass value
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  unfold early
  rw [← sum_filter, sum_const, nsmul_eq_mul, prefix_count hk (mem_range_succ_iff.mp hn)]
  ring

variable {Y : Type*} [Fintype Y]

abbrev Rule (Y : Type*) := Word → Y → Weights

/-- The paper indexes entries by k,y. Here q y k puts the column first. -/
structure Table (m : ℕ) (q : Y → ℕ → ℝ) : Prop where
  nonneg : ∀ y, Nonnegative m (q y)
  total : ∀ k ≤ m, ∑ y, q y k = 1

/-- Probability mass one per word, with no dependence on unrevealed tosses. -/
structure Stopping (m : ℕ) (P : Rule Y) : Prop where
  nonneg : ∀ k ≤ m, ∀ t ∈ row m k, ∀ y, Nonnegative m (P t y)
  total : ∀ k ≤ m, ∀ t ∈ row m k, ∑ y, mass m (P t y) = 1
  adapted : ∀ n ≤ m, ∀ t u : Word, t ⊆ range m → u ⊆ range m →
    (∀ a < n, a ∈ t ↔ a ∈ u) → ∀ y, P t y n = P u y n

/-- A stopping rule with prescribed conditional answer probabilities.
Each row equality is multiplied by its cardinality. -/
structure Realizes (m : ℕ) (q : Y → ℕ → ℝ) (P : Rule Y) extends Stopping m P : Prop where
  law : ∀ k ≤ m, ∀ y, ∑ t ∈ row m k, mass m (P t y) = (m.choose k : ℝ) * q y k

variable {Q : Y → ℕ → ℝ} {P : Rule Y} {W : Y → Weights}

/-- Necessity uses only nonanticipation, nonnegativity and the row law. -/
theorem path_feasible (h : Realizes m Q P) (y : Y) : Feasible m (Q y) (P ∅ y) := by
  have he : ∅ ∈ row m m := by simp [row_last]
  refine ⟨h.nonneg m le_rfl ∅ he y, ?_, ?_⟩
  · simpa [row_last, Nat.choose_self] using h.law m le_rfl y
  intro k hk
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.choose_pos hk) :
    (0 : ℝ) < m.choose k)
  rw [← early_row_sum hk, ← h.law k hk y]
  apply sum_le_sum
  intro t ht
  apply sum_le_sum
  intro n hn
  have hnm := mem_range_succ_iff.mp hn
  unfold early
  split
  next hd =>
    have ht' := (mem_powersetCard.mp ht).1
    apply le_of_eq
    apply h.adapted n hnm ∅ t (empty_subset _) ht' _ y
    intro a ha
    simp [show a ∉ t from fun hta => disjoint_left.mp hd hta (mem_range.mpr ha)]
  next => exact h.nonneg k hk t ht y n hnm


/-! ## Sufficiency by filling the unused part of each row

Draw (y,n) with masses W y n and accept y if the first n tosses are heads.
On failure read through m. The fresh answer distribution then depends on
the final count. When no slack is left we define that distribution to be
the original row and prove that no word reaches it with positive mass.
-/

def slack (m : ℕ) (Q : Y → ℕ → ℝ) (W : Y → Weights) (k : ℕ) (y : Y) : ℝ :=
  Q y k - value m (W y) (alpha m k)

def remaining (m : ℕ) (W : Y → Weights) (t : Word) : ℝ :=
  1 - ∑ y, mass m (early (W y) t)

def refill (m : ℕ) (Q : Y → ℕ → ℝ) (W : Y → Weights) (k : ℕ) (y : Y) : ℝ :=
  let r := ∑ z, slack m Q W k z
  if r = 0 then Q y k else slack m Q W k y / r

theorem slack_nonneg (hw : ∀ y, Feasible m (Q y) (W y)) (hk : k ≤ m) (y : Y) :
    0 ≤ slack m Q W k y := sub_nonneg.mpr ((hw y).2.2 k hk)

theorem remaining_nonneg (hq : Table m Q) (hw : ∀ y, Feasible m (Q y) (W y)) (t : Word) :
    0 ≤ remaining m W t := by
  unfold remaining
  rw [sub_nonneg, ← hq.total m le_rfl]
  apply sum_le_sum
  intro y _
  rw [← (hw y).2.1]
  apply sum_le_sum
  intro n hn
  unfold early
  split
  · exact le_rfl
  · exact (hw y).1 n (mem_range_succ_iff.mp hn)

theorem remaining_empty (hq : Table m Q) (hw : ∀ y, Feasible m (Q y) (W y)) :
    remaining m W ∅ = 0 := by
  simp only [remaining, early_empty, fun y => (hw y).2.1, hq.total m le_rfl, sub_self]

theorem remaining_sum (hq : Table m Q) (W : Y → Weights) (hk : k ≤ m) :
    ∑ t ∈ row m k, remaining m W t = (m.choose k : ℝ) * ∑ y, slack m Q W k y := by
  unfold remaining slack
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, row_size hk, mul_one,
      sum_comm, sum_sub_distrib, hq.total k hk, mul_sub, mul_one, mul_sum]
  simp_rw [early_row_sum hk]

theorem no_remaining (hq : Table m Q) (hw : ∀ y, Feasible m (Q y) (W y))
    (hk : k ≤ m) (hz : ∑ y, slack m Q W k y = 0) :
    ∀ t ∈ row m k, remaining m W t = 0 := by
  apply (sum_eq_zero_iff_of_nonneg (fun t _ => remaining_nonneg hq hw t)).mp
  rw [remaining_sum hq W hk, hz, mul_zero]

theorem refill_nonneg (hq : Table m Q) (hw : ∀ y, Feasible m (Q y) (W y))
    (hk : k ≤ m) (y : Y) : 0 ≤ refill m Q W k y := by
  unfold refill
  dsimp only
  split
  · exact hq.nonneg y k hk
  · exact div_nonneg (slack_nonneg hw hk y) (sum_nonneg fun z _ => slack_nonneg hw hk z)

theorem refill_total (hq : Table m Q) (W : Y → Weights) (hk : k ≤ m) :
    ∑ y, refill m Q W k y = 1 := by
  by_cases h : ∑ z, slack m Q W k z = 0
  · simpa only [refill, if_pos h] using hq.total k hk
  · simp only [refill, if_neg h, ← sum_div, div_self h]

theorem refill_exact (hw : ∀ y, Feasible m (Q y) (W y)) (hk : k ≤ m) (y : Y) :
    (∑ z, slack m Q W k z) * refill m Q W k y = slack m Q W k y := by
  unfold refill
  dsimp only
  split
  next hz =>
    have he := (sum_eq_zero_iff_of_nonneg (fun z _ => slack_nonneg hw hk z)).mp hz
    rw [hz, zero_mul, he y (mem_univ _)]
  next hn => exact mul_div_cancel₀ _ hn

def finish (m : ℕ) (Q : Y → ℕ → ℝ) (W : Y → Weights) : Rule Y :=
  fun t y n => early (W y) t n +
    if n = m then remaining m W t * refill m Q W (m - t.card) y else 0

theorem count_heads (hk : k ≤ m) {t : Word} (ht : t ∈ row m k) :
    m - t.card = k := by
  rw [(mem_powersetCard.mp ht).2]
  omega

theorem finish_mass (Q : Y → ℕ → ℝ) (W : Y → Weights) (hk : k ≤ m)
    {t : Word} (ht : t ∈ row m k) (y : Y) :
    mass m (finish m Q W t y) =
      mass m (early (W y) t) + remaining m W t * refill m Q W k y := by
  have hm : m ∈ range (m+1) := mem_range_succ_iff.mpr le_rfl
  simp only [mass, finish, sum_add_distrib, sum_ite_eq', if_pos hm, count_heads hk ht]

theorem finish_empty (hq : Table m Q) (hw : ∀ y, Feasible m (Q y) (W y)) :
    finish m Q W ∅ = W := by
  funext y n
  simp [finish, remaining_empty hq hw, early_empty]


theorem finish_realizes (hq : Table m Q) (hw : ∀ y, Feasible m (Q y) (W y)) :
    Realizes m Q (finish m Q W) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro k hk t ht y n hn
    unfold finish
    apply add_nonneg (early_nonneg (hw y).1 t n hn)
    rw [count_heads hk ht]
    split
    · exact mul_nonneg (remaining_nonneg hq hw t) (refill_nonneg hq hw hk y)
    · exact le_rfl
  · intro k hk t ht
    simp_rw [finish_mass Q W hk ht]
    rw [sum_add_distrib, ← mul_sum, refill_total hq W hk, mul_one, remaining]
    ring
  · intro n hn t u ht hu ha y
    rcases hn.eq_or_lt with rfl | hn
    · have he : t = u := by
        ext a
        by_cases h : a < n
        · exact ha a h
        · exact iff_of_false (fun hta => h (mem_range.mp (ht hta)))
            (fun hua => h (mem_range.mp (hu hua)))
      rw [he]
    · have hd : Disjoint t (range n) ↔ Disjoint u (range n) := by
        rw [disjoint_left, disjoint_left]
        exact ⟨fun d a hu' h => d ((ha a (mem_range.mp h)).mpr hu') h,
               fun d a ht' h => d ((ha a (mem_range.mp h)).mp ht') h⟩
      simp only [finish, if_neg hn.ne, early, hd]
  · intro k hk y
    calc
      ∑ t ∈ row m k, mass m (finish m Q W t y) =
          ∑ t ∈ row m k, (mass m (early (W y) t) + remaining m W t * refill m Q W k y) :=
        sum_congr rfl fun _ ht => finish_mass Q W hk ht y
      _ = (m.choose k : ℝ) * Q y k := by
        rw [sum_add_distrib, early_row_sum hk, ← sum_mul, remaining_sum hq W hk,
            mul_assoc, refill_exact hw hk, ← mul_add, slack, add_sub_cancel]

/-- Exactly the possible all-heads measures, for every answer simultaneously. -/
theorem path_iff (hq : Table m Q) :
    (∃ P : Rule Y, Realizes m Q P ∧ P ∅ = W) ↔ ∀ y, Feasible m (Q y) (W y) := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact path_feasible hP
  · intro hw
    exact ⟨finish m Q W, finish_realizes hq hw, finish_empty hq hw⟩

/-- Compress an entire rule without changing any answer's endpoint cost.
The new rule can change what happens on words containing tails. -/
theorem compress_rule (hq : Table m Q) (hP : Realizes m Q P) :
    ∃ R : Rule Y, Realizes m Q R ∧ ∀ y,
      Adjacent m (R ∅ y) ∧ mass m (R ∅ y) = mass m (P ∅ y) ∧
      moment m (R ∅ y) = moment m (P ∅ y) ∧ mean m (R ∅ y) = mean m (P ∅ y) ∧
      ∀ k ≤ m, value m (R ∅ y) (alpha m k) ≤ value m (P ∅ y) (alpha m k) := by
  choose V hv using fun y => compress_feasible (path_feasible hP y)
  obtain ⟨R, hR, he⟩ := (path_iff (W := V) hq).mpr (fun y => (hv y).1)
  exact ⟨R, hR, by rw [he]; exact fun y => (hv y).2⟩

/-- The first moment at t = 1, the word with no tails. -/
def cost (m : ℕ) (P : Rule Y) : ℝ := ∑ y, moment m (P ∅ y)

def price (m : ℕ) (Q : Y → ℕ → ℝ) : ℝ := ∑ y, Q y m * radius m (Q y)

theorem cost_bound (hq : Table m Q) (hP : Realizes m Q P) :
    price m Q ≤ cost m P :=
  sum_le_sum fun y _ => column_bound (hq.nonneg y) (path_feasible hP y)

/-- A single explicit rule attaining all the column minima simultaneously. -/
theorem attain (hq : Table m Q) :
    ∃ P : Rule Y, Realizes m Q P ∧ cost m P = price m Q ∧
      ∀ y, P ∅ y = optimal m (Q y) ∧ Adjacent m (P ∅ y) := by
  let V := fun y => optimal m (Q y)
  have hv : ∀ y, Feasible m (Q y) (V y) := fun y => (column_optimal (hq.nonneg y)).1
  refine ⟨finish m Q V, finish_realizes hq hv, ?_, ?_⟩
  · unfold cost
    rw [finish_empty hq hv]
    exact sum_congr rfl fun y _ => (column_optimal (hq.nonneg y)).2.2
  · rw [finish_empty hq hv]
    exact fun y => ⟨rfl, (column_optimal (hq.nonneg y)).2.1⟩

/-- Proposition 5 for rules specified by the conditional count table. -/
theorem endpoint_minimum (hq : Table m Q) :
    IsLeast {c : ℝ | ∃ P : Rule Y, Realizes m Q P ∧ cost m P = c} (price m Q) := by
  obtain ⟨P, hP, he, _⟩ := attain hq
  refine ⟨⟨P, hP, he⟩, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact cost_bound hq hR


/-! ## From the all-bias output law to the count table -/

/-- Eliminate a monomial by subtracting 2^a times the identity at x
from the identity at 2x. No polynomial or continuity library is needed. -/
theorem powers_unique (S : Finset ℕ) (d : ℕ → ℝ)
    (h : ∀ x : ℝ, 0 ≤ x → ∑ k ∈ S, d k * x^k = 0) :
    ∀ k ∈ S, d k = 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty => simp
  | @insert a S ha ih =>
    let g (k : ℕ) := ((2 : ℝ)^k - 2^a) * d k
    have hg (x : ℝ) (hx : 0 ≤ x) : ∑ k ∈ S, g k * x^k = 0 := by
      have h₂ := h (2*x) (mul_nonneg zero_le_two hx)
      have h₁ := h x hx
      rw [sum_insert ha, mul_pow] at h₂
      rw [sum_insert ha] at h₁
      calc
        ∑ k ∈ S, g k * x^k = (∑ k ∈ S, d k * (2*x)^k) - 2^a * ∑ k ∈ S, d k * x^k := by
          rw [mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_pow]
          dsimp only [g]
          ring
        _ = 0 := by linarith only [h₂, congrArg (fun z : ℝ => 2^a * z) h₁]
    have hd (k : ℕ) (hk : k ∈ S) : d k = 0 := by
      have ne : (2 : ℝ)^k ≠ 2^a :=
        (pow_right_strictMono (show (1 : ℝ) < 2 from one_lt_two)).injective.ne
          (show k ≠ a from fun he => ha (he ▸ hk))
      exact (mul_eq_zero.mp (ih g hg k hk)).resolve_left (sub_ne_zero.mpr ne)
    intro k hk
    rcases mem_insert.mp hk with rfl | hmem
    · have h₁ := h 1 zero_le_one
      rw [sum_insert ha, sum_eq_zero (fun i hi => by rw [hd i hi, zero_mul]),
          add_zero, one_pow, mul_one] at h₁
      exact h₁
    · exact hd k hmem

/-- Binomial multiplicities, when needed, are included in a k. -/
def mixture (m : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), a k * (t^k * (1-t)^(m-k))

theorem mixture_unique {a b : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → mixture m a t = mixture m b t) :
    ∀ k ≤ m, a k = b k := by
  have hz (x : ℝ) (hx : 0 ≤ x) : ∑ k ∈ range (m+1), (a k - b k) * x^k = 0 := by
    have hp : 0 < 1 + x := add_pos_of_pos_of_nonneg zero_lt_one hx
    have he := h (x/(1+x)) (div_nonneg hx hp.le) ((div_le_iff hp).mpr (by linarith))
    apply (div_eq_zero_iff.mp _).resolve_right (pow_ne_zero m hp.ne')
    rw [sum_div, ← sub_eq_zero.mpr he]
    unfold mixture
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← sub_mul, one_sub_div hp.ne', add_sub_cancel_right, div_pow, div_pow,
        ← mul_div_mul_comm, one_pow, mul_one, ← pow_add,
        Nat.add_sub_of_le (mem_range_succ_iff.mp hk), ← mul_div_assoc]
  intro k hk
  exact sub_eq_zero.mp
    (powers_unique _ (fun i => a i - b i) hz k (mem_range_succ_iff.mpr hk))

/-- Direct sum over all 2^m padded words, before grouping by count. -/
def output (m : ℕ) (P : Rule Y) (y : Y) (t : ℝ) : ℝ :=
  ∑ u ∈ (range m).powerset, mass m (P u y) * (t^(m-u.card) * (1-t)^u.card)

/-- Expectation over padded words, answers and stopping lengths. -/
def expectedTime (m : ℕ) (P : Rule Y) (t : ℝ) : ℝ :=
  ∑ u ∈ (range m).powerset, (∑ y, moment m (P u y)) * (t^(m-u.card) * (1-t)^u.card)

theorem expectedTime_one (m : ℕ) (P : Rule Y) : expectedTime m P 1 = cost m P := by
  rw [expectedTime, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
  · simp [cost]
  · intro u _ hu
    have hc : u.card ≠ 0 := by simpa using hu
    simp [zero_pow hc]

theorem row_fiber (hk : k ≤ m) :
    ((range m).powerset.filter fun u => m - u.card = k) = row m k := by
  ext u
  simp only [row, mem_filter, mem_powerset, mem_powersetCard]
  constructor
  · rintro ⟨hu, he⟩
    have hc : u.card ≤ m := by simpa using card_le_card hu
    exact ⟨hu, by omega⟩
  · rintro ⟨hu, he⟩
    exact ⟨hu, by omega⟩

theorem output_grouped (m : ℕ) (P : Rule Y) (y : Y) (t : ℝ) :
    output m P y t = mixture m (fun k => ∑ u ∈ row m k, mass m (P u y)) t := by
  have hg : ∀ u ∈ (range m).powerset, m - u.card ∈ range (m+1) :=
    fun _ _ => mem_range_succ_iff.mpr (Nat.sub_le _ _)
  unfold output mixture
  rw [← sum_fiberwise_of_maps_to (g := fun u => m - u.card) hg]
  apply sum_congr rfl
  intro k hk
  have hkm := mem_range_succ_iff.mp hk
  rw [row_fiber hkm, sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [count_heads hkm hu, (mem_powersetCard.mp hu).2]


/-- Correct for the specified output polynomial at every Bernoulli bias.
The same rule P is used at every t. No conditional law is assumed. -/
def Correct (m : ℕ) (Q : Y → ℕ → ℝ) (P : Rule Y) : Prop :=
  Stopping m P ∧ ∀ y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    output m P y t = mixture m (fun k => (m.choose k : ℝ) * Q y k) t

theorem correct_iff : Correct m Q P ↔ Realizes m Q P := by
  constructor
  · rintro ⟨hP, hlaw⟩
    refine ⟨hP, ?_⟩
    intro k hk y
    have h := hlaw y
    simp_rw [output_grouped] at h
    exact mixture_unique h k hk
  · intro h
    refine ⟨h.toStopping, ?_⟩
    intro y t _ _
    rw [output_grouped]
    apply sum_congr rfl
    intro k hk
    exact congrArg (fun z : ℝ => z * (t^k * (1-t)^(m-k)))
      (h.law k (mem_range_succ_iff.mp hk) y)

/-- Proposition 5 with the all-bias specification, including attainment. -/
theorem proposition_five (hq : Table m Q) :
    IsLeast {c : ℝ | ∃ P : Rule Y, Correct m Q P ∧ expectedTime m P 1 = c} (price m Q) ∧
    ∃ R : Rule Y, Correct m Q R ∧ expectedTime m R 1 = price m Q ∧
      ∀ y, R ∅ y = optimal m (Q y) ∧ Adjacent m (R ∅ y) := by
  simp only [correct_iff, expectedTime_one]
  exact ⟨endpoint_minimum hq, attain hq⟩


/-! ## Kernel dependency checks -/

#print axioms alpha_diff_mono
#print axioms alpha_convex
#print axioms finite_jensen
#print axioms compress
#print axioms compress_feasible
#print axioms allowed_iff
#print axioms radius_isLeast
#print axioms column_bound
#print axioms column_optimal
#print axioms zero_row
#print axioms one_toss
#print axioms prefix_count
#print axioms path_iff
#print axioms no_remaining
#print axioms compress_rule
#print axioms attain
#print axioms endpoint_minimum
#print axioms mixture_unique
#print axioms expectedTime_one
#print axioms correct_iff
#print axioms proposition_five

end CoinEnds
end
