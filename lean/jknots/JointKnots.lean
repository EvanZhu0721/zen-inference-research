import JointDefs
import Mathlib.Data.Real.Sqrt

/-!
# The five rays for the joint discount

We evaluate both inequalities of (8) at all ordered triples. The two
endpoints are taken *after* replacing 12r and 12ru by their affine forms.
Only the finite check takes place over the integers. In particular the
scaled numerator can be negative.
-/

namespace JointCost
namespace KnotCertificate

abbrev Point := ℤ × ℤ

noncomputable def embed (x : Point) : Pair := (x.1, x.2)

def overlap (x : Point) : ℤ := min x.1 x.2

def excess (x : Point) : ℤ := min (max (x.1 - x.2) 0) x.2

def weight (x y z : Point) : ℤ :=
  x.2 * y.1 * z.1 + x.1 * y.2 * z.1 + x.1 * y.1 * z.2

def charge (t : ℤ) (x y z : Point) : ℤ :=
  let c := y.2 * z.1 + y.1 * z.2
  let d := y.1 * z.1
  (c+d) * overlap x + t * (max (c-2*d) 0 * excess x + max (d-2*c) 0 * excess x.swap)

/-- Twelve times the signed numerator, with the quarter cleared. -/
def scaled (t : ℤ) (x y z : Point) : ℤ :=
  12 * (charge t x y z + charge t y z x + charge t z x y - (1+t) * x.1 * y.1 * z.1) +
    3*t * max (2*x.1 - x.2) 0 * max (2*y.1 - y.2) 0 * max (2*z.1 - z.2) 0

def check (t : ℤ) (x y z : Point) : Bool :=
  let w := (weight x y z, weight x.swap y.swap z.swap)
  let a := 32 - 3*t
  let b := 4 - 3*t
  decide (scaled t x y z ≤ a * overlap w + b * excess w ∧
    2 * scaled t x y z + scaled t x.swap y.swap z.swap ≤
      a * (3 * overlap w) + b * excess w.swap)

def five (f : Point → Bool) : Bool :=
  f (1,0) && f (2,1) && f (1,1) && f (1,2) && f (0,1)

def table : Bool :=
  five fun x => five fun y => five fun z => check 0 x y z && check 1 x y z

theorem table_true : table = true := by decide

theorem select {f : Point → Bool} (h : five f = true) {x : Pair} (hx : Knots x) :
    ∃ a : Point, embed a = x ∧ f a = true := by
  simp only [five, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1,0), by simp [embed], ha⟩
  · exact ⟨(2,1), by simp [embed], hb⟩
  · exact ⟨(1,1), by simp [embed], hc⟩
  · exact ⟨(1,2), by simp [embed], hd⟩
  · exact ⟨(0,1), by simp [embed], he⟩

theorem cast_charge (t : ℤ) (x y z : Point) :
    (charge t x y z : ℝ) =
      F t (C (embed y) (embed z)) (D (embed y) (embed z)) (embed x) := by
  simp [charge, overlap, excess, F, C, D, embed, m, e, Int.cast_min, Int.cast_max]

theorem cast_scaled (t : ℤ) (x y z : Point) :
    (scaled t x y z : ℝ) = 12 * N t (embed x) (embed y) (embed z) := by
  simp [scaled, cast_charge, N, B, V, Int.cast_max, embed]
  ring

/-- A real endpoint uses independent coefficients for overlap and excess. -/
def Endpoint (t : ℝ) (x y z : Pair) : Prop :=
  12 * N t x y z ≤ (32-3*t) * m (parent x y z) + (4-3*t) * e (parent x y z) ∧
  2 * (12 * N t x y z) + 12 * N t x.swap y.swap z.swap ≤
    (32-3*t) * (3 * m (parent x y z)) + (4-3*t) * e (parent x y z).swap

theorem sound {t : ℤ} {x y z : Point} (h : check t x y z = true) :
    Endpoint t (embed x) (embed y) (embed z) := by
  unfold check at h
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  have a := (Int.cast_le (R := ℝ)).mpr h₁
  have b := (Int.cast_le (R := ℝ)).mpr h₂
  unfold Endpoint
  simp [cast_scaled, overlap, excess, weight, embed, parent, P, m, e,
    Int.cast_min, Int.cast_max] at a b ⊢
  exact ⟨a, b⟩

theorem endpoints {x y z : Pair} (hx : Knots x) (hy : Knots y) (hz : Knots z) :
    Endpoint 0 x y z ∧ Endpoint 1 x y z := by
  have h := table_true
  unfold table at h
  obtain ⟨i,rfl,hi⟩ := select h hx
  obtain ⟨j,rfl,hj⟩ := select hi hy
  obtain ⟨k,rfl,hk⟩ := select hj hz
  simp only [Bool.and_eq_true] at hk
  simpa using And.intro (sound hk.1) (sound hk.2)

theorem affine (u : ℝ) (x y z : Pair) :
    (1-u) * (12 * N 0 x y z) + u * (12 * N 1 x y z) = 12 * N u x y z := by
  unfold N B F V
  ring

/-- Only the interpolated coefficients have to equal 12r and 12ru. -/
theorem interpolate {u r : ℝ} (h : Rates u r) {a b c d : ℝ}
    (h₀ : a ≤ (32-3*0) * c + (4-3*0) * d)
    (h₁ : b ≤ (32-3*1) * c + (4-3*1) * d) :
    (1-u) * a + u * b ≤ 12 * (r * (c + u * d)) := by
  obtain ⟨hu,hu',_,hr,hru⟩ := h
  calc
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hu'))
        (mul_le_mul_of_nonneg_left h₁ hu)
    _ = (32-3*u) * c + (4-3*u) * d := by ring
    _ = _ := by rw [← hr, ← hru]; ring

/-- The interpolation step is independent of the choice of rays. -/
theorem local_of_endpoints {u r : ℝ} {x y z : Pair} (h : Rates u r)
    (h₀ : Endpoint 0 x y z) (h₁ : Endpoint 1 x y z) : Local u r x y z := by
  constructor
  · have hs := interpolate h h₀.1 h₁.1
    rw [affine] at hs
    exact (mul_le_mul_left (by norm_num : (0 : ℝ) < 12)).mp hs
  · linarith only [interpolate h h₀.2 h₁.2, affine u x y z, affine u x.swap y.swap z.swap]

end KnotCertificate

/-- Both oriented inequalities hold on the full ordered grid. -/
theorem grid_of_rates (u r : ℝ) (h : Rates u r) : Grid u r := by
  intro x y z hx hy hz
  obtain ⟨h₀,h₁⟩ := KnotCertificate.endpoints hx hy hz
  exact KnotCertificate.local_of_endpoints h h₀ h₁

/-- The smaller admissible root for the discount and its associated rate. -/
theorem rates_sqrt :
    Rates ((35 - Real.sqrt 1177) / 6) ((29 + Real.sqrt 1177) / 24) := by
  have lo : (34 : ℝ) < Real.sqrt 1177 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : Real.sqrt 1177 < 35 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1177)
  refine ⟨by linarith only [hi], by linarith only [lo], by linarith only [lo], by ring, ?_⟩
  linarith only [hs]

theorem rate_gt_decimal : (2.6378097 : ℝ) < (29 + Real.sqrt 1177) / 24 := by
  rw [lt_div_iff (by norm_num : (0 : ℝ) < 24), add_comm, ← sub_lt_iff_lt_add]
  exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem grid_sqrt :
    Grid ((35 - Real.sqrt 1177) / 6) ((29 + Real.sqrt 1177) / 24) :=
  grid_of_rates _ _ rates_sqrt

/-- The one-sided constraint on ACC already obstructs any larger rate
when the root budget is required. No rate identity is assumed here. -/
theorem acc_of_grid {u r : ℝ} (g : Grid u r) : 3 - u / 2 ≤ r * (1 + u) := by
  have ha : Knots (1,0) := Or.inl rfl
  have hc : Knots (1,1) := Or.inr (Or.inr (Or.inl rfl))
  have h := (g _ _ _ ha hc hc).1
  norm_num [N, V, B, F, parent, P, C, D, m, e, min_def, max_def, Prod.swap] at h
  linarith only [h]

theorem root_value (u : ℝ) : V u (1,1) (1,1) (1,1) = 1 + 3*u/4 := by
  norm_num [V, max_def]
  ring

theorem rate_le_of_grid_budget {u r : ℝ} (g : Grid u r)
    (budget : V u (1,1) (1,1) (1,1) ≤ 9 - 3*r) :
    r ≤ (29 + Real.sqrt 1177) / 24 := by
  by_contra! h
  have hn := Real.sqrt_nonneg 1177
  have hr : 0 ≤ r + 1 / 2 := by linarith only [hn, h]
  rw [root_value] at budget
  have hb : 0 ≤ 32 - 12*r - 3*u := by linarith only [budget]
  have p : 12*r^2 - 29*r - 7 ≤ 0 := by
    linarith only [mul_nonneg hr hb, acc_of_grid g]
  have hs : Real.sqrt 1177 < 24*r - 29 := by linarith only [h]
  linarith only [p, mul_self_lt_mul_self hn hs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1177)]

/-- Sharpness within the fixed formulas for Grid and the unsplit root.
The upper bound even allows arbitrary real discount parameters. -/
theorem isGreatest_grid_rate :
    IsGreatest {r : ℝ | ∃ u : ℝ, Grid u r ∧ V u (1,1) (1,1) (1,1) ≤ 9 - 3*r}
      ((29 + Real.sqrt 1177) / 24) := by
  constructor
  · refine ⟨_, grid_sqrt, ?_⟩
    rw [root_value]
    linarith only [rates_sqrt.2.2.2.1]
  · rintro r ⟨u, g, budget⟩
    exact rate_le_of_grid_budget g budget

end JointCost

#print axioms JointCost.KnotCertificate.table_true
#print axioms JointCost.grid_of_rates
#print axioms JointCost.rates_sqrt
#print axioms JointCost.rate_gt_decimal
#print axioms JointCost.grid_sqrt
#print axioms JointCost.rate_le_of_grid_budget
#print axioms JointCost.isGreatest_grid_rate
