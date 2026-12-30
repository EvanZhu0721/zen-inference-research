import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The local cone for smoothed recursive majority

Coordinates are the two masses and the two slacks, in that order.
The cone is given by an explicit nonnegative span with two slack directions.
The test is given independently by (3) and its reflection.
-/

namespace SmoothCone

@[ext] structure Quad where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ

namespace Quad

def flip (x : Quad) : Quad := ⟨x.b, x.a, x.v, x.u⟩

instance : Add Quad := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.u + y.u, x.v + y.v⟩⟩

instance : SMul ℝ Quad := ⟨fun c x => ⟨c * x.a, c * x.b, c * x.u, c * x.v⟩⟩

theorem add_eq (x y : Quad) :
    x + y = (⟨x.a + y.a, x.b + y.b, x.u + y.u, x.v + y.v⟩ : Quad) := rfl

theorem smul_eq (c : ℝ) (x : Quad) :
    c • x = (⟨c * x.a, c * x.b, c * x.u, c * x.v⟩ : Quad) := rfl

def up (x : Quad) (s t : ℝ) : Quad := ⟨x.a, x.b, x.u + s, x.v + t⟩

@[simp] theorem flip_flip (x : Quad) : x.flip.flip = x := rfl

end Quad

def Z : Quad := ⟨1, 0, 0, 0⟩
def E (A : ℝ) : Quad := ⟨1, 1, -A, -A⟩
def D (A B : ℝ) : Quad := ⟨2, 1, -A - B, -A + 2 * B⟩

/-- Weights on Z, reflected Z, E, D, reflected D, then the two slack increments. -/
def mix (A B p n m d f s t : ℝ) : Quad :=
  (p • Z + n • Z.flip + m • E A + d • D A B + f • (D A B).flip).up s t

def InCone (A B : ℝ) (x : Quad) : Prop :=
  ∃ p n m d f s t : ℝ, 0 ≤ p ∧ 0 ≤ n ∧ 0 ≤ m ∧ 0 ≤ d ∧ 0 ≤ f ∧
    0 ≤ s ∧ 0 ≤ t ∧ x = mix A B p n m d f s t

/-- The five inequalities on the displayed side of (3). -/
def Five (A B : ℝ) (x : Quad) : Prop :=
  0 ≤ x.u + A * x.a ∧
  0 ≤ x.u + B * x.a + (A - B) * x.b ∧
  0 ≤ x.u + (A + B) * x.b ∧
  0 ≤ 2 * x.u + x.v + 3 * A * x.a ∧
  0 ≤ 2 * x.u + x.v + 3 * A * x.b

def Ten (A B : ℝ) (x : Quad) : Prop := Five A B x ∧ Five A B x.flip

def Test (A B : ℝ) (x : Quad) : Prop := 0 ≤ x.a ∧ 0 ≤ x.b ∧ Ten A B x

variable {A B : ℝ} {x y : Quad}

theorem mix_flip (A B p n m d f s t : ℝ) :
    (mix A B p n m d f s t).flip = mix A B n p m f d t s := by
  apply Quad.ext <;> dsimp [mix, Quad.flip, Quad.up, Quad.add_eq, Quad.smul_eq, Z, E, D] <;> ring

theorem InCone.flip (h : InCone A B x) : InCone A B x.flip := by
  obtain ⟨p, n, m, d, f, s, t, hp, hn, hm, hd, hf, hs, ht, rfl⟩ := h
  exact ⟨n, p, m, f, d, t, s, hn, hp, hm, hf, hd, ht, hs, mix_flip ..⟩

theorem Ten.flip (h : Ten A B x) : Ten A B x.flip := ⟨h.2, h.1⟩

theorem Test.flip (h : Test A B x) : Test A B x.flip := ⟨h.2.1, h.1, h.2.2.flip⟩

@[simp] theorem inCone_flip_iff : InCone A B x.flip ↔ InCone A B x :=
  ⟨fun h => h.flip, InCone.flip⟩

@[simp] theorem ten_flip_iff : Ten A B x.flip ↔ Ten A B x :=
  ⟨fun h => h.flip, Ten.flip⟩

/-- Use once in each argument of a separately linear, slack-monotone gate. -/
theorem InCone.induction {P : Quad → Prop} (h : InCone A B x)
    (add : ∀ x y : Quad, P x → P y → P (x + y))
    (scale : ∀ (c : ℝ) (x : Quad), 0 ≤ c → P x → P (c • x))
    (up : ∀ (x : Quad) (s t : ℝ), 0 ≤ s → 0 ≤ t → P x → P (x.up s t))
    (hz : P Z) (hz' : P Z.flip) (he : P (E A))
    (hd : P (D A B)) (hd' : P (D A B).flip) : P x := by
  obtain ⟨p, n, m, d, f, s, t, hp, hn, hm, hu, hv, hs, ht, rfl⟩ := h
  exact up _ _ _ hs ht
    (add _ _ (add _ _ (add _ _ (add _ _ (scale p _ hp hz) (scale n _ hn hz'))
      (scale m _ hm he)) (scale d _ hu hd)) (scale f _ hv hd'))

theorem Five.add (hx : Five A B x) (hy : Five A B y) : Five A B (x + y) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := hy
  dsimp [Five, Quad.add_eq]
  exact ⟨by linarith only [h₁, k₁], by linarith only [h₂, k₂], by linarith only [h₃, k₃],
    by linarith only [h₄, k₄], by linarith only [h₅, k₅]⟩

theorem Five.smul {c : ℝ} (hc : 0 ≤ c) (h : Five A B x) : Five A B (c • x) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  dsimp [Five, Quad.smul_eq]
  exact ⟨by linarith only [mul_nonneg hc h₁], by linarith only [mul_nonneg hc h₂],
    by linarith only [mul_nonneg hc h₃], by linarith only [mul_nonneg hc h₄],
    by linarith only [mul_nonneg hc h₅]⟩

theorem Five.up {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Five A B x) :
    Five A B (x.up s t) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  dsimp [Five, Quad.up]
  exact ⟨by linarith only [h₁, hs], by linarith only [h₂, hs], by linarith only [h₃, hs],
    by linarith only [h₄, hs, ht], by linarith only [h₅, hs, ht]⟩

theorem Test.add (hx : Test A B x) (hy : Test A B y) : Test A B (x + y) :=
  ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1,
    hx.2.2.1.add hy.2.2.1, hx.2.2.2.add hy.2.2.2⟩

theorem Test.smul {c : ℝ} (hc : 0 ≤ c) (h : Test A B x) : Test A B (c • x) :=
  ⟨mul_nonneg hc h.1, mul_nonneg hc h.2.1, h.2.2.1.smul hc, h.2.2.2.smul hc⟩

theorem Test.up {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Test A B x) :
    Test A B (x.up s t) := ⟨h.1, h.2.1, h.2.2.1.up hs ht, h.2.2.2.up ht hs⟩

theorem test_Z (hB : 0 ≤ B) (hBA : B ≤ A) : Test A B Z := by
  dsimp [Test, Ten, Five, Z, Quad.flip]
  repeat' apply And.intro
  all_goals linarith

theorem test_E (A : ℝ) (hB : 0 ≤ B) : Test A B (E A) := by
  dsimp [Test, Ten, Five, E, Quad.flip]
  repeat' apply And.intro
  all_goals linarith

theorem test_D (hB : 0 ≤ B) (hBA : B ≤ A) : Test A B (D A B) := by
  dsimp [Test, Ten, Five, D, Quad.flip]
  repeat' apply And.intro
  all_goals linarith

theorem InCone.test (hB : 0 ≤ B) (hBA : B ≤ A) (h : InCone A B x) :
    Test A B x :=
  h.induction (fun _ _ => Test.add) (fun _ _ => Test.smul) (fun _ _ _ => Test.up)
    (test_Z hB hBA) (test_Z hB hBA).flip (test_E A hB)
    (test_D hB hBA) (test_D hB hBA).flip

/-! ## Constructive converse -/

/-- Weight on D in the orientation b ≤ a. A zero deficit needs no D. -/
noncomputable def zWeight (A B : ℝ) (x : Quad) : ℝ :=
  max 0 (-A * x.b - x.u) / B

/-- The two residuals are exactly the increments needed after mixing the rays.
Even without a price restriction, a positive deficit forces positive B. -/
theorem Test.oriented_bounds (h : Test A B x) (hba : x.b ≤ x.a) :
    let z := zWeight A B x
    0 ≤ z ∧ z ≤ x.b ∧ z ≤ x.a - x.b ∧
      0 ≤ x.u + A * x.b + B * z ∧ 0 ≤ x.v + A * x.b - 2 * (B * z) := by
  have hb := h.2.1
  obtain ⟨_, h₂, h₃, _, h₅⟩ := h.2.2.1
  have hv : 0 ≤ x.v + A * x.b := h.2.2.2.1
  dsimp only [zWeight]
  by_cases hu : -A * x.b - x.u ≤ 0
  · rw [max_eq_left hu, zero_div, mul_zero]
    exact ⟨le_rfl, hb, sub_nonneg.mpr hba, by linarith only [hu], by linarith only [hv]⟩
  have hpos : 0 < -A * x.b - x.u := lt_of_not_ge hu
  have hB : 0 < B := by
    by_contra! hn
    linarith only [hpos, h₃, mul_nonpos_of_nonpos_of_nonneg hn hb]
  rw [max_eq_right hpos.le]
  have hz : B * ((-A * x.b - x.u) / B) = -A * x.b - x.u := by
    rw [mul_comm B, div_mul_cancel₀ _ hB.ne']
  refine ⟨div_nonneg hpos.le hB.le, (div_le_iff hB).mpr ?_, (div_le_iff hB).mpr ?_, ?_, ?_⟩
  · linarith only [h₃]
  · linarith only [h₂]
  · linarith only [hz]
  · linarith only [hz, h₅]

/-- An exact identity in all four coordinates, for any proposed D weight z. -/
theorem oriented_identity (A B : ℝ) (x : Quad) (z : ℝ) :
    x = mix A B (x.a - x.b - z) 0 (x.b - z) z 0
      (x.u + A * x.b + B * z) (x.v + A * x.b - 2 * (B * z)) := by
  apply Quad.ext <;> dsimp [mix, Quad.flip, Quad.up, Quad.add_eq, Quad.smul_eq, Z, E, D] <;> ring

theorem Test.oriented_decomposition (h : Test A B x) (hba : x.b ≤ x.a) :
    InCone A B x := by
  obtain ⟨hz, hzb, hza, hs, ht⟩ := h.oriented_bounds hba
  let z := zWeight A B x
  exact ⟨x.a - x.b - z, 0, x.b - z, z, 0, _, _, sub_nonneg.mpr hza, le_rfl,
    sub_nonneg.mpr hzb, hz, le_rfl, hs, ht, oriented_identity A B x z⟩

theorem Test.inCone (h : Test A B x) : InCone A B x := by
  rcases le_total x.b x.a with hba | hab
  · exact h.oriented_decomposition hba
  · exact (h.flip.oriented_decomposition hab).flip

theorem inCone_iff_test (hB : 0 ≤ B) (hBA : B ≤ A) : InCone A B x ↔ Test A B x :=
  ⟨InCone.test hB hBA, Test.inCone⟩

theorem inCone_iff_ten (hB : 0 ≤ B) (hBA : B ≤ A) (ha : 0 ≤ x.a) (hb : 0 ≤ x.b) :
    InCone A B x ↔ Ten A B x :=
  ⟨fun h => (h.test hB hBA).2.2, fun h => Test.inCone ⟨ha, hb, h⟩⟩

/-- The price hypothesis used at (3) in the manuscript. -/
theorem local_test (hB : 0 < B) (hBA : B ≤ A / 8) (ha : 0 ≤ x.a) (hb : 0 ≤ x.b) :
    InCone A B x ↔ Ten A B x :=
  inCone_iff_ten hB.le (by linarith only [hB, hBA]) ha hb

/-! ## Limits of the equivalence -/

theorem Z_inCone (A B : ℝ) : InCone A B Z := by
  refine ⟨1, 0, 0, 0, 0, 0, 0, zero_le_one, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
  apply Quad.ext <;> dsimp [mix, Quad.flip, Quad.up, Quad.add_eq, Quad.smul_eq, Z, E, D] <;> ring

/-- The two orientations of the second inequality on Z force the exact price range. -/
theorem price_range_iff (A B : ℝ) :
    (∀ x : Quad, 0 ≤ x.a → 0 ≤ x.b → (InCone A B x ↔ Ten A B x)) ↔
      0 ≤ B ∧ B ≤ A := by
  constructor
  · intro hall
    have hz := (hall Z zero_le_one le_rfl).mp (Z_inCone A B)
    have hl := hz.1.2.1
    have hr := hz.2.2.1
    dsimp [Z, Quad.flip] at hl hr
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  · rintro ⟨hB, hBA⟩ x ha hb
    exact inCone_iff_ten hB hBA ha hb

/-- The ten inequalities by themselves permit negative masses. -/
theorem masses_needed (hB : 0 ≤ B) (hBA : B ≤ A) :
    ∃ x : Quad, Ten A B x ∧ ¬ InCone A B x := by
  refine ⟨⟨-1, -1, A + B, A + B⟩, ?_, ?_⟩
  · dsimp [Ten, Five, Quad.flip]
    repeat' apply And.intro
    all_goals linarith only [hB]
  · intro hc
    have hn : (0 : ℝ) ≤ -1 := (hc.test hB hBA).1
    linarith only [hn]

/-! ## Sharp projections at fixed masses -/

/-- Maximum excess of the first signed price over its own width charge. -/
noncomputable def cap (A B a b : ℝ) : ℝ :=
  min (A * a) (min (B * a + (A - B) * b) ((A + B) * b))

theorem Five.cap_bound (h : Five A B x) : -x.u ≤ cap A B x.a x.b := by
  obtain ⟨h₁, h₂, h₃, _, _⟩ := h
  exact le_min (by linarith only [h₁]) (le_min (by linarith only [h₂]) (by linarith only [h₃]))

/-- Combining the two orientations of the mixed tests removes B entirely. -/
theorem Ten.sum_bound (h : Ten A B x) : -(x.u + x.v) ≤ 2 * A * min x.a x.b := by
  obtain ⟨_, _, _, h₄, h₅⟩ := h.1
  obtain ⟨_, _, _, k₄, k₅⟩ := h.2
  dsimp [Quad.flip] at k₄ k₅
  rcases le_total x.a x.b with hab | hba
  · rw [min_eq_left hab]
    linarith only [h₄, k₅]
  · rw [min_eq_right hba]
    linarith only [h₅, k₄]

variable {a b u t : ℝ}

/-- Put the common mass on E, the remainder on Z and its reflection.
Only the first slack may need an increment. -/
theorem balanced (B : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : -u ≤ A * min a b) :
    InCone A B ⟨a, b, u, -A * min a b⟩ := by
  let m := min a b
  refine ⟨a - m, b - m, m, 0, 0, u + A * m, 0,
    sub_nonneg.mpr (min_le_left _ _), sub_nonneg.mpr (min_le_right _ _),
    le_min ha hb, le_rfl, le_rfl, ?_, le_rfl, ?_⟩
  · dsimp [m]
    linarith only [hu]
  · apply Quad.ext <;>
      dsimp [m, mix, Quad.flip, Quad.up, Quad.add_eq, Quad.smul_eq, Z, E, D] <;> ring

/-- The first three half-spaces give the exact projection forgetting v. -/
theorem project_one_iff (hB : 0 ≤ B) (hBA : B ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ v, InCone A B ⟨a, b, u, v⟩) ↔ -u ≤ cap A B a b := by
  constructor
  · rintro ⟨v, hc⟩
    exact (hc.test hB hBA).2.2.1.cap_bound
  intro hu
  rw [cap, le_min_iff, le_min_iff] at hu
  obtain ⟨h₁, h₂, h₃⟩ := hu
  rcases le_total a b with hab | hba
  · rw [← min_eq_left hab] at h₁
    exact ⟨_, balanced B ha hb h₁⟩
  let z := min (a - b) b
  have hz := le_min (sub_nonneg.mpr hba) hb
  have hs : 0 ≤ u + A * b + B * z := by
    rcases le_total (a - b) b with h | h
    · rw [show z = a - b from min_eq_left h]
      linarith only [h₂]
    · rw [show z = b from min_eq_right h]
      linarith only [h₃]
  let v := -A * b + 2 * (B * z)
  have ht : 0 ≤ v + A * b - 2 * (B * z) := by
    dsimp [v]
    linarith only
  exact ⟨v, a - b - z, 0, b - z, z, 0, _, _,
    sub_nonneg.mpr (min_le_left _ _), le_rfl, sub_nonneg.mpr (min_le_right _ _),
    hz, le_rfl, hs, ht, oriented_identity A B ⟨a, b, u, v⟩ z⟩

/-- Exact projection retaining only the sum t of the two slacks. -/
theorem project_sum_iff (hB : 0 ≤ B) (hBA : B ≤ A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ u v : ℝ, InCone A B ⟨a, b, u, v⟩ ∧ u + v = t) ↔ -t ≤ 2 * A * min a b := by
  constructor
  · rintro ⟨u, v, hc, rfl⟩
    exact (hc.test hB hBA).2.2.sum_bound
  · intro ht
    refine ⟨t + A * min a b, -A * min a b, balanced B ha hb ?_, ?_⟩
    · linarith only [ht]
    · ring

/-- Even both sharp marginal bounds and the sharp sum bound together lose
one mixed inequality. The gap in that inequality is exactly B. -/
theorem projections_insufficient (hB : 0 < B) (hBA : B ≤ A) :
    ∃ x : Quad, 0 ≤ x.a ∧ 0 ≤ x.b ∧ -x.u ≤ cap A B x.a x.b ∧
      -x.v ≤ cap A B x.b x.a ∧ -(x.u + x.v) ≤ 2 * A * min x.a x.b ∧ ¬ Ten A B x := by
  refine ⟨⟨2, 1, -A - B, -A + B⟩, ?_⟩
  dsimp [cap]
  rw [min_eq_right (show (1 : ℝ) ≤ 2 by linarith)]
  have hfail : ¬ Ten A B ⟨2, 1, -A - B, -A + B⟩ := by
    intro h
    have h₅ := h.1.2.2.2.2
    dsimp at h₅
    linarith only [h₅, hB]
  refine ⟨?_, zero_le_one, le_min ?_ (le_min ?_ ?_), le_min ?_ (le_min ?_ ?_), ?_, hfail⟩
  all_goals linarith only [hB, hBA]

/-! ## Cylinder prices

The data are scalars. No positivity of either signed price is required.
The width q can be real. Nonnegativity is needed only to clip at zero.
-/

def cylinder (q a b y₁ y₀ : ℝ) : Quad := ⟨a, b, q * a - y₁, q * b - y₀⟩

variable {q y₁ y₀ β : ℝ}

theorem cylinder_flip (q a b y₁ y₀ : ℝ) :
    (cylinder q a b y₁ y₀).flip = cylinder q b a y₀ y₁ := rfl

theorem Ten.one_sided (h : Ten A B (cylinder q a b y₁ y₀)) :
    y₁ - cap A B a b ≤ q * a := by
  have hu : -(q * a - y₁) ≤ cap A B a b := h.1.cap_bound
  linarith only [hu]

theorem Ten.two_sided (h : Ten A B (cylinder q a b y₁ y₀)) :
    y₁ + y₀ - 2 * A * min a b ≤ q * (a + b) := by
  have ht : -(q * a - y₁ + (q * b - y₀)) ≤ 2 * A * min a b := h.sum_bound
  linarith only [ht]

theorem Test.clipped_prices (hq : 0 ≤ q) (h : Test A B (cylinder q a b y₁ y₀)) :
    max 0 (y₁ - cap A B a b) ≤ q * a ∧
    max 0 (y₁ + y₀ - 2 * A * min a b) ≤ q * (a + b) :=
  ⟨max_le (mul_nonneg hq h.1) h.2.2.one_sided,
   max_le (mul_nonneg hq (add_nonneg h.1 h.2.1)) h.2.2.two_sided⟩

/-- The third inequality gives the direct bound, including zero opposite mass. -/
theorem Ten.direct (h : Ten A B (cylinder q a b y₁ y₀)) :
    y₁ - (A + B) * b ≤ q * a := by
  have ht : 0 ≤ q * a - y₁ + (A + B) * b := h.1.2.2.1
  linarith only [ht]

theorem Ten.forcing (h : Ten A B (cylinder q a 0 y₁ y₀)) : y₁ ≤ q * a := by
  simpa only [mul_zero, sub_zero] using h.direct

/-- The second inequality separates the charge on a from the charge on b. -/
theorem Ten.shifted (h : Ten A B (cylinder q a b y₁ y₀)) :
    y₁ - B * a - (A - B) * b ≤ q * a := by
  have ht : 0 ≤ q * a - y₁ + B * a + (A - B) * b := h.1.2.1
  linarith only [ht]

theorem Ten.direct_beta (h : Ten A (β * A) (cylinder q a b y₁ y₀)) :
    y₁ - (1 + β) * A * b ≤ q * a := by
  linarith only [h.direct]

/-- Here z is the integral of the normalized density on this cylinder.
The relation y₁ = A z is supplied by the density construction. -/
theorem Ten.shifted_beta {z : ℝ} (h : Ten A (β * A) (cylinder q a b y₁ y₀))
    (hz : y₁ = A * z) : A * ((z - β * a) - (1 - β) * b) ≤ q * a := by
  linarith only [h.shifted, hz]

/-! ## Interface with the normalized gate calculation -/

/-- A change of price units leaves both masses fixed. -/
def Quad.rescale (x : Quad) (c : ℝ) : Quad := ⟨x.a, x.b, c * x.u, c * x.v⟩

theorem Five.rescale {c : ℝ} (hc : 0 ≤ c) (h : Five A B x) :
    Five (c * A) (c * B) (x.rescale c) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  dsimp [Five, Quad.rescale]
  exact ⟨by linarith only [mul_nonneg hc h₁], by linarith only [mul_nonneg hc h₂],
    by linarith only [mul_nonneg hc h₃], by linarith only [mul_nonneg hc h₄],
    by linarith only [mul_nonneg hc h₅]⟩

theorem Test.rescale {c : ℝ} (hc : 0 ≤ c) (h : Test A B x) :
    Test (c * A) (c * B) (x.rescale c) :=
  ⟨h.1, h.2.1, h.2.2.1.rescale hc, h.2.2.2.rescale hc⟩

theorem rescale_iff {c : ℝ} (hc : 0 < c) :
    Test (c * A) (c * B) (x.rescale c) ↔ Test A B x := by
  refine ⟨fun h => ?_, Test.rescale hc.le⟩
  have hinv (r : ℝ) : c⁻¹ * (c * r) = r := by
    rw [← mul_assoc, inv_mul_cancel hc.ne', one_mul]
  have hid : (x.rescale c).rescale c⁻¹ = x := by
    apply Quad.ext <;> simp only [Quad.rescale, hinv]
  simpa only [hinv, hid] using h.rescale (inv_pos.mpr hc).le

theorem normalize_iff (hA : 0 < A) :
    Test A (β * A) x ↔ Test 1 β (x.rescale A⁻¹) := by
  have h := rescale_iff (x := x) (A := A) (B := β * A) (inv_pos.mpr hA)
  rw [mul_comm β A, ← mul_assoc, inv_mul_cancel hA.ne', one_mul] at h
  simpa only [mul_comm β A] using h.symm

/-! ## Dependency audit -/

#print axioms InCone.induction
#print axioms inCone_flip_iff
#print axioms ten_flip_iff
#print axioms InCone.test
#print axioms Test.oriented_bounds
#print axioms oriented_identity
#print axioms Test.inCone
#print axioms inCone_iff_test
#print axioms inCone_iff_ten
#print axioms local_test
#print axioms price_range_iff
#print axioms masses_needed
#print axioms project_one_iff
#print axioms project_sum_iff
#print axioms projections_insufficient
#print axioms Ten.one_sided
#print axioms Ten.two_sided
#print axioms Test.clipped_prices
#print axioms Ten.direct
#print axioms Ten.forcing
#print axioms Ten.shifted
#print axioms Ten.direct_beta
#print axioms Ten.shifted_beta
#print axioms rescale_iff
#print axioms normalize_iff

end SmoothCone
