import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bundling two independent reports before a common continuation

All masses are joint masses at a fixed incoming history. Real division is used
only for likelihood ratios and for rescaling a reservation. The performance
functional itself uses the two original rows, including their singular parts.
-/

noncomputable section

open Finset

namespace BundleSafe

variable {I E Z H : Type}

def OK (p : I → ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∀ i, s ≤ p i

/-- Total input masses on the report with unread probability a and paid probability b. -/
def post (p : I → ℝ) (s a b : ℝ) : I → ℝ := fun i => a * s + b * (p i - s)

theorem OK.post_ok {p : I → ℝ} {s a b : ℝ} (h : OK p s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : OK (post p s a b) (a * s) :=
  ⟨mul_nonneg ha h.1, fun i => le_add_of_nonneg_right
    (mul_nonneg hb (sub_nonneg.mpr (h.2 i)))⟩

theorem OK.lower {p : I → ℝ} {s t : ℝ} (h : OK p s) (ht : 0 ≤ t) (hle : t ≤ s) :
    OK p t := ⟨ht, fun i => hle.trans (h.2 i)⟩

/-- The only continuation interface. All laws are restricted to feasible states.
The argument S is supply just before the next decision, with immediate payment allowed. -/
structure Value (I : Type) where
  val : (I → ℝ) → ℝ → ℝ
  bounds : ∀ {p s}, OK p s → 0 ≤ val p s ∧ val p s ≤ s
  scale : ∀ {p s}, OK p s → ∀ {a : ℝ}, 0 ≤ a →
    val (fun i => a * p i) (a * s) = a * val p s
  add : ∀ {p s q t}, OK p s → OK q t →
    val p s + val q t ≤ val (fun i => p i + q i) (s + t)
  mono : ∀ {p s q t}, OK p s → OK q t → (∀ i, p i ≤ q i) → s ≤ t →
    val p s ≤ val q t

namespace Value

variable (V : Value I)

def c : ℝ := V.val (fun _ => 1) 1

theorem c_nonneg : 0 ≤ V.c := (V.bounds (p := fun _ => 1) (s := 1)
  ⟨zero_le_one, fun _ => le_rfl⟩).1

theorem no_supply {p : I → ℝ} (hp : OK p 0) : V.val p 0 = 0 :=
  le_antisymm (V.bounds hp).2 (V.bounds hp).1

theorem uniform {u : ℝ} (hu : 0 ≤ u) : V.val (fun _ => u) u = u * V.c := by
  simpa only [mul_one, c] using
    V.scale (p := fun _ => 1) (s := 1) ⟨zero_le_one, fun _ => le_rfl⟩ hu

theorem combine (s : Finset Z) (p : Z → I → ℝ) (w : Z → ℝ)
    (h : ∀ z, OK (p z) (w z)) :
    ∑ z ∈ s, V.val (p z) (w z) ≤ V.val (fun i => ∑ z ∈ s, p z i) (∑ z ∈ s, w z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (V.bounds ⟨le_rfl, fun _ => le_rfl⟩).1
  | @insert z s hz ih =>
    have hs : OK (fun i => ∑ j ∈ s, p j i) (∑ j ∈ s, w j) :=
      ⟨sum_nonneg fun j _ => (h j).1, fun i => sum_le_sum fun j _ => (h j).2 i⟩
    simp only [sum_insert hz]
    exact (add_le_add_left ih _).trans (V.add (h z) hs)

end Value

/-- Fresh conditional rows of one device. -/
structure Device (Z : Type) [Fintype Z] where
  a : Z → ℝ
  b : Z → ℝ
  a0 : ∀ z, 0 ≤ a z
  b0 : ∀ z, 0 ≤ b z
  a1 : ∑ z, a z = 1
  b1 : ∑ z, b z = 1

namespace Device

variable [Fintype Z] (W : Device Z)

def ratio (z : Z) : ℝ := W.b z / W.a z

def mean : ℝ := ∑ z, W.a z * W.ratio z

def weight (z : Z) : ℝ := if 0 < W.ratio z then W.a z else 0

def rho : ℝ := ∑ z, W.weight z

theorem support : (univ : Finset Z).Nonempty := by
  by_contra h
  have h1 := W.a1
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h1
  exact zero_ne_one h1

def peak : ℝ := univ.sup' W.support W.ratio

theorem le_peak (z : Z) : W.ratio z ≤ W.peak := le_sup' W.ratio (mem_univ z)

theorem ratio_nonneg (z : Z) : 0 ≤ W.ratio z := div_nonneg (W.b0 z) (W.a0 z)

theorem visible {z : Z} (h : W.a z ≠ 0) : W.a z * W.ratio z = W.b z :=
  mul_div_cancel₀ _ h

/-- Extending b/a by zero off support does not change the maximum on support. -/
theorem peak_attained : ∃ z, 0 < W.a z ∧ W.ratio z = W.peak := by
  obtain ⟨z, _, hz⟩ := exists_max_image univ W.ratio W.support
  have he : W.ratio z = W.peak :=
    le_antisymm (W.le_peak z) (sup'_le _ _ hz)
  by_cases ha : W.a z = 0
  · have hpos : ∃ j, 0 < W.a j := by
      by_contra! hn
      have hu : (∑ j, W.a j) ≤ 0 := sum_nonpos fun j _ => hn j
      rw [W.a1] at hu
      exact not_le_of_gt zero_lt_one hu
    obtain ⟨j, hj⟩ := hpos
    have hzero : W.peak = 0 := by rw [← he, ratio, ha, div_zero]
    exact ⟨j, hj, le_antisymm (W.le_peak j) (hzero.le.trans (W.ratio_nonneg j))⟩
  · exact ⟨z, lt_of_le_of_ne (W.a0 z) (Ne.symm ha), he⟩

/-- Missing first moment is exactly the paid mass off the unread support. -/
theorem lost_mass : 1 - W.mean = ∑ z, if W.a z = 0 then W.b z else 0 := by
  rw [← W.b1, mean, ← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  by_cases ha : W.a z = 0
  · rw [if_pos ha, ha, zero_mul, sub_zero]
  · rw [if_neg ha, W.visible ha, sub_self]

theorem mean_le_one : W.mean ≤ 1 := by
  apply sub_nonneg.mp
  rw [W.lost_mass]
  apply sum_nonneg
  intro z _
  split
  · exact W.b0 z
  · exact le_rfl

theorem rho_le_one : W.rho ≤ 1 := by
  rw [← W.a1]
  apply sum_le_sum
  intro z _
  unfold weight
  split
  · exact le_rfl
  · exact W.a0 z

theorem weight_nonneg (z : Z) : 0 ≤ W.weight z := by
  unfold weight
  split
  · exact W.a0 z
  · exact le_rfl

theorem ratio_zero_of_rho (h : W.rho = 0) (z : Z) : W.ratio z = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (W.ratio_nonneg z) (Ne.symm hn)
  have hw : W.weight z ≤ W.rho :=
    single_le_sum (f := W.weight) (fun j _ => W.weight_nonneg j) (mem_univ z)
  rw [weight, if_pos hp, h] at hw
  have ha := le_antisymm hw (W.a0 z)
  simp only [ratio, ha, div_zero, ne_eq, not_true_eq_false] at hn

end Device

namespace Device

variable [Fintype Z] (W : Device Z) (V : Value I)

/-- Survival after drawing W, summed in the original mass units. -/
def after (p : I → ℝ) (w : ℝ) : ℝ :=
  ∑ z, V.val (post p w (W.a z) (W.b z)) (W.a z * w)

theorem sum_post (p : I → ℝ) (w : ℝ) (i : I) :
    ∑ z, post p w (W.a z) (W.b z) i = p i := by
  simp only [post, sum_add_distrib, ← sum_mul, W.a1, W.b1, one_mul]
  ring

theorem after_zero {p : I → ℝ} (hp : OK p 0) : W.after V p 0 = 0 := by
  apply sum_eq_zero
  intro z _
  have hz := hp.post_ok (W.a0 z) (W.b0 z)
  rw [mul_zero] at hz ⊢
  exact V.no_supply hz

theorem after_scale {p : I → ℝ} {w a : ℝ} (hp : OK p w) (ha : 0 ≤ a) :
    W.after V (fun i => a * p i) (a * w) = a * W.after V p w := by
  unfold after
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← V.scale (hp.post_ok (W.a0 z) (W.b0 z)) ha]
  congr 1
  · funext i
    unfold post
    ring
  · ring

/-- Pooling all plans includes the full paid row even at a = 0. -/
theorem after_le {p : I → ℝ} {w : ℝ} (hp : OK p w) :
    W.after V p w ≤ V.val p w := by
  have h := V.combine univ (fun z => post p w (W.a z) (W.b z))
    (fun z => W.a z * w) (fun z => hp.post_ok (W.a0 z) (W.b0 z))
  simpa only [W.sum_post, ← sum_mul, W.a1, one_mul, after] using h

theorem uniform_le {u w : ℝ} (hw : 0 ≤ w) (hwu : w ≤ u) :
    W.after V (fun _ => u) w ≤ u * V.c := by
  have hu := hw.trans hwu
  have hp : OK (fun _ : I => u) u := ⟨hu, fun _ => le_rfl⟩
  have hq := hp.lower hw hwu
  calc
    _ ≤ V.val (fun _ => u) w := W.after_le V hq
    _ ≤ V.val (fun _ => u) u := V.mono hq hp (fun _ => le_rfl) hwu
    _ = _ := V.uniform hu

theorem uniform_wait {u : ℝ} (hu : 0 ≤ u) :
    W.after V (fun _ => u) u = u * V.c := by
  unfold after
  calc
    _ = ∑ z, W.a z * u * V.c := by
      apply sum_congr rfl
      intro z _
      rw [show post (fun _ : I => u) u (W.a z) (W.b z) = (fun _ => W.a z * u) by
        funext _
        simp only [post, sub_self, mul_zero, add_zero]]
      exact V.uniform (mul_nonneg (W.a0 z) hu)
    _ = _ := by rw [← sum_mul, ← sum_mul, W.a1, one_mul]

/-- The gain is zero on the singular part of the paid row. -/
def gain (w v d : ℝ) (z : Z) : ℝ :=
  W.a z * (v - w) - W.a z * W.ratio z * d

theorem sum_gain (w v d : ℝ) :
    ∑ z, W.gain w v d z = v - w - W.mean * d := by
  simp only [gain, mean, sum_sub_distrib, ← sum_mul, W.a1, one_mul]

/-- A report with positive unread probability admits a diagonal increment.
On the other reports both survivals vanish, even when the paid mass changes. -/
theorem gain_one {p q : I → ℝ} {w v d : ℝ} (hp : OK p w) (hq : OK q v)
    (hd : 0 ≤ d) (hR : W.peak * d ≤ v - w)
    (hshift : ∀ i, q i - v = p i - w - d) (z : Z) :
    V.val (post p w (W.a z) (W.b z)) (W.a z * w) + W.gain w v d z * V.c ≤
      V.val (post q v (W.a z) (W.b z)) (W.a z * v) := by
  have h₁ := hp.post_ok (W.a0 z) (W.b0 z)
  have h₂ := hq.post_ok (W.a0 z) (W.b0 z)
  by_cases ha : W.a z = 0
  · simp only [gain, ha, zero_mul, sub_zero, add_zero] at h₁ h₂ ⊢
    rw [V.no_supply h₁, V.no_supply h₂]
  have hg : 0 ≤ W.gain w v d z := by
    unfold gain
    rw [mul_assoc (W.a z) (W.ratio z)]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (W.le_peak z) hd).trans hR) (W.a0 z))
  have he : (fun i => post p w (W.a z) (W.b z) i + W.gain w v d z) =
      post q v (W.a z) (W.b z) := by
    funext i
    unfold post gain
    rw [W.visible ha, hshift i]
    ring
  have hs : W.a z * w + W.gain w v d z ≤ W.a z * v := by
    unfold gain
    rw [W.visible ha]
    linarith only [mul_nonneg (W.b0 z) hd]
  have hplus := V.add h₁ (show OK (fun _ : I => W.gain w v d z) (W.gain w v d z)
    from ⟨hg, fun _ => le_rfl⟩)
  rw [V.uniform hg, he] at hplus
  exact hplus.trans (V.mono (h₂.lower (add_nonneg h₁.1 hg) hs) h₂ (fun _ => le_rfl) hs)

theorem after_gain {p q : I → ℝ} {w v d : ℝ} (hp : OK p w) (hq : OK q v)
    (hd : 0 ≤ d) (hR : W.peak * d ≤ v - w)
    (hshift : ∀ i, q i - v = p i - w - d) :
    W.after V p w + (v - w - W.mean * d) * V.c ≤ W.after V q v := by
  unfold after
  rw [← W.sum_gain, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun z _ => W.gain_one V hp hq hd hR hshift z

theorem wait_le_of_peak {p : I → ℝ} {w u : ℝ} (hp : OK p u)
    (hw : 0 ≤ w) (hwu : w ≤ u) (hR : W.peak ≤ 1) :
    W.after V p w ≤ W.after V p u := by
  have hd := sub_nonneg.mpr hwu
  have hr : W.peak * (u - w) ≤ u - w := mul_le_of_le_one_left hd hR
  have hm : W.mean * (u - w) ≤ u - w := mul_le_of_le_one_left hd W.mean_le_one
  have hg := W.after_gain V (hp.lower hw hwu) hp hd hr (fun i => by ring)
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm) V.c_nonneg)).trans hg

end Device

/-! The scalar substitution. Write t = (η - ρ)/(R - 1), k = η + t and
x = (u - w)/k. Then the reduction in paid mass before W is d = t x.
After W the normalized increment is (v - w) - r d. -/

def tilt (R η ρ : ℝ) : ℝ := (η - ρ) / (R - 1)

def k (R η ρ : ℝ) : ℝ := η + tilt R η ρ

theorem k_formula {R : ℝ} (hR : 1 < R) (η ρ : ℝ) :
    k R η ρ = (η * R - ρ) / (R - 1) := by
  have h := ne_of_gt (sub_pos.mpr hR)
  unfold k tilt
  apply (eq_div_iff h).mpr
  rw [add_mul, div_mul_cancel₀ _ h]
  ring

/-- The two coefficients in (4), with no division by an observed probability. -/
theorem equation_four (p : I → ℝ) (i : I) (R u w r : ℝ) {η ρ ℓ : ℝ}
    (hℓ : η = ρ * ℓ) :
    let v := u - ρ * ((u - w) / k R η ρ)
    v - w = (1 - ρ / k R η ρ) * (u - w) ∧
    post (post p v 1 ℓ) v 1 r i - post (post p u 1 ℓ) w 1 r i =
      (1 - ρ / k R η ρ - (1 - η / k R η ρ) * r) * (u - w) := by
  dsimp only
  simp only [post, div_eq_mul_inv]
  constructor
  · ring
  · rw [hℓ]
    ring

/-- Coordinates used by the mass comparison, including the entire L = 0 loss. -/
structure Shift (R ν ρ ℓ u w v d : ℝ) : Prop where
  above : w ≤ v
  below : v ≤ u
  nonneg : 0 ≤ d
  tight : R * d = v - w
  paid : u - w - ℓ * (u - v) = d
  covers : (1 - ρ) * (u - v) ≤ ρ * (v - w - ν * d)

theorem substitution {R ν ρ η ℓ u w : ℝ} (hR : 1 < R) (hν : ν ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hℓ : η = ρ * ℓ)
    (test : (R - 1) * (1 - η) ≤ (η - ρ) * (1 - ν)) (hwu : w ≤ u) :
    Shift R ν ρ ℓ u w (u - ρ * ((u - w) / k R η ρ))
      (tilt R η ρ * ((u - w) / k R η ρ)) := by
  have hr := sub_pos.mpr hR
  have he : ρ ≤ η := by
    by_contra! h
    have hleft := mul_pos hr (sub_pos.mpr (lt_of_lt_of_le h hρ1))
    have hright := mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h.le) (sub_nonneg.mpr hν)
    exact (not_lt_of_ge (test.trans hright)) hleft
  let t := tilt R η ρ
  let x := (u - w) / k R η ρ
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr he) hr.le
  have htk : t * (R - 1) = η - ρ := div_mul_cancel₀ _ (ne_of_gt hr)
  have hk : 0 < k R η ρ := add_pos_of_pos_of_nonneg (hρ.trans_le he) ht
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hwu) hk.le
  have hkx : (η + t) * x = u - w := mul_div_cancel₀ _ (ne_of_gt hk)
  have htν : 1 - η ≤ t * (1 - ν) := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ (η - ρ) * (1 - ν) := test
      _ = _ := by rw [← htk]; ring
  have hd := mul_nonneg ht hx
  have hv : R * (t * x) = u - ρ * x - w := by
    calc
      _ = (t * (R - 1) + t) * x := by ring
      _ = (η + t) * x - ρ * x := by rw [htk]; ring
      _ = _ := by rw [hkx]; ring
  refine ⟨sub_nonneg.mp (hv ▸ mul_nonneg (zero_le_one.trans hR.le) hd),
    sub_le_self _ (mul_nonneg hρ.le hx), hd, hv, ?_, ?_⟩
  · change u - w - ℓ * (u - (u - ρ * x)) = t * x
    rw [← hkx, hℓ]
    ring
  · change (1 - ρ) * (u - (u - ρ * x)) ≤ ρ * (u - ρ * x - w - ν * (t * x))
    have hsign := mul_nonneg (mul_nonneg hρ.le hx) (sub_nonneg.mpr htν)
    have hid : ρ * (u - ρ * x - w - ν * (t * x)) - (1 - ρ) * (u - (u - ρ * x)) =
        ρ * x * (t * (1 - ν) - (1 - η)) := by
      calc
        _ = ρ * ((u - w) - x - ν * (t * x)) := by ring
        _ = _ := by rw [← hkx]; ring
    exact sub_nonneg.mp (hid.symm ▸ hsign : 0 ≤
      ρ * (u - ρ * x - w - ν * (t * x)) - (1 - ρ) * (u - (u - ρ * x)))

variable [Fintype E] [Fintype Z]

/-- t e is the actual unread mass kept after report e, before drawing W. -/
def Valid (A : Device E) (u : ℝ) (t : E → ℝ) : Prop :=
  ∀ e, 0 ≤ t e ∧ t e ≤ A.a e * u

def wait (A : Device E) (v : ℝ) (e : E) : ℝ := A.a e * v

theorem wait_valid (A : Device E) {v : ℝ} (hv : 0 ≤ v) : Valid A v (wait A v) :=
  fun e => ⟨mul_nonneg (A.a0 e) hv, le_rfl⟩

/-- Joint (e,z) survival. The inner report is drawn from the current flag.
Taking t = wait A u gives the product rows on the original flag. -/
def survival (A : Device E) (W : Device Z) (V : Value I)
    (p : I → ℝ) (u : ℝ) (t : E → ℝ) : ℝ :=
  ∑ e, W.after V (post p u (A.a e) (A.b e)) (t e)

theorem product_rows (A : Device E) (W : Device Z) (p : I → ℝ) (v : ℝ) (e : E) (z : Z) :
    post (post p v (A.a e) (A.b e)) (wait A v e) (W.a z) (W.b z) =
      post p v (A.a e * W.a z) (A.b e * W.b z) ∧
    W.a z * wait A v e = A.a e * W.a z * v := by
  constructor
  · funext i
    unfold post wait
    ring
  · unfold wait
    ring

theorem rescale (A : Device E) (W : Device Z) (V : Value I)
    {p : I → ℝ} {u : ℝ} (hp : OK p u) (e : E) {w : ℝ} (hw : 0 ≤ w) (hwu : w ≤ u) :
    W.after V (post p u (A.a e) (A.b e)) (A.a e * w) =
      A.a e * W.after V (post p u 1 (A.ratio e)) w := by
  have he := hp.post_ok (A.a0 e) (A.b0 e)
  by_cases ha : A.a e = 0
  · rw [ha, zero_mul] at he
    rw [ha, zero_mul, zero_mul, W.after_zero V he]
  have he' : OK (post p u 1 (A.ratio e)) u := by
    simpa only [one_mul] using hp.post_ok zero_le_one (A.ratio_nonneg e)
  rw [← W.after_scale V (he'.lower hw hwu) (A.a0 e)]
  congr 1
  funext i
  unfold post
  rw [mul_add, ← mul_assoc (A.a e) (A.ratio e), A.visible ha, one_mul]

theorem normalize (A : Device E) (W : Device Z) (V : Value I)
    {p : I → ℝ} {u : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t) :
    ∃ w : E → ℝ, (∀ e, 0 ≤ w e ∧ w e ≤ u) ∧
      survival A W V p u t =
        ∑ e, A.a e * W.after V (post p u 1 (A.ratio e)) (w e) := by
  let w := fun e => t e / A.a e
  have hw : ∀ e, 0 ≤ w e ∧ w e ≤ u := by
    intro e
    refine ⟨div_nonneg (ht e).1 (A.a0 e), ?_⟩
    by_cases ha : A.a e = 0
    · simpa only [w, ha, div_zero] using hp.1
    · apply (div_le_iff (lt_of_le_of_ne (A.a0 e) (Ne.symm ha))).mpr
      rw [mul_comm u]
      exact (ht e).2
  refine ⟨w, hw, sum_congr rfl ?_⟩
  intro e _
  have hte : A.a e * w e = t e := by
    by_cases ha : A.a e = 0
    · rw [ha, zero_mul]
      exact le_antisymm (ht e).1 ((ht e).2.trans (by rw [ha, zero_mul]))
    · exact mul_div_cancel₀ _ ha
  rw [← hte]
  exact rescale A W V hp e (hw e).1 (hw e).2

theorem normalize_wait (A : Device E) (W : Device Z) (V : Value I)
    {p : I → ℝ} {v : ℝ} (hp : OK p v) :
    survival A W V p v (wait A v) =
      ∑ e, A.a e * W.after V (post p v 1 (A.ratio e)) v :=
  sum_congr rfl fun e _ => rescale A W V hp e hp.1 le_rfl

def Single (A : Device E) (ℓ : ℝ) : Prop := ∀ e, 0 < A.ratio e → A.ratio e = ℓ

theorem Single.mean_eq {A : Device E} {ℓ : ℝ} (h : Single A ℓ) :
    A.mean = A.rho * ℓ := by
  unfold Device.mean Device.rho
  rw [sum_mul]
  apply sum_congr rfl
  intro e _
  by_cases he : 0 < A.ratio e
  · rw [Device.weight, if_pos he, h e he]
  · have hz := le_antisymm (le_of_not_gt he) (A.ratio_nonneg e)
    rw [Device.weight, if_neg he, hz, mul_zero, zero_mul]

theorem group_sum (A : Device E) (x y : ℝ) :
    ∑ e, A.a e * (if 0 < A.ratio e then x else y) = A.rho * x + (1 - A.rho) * y := by
  calc
    _ = ∑ e, (A.weight e * x + (A.a e - A.weight e) * y) := by
      apply sum_congr rfl
      intro e _
      unfold Device.weight
      split <;> ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, A.a1]; rfl

theorem post_zero (p : I → ℝ) (u : ℝ) : post p u 1 0 = fun _ => u := by
  funext _
  simp only [post, one_mul, zero_mul, add_zero]

/-- Even distinct reservations within the positive group are covered.
Choose the best of the finitely many supplied actions for that problem. -/
theorem group_upper {A : Device E} (W : Device Z) (V : Value I)
    {p : I → ℝ} {u ℓ : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t)
    (h : Single A ℓ) :
    ∃ w, 0 ≤ w ∧ w ≤ u ∧ survival A W V p u t ≤
      A.rho * W.after V (post p u 1 ℓ) w + (1 - A.rho) * (u * V.c) := by
  obtain ⟨f, hf, heq⟩ := normalize A W V hp ht
  obtain ⟨j, _, hj⟩ := exists_max_image univ
    (fun e => W.after V (post p u 1 ℓ) (f e)) A.support
  refine ⟨f j, (hf j).1, (hf j).2, ?_⟩
  rw [heq, ← group_sum]
  apply sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (A.a0 e)
  split
  next he =>
    rw [h e he]
    exact hj e (mem_univ e)
  next he =>
    rw [le_antisymm (le_of_not_gt he) (A.ratio_nonneg e), post_zero]
    exact W.uniform_le V (hf e).1 (hf e).2

theorem group_wait {A : Device E} (W : Device Z) (V : Value I)
    {p : I → ℝ} {v ℓ : ℝ} (hp : OK p v) (h : Single A ℓ) :
    survival A W V p v (wait A v) =
      A.rho * W.after V (post p v 1 ℓ) v + (1 - A.rho) * (v * V.c) := by
  rw [normalize_wait A W V hp, ← group_sum]
  apply sum_congr rfl
  intro e _
  split
  next he => rw [h e he]
  next he =>
    rw [le_antisymm (le_of_not_gt he) (A.ratio_nonneg e), post_zero, W.uniform_wait V hp.1]

/-- The sufficient cases of Theorem 1. The positive support is under the unread row. -/
def Safe (A : Device E) (W : Device Z) : Prop :=
  W.peak ≤ 1 ∨ A.rho = 0 ∨
  (1 < W.peak ∧ 0 < A.rho ∧ (∃ ℓ, 0 < ℓ ∧ Single A ℓ) ∧
   (W.peak - 1) * (1 - A.mean) ≤ (A.mean - A.rho) * (1 - W.mean))

theorem small_peak {A : Device E} {W : Device Z} (V : Value I)
    {p : I → ℝ} {u : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t) (hr : W.peak ≤ 1) :
    survival A W V p u t ≤ survival A W V p u (wait A u) :=
  sum_le_sum fun e _ => W.wait_le_of_peak V (hp.post_ok (A.a0 e) (A.b0 e))
    (ht e).1 (ht e).2 hr

theorem no_positive {A : Device E} (W : Device Z) (V : Value I)
    {p : I → ℝ} {u : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t) (hr : A.rho = 0) :
    survival A W V p u t ≤ survival A W V p u (wait A u) := by
  have h : Single A 0 := fun e _ => A.ratio_zero_of_rho hr e
  obtain ⟨w, _, _, hub⟩ := group_upper W V hp ht h
  rw [group_wait W V hp h]
  simpa only [hr, zero_mul] using hub

theorem shifted_comparison {A : Device E} (W : Device Z) (V : Value I)
    {p : I → ℝ} {u w v d ℓ : ℝ} {t : E → ℝ} (hp : OK p u)
    (hℓ : 0 < ℓ) (h : Single A ℓ) (hw : 0 ≤ w) (hρ : 0 < A.rho)
    (hs : Shift W.peak W.mean A.rho ℓ u w v d)
    (hub : survival A W V p u t ≤
      A.rho * W.after V (post p u 1 ℓ) w + (1 - A.rho) * (u * V.c)) :
    survival A W V p u t ≤ survival A W V p v (wait A v) := by
  have hv := hw.trans hs.above
  have hpv := hp.lower hv hs.below
  have hu' : OK (post p u 1 ℓ) u := by
    simpa only [one_mul] using hp.post_ok zero_le_one hℓ.le
  have hv' : OK (post p v 1 ℓ) v := by
    simpa only [one_mul] using hpv.post_ok zero_le_one hℓ.le
  have hchange : ∀ i, post p v 1 ℓ i - v = post p u 1 ℓ i - w - d := by
    intro i
    unfold post
    rw [← hs.paid]
    ring
  have hg := W.after_gain V (hu'.lower hw (hs.above.trans hs.below))
    hv' hs.nonneg hs.tight.le hchange
  rw [group_wait W V hpv h]
  apply hub.trans
  linarith only [mul_le_mul_of_nonneg_left hg hρ.le,
    mul_le_mul_of_nonneg_right hs.covers V.c_nonneg]

/-- Local comparison at an arbitrary incoming history. No common reservation
or maximizing action on the adaptive side is required. -/
theorem replace_history {A : Device E} {W : Device Z} (safe : Safe A W)
    (V : Value I) {p : I → ℝ} {u : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t) :
    ∃ v, 0 ≤ v ∧ v ≤ u ∧ OK p v ∧ Valid A v (wait A v) ∧
      survival A W V p u t ≤ survival A W V p v (wait A v) := by
  rcases safe with hr | hz | ⟨hr, hρ, ⟨ℓ, hℓ, h⟩, test⟩
  · exact ⟨u, hp.1, le_rfl, hp, wait_valid A hp.1, small_peak V hp ht hr⟩
  · exact ⟨u, hp.1, le_rfl, hp, wait_valid A hp.1, no_positive W V hp ht hz⟩
  obtain ⟨w, hw, hwu, hub⟩ := group_upper W V hp ht h
  have hs := substitution hr W.mean_le_one hρ A.rho_le_one h.mean_eq test hwu
  have hv := hw.trans hs.above
  exact ⟨_, hv, hs.below, hp.lower hv hs.below, wait_valid A hv,
    shifted_comparison W V hp hℓ h hw hρ hs hub⟩

/-! First payments and substitution at the preceding delivery. -/

/-- New first reads in the gap plus new first reads in the continuation.
Already paid runs are absent from both summands. -/
def newReads (A : Device E) (W : Device Z) (V : Value I) (p : I → ℝ)
    (u : ℝ) (t : E → ℝ) : ℝ :=
  ∑ e, (A.a e * u - t e +
    ∑ z, (W.a z * t e -
      V.val (post (post p u (A.a e) (A.b e)) (t e) (W.a z) (W.b z)) (W.a z * t e)))

/-- First reads attributable to this history, including runs already paid on input i. -/
def firstReads (A : Device E) (W : Device Z) (V : Value I) (p : I → ℝ)
    (u : ℝ) (t : E → ℝ) (i : I) : ℝ :=
  p i - u + newReads A W V p u t

theorem newReads_eq (A : Device E) (W : Device Z) (V : Value I)
    (p : I → ℝ) (u : ℝ) (t : E → ℝ) :
    newReads A W V p u t = u - survival A W V p u t := by
  unfold newReads survival Device.after
  simp only [sum_sub_distrib, ← sum_mul, W.a1, one_mul, sum_add_distrib, A.a1]
  ring

theorem firstReads_eq (A : Device E) (W : Device Z) (V : Value I)
    (p : I → ℝ) (u : ℝ) (t : E → ℝ) (i : I) :
    firstReads A W V p u t i = p i - survival A W V p u t := by
  rw [firstReads, newReads_eq]
  ring

theorem joint_total (A : Device E) (W : Device Z) (p : I → ℝ)
    (u : ℝ) (t : E → ℝ) (i : I) :
    ∑ e, ∑ z, post (post p u (A.a e) (A.b e)) (t e) (W.a z) (W.b z) i = p i := by
  simp only [W.sum_post, A.sum_post]

theorem newReads_nonneg {A : Device E} (W : Device Z) (V : Value I)
    {p : I → ℝ} {u : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t) :
    0 ≤ newReads A W V p u t := by
  apply sum_nonneg
  intro e _
  have he := (hp.post_ok (A.a0 e) (A.b0 e)).lower (ht e).1 (ht e).2
  apply add_nonneg (sub_nonneg.mpr (ht e).2)
  exact sum_nonneg fun z _ => sub_nonneg.mpr (V.bounds (he.post_ok (W.a0 z) (W.b0 z))).2

/-- One preceding allocation constraint per history. The other children retain their
reservations. The data p, budget and siblings are fixed throughout the comparison. -/
def Fits (A : Device E) (p : H → I → ℝ) (budget siblings u : H → ℝ)
    (t : H → E → ℝ) : Prop :=
  ∀ h, OK (p h) (u h) ∧ siblings h + u h ≤ budget h ∧ Valid A (u h) (t h)

variable [Fintype H]

/-- Substitute at all entering histories at once. V h may vary across earlier records.
For each h it is common to all (e,z). The extra payment u h - v h is charged explicitly. -/
theorem global_replacement {A : Device E} {W : Device Z} (safe : Safe A W)
    (V : H → Value I) {p : H → I → ℝ} {budget siblings u : H → ℝ} {t : H → E → ℝ}
    (fit : Fits A p budget siblings u t) :
    ∃ v : H → ℝ, Fits A p budget siblings v (fun h => wait A (v h)) ∧
      (∀ h, v h ≤ u h ∧
        u h - v h + newReads A W (V h) (p h) (v h) (wait A (v h)) ≤
          newReads A W (V h) (p h) (u h) (t h)) ∧
      (∀ h i, firstReads A W (V h) (p h) (v h) (wait A (v h)) i ≤
        firstReads A W (V h) (p h) (u h) (t h) i) ∧
      (∀ i, ∑ h, firstReads A W (V h) (p h) (v h) (wait A (v h)) i ≤
        ∑ h, firstReads A W (V h) (p h) (u h) (t h) i) := by
  have loc := fun h => replace_history safe (V h) (fit h).1 (fit h).2.2
  let v := fun h => Classical.choose (loc h)
  have hv := fun h => Classical.choose_spec (loc h)
  have hcost : ∀ h i, firstReads A W (V h) (p h) (v h) (wait A (v h)) i ≤
      firstReads A W (V h) (p h) (u h) (t h) i := by
    intro h i
    rw [firstReads_eq, firstReads_eq]
    exact sub_le_sub_left (hv h).2.2.2.2 _
  refine ⟨v, ?_, ?_, hcost, fun i => sum_le_sum fun h _ => hcost h i⟩
  · intro h
    exact ⟨(hv h).2.2.1, (add_le_add_left (hv h).2.1 _).trans (fit h).2.1, (hv h).2.2.2.1⟩
  · intro h
    refine ⟨(hv h).2.1, ?_⟩
    rw [newReads_eq, newReads_eq, ← add_sub_assoc, sub_add_cancel]
    exact sub_le_sub_left (hv h).2.2.2.2 _

/-- The same simultaneous per-input budgets are attainable in either experiment
at the level of continuation values. No optimization over u is assumed attained. -/
theorem same_price_bounds {A : Device E} {W : Device Z} (safe : Safe A W)
    (V : H → Value I) (p : H → I → ℝ) (budget siblings : H → ℝ) (bound : I → ℝ) :
    (∃ u t, Fits A p budget siblings u t ∧
      ∀ i, ∑ h, firstReads A W (V h) (p h) (u h) (t h) i ≤ bound i) ↔
    (∃ v, Fits A p budget siblings v (fun h => wait A (v h)) ∧
      ∀ i, ∑ h, firstReads A W (V h) (p h) (v h) (wait A (v h)) i ≤ bound i) := by
  constructor
  · rintro ⟨u, t, fit, hcost⟩
    obtain ⟨v, hfit, _, _, hv⟩ := global_replacement safe V fit
    exact ⟨v, hfit, fun i => (hv i).trans (hcost i)⟩
  · rintro ⟨v, hfit, hcost⟩
    exact ⟨v, fun h => wait A (v h), hfit, hcost⟩

/-! Realization of the interface by finite trees of Chapter 3.
A fork emits a child y, then draws that child's device before the next decision.
A trivial device can stand at a leaf. The continuation after y is independent of z.
All plan variables below are masses, never conditional probabilities. -/

structure Fork (I : Type) where
  Y : Type
  Z : Y → Type
  [fy : Fintype Y]
  [fz : ∀ y, Fintype (Z y)]
  q : I → Y → ℝ
  q0 : ∀ i y, 0 ≤ q i y
  q1 : ∀ i, ∑ y, q i y = 1
  dev : ∀ y, Device (Z y)

attribute [instance] Fork.fy Fork.fz

namespace Fork

variable (D : Fork I)

def mass (p : I → ℝ) (y : D.Y) : I → ℝ := fun i => p i * D.q i y

def arrive (p : I → ℝ) (d : D.Y → ℝ) (y : D.Y) (z : D.Z y) : I → ℝ :=
  post (D.mass p y) (d y) ((D.dev y).a z) ((D.dev y).b z)

def supply (d : D.Y → ℝ) (y : D.Y) (z : D.Z y) : ℝ := (D.dev y).a z * d y

theorem child_ok {p : I → ℝ} {d : D.Y → ℝ} {y : D.Y}
    (h : OK (D.mass p y) (d y)) (z : D.Z y) :
    OK (D.arrive p d y z) (D.supply d y z) :=
  h.post_ok ((D.dev y).a0 z) ((D.dev y).b0 z)

theorem residual (p : I → ℝ) (d : D.Y → ℝ) (i : I) :
    ∑ y, (D.mass p y i - d y) = p i - ∑ y, d y := by
  simp only [mass, sum_sub_distrib, ← mul_sum, D.q1, mul_one]

theorem sum_supply (d : D.Y → ℝ) (y : D.Y) : ∑ z, D.supply d y z = d y := by
  simp only [supply, ← sum_mul, (D.dev y).a1, one_mul]

end Fork

inductive Tree (I : Type) : Type 1
  | leaf
  | node (D : Fork I) (next : D.Y → Tree I)

namespace Tree

/-- Exact survival of a feasible plan. At a fork, d is the vector of reservations
at delivery. The continuation plans and their survivals g can depend on both y and z. -/
def Runs : Tree I → (I → ℝ) → ℝ → ℝ → Prop
  | leaf, _, s, r => r = s
  | node D next, p, s, r =>
      ∃ (d : D.Y → ℝ) (g : ∀ y, D.Z y → ℝ),
        (∑ y, d y) ≤ s ∧ (∀ y, OK (D.mass p y) (d y)) ∧
        (∀ y z, (next y).Runs (D.arrive p d y z) (D.supply d y z) (g y z)) ∧
        r = ∑ y, ∑ z, g y z

variable (T : Tree I) {p q : I → ℝ} {s t r r' : ℝ}

theorem bounds (hp : OK p s) (h : T.Runs p s r) : 0 ≤ r ∧ r ≤ s := by
  induction T generalizing p s r with
  | leaf =>
    rw [Runs] at h
    exact h.symm ▸ (show 0 ≤ s ∧ s ≤ s from ⟨hp.1, le_rfl⟩)
  | node D next ih =>
    rw [Runs] at h
    obtain ⟨d, g, hd, hm, hg, rfl⟩ := h
    have hb := fun y z => ih y (D.child_ok (hm y) z) (hg y z)
    refine ⟨sum_nonneg fun y _ => sum_nonneg fun z _ => (hb y z).1, le_trans ?_ hd⟩
    apply sum_le_sum
    intro y _
    exact (sum_le_sum fun z _ => (hb y z).2).trans (D.sum_supply d y).le

theorem exists_run (hp : OK p s) : ∃ r, T.Runs p s r := by
  induction T generalizing p s with
  | leaf => exact ⟨s, by rw [Runs]⟩
  | node D next ih =>
    let d : D.Y → ℝ := fun _ => 0
    have hm : ∀ y, OK (D.mass p y) (d y) := fun y =>
      ⟨le_rfl, fun i => mul_nonneg (hp.1.trans (hp.2 i)) (D.q0 i y)⟩
    have hr := fun y z => ih y (D.child_ok (hm y) z)
    let g := fun y z => Classical.choose (hr y z)
    refine ⟨∑ y, ∑ z, g y z, ?_⟩
    rw [Runs]
    exact ⟨d, g, by simpa only [d, sum_const_zero] using hp.1, hm,
      fun y z => Classical.choose_spec (hr y z), rfl⟩

theorem scale {a : ℝ} (ha : 0 ≤ a) (h : T.Runs p s r) :
    T.Runs (fun i => a * p i) (a * s) (a * r) := by
  induction T generalizing p s r with
  | leaf => simp only [Runs] at h ⊢; rw [h]
  | node D next ih =>
    rw [Runs] at h ⊢
    obtain ⟨d, g, hd, hm, hg, rfl⟩ := h
    refine ⟨fun y => a * d y, fun y z => a * g y z, ?_, ?_, ?_, ?_⟩
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hd ha
    · intro y
      refine ⟨mul_nonneg ha (hm y).1, fun i => ?_⟩
      rw [Fork.mass, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hm y).2 i) ha
    · intro y z
      have h' := ih y (hg y z)
      convert h' using 1
      · funext i
        unfold Fork.arrive post Fork.mass
        ring
      · unfold Fork.supply
        ring
    · simp only [mul_sum]

theorem add (h : T.Runs p s r) (h' : T.Runs q t r') :
    T.Runs (fun i => p i + q i) (s + t) (r + r') := by
  induction T generalizing p s r q t r' with
  | leaf => simp only [Runs] at h h' ⊢; rw [h, h']
  | node D next ih =>
    rw [Runs] at h h' ⊢
    obtain ⟨d, g, hd, hm, hg, rfl⟩ := h
    obtain ⟨d', g', hd', hm', hg', rfl⟩ := h'
    refine ⟨fun y => d y + d' y, fun y z => g y z + g' y z, ?_, ?_, ?_, ?_⟩
    · rw [sum_add_distrib]
      exact add_le_add hd hd'
    · intro y
      refine ⟨add_nonneg (hm y).1 (hm' y).1, fun i => ?_⟩
      rw [Fork.mass, add_mul]
      exact add_le_add ((hm y).2 i) ((hm' y).2 i)
    · intro y z
      have h' := ih y (hg y z) (hg' y z)
      convert h' using 1
      · funext i
        unfold Fork.arrive post Fork.mass
        ring
      · unfold Fork.supply
        ring
    · simp only [sum_add_distrib]

theorem enlarge (h : T.Runs p s r) (hqin : ∀ i, p i ≤ q i) (hst : s ≤ t) :
    ∃ r', T.Runs q t r' ∧ r ≤ r' := by
  induction T generalizing p s r q t with
  | leaf =>
    rw [Runs] at h
    exact ⟨t, by rw [Runs], h.le.trans hst⟩
  | node D next ih =>
    rw [Runs] at h
    obtain ⟨d, g, hd, hm, hg, rfl⟩ := h
    have hm' (y : D.Y) (i : I) : D.mass p y i ≤ D.mass q y i :=
      mul_le_mul_of_nonneg_right (hqin i) (D.q0 i y)
    have hq' (y : D.Y) (z : D.Z y) (i : I) :
        D.arrive p d y z i ≤ D.arrive q d y z i :=
      add_le_add_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hm' y i) (d y)) ((D.dev y).b0 z)) _
    have hr := fun y z => ih y (hg y z) (hq' y z) le_rfl
    let g' := fun y z => Classical.choose (hr y z)
    refine ⟨∑ y, ∑ z, g' y z, ?_, sum_le_sum fun y _ =>
      sum_le_sum fun z _ => (Classical.choose_spec (hr y z)).2⟩
    rw [Runs]
    exact ⟨d, g', hd.trans hst, fun y => ⟨(hm y).1,
      fun i => ((hm y).2 i).trans (hm' y i)⟩,
      fun y z => (Classical.choose_spec (hr y z)).1, rfl⟩

/-! Attainment. With s ≤ C, all d and g at a fork lie in [0,C].
Projecting out these compact coordinates preserves closedness. Input masses
need no uniform bound, and compactness of the set of input indices is never used. -/

abbrev Box (D : Fork I) (C : ℝ) :=
  (D.Y → Set.Icc (0 : ℝ) C) × (∀ y, D.Z y → Set.Icc (0 : ℝ) C)

def reserve {D : Fork I} {C : ℝ} (b : Box D C) (y : D.Y) : ℝ := (b.1 y).val

def score {D : Fork I} {C : ℝ} (b : Box D C) (y : D.Y) (z : D.Z y) : ℝ := (b.2 y z).val

theorem boxed (D : Fork I) (next : D.Y → Tree I) (C : ℝ) :
    s ≤ C ∧ (node D next).Runs p s r ↔
      ∃ b : Box D C, s ≤ C ∧ (∑ y, reserve b y) ≤ s ∧
        (∀ y, OK (D.mass p y) (reserve b y)) ∧
        (∀ y z, D.supply (reserve b) y z ≤ C ∧
          (next y).Runs (D.arrive p (reserve b) y z) (D.supply (reserve b) y z) (score b y z)) ∧
        r = ∑ y, ∑ z, score b y z := by
  rw [Runs]
  constructor
  · rintro ⟨hs, d, g, hd, hm, hg, he⟩
    have hdc (y : D.Y) : d y ≤ C :=
      (single_le_sum (f := d) (fun j _ => (hm j).1) (mem_univ y)).trans (hd.trans hs)
    have hsc (y : D.Y) (z : D.Z y) : D.supply d y z ≤ C := by
      have h := single_le_sum (f := D.supply d y)
        (fun j _ => (D.child_ok (hm y) j).1) (mem_univ z)
      exact h.trans ((D.sum_supply d y).le.trans (hdc y))
    have hgc (y : D.Y) (z : D.Z y) : g y z ∈ Set.Icc (0 : ℝ) C := by
      have h := (next y).bounds (D.child_ok (hm y) z) (hg y z)
      exact ⟨h.1, h.2.trans (hsc y z)⟩
    exact ⟨⟨fun y => ⟨d y, (hm y).1, hdc y⟩, fun y z => ⟨g y z, hgc y z⟩⟩,
      hs, hd, hm, fun y z => ⟨hsc y z, hg y z⟩, he⟩
  · rintro ⟨b, hs, hd, hm, hg, he⟩
    exact ⟨hs, reserve b, score b, hd, hm, fun y z => (hg y z).2, he⟩

private theorem closed_and {X : Type} [TopologicalSpace X] {P Q : X → Prop}
    (hp : IsClosed {x | P x}) (hq : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  hp.inter hq

private theorem closed_all {X J : Type} [TopologicalSpace X] {P : X → J → Prop}
    (hp : ∀ j, IsClosed {x | P x j}) : IsClosed {x | ∀ j, P x j} := by
  rw [show {x | ∀ j, P x j} = ⋂ j, {x | P x j} by ext; simp only [Set.mem_setOf, Set.mem_iInter]]
  exact isClosed_iInter hp

private theorem closed_some {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    [CompactSpace B] {P : X → B → Prop}
    (hp : IsClosed {a : X × B | P a.1 a.2}) : IsClosed {x | ∃ b, P x b} := by
  have h := isClosedMap_fst_of_compactSpace _ hp
  rwa [show Prod.fst '' {a : X × B | P a.1 a.2} = {x | ∃ b, P x b} by
    ext x
    constructor
    · rintro ⟨⟨_, b⟩, hb, rfl⟩
      exact ⟨b, hb⟩
    · rintro ⟨b, hb⟩
      exact ⟨(x, b), hb, rfl⟩] at h

theorem closed_runs (C : ℝ) {X : Type} [TopologicalSpace X] (p : X → I → ℝ)
    (s r : X → ℝ) (hp : ∀ i, Continuous fun x => p x i)
    (hs : Continuous s) (hr : Continuous r) :
    IsClosed {x | s x ≤ C ∧ T.Runs (p x) (s x) (r x)} := by
  induction T generalizing X with
  | leaf =>
    simp only [Runs]
    exact closed_and (isClosed_le hs continuous_const) (isClosed_eq hr hs)
  | node D next ih =>
    simp only [boxed D next C]
    apply closed_some
    have hd (y : D.Y) : Continuous (fun a : X × Box D C => reserve a.2 y) :=
      continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd.fst)
    have hg (y : D.Y) (z : D.Z y) : Continuous (fun a : X × Box D C => score a.2 y z) :=
      continuous_subtype_val.comp ((continuous_apply z).comp
        ((continuous_apply y).comp continuous_snd.snd))
    have hm (y : D.Y) (i : I) :
        Continuous (fun a : X × Box D C => D.mass (p a.1) y i) :=
      ((hp i).comp continuous_fst).mul continuous_const
    refine closed_and (isClosed_le (hs.comp continuous_fst) continuous_const) ?_
    refine closed_and (isClosed_le (continuous_finset_sum _ fun y _ => hd y)
      (hs.comp continuous_fst)) ?_
    refine closed_and (closed_all fun y =>
      closed_and (isClosed_le continuous_const (hd y))
        (closed_all fun i => isClosed_le (hd y) (hm y i))) ?_
    refine closed_and ?_ (isClosed_eq (hr.comp continuous_fst)
      (continuous_finset_sum _ fun y _ => continuous_finset_sum _ fun z _ => hg y z))
    refine closed_all fun y => closed_all fun z => ?_
    apply ih y
    · intro i
      exact (continuous_const.mul (hd y)).add
        (continuous_const.mul ((hm y i).sub (hd y)))
    · exact continuous_const.mul (hd y)
    · exact hg y z

theorem optimal (hp : OK p s) :
    IsGreatest {r | T.Runs p s r} (sSup {r | T.Runs p s r}) := by
  have hcl : IsClosed {r | T.Runs p s r} := by
    simpa only [le_refl, true_and] using T.closed_runs s (fun _ : ℝ => p)
      (fun _ => s) id (fun _ => continuous_const) continuous_const continuous_id
  have hc : IsCompact {r | T.Runs p s r} :=
    isCompact_Icc.of_isClosed_subset hcl (fun _ hr => T.bounds hp hr)
  obtain ⟨r, hr⟩ := hc.exists_isGreatest (T.exists_run hp)
  rw [hr.csSup_eq]
  exact hr

/-- The actual maximum of the flow problem satisfies every law used above. -/
def value : Value I where
  val p s := sSup {r | T.Runs p s r}
  bounds hp := T.bounds hp (T.optimal hp).1
  scale := by
    intro p s hp a ha
    have hp' : OK (fun i => a * p i) (a * s) :=
      ⟨mul_nonneg ha hp.1, fun i => mul_le_mul_of_nonneg_left (hp.2 i) ha⟩
    have h := T.optimal hp
    have h' := T.optimal hp'
    apply le_antisymm _ (h'.2 (T.scale ha h.1))
    rcases ha.eq_or_lt with ha0 | ha'
    · have hb := (T.bounds hp' h'.1).2
      simpa only [← ha0, zero_mul] using hb
    have hs := T.scale (inv_nonneg.mpr ha) h'.1
    have he : a⁻¹ * (a * s) = s := inv_mul_cancel_left₀ ha'.ne' s
    have he' : (fun i => a⁻¹ * (a * p i)) = p := by
      funext i
      exact inv_mul_cancel_left₀ ha'.ne' _
    rw [he, he'] at hs
    have hmul := mul_le_mul_of_nonneg_left (h.2 hs) ha
    rwa [mul_inv_cancel_left₀ ha'.ne'] at hmul
  add := by
    intro p s q t hp hq
    have hpq : OK (fun i => p i + q i) (s + t) :=
      ⟨add_nonneg hp.1 hq.1, fun i => add_le_add (hp.2 i) (hq.2 i)⟩
    exact (T.optimal hpq).2 (T.add (T.optimal hp).1 (T.optimal hq).1)
  mono := by
    intro p s q t hp hq hin hst
    obtain ⟨r, hr, hle⟩ := T.enlarge (T.optimal hp).1 hin hst
    exact hle.trans ((T.optimal hq).2 hr)

theorem realized (hp : OK p s) :
    T.Runs p s (T.value.val p s) ∧ ∀ r, T.Runs p s r → r ≤ T.value.val p s :=
  ⟨(T.optimal hp).1, fun _ h => (T.optimal hp).2 h⟩

end Tree

/-- A feasible continuation choice separately on each joint report. -/
def Plays (A : Device E) (W : Device Z) (T : Tree I) (p : I → ℝ) (u : ℝ)
    (t : E → ℝ) (g : E → Z → ℝ) : Prop :=
  ∀ e z, T.Runs (post (post p u (A.a e) (A.b e)) (t e) (W.a z) (W.b z))
    (W.a z * t e) (g e z)

theorem best_play {A : Device E} (W : Device Z) (T : Tree I)
    {p : I → ℝ} {u : ℝ} {t : E → ℝ} (hp : OK p u) (ht : Valid A u t) :
    ∃ g, Plays A W T p u t g ∧ survival A W T.value p u t = ∑ e, ∑ z, g e z ∧
      ∀ g', Plays A W T p u t g' → (∑ e, ∑ z, g' e z) ≤ survival A W T.value p u t := by
  have hb (e : E) (z : Z) := T.realized
    (((hp.post_ok (A.a0 e) (A.b0 e)).lower (ht e).1 (ht e).2).post_ok (W.a0 z) (W.b0 z))
  exact ⟨fun e z => T.value.val
    (post (post p u (A.a e) (A.b e)) (t e) (W.a z) (W.b z)) (W.a z * t e),
    fun e z => (hb e z).1, rfl, fun g' h => sum_le_sum fun e _ =>
      sum_le_sum fun z _ => (hb e z).2 _ (h e z)⟩

/-- No abstract continuation laws in the hypotheses. Given any feasible adaptive
flow, produce feasible bundled flows for all histories, with no greater first-read
mass on any input. The old flow need not be optimal, even within a single record. -/
theorem tree_replacement {A : Device E} {W : Device Z} (safe : Safe A W)
    (T : H → Tree I) {p : H → I → ℝ} {budget siblings u : H → ℝ} {t : H → E → ℝ}
    {g : H → E → Z → ℝ} (fit : Fits A p budget siblings u t)
    (play : ∀ h, Plays A W (T h) (p h) (u h) (t h) (g h)) :
    ∃ (v : H → ℝ) (g' : H → E → Z → ℝ),
      Fits A p budget siblings v (fun h => wait A (v h)) ∧
      (∀ h, v h ≤ u h ∧ Plays A W (T h) (p h) (v h) (wait A (v h)) (g' h) ∧
        (∑ e, ∑ z, g h e z) ≤ ∑ e, ∑ z, g' h e z) ∧
      ∀ i, (∑ h, (p h i - ∑ e, ∑ z, g' h e z)) ≤ ∑ h, (p h i - ∑ e, ∑ z, g h e z) := by
  obtain ⟨v, hfit, hc, _, _⟩ := global_replacement safe (fun h => (T h).value) fit
  have hbest := fun h => best_play W (T h) (hfit h).1 (hfit h).2.2
  let g' := fun h => Classical.choose (hbest h)
  have hb := fun h => Classical.choose_spec (hbest h)
  have hle (h : H) : (∑ e, ∑ z, g h e z) ≤ ∑ e, ∑ z, g' h e z := by
    obtain ⟨_, _, _, hold⟩ := best_play W (T h) (fit h).1 (fit h).2.2
    apply (hold _ (play h)).trans
    change _ ≤ ∑ e, ∑ z, Classical.choose (hbest h) e z
    rw [← (hb h).2.1]
    have hcost := (hc h).2
    rw [newReads_eq, newReads_eq, ← add_sub_assoc, sub_add_cancel] at hcost
    exact (sub_le_sub_iff_left _).mp hcost
  exact ⟨v, g', hfit, fun h => ⟨(hc h).1, (hb h).1, hle h⟩,
    fun i => sum_le_sum fun h _ => sub_le_sub_left (hle h) (p h i)⟩

/-- Exact equality of all feasible first-read bounds, now quantified over actual
flows on the continuation trees. This also identifies any least common bound. -/
theorem tree_price_bounds {A : Device E} {W : Device Z} (safe : Safe A W)
    (T : H → Tree I) (p : H → I → ℝ) (budget siblings : H → ℝ) (bound : I → ℝ) :
    (∃ (u : H → ℝ) (t : H → E → ℝ) (g : H → E → Z → ℝ), Fits A p budget siblings u t ∧
      (∀ h, Plays A W (T h) (p h) (u h) (t h) (g h)) ∧
      ∀ i, (∑ h, (p h i - ∑ e, ∑ z, g h e z)) ≤ bound i) ↔
    (∃ (v : H → ℝ) (g : H → E → Z → ℝ), Fits A p budget siblings v (fun h => wait A (v h)) ∧
      (∀ h, Plays A W (T h) (p h) (v h) (wait A (v h)) (g h)) ∧
      ∀ i, (∑ h, (p h i - ∑ e, ∑ z, g h e z)) ≤ bound i) := by
  constructor
  · rintro ⟨u, t, g, fit, play, hcost⟩
    obtain ⟨v, g', hfit, hv, hc⟩ := tree_replacement safe T fit play
    exact ⟨v, g', hfit, fun h => (hv h).2.1, fun i => (hc i).trans (hcost i)⟩
  · rintro ⟨v, g, fit, play, hcost⟩
    exact ⟨v, fun h => wait A (v h), g, fit, play, hcost⟩

/-- One final delivery. A report at a leaf cannot affect survival. -/
theorem last_delivery (D : Fork I) (p : I → ℝ) (s r : ℝ) :
    (Tree.node D (fun _ => .leaf)).Runs p s r ↔
      ∃ d : D.Y → ℝ, (∑ y, d y) ≤ s ∧ (∀ y, OK (D.mass p y) (d y)) ∧ r = ∑ y, d y := by
  simp only [Tree.Runs]
  constructor
  · rintro ⟨d, g, hd, hm, hg, hr⟩
    exact ⟨d, hd, hm, by simp only [hr, hg, D.sum_supply]⟩
  · rintro ⟨d, hd, hm, hr⟩
    exact ⟨d, D.supply d, hd, hm, fun _ _ => rfl, by simp only [hr, D.sum_supply]⟩

/-! A sharp boundary check. Both rows have singular mass, L can vanish,
and (3) holds at equality. Keeping u fixed would make the conclusion false. -/

namespace Boundary

def row (x y z : ℝ) : Fin 3 → ℝ
  | 0 => x
  | 1 => y
  | 2 => z

def A : Device (Fin 3) where
  a := row (1/4) (3/4) 0
  b := row (3/4) 0 (1/4)
  a0 := by intro i; fin_cases i <;> norm_num [row]
  b0 := by intro i; fin_cases i <;> norm_num [row]
  a1 := by norm_num [Fin.sum_univ_three, row]
  b1 := by norm_num [Fin.sum_univ_three, row]

def W : Device (Fin 3) where
  a := row (1/2) (1/2) 0
  b := row 0 (3/4) (1/4)
  a0 := by intro i; fin_cases i <;> norm_num [row]
  b0 := by intro i; fin_cases i <;> norm_num [row]
  a1 := by norm_num [Fin.sum_univ_three, row]
  b1 := by norm_num [Fin.sum_univ_three, row]

theorem at_threshold : W.peak = 3 / 2 ∧ A.rho = 1 / 4 ∧
    A.mean = 3 / 4 ∧ W.mean = 3 / 4 := by
  refine ⟨le_antisymm ?_ ?_, ?_, ?_, ?_⟩
  · apply Finset.sup'_le
    intro z _
    fin_cases z <;> norm_num [W, Device.ratio, row]
  · exact le_trans (by norm_num [W, Device.ratio, row] : (3 : ℝ) / 2 ≤ W.ratio 1)
      (W.le_peak 1)
  all_goals norm_num [Device.rho, Device.weight, Device.mean, Device.ratio,
    A, W, Fin.sum_univ_three, row]

theorem safe : Safe A W := by
  obtain ⟨hr, hp, he, hn⟩ := at_threshold
  refine Or.inr (Or.inr ⟨by rw [hr]; norm_num, by rw [hp]; norm_num,
    ⟨3, by norm_num, ?_⟩, ?_⟩)
  · intro e
    fin_cases e <;> norm_num [A, Device.ratio, row]
  · rw [hr, hp, he, hn]
    norm_num

abbrev lastFork : Fork Bool where
  Y := Fin 3
  Z := fun _ => Fin 3
  q := fun i => if i then row (1/8) 0 (7/8) else row (1/2) (1/2) 0
  q0 := by intro i y; cases i <;> fin_cases y <;> norm_num [row]
  q1 := by intro i; cases i <;> norm_num [Fin.sum_univ_three, row]
  dev := fun _ => W

def finalTree : Tree Bool := .node lastFork (fun _ => .leaf)

def overlap (p : Bool → ℝ) (s : ℝ) : ℝ := min s (min (p false / 2) (p true / 8))

theorem final_value {p : Bool → ℝ} {s : ℝ} (hp : OK p s) :
    finalTree.value.val p s = overlap p s := by
  have h := finalTree.realized hp
  have hsum (d : lastFork.Y → ℝ) : (∑ y, d y) = d 0 + d 1 + d 2 := Fin.sum_univ_three d
  apply le_antisymm
  · obtain ⟨d, hd, hm, he⟩ := (last_delivery lastFork p s _).mp h.1
    rw [he]
    refine le_min hd ?_
    have h1 := (hm 1).2 true
    have h2 := (hm 2).2 false
    have h0 := (hm 0).2 false
    have h0' := (hm 0).2 true
    norm_num [Fork.mass, lastFork, row] at h1 h2 h0 h0'
    rw [hsum]
    apply le_min <;> linarith only [h0, h0', h1, h2]
  · have h0 := hp.1.trans (hp.2 false)
    have h1 := hp.1.trans (hp.2 true)
    have hn : 0 ≤ overlap p s := le_min hp.1
      (le_min (by linarith only [h0]) (by linarith only [h1]))
    apply h.2
    apply (last_delivery lastFork p s _).mpr
    let d := row (overlap p s) 0 0
    have hd : (∑ y : lastFork.Y, d y) = overlap p s := by rw [hsum]; simp [d, row]
    refine ⟨d, hd.le.trans (min_le_left _ _), ?_, hd.symm⟩
    have h2 : overlap p s ≤ p false / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : overlap p s ≤ p true / 8 := (min_le_right _ _).trans (min_le_right _ _)
    change ∀ y : Fin 3, OK (lastFork.mass p y) (d y)
    intro y
    constructor
    · fin_cases y <;> simp [d, row, hn]
    · intro i
      fin_cases y <;> cases i <;> norm_num [d, Fork.mass, lastFork, row] <;>
        linarith only [h0, h1, h2, h3]

def p (i : Bool) : ℝ := if i then 1 else 1/2

def adaptive : Fin 3 → ℝ := row (3/32) (3/8) 0

theorem legal : OK p (1/2) ∧ Valid A (1/2) adaptive ∧
    OK p (27/56) ∧ (27 : ℝ)/56 ≤ 1/2 := by
  refine ⟨⟨by norm_num, ?_⟩, ?_, ⟨by norm_num, ?_⟩, by norm_num⟩
  · intro i; cases i <;> norm_num [p]
  · intro e; fin_cases e <;> norm_num [adaptive, A, row]
  · intro i; cases i <;> norm_num [p]

def amount (u : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  ∑ e, ∑ z, overlap (post (post p u (A.a e) (A.b e)) (t e) (W.a z) (W.b z))
    (W.a z * t e)

theorem evaluate {u : ℝ} {t : Fin 3 → ℝ} (hp : OK p u) (ht : Valid A u t) :
    survival A W finalTree.value p u t = amount u t := by
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro z _
  exact final_value (((hp.post_ok (A.a0 e) (A.b0 e)).lower (ht e).1 (ht e).2).post_ok
    (W.a0 z) (W.b0 z))

theorem adaptive_score : survival A W finalTree.value p (1/2) adaptive = 45/512 := by
  rw [evaluate legal.1 legal.2.1]
  norm_num [amount, Fin.sum_univ_three, A, W, post, p, row, adaptive, overlap, min_def]

theorem fixed_score : survival A W finalTree.value p (1/2) (wait A (1/2)) = 44/512 := by
  rw [evaluate legal.1 (wait_valid A legal.1.1)]
  norm_num [amount, Fin.sum_univ_three, A, W, post, p, row, wait, overlap, min_def]

theorem shifted_score : survival A W finalTree.value p (27/56) (wait A (27/56)) = 45/512 := by
  rw [evaluate legal.2.2.1 (wait_valid A legal.2.2.1.1)]
  norm_num [amount, Fin.sum_univ_three, A, W, post, p, row, wait, overlap, min_def]

theorem fixed_supply_fails :
    Safe A W ∧ OK p (1/2) ∧ Valid A (1/2) adaptive ∧
    survival A W finalTree.value p (1/2) (wait A (1/2)) <
      survival A W finalTree.value p (1/2) adaptive ∧
    survival A W finalTree.value p (1/2) adaptive =
      survival A W finalTree.value p (27/56) (wait A (27/56)) := by
  refine ⟨safe, legal.1, legal.2.1, ?_, adaptive_score.trans shifted_score.symm⟩
  rw [fixed_score, adaptive_score]
  norm_num

end Boundary
end BundleSafe

#print axioms BundleSafe.Device.peak_attained
#print axioms BundleSafe.Device.lost_mass
#print axioms BundleSafe.equation_four
#print axioms BundleSafe.substitution
#print axioms BundleSafe.replace_history
#print axioms BundleSafe.global_replacement
#print axioms BundleSafe.same_price_bounds
#print axioms BundleSafe.Tree.realized
#print axioms BundleSafe.tree_replacement
#print axioms BundleSafe.tree_price_bounds
#print axioms BundleSafe.Boundary.fixed_supply_fails
