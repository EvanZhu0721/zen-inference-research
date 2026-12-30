import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section

namespace M3Move

/-!
A finite binary query tree, conditional input laws and an independent
fair auxiliary law. The number of coordinates and scale of the sign
are arbitrary until the final application to recursive majority of three.
-/

variable {I Ω : Type*}

abbrev Likelihood (I : Type*) := I → Bool → ℝ

def Valid (l : Likelihood I) : Prop := ∀ i b, 0 ≤ l i b

def d (l : Likelihood I) (i : I) : ℝ := (l i false + l i true) / 2

/-- Lean assigns zero to division by zero. The probabilistic interpretation
    of this quantity will only be used on positive-mass events. -/
def post (r : ℝ) (l : Likelihood I) (i : I) : ℝ :=
  r * (l i true - l i false) / (l i false + l i true)

def cube (r : ℝ) (s : I → ℝ) : Prop := ∀ i, -r ≤ s i ∧ s i ≤ r

def shape (r : ℝ) (s : I → ℝ) : Likelihood I :=
  fun i b => if b then r + s i else r - s i

def scale (c : I → ℝ) (l : Likelihood I) : Likelihood I :=
  fun i b => c i * l i b

variable {l u v : Likelihood I} {r : ℝ} {j : I}

theorem Valid.d_nonneg (hl : Valid l) (i : I) : 0 ≤ d l i :=
  div_nonneg (add_nonneg (hl i false) (hl i true)) (by norm_num)

theorem Valid.null_pair (hl : Valid l) {i : I} (h : d l i = 0) :
    l i false = 0 ∧ l i true = 0 := by
  unfold d at h
  constructor <;> linarith [hl i false, hl i true]

theorem Valid.moment (hl : Valid l) (r : ℝ) (i : I) :
    d l i * post r l i = r * (l i true - l i false) / 2 := by
  by_cases h : l i false + l i true = 0
  · obtain ⟨h₀, h₁⟩ := hl.null_pair (i := i) (by simp [d, h])
    simp [d, post, h₀, h₁]
  · unfold d post
    rw [div_mul_eq_mul_div, mul_div_cancel₀ _ h]

theorem Valid.in_cube (hl : Valid l) (hr : 0 ≤ r) : cube r (post r l) := by
  intro i
  rcases (add_nonneg (hl i false) (hl i true)).eq_or_lt with h | h
  · simp only [post, ← h, div_zero]
    exact ⟨neg_nonpos.mpr hr, hr⟩
  · unfold post
    rw [le_div_iff h, div_le_iff h]
    constructor <;> linarith [mul_nonneg hr (hl i false), mul_nonneg hr (hl i true)]

/-- No positivity of the transcript is needed for this inverse. -/
theorem Valid.reconstruct (hl : Valid l) (hr : 0 < r) :
    scale (fun i => d l i / r) (shape r (post r l)) = l := by
  funext i b
  unfold scale shape
  rw [div_mul_eq_mul_div, div_eq_iff hr.ne']
  have h := hl.moment r i
  unfold d at h ⊢
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith

variable [Fintype I]

def mass (l : Likelihood I) : ℝ := ∏ i, d l i

theorem Valid.mass_nonneg (hl : Valid l) : 0 ≤ mass l :=
  prod_nonneg fun i _ => hl.d_nonneg i

theorem Valid.mass_zero_iff (hl : Valid l) :
    mass l = 0 ↔ ∃ i, l i false = 0 ∧ l i true = 0 := by
  rw [mass, prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hl.null_pair hi⟩
  · rintro ⟨i, h₀, h₁⟩
    exact ⟨i, mem_univ _, by simp [d, h₀, h₁]⟩

/-- Only the active pair is partitioned. Both inactive likelihoods are copied. -/
structure Split (j : I) (l u v : Likelihood I) : Prop where
  left : Valid u
  right : Valid v
  active : ∀ b, u j b + v j b = l j b
  fixed : ∀ i, i ≠ j → u i = l i ∧ v i = l i

namespace Split

theorem parent (h : Split j l u v) : Valid l := by
  intro i b
  by_cases e : i = j
  · subst i
    rw [← h.active]
    exact add_nonneg (h.left j b) (h.right j b)
  · rw [← (h.fixed i e).1]
    exact h.left i b

theorem unchanged (h : Split j l u v) (r : ℝ) {i : I} (hi : i ≠ j) :
    post r u i = post r l i ∧ post r v i = post r l i := by
  simp [post, (h.fixed i hi).1, (h.fixed i hi).2]

theorem split_d (h : Split j l u v) : d u j + d v j = d l j := by
  unfold d
  linarith [h.active false, h.active true]

variable [DecidableEq I]

theorem factor (h : Split j l u v) :
    ∃ w : ℝ, mass l = d l j * w ∧ mass u = d u j * w ∧ mass v = d v j * w := by
  refine ⟨∏ i ∈ univ.erase j, d l i, (mul_prod_erase _ _ (mem_univ j)).symm, ?_, ?_⟩
  · rw [mass, ← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    exact prod_congr rfl fun i hi => by simp [d, (h.fixed i (mem_erase.mp hi).1).1]
  · rw [mass, ← mul_prod_erase _ _ (mem_univ j)]
    congr 1
    exact prod_congr rfl fun i hi => by simp [d, (h.fixed i (mem_erase.mp hi).1).2]

theorem conserve (h : Split j l u v) : mass u + mass v = mass l := by
  obtain ⟨w, hl, hu, hv⟩ := h.factor
  rw [hu, hv, ← add_mul, h.split_d, hl]

theorem null_children (h : Split j l u v) (hz : mass l = 0) :
    mass u = 0 ∧ mass v = 0 := by
  have he := h.conserve
  constructor <;> linarith [h.left.mass_nonneg, h.right.mass_nonneg]

/-- The unconditional identity includes impossible parents and children. -/
theorem raw_mean (h : Split j l u v) (r : ℝ) (i : I) :
    mass u * post r u i + mass v * post r v i = mass l * post r l i := by
  by_cases e : i = j
  · subst i
    obtain ⟨w, hl, hu, hv⟩ := h.factor
    rw [hu, hv, hl, mul_right_comm (d u j), mul_right_comm (d v j),
        mul_right_comm (d l j), h.left.moment, h.right.moment, h.parent.moment,
        ← h.active true, ← h.active false]
    ring
  · rw [(h.unchanged r e).1, (h.unchanged r e).2, ← add_mul, h.conserve]

theorem normalized (h : Split j l u v) (hp : 0 < mass l) :
    0 ≤ mass u / mass l ∧ 0 ≤ mass v / mass l ∧
    mass u / mass l + mass v / mass l = 1 := by
  refine ⟨div_nonneg h.left.mass_nonneg hp.le, div_nonneg h.right.mass_nonneg hp.le, ?_⟩
  rw [← add_div, h.conserve, div_self hp.ne']

/-- The global branch weights are precisely the local Bayes weights.
    A positive parent, rather than positive children, licenses cancellation. -/
theorem active_weights (h : Split j l u v) (hp : 0 < mass l) :
    0 < d l j ∧ mass u / mass l = d u j / d l j ∧ mass v / mass l = d v j / d l j := by
  obtain ⟨w, hl, hu, hv⟩ := h.factor
  have hn : d l j * w ≠ 0 := hl ▸ hp.ne'
  have hd := left_ne_zero_of_mul hn
  have hw := right_ne_zero_of_mul hn
  refine ⟨lt_of_le_of_ne (h.parent.d_nonneg j) hd.symm, ?_, ?_⟩
  · rw [hu, hl, mul_div_mul_right _ _ hw]
  · rw [hv, hl, mul_div_mul_right _ _ hw]

theorem martingale (h : Split j l u v) (hp : 0 < mass l) (r : ℝ) :
    (fun i => mass u / mass l * post r u i + mass v / mass l * post r v i) =
      post r l := by
  funext i
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h.raw_mean, mul_div_cancel_left₀ _ hp.ne']

end Split


/-- Two-point Jensen on every chord parallel to one coordinate axis. -/
def AxisConcave (r : ℝ) (F : (I → ℝ) → ℝ) : Prop :=
  ∀ (j : I) (x y : I → ℝ), cube r x → cube r y → (∀ i, i ≠ j → x i = y i) →
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a * F x + b * F y ≤ F (fun i => a * x i + b * y i)

theorem Split.jensen (h : Split j l u v) (hr : 0 ≤ r)
    {F : (I → ℝ) → ℝ} (hf : AxisConcave r F) [DecidableEq I] :
    mass u * F (post r u) + mass v * F (post r v) ≤ mass l * F (post r l) := by
  rcases h.parent.mass_nonneg.eq_or_lt with hz | hp
  · obtain ⟨hu, hv⟩ := h.null_children hz.symm
    simp [hu, hv, ← hz]
  · obtain ⟨ha, hb, hab⟩ := h.normalized hp
    have hc := hf j _ _ (h.left.in_cube hr) (h.right.in_cube hr)
      (fun i hi => (h.unchanged r hi).1.trans (h.unchanged r hi).2.symm) _ _ ha hb hab
    rw [h.martingale hp, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_le_iff' hp] at hc
    exact hc

/-- Degree one in each pair separately, including when a scale vanishes. -/
def MultiHom (D : Likelihood I → ℝ) : Prop :=
  ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → ∀ a : Likelihood I, D (scale c a) = (∏ i, c i) * D a

theorem MultiHom.change {D : Likelihood I → ℝ} (hd : MultiHom D) (hl : Valid l)
    (hr : 0 < r) :
    D l = mass l / r ^ Fintype.card I * D (shape r (post r l)) := by
  have e := hd (fun i => d l i / r) (fun i => div_nonneg (hl.d_nonneg i) hr.le)
    (shape r (post r l))
  rw [hl.reconstruct hr, prod_div_distrib, prod_const, card_univ] at e
  exact e

theorem MultiHom.vanish {D : Likelihood I → ℝ} (hd : MultiHom D) (hl : Valid l)
    (hz : mass l = 0) : D l = 0 := by
  rw [hd.change hl zero_lt_one, hz, zero_div, zero_mul]

/-! ## Actual finite experiments -/

/-- Each child has its own two probability laws on its physical inputs.
    The laws may have atoms of weight zero or overlapping supports. -/
structure Laws (I Ω : Type*) [Fintype Ω] where
  p : I → Bool → Ω → ℝ
  nonneg : ∀ i b x, 0 ≤ p i b x
  total : ∀ i b, ∑ x, p i b x = 1

abbrev Box (I Ω : Type*) := I → Ω → Bool

def root : Box I Ω := fun _ _ => true

def refineBox [DecidableEq I] (A : Box I Ω) (j : I) (q : Ω → Bool) (a : Bool) :
    Box I Ω := fun i x => if i = j then A i x && (q x == a) else A i x

variable [Fintype Ω]

namespace Laws

variable (P : Laws I Ω)

def ell (A : Box I Ω) : Likelihood I :=
  fun i b => ∑ x, if A i x then P.p i b x else 0

theorem valid (A : Box I Ω) : Valid (P.ell A) := by
  intro i b
  exact sum_nonneg fun x _ => ite_nonneg (P.nonneg i b x) le_rfl

theorem ell_root (i : I) (b : Bool) : P.ell root i b = 1 := by
  simp [ell, root, P.total]

theorem mass_root : mass (P.ell root) = 1 := by
  norm_num [mass, d, P.ell_root]

theorem post_root (r : ℝ) : post r (P.ell root) = fun _ => 0 := by
  funext i
  simp [post, P.ell_root]

variable [DecidableEq I]

theorem split (A : Box I Ω) (j : I) (q : Ω → Bool) :
    Split j (P.ell A) (P.ell (refineBox A j q false)) (P.ell (refineBox A j q true)) := by
  refine ⟨P.valid _, P.valid _, ?_, ?_⟩
  · intro b
    unfold ell
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    cases h : q x <;> simp [refineBox, h]
  · intro i hi
    constructor <;> funext b <;> simp [ell, refineBox, hi]

/-- Probability of the transcript given a fixed vector of child outputs. -/
def given (A : Box I Ω) (y : I → Bool) : ℝ := ∏ i, P.ell A i (y i)

/-- Joint mass of child outputs and physical inputs under fair independent bits. -/
def atom (y : I → Bool) (x : I → Ω) : ℝ := ∏ i, P.p i (y i) (x i) / 2

theorem atom_nonneg (y : I → Bool) (x : I → Ω) : 0 ≤ P.atom y x :=
  prod_nonneg fun i _ => div_nonneg (P.nonneg _ _ _) (by norm_num)

end Laws

/-- Indicator of compatibility with all local answers. -/
def indicator (A : Box I Ω) (x : I → Ω) : ℝ :=
  ∏ i, if A i (x i) then 1 else 0

theorem indicator_eq [DecidableEq I] (A : Box I Ω) (x : I → Ω) :
    indicator A x = if ∀ i, A i (x i) = true then 1 else 0 := by
  simp only [indicator, Fintype.prod_boole]

namespace Laws

variable (P : Laws I Ω) [DecidableEq I]

theorem given_eq (A : Box I Ω) (y : I → Bool) :
    P.given A y = ∑ x : I → Ω, indicator A x * ∏ i, P.p i (y i) (x i) := by
  unfold given ell
  rw [Fintype.prod_sum (κ := fun _ : I => Ω)]
  apply sum_congr rfl
  intro x _
  simp [indicator, ← prod_mul_distrib, ite_mul]

theorem joint_eq (A : Box I Ω) (y : I → Bool) :
    (∑ x : I → Ω, indicator A x * P.atom y x) = ∏ i, P.ell A i (y i) / 2 := by
  rw [prod_div_distrib, ← show P.given A y = ∏ i, P.ell A i (y i) from rfl,
      P.given_eq, sum_div]
  apply sum_congr rfl
  intro x _
  rw [atom, prod_div_distrib, mul_div_assoc]

/-- Before any query each output assignment has the fair product weight. -/
theorem output_prior (y : I → Bool) :
    (∑ x : I → Ω, P.atom y x) = (1 / 2 : ℝ) ^ Fintype.card I := by
  have h := P.joint_eq root y
  simp only [P.ell_root, prod_const, card_univ] at h
  simpa [indicator, root] using h

theorem aux_mass (A : Box I Ω) :
    (∑ y : I → Bool, ∑ x : I → Ω, indicator A x * P.atom y x) = mass (P.ell A) := by
  simp only [P.joint_eq, ← Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun i b => P.ell A i b / 2)]
  apply prod_congr rfl
  intro i _
  rw [Fintype.sum_bool, d]
  ring

theorem aux_total : (∑ y : I → Bool, ∑ x : I → Ω, P.atom y x) = 1 := by
  simpa [indicator, root] using (P.aux_mass root).trans P.mass_root


/-- The output posterior factors even after adaptive local queries.
    The ratio is used probabilistically only when the box has positive mass. -/
theorem posterior_product (A : Box I Ω) (y : I → Bool) :
    (∑ x : I → Ω, indicator A x * P.atom y x) / mass (P.ell A) =
      ∏ i, (P.ell A i (y i) / 2) / d (P.ell A) i := by
  rw [P.joint_eq, mass, ← prod_div_distrib]

/-- Integrate a function of one child bit over the transcript event. -/
theorem marginal (A : Box I Ω) (j : I) (g : Bool → ℝ) :
    (∑ y : I → Bool, g (y j) * ∑ x : I → Ω, indicator A x * P.atom y x) =
      (g false * P.ell A j false + g true * P.ell A j true) / 2 *
        ∏ i ∈ univ.erase j, d (P.ell A) i := by
  let f : I → Bool → ℝ := fun i b => (if j = i then g b else 1) * (P.ell A i b / 2)
  calc
    _ = ∑ y : I → Bool, ∏ i, f i (y i) := by
      apply sum_congr rfl
      intro y _
      rw [P.joint_eq]
      simp only [f, prod_mul_distrib, prod_ite_eq, mem_univ, if_true]
    _ = ∏ i, ∑ b, f i b := (Fintype.prod_sum (κ := fun _ : I => Bool) f).symm
    _ = _ := by
      rw [← mul_prod_erase _ _ (mem_univ j)]
      congr 1
      · simp only [Fintype.sum_bool, f, if_true]
        ring
      · apply prod_congr rfl
        intro i hi
        have hij := (mem_erase.mp hi).1.symm
        simp only [Fintype.sum_bool, f, if_neg hij, d]
        ring

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem posterior_mean (A : Box I Ω) (hp : 0 < mass (P.ell A)) (j : I) (r : ℝ) :
    (∑ y : I → Bool, r * sign (y j) * ∑ x : I → Ω, indicator A x * P.atom y x) /
      mass (P.ell A) = post r (P.ell A) j := by
  rw [P.marginal A j (fun b => r * sign b), div_eq_iff hp.ne',
      mass, ← mul_prod_erase _ _ (mem_univ j), ← mul_assoc,
      mul_comm (post r (P.ell A) j), (P.valid A).moment]
  simp only [sign, Bool.false_eq_true, if_false, if_true]
  ring

end Laws

/-! ## Query semantics and finite terminal sums -/

/-- The next probe is a Boolean function of just one physical child.
    The two subtrees are arbitrary and can revisit any child. -/
inductive Tree (I Ω : Type*) where
  | stop
  | ask (j : I) (q : Ω → Bool) (no yes : Tree I Ω)

namespace Tree

variable [DecidableEq I]

/-- Count every terminal path once. No quotient by output or by box. -/
def leaves (T : Tree I Ω) (A : Box I Ω) (f : Box I Ω → ℝ) : ℝ :=
  match T with
  | .stop => f A
  | .ask j q no yes =>
      no.leaves (refineBox A j q false) f + yes.leaves (refineBox A j q true) f

/-- Execute the probes on a fixed physical input and retain the final box. -/
def run (T : Tree I Ω) (A : Box I Ω) (x : I → Ω) : Box I Ω :=
  match T with
  | .stop => A
  | .ask j q no yes =>
      if q (x j) then yes.run (refineBox A j q true) x
      else no.run (refineBox A j q false) x

theorem indicator_refine (A : Box I Ω) (j : I) (q : Ω → Bool) (a : Bool) (x : I → Ω) :
    indicator (refineBox A j q a) x = if q (x j) = a then indicator A x else 0 := by
  rw [indicator_eq, indicator_eq]
  have he : (∀ i, refineBox A j q a i (x i) = true) ↔
      (∀ i, A i (x i) = true) ∧ q (x j) = a := by
    constructor
    · intro h
      have hj : A j (x j) = true ∧ q (x j) = a := by simpa [refineBox] using h j
      refine ⟨fun i => ?_, hj.2⟩
      by_cases e : i = j
      · exact e.symm ▸ hj.1
      · simpa [refineBox, e] using h i
    · rintro ⟨h, hq⟩ i
      by_cases e : i = j
      · subst i
        simp [refineBox, h, hq]
      · simp [refineBox, e, h]
  by_cases h : q (x j) = a <;> simp [he, h]

theorem leaves_mono (T : Tree I Ω) (A : Box I Ω) {f g : Box I Ω → ℝ}
    (h : ∀ B, f B ≤ g B) : T.leaves A f ≤ T.leaves A g := by
  induction T generalizing A with
  | stop => exact h A
  | ask _ _ _ _ ih₀ ih₁ => exact add_le_add (ih₀ _) (ih₁ _)

theorem leaves_congr (T : Tree I Ω) (A : Box I Ω) {f g : Box I Ω → ℝ}
    (h : ∀ B, f B = g B) : T.leaves A f = T.leaves A g := by
  rw [funext h]

theorem leaves_sub (T : Tree I Ω) (A : Box I Ω) (f g : Box I Ω → ℝ) :
    T.leaves A (fun B => f B - g B) = T.leaves A f - T.leaves A g := by
  induction T generalizing A with
  | stop => rfl
  | ask _ _ _ _ ih₀ ih₁ => simp only [leaves, ih₀, ih₁]; ring

theorem leaves_mul (T : Tree I Ω) (A : Box I Ω) (c : ℝ) (f : Box I Ω → ℝ) :
    T.leaves A (fun B => c * f B) = c * T.leaves A f := by
  induction T generalizing A with
  | stop => rfl
  | ask _ _ _ _ ih₀ ih₁ => simp only [leaves, ih₀, ih₁, mul_add]

variable (P : Laws I Ω)

/-- The same deterministic execution works with arbitrary weights on hidden
    labels and inputs. In particular, changing the law never changes the paths. -/
theorem pushforward {Y : Type*} [Fintype Y] (T : Tree I Ω) (A : Box I Ω)
    (w : Y → (I → Ω) → ℝ) (f : Box I Ω → ℝ) :
    T.leaves A (fun B => (∑ y, ∑ x, indicator B x * w y x) * f B) =
      ∑ y, ∑ x, indicator A x * w y x * f (T.run A x) := by
  induction T generalizing A with
  | stop =>
      simp only [leaves, run, ← sum_mul]
  | ask j q no yes ih₀ ih₁ =>
      rw [leaves, ih₀, ih₁, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      cases h : q (x j) <;> simp [run, indicator_refine, h]

/-- Identity with a direct sum over complete inputs. It remains valid for
    subtrees under incompatible prefixes, without a conditional quotient. -/
theorem expectation (T : Tree I Ω) (A : Box I Ω) (f : Box I Ω → ℝ) :
    T.leaves A (fun B => mass (P.ell B) * f B) =
      ∑ y : I → Bool, ∑ x : I → Ω, indicator A x * P.atom y x * f (T.run A x) := by
  simpa only [P.aux_mass] using T.pushforward A P.atom f

theorem leaves_mass (T : Tree I Ω) :
    T.leaves root (fun B => mass (P.ell B)) = 1 := by
  simpa [indicator, root, P.aux_total] using T.expectation P root (fun _ => 1)

theorem backward (T : Tree I Ω) (A : Box I Ω) (hr : 0 ≤ r)
    {F : (I → ℝ) → ℝ} (hf : AxisConcave r F) :
    T.leaves A (fun B => mass (P.ell B) * F (post r (P.ell B))) ≤
      mass (P.ell A) * F (post r (P.ell A)) := by
  induction T generalizing A with
  | stop => exact le_rfl
  | ask j q no yes ih₀ ih₁ =>
      rw [leaves]
      exact (add_le_add (ih₀ _) (ih₁ _)).trans ((P.split A j q).jensen hr hf)

theorem majorant (T : Tree I Ω) (hr : 0 ≤ r) {F G : (I → ℝ) → ℝ}
    (hf : AxisConcave r F) (hg : ∀ s, cube r s → G s ≤ F s) :
    T.leaves root (fun B => mass (P.ell B) * G (post r (P.ell B))) ≤ F (fun _ => 0) := by
  have hb := T.backward P root hr hf
  rw [P.mass_root, one_mul, P.post_root] at hb
  exact (T.leaves_mono root fun B => mul_le_mul_of_nonneg_left
    (hg _ ((P.valid B).in_cube hr)) (P.valid B).mass_nonneg).trans hb

end Tree


/-- A general transfer for any separately homogeneous leaf comparison.
    Both sides sum over paths. Only the right-hand side carries auxiliary weights. -/
theorem Tree.transfer [DecidableEq I] (T : Tree I Ω) (P : Laws I Ω)
    {D : Likelihood I → ℝ} (hd : MultiHom D) (hr : 0 < r) (k : ℝ) :
    (k * r ^ Fintype.card I) * T.leaves root (fun A => D (P.ell A)) =
      T.leaves root (fun A => mass (P.ell A) * (k * D (shape r (post r (P.ell A))))) := by
  rw [← T.leaves_mul]
  apply T.leaves_congr
  intro A
  rw [hd.change (P.valid A) hr]
  have h := pow_ne_zero (Fintype.card I) hr.ne'
  calc
    _ = k * (r ^ Fintype.card I * (mass (P.ell A) / r ^ Fintype.card I)) *
          D (shape r (post r (P.ell A))) := by ring
    _ = _ := by rw [mul_div_cancel₀ _ h]; ring

/-! ## Why a vector martingale alone is insufficient -/

/-- Cross products with either sign are affine on every axis. -/
theorem cross_axis {i k : I} (hik : i ≠ k) (r t : ℝ) :
    AxisConcave r (fun s : I → ℝ => t * s i * s k) := by
  intro j x y _ _ fixed a b _ _ hab
  dsimp only
  rcases eq_or_ne i j with hij | hij
  · subst j
    have e : a * x k + b * y k = y k := by
      rw [fixed k hik.symm, ← add_mul, hab, one_mul]
    rw [e, fixed k hik.symm]
    exact le_of_eq (by ring)
  · have e : a * x i + b * y i = y i := by
      rw [fixed i hij, ← add_mul, hab, one_mul]
    rw [e, fixed i hij]
    exact le_of_eq (by ring)

/-- For a genuine binary split the axis restriction is sharp if all we know
    about a potential is separate concavity. The two endpoints may coincide. -/
theorem binary_jensen_iff {x y : I → ℝ} (hx : cube r x) (hy : cube r y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    (∀ F : (I → ℝ) → ℝ, AxisConcave r F →
      a * F x + b * F y ≤ F (fun i => a * x i + b * y i)) ↔
    (∀ i k : I, i ≠ k → x i = y i ∨ x k = y k) := by
  constructor
  · intro h i k hik
    have plus := h _ (cross_axis hik r 1)
    have minus := h _ (cross_axis hik r (-1))
    dsimp only at plus minus
    have e : a * b * ((x i - y i) * (x k - y k)) = 0 := by
      calc
        _ = a * (x i * x k) + b * (y i * y k) -
            (a * x i + b * y i) * (a * x k + b * y k) := by
          rw [show b = 1 - a by linarith only [hab]]
          ring
        _ = 0 := by linarith only [plus, minus]
    have hz := (mul_eq_zero.mp e).resolve_left (mul_pos ha hb).ne'
    simpa only [mul_eq_zero, sub_eq_zero] using hz
  · intro h F hf
    by_cases e : ∃ j, x j ≠ y j
    · obtain ⟨j, hj⟩ := e
      exact hf j x y hx hy (fun i hi => (h i j hi).resolve_right hj) a b ha.le hb.le hab
    · have he : x = y := funext fun i => by
        by_contra hne
        exact e ⟨i, hne⟩
      subst y
      simp only [← add_mul, hab, one_mul, le_refl]

/-! ## The actual ternary score and bill -/

namespace Ternary

abbrev J := Fin 3

/-- The three minority positions are indexed once each, for either parent side. -/
def row (k : J) (b : Bool) (i : J) : Bool := if i = k then !b else b

def H (a b : ℝ) : ℝ :=
  3/5 * max (b - a) 0 + 2/5 * max (a - 4/3 * b) 0

def M (b : Bool) (a : Likelihood J) : ℝ :=
  (∑ k : J, ∏ i : J, a i (row k b i)) / 3

def charge (a : Likelihood J) (y : J → Bool) (j : J) : ℝ :=
  H (a j (y j)) (a j (!y j)) * ∏ i ∈ univ.erase j, a i (y i)

def B (a : Likelihood J) : ℝ :=
  (∑ k : J, ∑ j : J, charge a (row k false) j) / 3

def score (a : Likelihood J) : ℝ := H (M false a) (M true a)

def gap (a : Likelihood J) : ℝ := 131/50 * score a - B a

def G (s : J → ℝ) : ℝ := 2250 * gap (shape 7 s)

theorem H_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : H (t * a) (t * b) = t * H a b := by
  have hm (z : ℝ) : max (t * z) 0 = t * max z 0 := by
    rw [mul_max_of_nonneg _ _ ht, mul_zero]
  unfold H
  rw [← mul_sub, show t * a - 4 / 3 * (t * b) = t * (a - 4 / 3 * b) by ring, hm, hm]
  ring

theorem M_hom (b : Bool) : MultiHom (M b) := by
  intro c _ a
  simp only [M, scale, prod_mul_distrib, ← mul_sum, mul_div_assoc]

theorem score_hom : MultiHom score := by
  intro c hc a
  rw [score, score, M_hom false c hc, M_hom true c hc,
      H_scale (prod_nonneg fun i _ => hc i)]

theorem charge_hom (y : J → Bool) (j : J) :
    MultiHom (fun a => charge a y j) := by
  intro c hc a
  simp only [charge, scale, H_scale (hc j), prod_mul_distrib]
  rw [← mul_prod_erase univ c (mem_univ j)]
  ring

theorem B_hom : MultiHom B := by
  intro c hc a
  have h (y : J → Bool) (j : J) :
      charge (scale c a) y j = (∏ i, c i) * charge a y j := charge_hom y j c hc a
  simp only [B, h, ← mul_sum, mul_div_assoc]

theorem gap_hom : MultiHom gap := by
  intro c hc a
  rw [gap, gap, score_hom c hc, B_hom c hc]
  ring

/-- In particular the local H term at the zero pair cannot leave a bill.
    This also covers a zero factor outside the charged child. -/
theorem null_terms {a : Likelihood J} (ha : Valid a) (hz : mass a = 0) :
    (∀ b, M b a = 0) ∧ (∀ y j, charge a y j = 0) ∧
    score a = 0 ∧ B a = 0 ∧ gap a = 0 :=
  ⟨fun b => (M_hom b).vanish ha hz, fun y j => (charge_hom y j).vanish ha hz,
   score_hom.vanish ha hz, B_hom.vanish ha hz, gap_hom.vanish ha hz⟩

variable (P : Laws J Ω) (T : Tree J Ω)

/-- Parent mass uses the minority mixture of the original conditional laws. -/
theorem parent_mass (A : Box J Ω) (b : Bool) :
    M b (P.ell A) =
      (∑ k : J, ∑ x : J → Ω, indicator A x * ∏ i, P.p i (row k b i) (x i)) / 3 := by
  unfold M
  simp_rw [← P.given_eq]
  rfl

/-- Identify the left and right side transcript laws on the very same tree
    as the auxiliary expectation. This is an identity for all test functions. -/
theorem parent_expectation (b : Bool) (f : Box J Ω → ℝ) :
    T.leaves root (fun A => M b (P.ell A) * f A) =
      (∑ k : J, ∑ x : J → Ω, (∏ i, P.p i (row k b i) (x i)) * f (T.run root x)) / 3 := by
  simp_rw [parent_mass, sum_div, mul_div_assoc]
  rw [T.pushforward root (fun k x => (∏ i, P.p i (row k b i) (x i)) / 3)]
  simp only [indicator, root, if_true, prod_const_one, one_mul, div_mul_eq_mul_div,
    mul_div_assoc]

theorem parent_normalized (b : Bool) :
    T.leaves root (fun A => M b (P.ell A)) = 1 := by
  have he := parent_expectation P T b (fun _ => 1)
  have hm := parent_mass P root b
  simp only [indicator, root, if_true, prod_const_one, one_mul] at hm
  simp only [mul_one, ← hm] at he
  rw [he]
  norm_num [M, P.ell_root, J]

theorem leaf_identity :
    T.leaves root (fun A => gap (P.ell A)) =
      T.leaves root (fun A => mass (P.ell A) * G (post 7 (P.ell A))) /
        (2250 * 7 ^ 3) := by
  apply (eq_div_iff (by norm_num : (2250 * 7 ^ 3 : ℝ) ≠ 0)).mpr
  rw [mul_comm]
  simpa only [J, Fintype.card_fin, G] using
    T.transfer P gap_hom (by norm_num : (0 : ℝ) < 7) 2250

/-- The expectation in the manuscript, evaluated directly on inputs. -/
theorem input_identity :
    T.leaves root (fun A => gap (P.ell A)) =
      (∑ y : J → Bool, ∑ x : J → Ω, P.atom y x * G (post 7 (P.ell (T.run root x)))) /
        (2250 * 7 ^ 3) := by
  rw [leaf_identity, T.expectation P root (fun A => G (post 7 (P.ell A)))]
  simp [indicator, root]

/-- The only analytic inputs are properties of a function on the full cube.
    No stopping, cost, or terminal distribution inequality is assumed. -/
theorem comparison {F : (J → ℝ) → ℝ} (hf : AxisConcave 7 F)
    (hg : ∀ s, cube 7 s → G s ≤ F s) (h0 : F (fun _ => 0) ≤ 0) :
    131/50 * T.leaves root (fun A => score (P.ell A)) ≤
      T.leaves root (fun A => B (P.ell A)) := by
  have he := (T.majorant P (by norm_num : (0 : ℝ) ≤ 7) hf hg).trans h0
  have h : T.leaves root (fun A => gap (P.ell A)) ≤ 0 := by
    rw [leaf_identity]
    exact div_nonpos_of_nonpos_of_nonneg he (by norm_num)
  rw [← sub_nonpos, ← T.leaves_mul, ← T.leaves_sub]
  exact h


/-! ## Counterexample using the parent rows

Draw a fair parent side and a uniform minority index. Reveal child zero
exactly. Each child bit is initially fair, but the probe moves other bits.
-/
namespace Correlated

/-- A local observation is represented by the allowed answers to the probe. -/
def restricted (keep : Bool → Bool) (k : J) (b : Bool) : ℝ :=
  if keep (row k b 0) then 1/6 else 0

def prob (keep : Bool → Bool) : ℝ :=
  ∑ k : J, ∑ b : Bool, restricted keep k b

def state (keep : Bool → Bool) (i : J) : ℝ :=
  (∑ k : J, ∑ b : Bool, restricted keep k b * (7 * Laws.sign (row k b i))) / prob keep

def witness (s : J → ℝ) : ℝ := -1 * s 0 * s 1

theorem failure :
    AxisConcave 7 witness ∧
    prob (fun _ => true) = 1 ∧ prob not = 1/2 ∧ prob id = 1/2 ∧
    state (fun _ => true) 1 = 0 ∧ state not 1 = 7/3 ∧ state id 1 = -7/3 ∧
    witness (state (fun _ => true)) = 0 ∧
    prob not * witness (state not) + prob id * witness (state id) = 49/3 ∧
    witness (state (fun _ => true)) <
      prob not * witness (state not) + prob id * witness (state id) := by
  refine ⟨cross_axis (by decide : (0 : J) ≠ 1) 7 (-1), ?_⟩
  norm_num [prob, state, witness, restricted, Fin.sum_univ_three, Fintype.sum_bool,
    row, Laws.sign, J, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

end Correlated

end Ternary


end M3Move

#print axioms M3Move.Valid.reconstruct
#print axioms M3Move.Laws.output_prior
#print axioms M3Move.Laws.aux_mass
#print axioms M3Move.Laws.aux_total
#print axioms M3Move.Laws.posterior_product
#print axioms M3Move.Laws.posterior_mean
#print axioms M3Move.Laws.split
#print axioms M3Move.Split.normalized
#print axioms M3Move.Split.active_weights
#print axioms M3Move.Split.martingale
#print axioms M3Move.Split.null_children
#print axioms M3Move.Split.jensen
#print axioms M3Move.Tree.leaves_mass
#print axioms M3Move.Tree.majorant
#print axioms M3Move.Tree.transfer
#print axioms M3Move.Ternary.null_terms
#print axioms M3Move.Ternary.parent_mass
#print axioms M3Move.Ternary.parent_expectation
#print axioms M3Move.Ternary.parent_normalized
#print axioms M3Move.Ternary.leaf_identity
#print axioms M3Move.Ternary.input_identity
#print axioms M3Move.Ternary.comparison
#print axioms M3Move.binary_jensen_iff
#print axioms M3Move.Ternary.Correlated.failure
