import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From signed local functions to nonnegative sums of cylinders

The coordinates need no global enumeration. The finite sets in each row
specify the actual literals of a conjunction. All sums are finite.
-/

noncomputable section
open Finset
open scoped Classical

namespace SignToCone

abbrev Input (ι : Type) := ι → Bool
abbrev Value (ι : Type) := Input ι → ℝ

variable {ι : Type} {s : Finset ι} {w u : ℕ} {f g : Value ι}

/-- Locality is invariance under every change outside the indicated coordinates. -/
def LocalOn {α : Type} (s : Finset ι) (f : Input ι → α) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def restrict (s : Finset ι) (x : Input ι) : Input ↥s := fun i => x i

/-- A row of a truth table can be evaluated at any extension. -/
def extend (s : Finset ι) (b : Input ↥s) : Input ι :=
  fun i => if h : i ∈ s then b ⟨i, h⟩ else false

theorem restrict_extend (s : Finset ι) (b : Input ↥s) :
    restrict s (extend s b) = b := by
  funext i
  simp [restrict, extend, i.property]

theorem LocalOn.extend_restrict {α : Type} {F : Input ι → α}
    (h : LocalOn s F) (x : Input ι) : F (extend s (restrict s x)) = F x := by
  apply h
  intro i hi
  simp [extend, hi, restrict]

/-- Conjunction of the literals x[i] = a[i] for i in s, valued in the reals. -/
def cylinder (s : Finset ι) (a x : Input ι) : ℝ :=
  if restrict s x = restrict s a then 1 else 0

theorem cylinder_one_iff (s : Finset ι) (a x : Input ι) :
    cylinder s a x = 1 ↔ ∀ i ∈ s, x i = a i := by
  simp only [cylinder, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.property⟩

theorem cylinder_local (s : Finset ι) (a : Input ι) : LocalOn s (cylinder s a) := by
  intro x y h
  have eq : restrict s x = restrict s y := funext fun i => h i i.property
  simp only [cylinder, eq]

theorem cylinder_nonneg (s : Finset ι) (a x : Input ι) : 0 ≤ cylinder s a x := by
  unfold cylinder
  split <;> simp

/-- Exactly one row contributes, including for the empty support. -/
theorem truth_table (h : LocalOn s f) (x : Input ι) :
    f x = ∑ b : Input ↥s, f (extend s b) * cylinder s (extend s b) x := by
  simp only [cylinder, restrict_extend, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_ite_eq, h.extend_restrict]

/-- The row weights and the original function have exactly the same range. -/
theorem truth_table_range (h : LocalOn s f) :
    Set.range (fun b : Input ↥s => f (extend s b)) = Set.range f := by
  ext y
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨extend s b, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨restrict s x, h.extend_restrict x⟩

structure Row (ι : Type) where
  bits : Finset ι
  center : Input ι
  weight : ℝ
  nonneg : 0 ≤ weight

def Row.eval (r : Row ι) (x : Input ι) := r.weight * cylinder r.bits r.center x

theorem Row.eval_nonneg (r : Row ι) (x : Input ι) : 0 ≤ r.eval x :=
  mul_nonneg r.nonneg (cylinder_nonneg _ _ _)

/-- One finite, flat representation, with a width bound on every conjunction. -/
def InCone (w : ℕ) (f : Value ι) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (r : T → Row ι),
    (∀ i, (r i).bits.card ≤ w) ∧ ∀ x, f x = ∑ i, (r i).eval x

/-- Every nonnegative representation bounds each weight by an attained value. -/
theorem row_weight_le {T : Type} [Fintype T] (r : T → Row ι)
    (hf : ∀ x, f x = ∑ i, (r i).eval x) (i : T) :
    (r i).weight ≤ f (r i).center := by
  rw [hf]
  have he := single_le_sum (f := fun j => (r j).eval (r i).center)
    (fun j _ => (r j).eval_nonneg _) (mem_univ i)
  simpa [Row.eval, cylinder] using he

namespace InCone

theorem of_local (hw : s.card ≤ w) (h : LocalOn s f) (hp : ∀ x, 0 ≤ f x) :
    InCone w f :=
  ⟨Input ↥s, inferInstance, fun b => ⟨s, extend s b, f (extend s b), hp _⟩,
    fun _ => hw, truth_table h⟩

theorem const {a : ℝ} (ha : 0 ≤ a) : InCone w (fun _ : Input ι => a) :=
  of_local (s := ∅) (by simp) (fun _ _ _ => rfl) (fun _ => ha)

theorem nonneg (h : InCone w f) (x : Input ι) : 0 ≤ f x := by
  obtain ⟨T, ht, r, _, hr⟩ := h
  rw [hr]
  exact sum_nonneg fun i _ => (r i).eval_nonneg _

theorem mono (h : InCone w f) (le : w ≤ u) : InCone u f := by
  obtain ⟨T, ht, r, hw, hr⟩ := h
  exact ⟨T, ht, r, fun i => (hw i).trans le, hr⟩

theorem congr (h : InCone w f) (he : ∀ x, f x = g x) : InCone w g :=
  (funext he : f = g) ▸ h

theorem scale (h : InCone w f) {a : ℝ} (ha : 0 ≤ a) :
    InCone w (fun x => a * f x) := by
  obtain ⟨T, ht, r, hw, hr⟩ := h
  refine ⟨T, ht, fun i => ⟨(r i).bits, (r i).center, a * (r i).weight,
    mul_nonneg ha (r i).nonneg⟩, hw, ?_⟩
  intro x
  simp only [hr, mul_sum, Row.eval, mul_assoc]

theorem add (hf : InCone w f) (hg : InCone w g) : InCone w (fun x => f x + g x) := by
  obtain ⟨I, hi, r, hw, hr⟩ := hf
  obtain ⟨J, hj, t, hu, ht⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim r t, ?_, ?_⟩
  · exact fun i => Sum.rec hw hu i
  · intro x
    simp only [Fintype.sum_sum_type, hr, ht, Sum.elim_inl, Sum.elim_inr]

theorem sum {J : Type} (t : Finset J) {F : J → Value ι}
    (h : ∀ j ∈ t, InCone w (F j)) : InCone w (fun x => ∑ j ∈ t, F j x) := by
  induction t using Finset.induction_on with
  | empty => simpa using (const (ι := ι) (w := w) (le_refl (0 : ℝ)))
  | @insert j t hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

/-- The union bound works even for overlapping or contradictory literals. -/
theorem mul (hf : InCone w f) (hg : InCone u g) :
    InCone (w + u) (fun x => f x * g x) := by
  obtain ⟨I, hi, r, hw, hr⟩ := hf
  obtain ⟨J, hj, t, hu, ht⟩ := hg
  simp only [hr, ht, sum_mul, mul_sum]
  refine sum univ fun j _ => sum univ fun i _ => ?_
  refine of_local ((card_union_le (r i).bits (t j).bits).trans
    (Nat.add_le_add (hw i) (hu j))) ?_ (fun x => mul_nonneg
      ((r i).eval_nonneg x) ((t j).eval_nonneg x))
  intro x y h
  have a := cylinder_local (r i).bits (r i).center x y
    (fun k hk => h k (mem_union_left _ hk))
  have b := cylinder_local (t j).bits (t j).center x y
    (fun k hk => h k (mem_union_right _ hk))
  simp only [Row.eval, a, b]

end InCone

/-- The pair of signs uses the same width, with separate representations. -/
def Both (w : ℕ) (A B : Value ι) : Prop :=
  InCone w (fun x => A x + B x) ∧ InCone w (fun x => A x - B x)

namespace Both

variable {A B C D : Value ι}

theorem congr (h : Both w A B) (ha : ∀ x, A x = C x) (hb : ∀ x, B x = D x) :
    Both w C D := by
  rwa [funext ha, funext hb] at h

theorem add (h : Both w A B) (k : Both w C D) :
    Both w (fun x => A x + C x) (fun x => B x + D x) :=
  ⟨(h.1.add k.1).congr (fun _ => by ring), (h.2.add k.2).congr (fun _ => by ring)⟩

theorem scale (h : Both w A B) {a : ℝ} (ha : 0 ≤ a) :
    Both w (fun x => a * A x) (fun x => a * B x) :=
  ⟨(h.1.scale ha).congr (fun _ => mul_add _ _ _),
   (h.2.scale ha).congr (fun _ => mul_sub _ _ _)⟩

theorem sum {J : Type} (t : Finset J) {P Q : J → Value ι}
    (h : ∀ j ∈ t, Both w (P j) (Q j)) :
    Both w (fun x => ∑ j ∈ t, P j x) (fun x => ∑ j ∈ t, Q j x) := by
  constructor
  · simp only [← sum_add_distrib]
    exact InCone.sum t fun j hj => (h j hj).1
  · simp only [← sum_sub_distrib]
    exact InCone.sum t fun j hj => (h j hj).2

theorem of_local {a : ℝ} (hw : s.card ≤ w) (h : LocalOn s B)
    (hb : ∀ x, |B x| ≤ a) : Both w (fun _ => a) B := by
  constructor
  · exact InCone.of_local hw (fun x y e => congrArg (a + ·) (h x y e))
      fun x => neg_le_iff_add_nonneg'.mp (abs_le.mp (hb x)).1
  · exact InCone.of_local hw (fun x y e => congrArg (a - ·) (h x y e))
      fun x => sub_nonneg.mpr (abs_le.mp (hb x)).2

theorem const {a b : ℝ} (h : |b| ≤ a) :
    Both w (fun _ : Input ι => a) (fun _ => b) :=
  of_local (s := ∅) (by simp) (fun _ _ _ => rfl) (fun _ => h)

theorem mul_left (h : Both w A B) (k : InCone u C) :
    Both (u + w) (fun x => C x * A x) (fun x => C x * B x) :=
  ⟨(k.mul h.1).congr (fun _ => mul_add _ _ _),
   (k.mul h.2).congr (fun _ => mul_sub _ _ _)⟩

/-- Average the two ways to get each desired product of signs. -/
theorem mul (h : Both w A B) (k : Both u C D) :
    Both (w + u) (fun x => A x * C x) (fun x => B x * D x) := by
  have half : 0 ≤ (1 / 2 : ℝ) := by norm_num
  exact ⟨(((h.1.mul k.1).add (h.2.mul k.2)).scale half).congr (fun _ => by ring),
    (((h.1.mul k.2).add (h.2.mul k.1)).scale half).congr (fun _ => by ring)⟩

theorem prod {J : Type} (t : Finset J) {v : J → ℕ} {P Q : J → Value ι}
    (h : ∀ j ∈ t, Both (v j) (P j) (Q j)) :
    Both (∑ j ∈ t, v j) (fun x => ∏ j ∈ t, P j x) (fun x => ∏ j ∈ t, Q j x) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty]
    exact const (by simp)
  | @insert j t hj ih =>
    simp only [sum_insert hj, prod_insert hj]
    exact (h j (mem_insert_self _ _)).mul (ih fun k hk => h k (mem_insert_of_mem hk))

end Both

/-- Real atoms need only have magnitude at most one. Allocate |c| to each
atom before expanding any of its rows. Allocate the slack to a constant. -/
theorem bounded_shift {T : Type} [Fintype T] {M : ℝ}
    (c : T → ℝ) (B : T → Value ι)
    (hmass : ∑ i, |c i| ≤ M)
    (hloc : ∀ i, ∃ s : Finset ι, s.card ≤ w ∧ LocalOn s (B i))
    (hb : ∀ i x, |B i x| ≤ 1) :
    Both w (fun _ => M) (fun x => ∑ i, c i * B i x) := by
  have terms : Both w (fun _ => ∑ i, |c i|) (fun x => ∑ i, c i * B i x) := by
    refine Both.sum univ (P := fun i _ => |c i|) (Q := fun i x => c i * B i x) ?_
    intro i _
    obtain ⟨s, hw, hs⟩ := hloc i
    refine Both.of_local hw (fun x y h => congrArg (c i * ·) (hs x y h)) ?_
    intro x
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb i x)
  have slack : Both w (fun _ : Input ι => M - ∑ i, |c i|) (fun _ => 0) :=
    Both.const (by rw [abs_zero]; exact sub_nonneg.mpr hmass)
  exact (slack.add terms).congr (fun _ => sub_add_cancel _ _) (fun _ => zero_add _)

theorem Both.normalize {M : ℝ} {X : Value ι} (h : Both w (fun _ => M) X)
    (hM : 0 < M) : Both w (fun _ => 1) (fun x => X x / M) := by
  apply (h.scale (inv_nonneg.mpr hM.le)).congr
  · intro x
    rw [← div_eq_inv_mul, div_self hM.ne']
  · intro x
    rw [div_eq_inv_mul]

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The budget is charged once per Boolean atom, before truth-table expansion. -/
def Signed (w : ℕ) (M : ℝ) (X : Value ι) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (c : T → ℝ) (B : T → Input ι → Bool),
    (∑ i, |c i| ≤ M) ∧
    (∀ i, ∃ s : Finset ι, s.card ≤ w ∧ LocalOn s (B i)) ∧
    ∀ x, X x = ∑ i, c i * bit (B i x)

theorem Signed.shift {M : ℝ} {X : Value ι} (h : Signed w M X) :
    Both w (fun _ => M) X := by
  obtain ⟨T, ht, c, B, hmass, hloc, hx⟩ := h
  rw [funext hx]
  refine bounded_shift c (fun i x => bit (B i x)) hmass ?_ ?_
  · intro i
    obtain ⟨s, hw, hs⟩ := hloc i
    exact ⟨s, hw, fun x y e => congrArg bit (hs x y e)⟩
  · intro i x
    change |bit (B i x)| ≤ 1
    cases B i x <;> simp [bit]

/-- The sign observation following (4) in total-prices. -/
theorem signed_to_cone {M : ℝ} {X : Value ι} (hM : 0 < M) (h : Signed w M X) :
    Both w (fun _ => 1) (fun x => X x / M) :=
  h.shift.normalize hM

/-! ## Completing a label word

A physical input x produces the label word Y x. Use the certificate on S,
then test only the remaining coordinates. Certified positions supply a
constant 1/M so that all words get the same denominator.
-/
section Labels

variable {κ : Type}

/-- The indicator of the label test Y(x)[i] = b. -/
def literal (Y : Input ι → Input κ) (i : κ) (b : Bool) : Value ι :=
  fun x => if Y x i = b then 1 else 0

/-- Indicator of agreement with z on the chosen positions. -/
def cert (Y : Input ι → Input κ) (S : Finset κ) (z : Input κ) : Value ι :=
  fun x => cylinder S z (Y x)

def remaining (Y : Input ι → Input κ) (S : Finset κ) (z : Input κ) (i : κ) : Value ι :=
  if i ∈ S then fun _ => 1 else literal Y i (z i)

variable {Y : Input ι → Input κ} {p : κ → Finset ι}

theorem cert_local (hy : ∀ i, LocalOn (p i) (fun x => Y x i))
    (S : Finset κ) (z : Input κ) : LocalOn (S.biUnion p) (cert Y S z) := by
  intro x y h
  apply cylinder_local
  intro i hi
  exact hy i x y fun j hj => h j (mem_biUnion.mpr ⟨i, hi, hj⟩)

theorem cert_cone (hy : ∀ i, LocalOn (p i) (fun x => Y x i))
    {S : Finset κ} (hw : ∑ i ∈ S, (p i).card ≤ w) (z : Input κ) :
    InCone w (cert Y S z) :=
  InCone.of_local (card_biUnion_le.trans hw) (cert_local hy S z)
    (fun _ => cylinder_nonneg _ _ _)

variable [Fintype κ]

theorem complete_word (Y : Input ι → Input κ) (S : Finset κ) (z : Input κ) (x : Input ι) :
    cert Y S z x * (∏ i, remaining Y S z i x) = if Y x = z then 1 else 0 := by
  by_cases he : Y x = z
  · subst z
    have h : (∏ i, remaining Y S (Y x) i x) = 1 := by
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ S <;> simp [remaining, hi, literal]
    simp [h, cert, cylinder]
  · rw [if_neg he]
    have diff : ∃ i, Y x i ≠ z i := by
      by_contra! hall
      exact he (funext hall)
    obtain ⟨i, hi⟩ := diff
    by_cases hs : i ∈ S
    · have hne : restrict S (Y x) ≠ restrict S z := fun h => hi (congrFun h ⟨i, hs⟩)
      simp [cert, cylinder, hne]
    · have h : (∏ j, remaining Y S z j x) = 0 :=
        prod_eq_zero (mem_univ i) (by simp [remaining, hs, literal, hi])
      rw [h, mul_zero]

/-- For a single word only the uncertified positions need signed expansions. -/
theorem word_signs {M : ℝ} {v : κ → ℕ} {z : Input κ} {S : Finset κ}
    (hM : 1 ≤ M) (hc : InCone w (cert Y S z))
    (hl : ∀ i, i ∉ S → Signed (v i) M (literal Y i (z i))) :
    Both (w + ∑ i, v i) (cert Y S z)
      (fun x => (if Y x = z then 1 else 0) / M ^ Fintype.card κ) := by
  have hpos := lt_of_lt_of_le zero_lt_one hM
  have h : ∀ i, Both (v i) (fun _ : Input ι => 1) (fun x => remaining Y S z i x / M) := by
    intro i
    by_cases hs : i ∈ S
    · simp only [remaining, if_pos hs]
      apply Both.const
      rw [abs_of_nonneg (div_nonneg zero_le_one hpos.le)]
      exact (div_le_one hpos).mpr hM
    · simp only [remaining, if_neg hs]
      exact signed_to_cone hpos (hl i hs)
  have hp := Both.prod univ (v := v) (P := fun _ _ => (1 : ℝ))
    (Q := fun i x => remaining Y S z i x / M) (fun i _ => h i)
  apply (hp.mul_left hc).congr
  · intro x
    simp
  · intro x
    simp only [prod_div_distrib, prod_const, card_univ, ← mul_div_assoc, complete_word]

/-- Only words selected by H contribute a certificate. -/
def masked (Y : Input ι → Input κ) (H : Input κ → Bool)
    (S : Input κ → Finset κ) (z : Input κ) : Value ι :=
  fun x => bit (H z) * cert Y (S z) z x

/-- Uniform average over *all* words, with zeros for the negative words. -/
def V (Y : Input ι → Input κ) (H : Input κ → Bool)
    (S : Input κ → Finset κ) : Value ι :=
  fun x => ((2 : ℝ) ^ Fintype.card κ)⁻¹ * ∑ z, masked Y H S z x

variable {H : Input κ → Bool} {S : Input κ → Finset κ}

/-- The sign pair of (5) with explicit individual width budgets. -/
theorem V_signs {M : ℝ} {v : κ → ℕ} (hM : 1 ≤ M)
    (hy : ∀ i, LocalOn (p i) (fun x => Y x i))
    (hw : ∀ z, H z = true → ∑ i ∈ S z, (p i).card ≤ w)
    (hl : ∀ z, H z = true → ∀ i, i ∉ S z → Signed (v i) M (literal Y i (z i))) :
    Both (w + ∑ i, v i) (V Y H S)
      (fun x => ((2 : ℝ) ^ Fintype.card κ)⁻¹ * (M ^ Fintype.card κ)⁻¹ * bit (H (Y x))) := by
  let Q : Input κ → Value ι := fun z x =>
    (if Y x = z then bit (H z) else 0) / M ^ Fintype.card κ
  have terms : ∀ z, Both (w + ∑ i, v i) (masked Y H S z) (Q z) := by
    intro z
    unfold masked
    cases hz : H z with
    | false =>
      simp [Q, bit, hz]
      exact Both.const (by simp)
    | true =>
      have h := word_signs hM (cert_cone hy (hw z hz) z) (hl z hz)
      simpa [Q, bit, hz] using h
  have total := Both.sum univ (P := masked Y H S) (Q := Q) (fun z _ => terms z)
  have hscale : 0 ≤ ((2 : ℝ) ^ Fintype.card κ)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  apply (total.scale hscale).congr (fun _ => rfl)
  intro x
  simp only [Q, ← sum_div, Fintype.sum_ite_eq]
  rw [div_eq_inv_mul, mul_assoc]

/-- Real width accounting for (5), with C denoting the physical certificate
budget. The caller supplies the individual estimates (4). Floors are taken
only where the argument is a count of literal positions. -/
theorem V_budget {M A C : ℝ} (d : ℕ) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hy : ∀ i, LocalOn (p i) (fun x => Y x i))
    (hw : ∀ z, H z = true → (↑(∑ i ∈ S z, (p i).card) : ℝ) ≤ C)
    (hA : (∑ i, ((p i).card : ℝ)) ≤ A)
    (hl : ∀ z, H z = true → ∀ i, i ∉ S z →
      Signed ⌊(2 : ℝ) ^ d + 3 * (2 / 3 : ℝ) ^ d * (p i).card⌋₊ M (literal Y i (z i))) :
    Both ⌊C + (2 : ℝ) ^ d * Fintype.card κ + 3 * (2 / 3 : ℝ) ^ d * A⌋₊ (V Y H S)
      (fun x => ((2 : ℝ) ^ Fintype.card κ)⁻¹ * (M ^ Fintype.card κ)⁻¹ * bit (H (Y x))) := by
  let a := (2 : ℝ) ^ d
  let b := 3 * (2 / 3 : ℝ) ^ d
  let v := fun i => ⌊a + b * (p i).card⌋₊
  have ha : 0 ≤ a := pow_nonneg (by norm_num) _
  have hb : 0 ≤ b := mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have hv : ∀ i, (v i : ℝ) ≤ a + b * (p i).card := fun _ =>
    Nat.floor_le (add_nonneg ha (mul_nonneg hb (Nat.cast_nonneg _)))
  have width : ⌊C⌋₊ + ∑ i, v i ≤ ⌊C + a * Fintype.card κ + b * A⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_sum]
    refine (add_le_add (Nat.floor_le hC) (sum_le_sum (fun i _ => hv i))).trans ?_
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
        mul_comm _ a, ← add_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hA hb) _
  have pair := V_signs (v := v) (w := ⌊C⌋₊) hM hy
    (fun z hz => Nat.le_floor (hw z hz)) hl
  exact ⟨pair.1.mono width, pair.2.mono width⟩

/-- The same certificate widths work for both V and 1 - V. The zero
terms on negative words become constant ones for the complement. -/
theorem V_complement (hy : ∀ i, LocalOn (p i) (fun x => Y x i))
    (hw : ∀ z, H z = true → ∑ i ∈ S z, (p i).card ≤ w) :
    InCone w (V Y H S) ∧ InCone w (fun x => 1 - V Y H S x) := by
  have terms : ∀ z, InCone w (masked Y H S z) ∧
      InCone w (fun x => 1 - masked Y H S z x) := by
    intro z
    unfold masked
    cases hz : H z with
    | false =>
      simp only [bit, hz, Bool.false_eq_true, if_false, zero_mul, sub_zero]
      exact ⟨InCone.const le_rfl, InCone.const zero_le_one⟩
    | true =>
      simp only [bit, hz, if_true, one_mul]
      refine ⟨cert_cone hy (hw z hz) z, InCone.of_local
        (card_biUnion_le.trans (hw z hz)) ?_ ?_⟩
      · exact fun x y h => congrArg (1 - ·) (cert_local hy (S z) z x y h)
      · intro x
        simp only [cert, cylinder]
        split <;> simp
  have hp : 0 < (2 : ℝ) ^ Fintype.card κ := pow_pos (by norm_num) _
  have h₁ := InCone.sum univ (F := masked Y H S) (fun z _ => (terms z).1)
  have h₂ := InCone.sum univ (F := fun z x => 1 - masked Y H S z x)
    (fun z _ => (terms z).2)
  refine ⟨h₁.scale (inv_nonneg.mpr hp.le), (h₂.scale (inv_nonneg.mpr hp.le)).congr ?_⟩
  intro x
  have count : (∑ _z : Input κ, (1 : ℝ)) = 2 ^ Fintype.card κ := by
    simp [Input, Fintype.card_fun]
  simp only [V, sum_sub_distrib, count, mul_sub]
  rw [← div_eq_inv_mul, div_self hp.ne']

/-- Logical validity of the certificates is used here, independently
of the width and signed-weight arguments. -/
theorem V_vanishes
    (valid : ∀ z, H z = true → ∀ y, (∀ i ∈ S z, y i = z i) → H y = true)
    (x : Input ι) (hx : H (Y x) = false) : V Y H S x = 0 := by
  unfold V
  suffices (∑ z, masked Y H S z x) = 0 by rw [this, mul_zero]
  refine sum_eq_zero fun z _ => ?_
  cases hz : H z with
  | false => simp [masked, bit, hz]
  | true =>
    have hne : restrict (S z) (Y x) ≠ restrict (S z) z := by
      intro he
      have h := valid z hz (Y x) (fun i hi => congrFun he ⟨i, hi⟩)
      rw [hx] at h
      contradiction
    simp [masked, cert, cylinder, hne]

end Labels

/-! ## Why a pointwise bound cannot replace the coefficient budget -/

/-- If the test points hit every allowed cylinder through x, their
combined value must dominate the value at x. -/
theorem InCone.cover_le {J : Type} [Fintype J] (h : InCone w f)
    (x : Input ι) (y : J → Input ι)
    (hit : ∀ s : Finset ι, s.card ≤ w → ∃ j, ∀ i ∈ s, y j i = x i) :
    f x ≤ ∑ j, f (y j) := by
  obtain ⟨T, ht, r, hw, hr⟩ := h
  simp only [hr]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨j, hj⟩ := hit (r i).bits (hw i)
  have hsame : (r i).eval (y j) = (r i).eval x := by
    unfold Row.eval
    rw [cylinder_local _ _ (y j) x hj]
  rw [← hsame]
  exact single_le_sum (f := fun k => (r i).eval (y k))
    (fun k _ => (r i).eval_nonneg _) (mem_univ j)

/-- If z mixes coordinates of x and y, every cylinder covering both
endpoints also covers z. Hence the mass pays at least f(x)+f(y)-f(z). -/
theorem mass_lower_bound {T : Type} [Fintype T] (r : T → Row ι)
    (hr : ∀ a, f a = ∑ i, (r i).eval a) {x y z : Input ι}
    (hz : ∀ j, z j = x j ∨ z j = y j) :
    f x + f y ≤ (∑ i, (r i).weight) + f z := by
  rw [hr, hr, hr, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hw := (r i).nonneg
  have hn := (r i).eval_nonneg z
  by_cases hx : restrict (r i).bits x = restrict (r i).bits (r i).center
  · by_cases hy : restrict (r i).bits y = restrict (r i).bits (r i).center
    · have he : restrict (r i).bits z = restrict (r i).bits (r i).center := by
        funext j
        rcases hz j with h | h
        · exact h.trans (congrFun hx j)
        · exact h.trans (congrFun hy j)
      simp [Row.eval, cylinder, hx, hy, he]
    · have hx' : (r i).eval x = (r i).weight := by simp [Row.eval, cylinder, hx]
      have hy' : (r i).eval y = 0 := by simp [Row.eval, cylinder, hy]
      rw [hx', hy']
      exact add_le_add_left hn _
  · have hx' : (r i).eval x = 0 := by simp [Row.eval, cylinder, hx]
    have hy' : (r i).eval y ≤ (r i).weight := by
      unfold Row.eval cylinder
      split <;> simp [hw]
    rw [hx', zero_add]
    exact hy'.trans (le_add_of_nonneg_right hn)

namespace ThreeBits

/-- Not-all-equal. Its complement is supported on the two constant inputs. -/
def nae (x : Input (Fin 3)) : Bool := (x 0 != x 1) || (x 1 != x 2)

def X : Value (Fin 3) := fun x => bit (nae x)

def nextBit (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 2 else 0

/-- Each nonconstant word has exactly two disagreeing edges on the triangle. -/
theorem signed_nae : Signed 2 (3 / 2) X := by
  refine ⟨Fin 3, inferInstance, fun _ => 1 / 2, fun i x => x i != x (nextBit i),
    ?_, ?_, ?_⟩
  · norm_num [abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) by norm_num)]
  · intro i
    refine ⟨{i, nextBit i}, ?_, ?_⟩
    · exact (card_insert_le _ _).trans (by simp)
    · intro x y h
      simp only [h i (by simp), h (nextBit i) (by simp)]
  · intro x
    rw [Fin.sum_univ_three]
    have a : nextBit 0 = 1 := rfl
    have b : nextBit 1 = 2 := rfl
    have c : nextBit 2 = 0 := rfl
    cases h₀ : x 0 <;> cases h₁ : x 1 <;> cases h₂ : x 2 <;>
      norm_num [X, nae, bit, a, b, c, h₀, h₁, h₂]

/-- Every width-two cylinder through 000 contains a one-hot input.
Thus a nonnegative representation of M-X forces M ≤ 3(M-1). -/
theorem shift_lower {M : ℝ} (hc : InCone 2 (fun x => M - X x)) : 3 / 2 ≤ M := by
  let y : Fin 3 → Input (Fin 3) := fun i j => decide (j = i)
  have hit : ∀ s : Finset (Fin 3), s.card ≤ 2 → ∃ i, ∀ j ∈ s, y i j = false := by
    intro s hw
    have hmiss : ∃ i : Fin 3, i ∉ s := by
      by_contra! hall
      have hle := card_le_card (show univ ⊆ s from fun i _ => hall i)
      simp only [card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨i, hi⟩ := hmiss
    refine ⟨i, fun j hj => ?_⟩
    have hne : j ≠ i := fun he => hi (he ▸ hj)
    simp [y, hne]
  have h := hc.cover_le (fun _ => false) y hit
  have hne : (1 : Fin 3) ≠ 2 := by omega
  rw [Fin.sum_univ_three] at h
  norm_num [X, bit, nae, y, hne] at h
  linarith

theorem signed_iff {M : ℝ} : Signed 2 M X ↔ 3 / 2 ≤ M := by
  constructor
  · exact fun h => shift_lower h.shift.2
  · intro h
    obtain ⟨T, ht, c, B, hm, hl, he⟩ := signed_nae
    exact ⟨T, ht, c, B, hm.trans h, hl, he⟩

/-- X takes values in [0,1] and has signed width two, yet 1-X
has no conical representation of width two. -/
theorem pointwise_gap : Signed 2 (3 / 2) X ∧ (∀ x, 0 ≤ X x ∧ X x ≤ 1) ∧
    ¬ InCone 2 (fun x => 1 - X x) := by
  refine ⟨signed_nae, ?_, ?_⟩
  · intro x
    unfold X bit
    split <;> simp
  · intro hc
    have h := shift_lower hc
    norm_num at h

/-- The complement is one Boolean atom of mass one. Every exact
nonnegative cylinder representation has mass at least two. -/
theorem mass_gap : Signed 3 1 (fun x => 1 - X x) ∧
    ∀ (T : Type) (_ : Fintype T) (r : T → Row (Fin 3)),
      (∀ x, 1 - X x = ∑ i, (r i).eval x) → 2 ≤ ∑ i, (r i).weight := by
  constructor
  · refine ⟨Unit, inferInstance, fun _ => 1, fun _ x => !(nae x), by simp, ?_, ?_⟩
    · exact fun _ => ⟨univ, by simp, fun x y h =>
        congrArg (fun z => !(nae z)) (funext fun i => h i (mem_univ _))⟩
    · intro x
      unfold X
      cases h : nae x <;> simp [bit, h]
  · intro T ht r hr
    have h := mass_lower_bound (f := fun x => 1 - X x) r hr
      (x := fun _ => false) (y := fun _ => true) (z := fun i => decide (i = 0))
      (by intro j; by_cases hj : j = 0 <;> simp [hj])
    norm_num [X, nae, bit] at h
    exact h

end ThreeBits

/- Kernel dependency audit for the principal results. -/
#print axioms cylinder_one_iff
#print axioms truth_table
#print axioms truth_table_range
#print axioms row_weight_le
#print axioms InCone.of_local
#print axioms InCone.mul
#print axioms Both.prod
#print axioms bounded_shift
#print axioms signed_to_cone
#print axioms word_signs
#print axioms V_signs
#print axioms V_budget
#print axioms V_complement
#print axioms V_vanishes
#print axioms ThreeBits.signed_iff
#print axioms ThreeBits.pointwise_gap
#print axioms ThreeBits.mass_gap

end SignToCone
