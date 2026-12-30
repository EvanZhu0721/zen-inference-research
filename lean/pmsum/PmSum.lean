import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.EReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite exact samplers and the price comparison in price-maximum.md.
A menu records the actual response and probe count of each deterministic
tree on each legal input. Only probing trees need indices. Constant leaves
are represented separately, including when several have the same letter.
-/

noncomputable section
open Finset
open scoped Classical
namespace PmSum

abbrev Rows (Y : Type) := Bool → Y → ℝ

variable {Y : Type} [Fintype Y]

structure Valid (ρ : Rows Y) : Prop where
  nn : ∀ b y, 0 ≤ ρ b y
  total : ∀ b, ∑ y, ρ b y = 1

structure Menu (Y : Type) where
  X : Type
  T : Type
  [fx : Fintype X]
  [ft : Fintype T]
  label : X → Bool
  rep : Bool → X
  realizes : ∀ b, label (rep b) = b
  out : T → X → Y
  reads : T → X → ℕ
  starts : ∀ i x, 1 ≤ reads i x

attribute [instance] Menu.fx Menu.ft

abbrev Mix (A : Menu Y) := (Y → ℝ) × (A.T → ℝ)

variable {A D F G : Menu Y} {ρ : Rows Y} {q : Mix A}

def start (A : Menu Y) (q : Mix A) := ∑ i, q.2 i

def law (A : Menu Y) (q : Mix A) (x : A.X) (y : Y) :=
  q.1 y + ∑ i, if A.out i x = y then q.2 i else 0

def mean (A : Menu Y) (q : Mix A) (x : A.X) :=
  ∑ i, q.2 i * (A.reads i x : ℝ)

def worst (A : Menu Y) (q : Mix A) :=
  univ.sup' ⟨A.rep true, mem_univ _⟩ (mean A q)

structure Exact (A : Menu Y) (ρ : Rows Y) (q : Mix A) : Prop where
  leaf : ∀ y, 0 ≤ q.1 y
  tree : ∀ i, 0 ≤ q.2 i
  total : (∑ y, q.1 y) + start A q = 1
  output : ∀ x y, law A q x y = ρ (A.label x) y

def Feasible (A : Menu Y) (ρ : Rows Y) := ∃ q, Exact A ρ q

theorem mean_le (q : Mix A) (x : A.X) : mean A q x ≤ worst A q :=
  le_sup' (mean A q) (mem_univ x)

theorem worst_le {c : ℝ} (h : ∀ x, mean A q x ≤ c) : worst A q ≤ c :=
  sup'_le _ _ (fun x _ => h x)

theorem worst_at (A : Menu Y) (q : Mix A) : ∃ x, worst A q = mean A q x := by
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup' (s := univ)
    ⟨A.rep true, mem_univ _⟩ (mean A q)
  exact ⟨x, hx⟩

theorem Exact.start_nn (h : Exact A ρ q) : 0 ≤ start A q :=
  sum_nonneg fun i _ => h.tree i

theorem Exact.start_le (h : Exact A ρ q) : start A q ≤ worst A q := by
  refine le_trans ?_ (mean_le q (A.rep true))
  apply sum_le_sum
  intro i _
  exact le_mul_of_one_le_right (h.tree i) (by exact_mod_cast A.starts i (A.rep true))

theorem Exact.below (h : Exact A ρ q) (b : Bool) (y : Y) : q.1 y ≤ ρ b y := by
  have he := h.output (A.rep b) y
  rw [A.realizes, law] at he
  rw [← he]
  exact le_add_of_nonneg_right <| sum_nonneg fun i _ =>
    ite_nonneg (h.tree i) le_rfl

theorem Exact.valid (h : Exact A ρ q) : Valid ρ := by
  refine ⟨fun b y => (h.leaf y).trans (h.below b y), fun b => ?_⟩
  conv_lhs => rw [← A.realizes b]
  simp_rw [← h.output, law]
  rw [sum_add_distrib, sum_comm (s := univ) (t := (univ : Finset A.T))]
  simpa [start] using h.total

/- The coefficient s is paid once on a probing run. -/
def charge (A : Menu Y) (w s : ℝ) (q : Mix A) :=
  w * worst A q + s * start A q

def fee (A : Menu Y) (w s : ℝ) (ρ : Rows Y) :=
  sInf (charge A w s '' {q | Exact A ρ q})

def price (A : Menu Y) (ρ : Rows Y) := fee A 1 0 ρ

theorem compact_exact (A : Menu Y) (ρ : Rows Y) : IsCompact {q | Exact A ρ q} := by
  have hs : Continuous (start A) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hl (x : A.X) (y : Y) : Continuous fun q => law A q x y := by
    refine ((continuous_apply y).comp continuous_fst).add (continuous_finset_sum _ ?_)
    intro i _
    by_cases he : A.out i x = y
    · simp only [he, if_true]
      exact (continuous_apply i).comp continuous_snd
    · simp only [he, if_false]
      exact continuous_const
  have hc : IsClosed {q | Exact A ρ q} := by
    have he : {q | Exact A ρ q} = Set.Ici (0 : Mix A) ∩
        ({q | (∑ y, q.1 y) + start A q = 1} ∩
        {q | ∀ x y, law A q x y = ρ (A.label x) y}) := by
      ext q
      exact ⟨fun h => ⟨⟨h.leaf, h.tree⟩, h.total, h.output⟩,
        fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩⟩
    rw [he, Set.setOf_forall]
    refine isClosed_Ici.inter (IsClosed.inter (isClosed_eq ?_ continuous_const) ?_)
    · exact (continuous_finset_sum _ fun y _ =>
        (continuous_apply y).comp continuous_fst).add hs
    · refine isClosed_iInter fun x => ?_
      rw [Set.setOf_forall]
      exact isClosed_iInter fun y => isClosed_eq (hl x y) continuous_const
  apply (isCompact_Icc (a := (0 : Mix A)) (b := (1, 1))).of_isClosed_subset hc
  intro q h
  change Exact A ρ q at h
  refine ⟨⟨h.leaf, h.tree⟩, ?_, ?_⟩
  · intro y
    have hi := single_le_sum (f := q.1) (fun i _ => h.leaf i) (mem_univ y)
    change q.1 y ≤ 1
    linarith [h.total, h.start_nn]
  · intro i
    have hi : q.2 i ≤ start A q := single_le_sum (fun j _ => h.tree j) (mem_univ i)
    change q.2 i ≤ 1
    linarith [h.total, sum_nonneg (s := univ) (fun y _ => h.leaf y)]

theorem fee_min (h : Feasible A ρ) (w s : ℝ) :
    ∃ q, Exact A ρ q ∧ fee A w s ρ = charge A w s q ∧
      ∀ u, Exact A ρ u → fee A w s ρ ≤ charge A w s u := by
  have hc : Continuous (worst A) := by
    let f : A.X → Mix A → ℝ := fun x q => mean A q x
    have he : worst A = univ.sup' ⟨A.rep true, mem_univ _⟩ f :=
      funext fun q => (Finset.sup'_apply _ f q).symm
    rw [he]
    refine Continuous.finset_sup' _ fun x _ => continuous_finset_sum _ ?_
    exact fun i _ => ((continuous_apply i).comp continuous_snd).mul continuous_const
  have hs : Continuous (start A) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).comp continuous_snd
  have hf : Continuous (charge A w s) :=
    (continuous_const.mul hc).add (continuous_const.mul hs)
  obtain ⟨q, hq, hm⟩ := (compact_exact A ρ).exists_isMinOn h hf.continuousOn
  have he : IsLeast (charge A w s '' {q | Exact A ρ q}) (charge A w s q) := by
    refine ⟨⟨q, hq, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hm hu
  refine ⟨q, hq, he.csInf_eq, fun u hu => ?_⟩
  rw [show fee A w s ρ = _ from he.csInf_eq]
  exact hm hu

theorem price_min (h : Feasible A ρ) :
    ∃ q, Exact A ρ q ∧ price A ρ = worst A q ∧
      ∀ u, Exact A ρ u → price A ρ ≤ worst A u := by
  simpa [price, charge] using fee_min h 1 0

theorem Exact.upper (h : Exact A ρ q) : price A ρ ≤ worst A q := by
  obtain ⟨_, _, _, hm⟩ := price_min (A := A) (ρ := ρ) ⟨q, h⟩
  exact hm q h

theorem fee_bounds (h : Feasible A ρ) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s) :
    w * price A ρ ≤ fee A w s ρ ∧ fee A w s ρ ≤ (w + s) * price A ρ := by
  obtain ⟨q, hq, he, hm⟩ := fee_min h w s
  obtain ⟨u, hu, hu', _⟩ := price_min h
  constructor
  · rw [he, charge]
    exact (mul_le_mul_of_nonneg_left hq.upper hw).trans
      (le_add_of_nonneg_right (mul_nonneg hs hq.start_nn))
  · rw [hu', add_mul]
    exact (hm u hu).trans (add_le_add_left (mul_le_mul_of_nonneg_left hu.start_le hs) _)

/- Removing a subprobability common to both rows. -/
def rest (a : Y → ℝ) := 1 - ∑ y, a y

def residual (ρ : Rows Y) (a : Y → ℝ) : Rows Y :=
  fun b y => (ρ b y - a y) / rest a

structure Common (ρ : Rows Y) (a : Y → ℝ) : Prop where
  nn : ∀ y, 0 ≤ a y
  le : ∀ b y, a y ≤ ρ b y

variable {a : Y → ℝ}

theorem Valid.rest_nn (h : Valid ρ) (ha : Common ρ a) : 0 ≤ rest a := by
  have hi := sum_le_sum (s := univ) (fun y _ => ha.le true y)
  rw [h.total] at hi
  exact sub_nonneg.mpr hi

theorem Valid.residual (h : Valid ρ) (ha : Common ρ a) (hp : 0 < rest a) :
    Valid (PmSum.residual ρ a) := by
  refine ⟨fun b y => div_nonneg (sub_nonneg.mpr (ha.le b y)) hp.le, fun b => ?_⟩
  simp only [PmSum.residual, ← sum_div, sum_sub_distrib, h.total]
  exact div_self hp.ne'

theorem Valid.free (h : Valid ρ) (ha : Common ρ a) (hp : rest a = 0) (M : Menu Y) :
    Exact M ρ (a, 0) ∧ worst M (a, 0) = 0 := by
  have ht := sub_eq_zero.mp hp
  refine ⟨⟨ha.nn, fun _ => le_rfl, by simp [start, ← ht], ?_⟩, ?_⟩
  · intro x y
    have he : ∑ i, (ρ (M.label x) i - a i) = 0 := by
      rw [sum_sub_distrib, h.total, ← ht, sub_self]
    have hy := (sum_eq_zero_iff_of_nonneg (fun i _ =>
      sub_nonneg.mpr (ha.le (M.label x) i))).mp he y (mem_univ _)
    simpa [law] using (sub_eq_zero.mp hy).symm
  · obtain ⟨x, hx⟩ := worst_at M (a, 0)
    simp [hx, mean]

def trim (A : Menu Y) (q : Mix A) (a : Y → ℝ) : Mix A :=
  (fun y => (q.1 y - a y) / rest a, fun i => q.2 i / rest a)

def blend (A : Menu Y) (a : Y → ℝ) (u : Mix A) : Mix A :=
  (fun y => a y + rest a * u.1 y, fun i => rest a * u.2 i)

theorem Exact.trim (h : Exact A ρ q) (ha : ∀ y, a y ≤ q.1 y) (hp : 0 < rest a) :
    Exact A (residual ρ a) (PmSum.trim A q a) := by
  refine ⟨fun y => div_nonneg (sub_nonneg.mpr (ha y)) hp.le,
    fun i => div_nonneg (h.tree i) hp.le, ?_, ?_⟩
  · simp only [PmSum.trim, start, ← sum_div, ← add_div, sum_sub_distrib]
    rw [div_eq_iff hp.ne', one_mul, rest]
    have ht := h.total
    unfold start at ht
    linarith
  · intro x y
    have he := h.output x y
    unfold law at he
    have hd (i : A.T) : (if A.out i x = y then q.2 i / rest a else 0) =
        (if A.out i x = y then q.2 i else 0) / rest a := by split <;> simp
    simp only [law, PmSum.trim, residual, hd, ← sum_div, ← add_div]
    rw [← he]
    congr 1
    ring

theorem Exact.blend {u : Mix A} (h : Exact A (residual ρ a) u)
    (ha : Common ρ a) (hp : 0 < rest a) : Exact A ρ (PmSum.blend A a u) := by
  refine ⟨fun y => add_nonneg (ha.nn y) (mul_nonneg hp.le (h.leaf y)),
    fun i => mul_nonneg hp.le (h.tree i), ?_, ?_⟩
  · simp only [PmSum.blend, start, sum_add_distrib, ← mul_sum]
    rw [add_assoc, ← mul_add, show (∑ y, u.1 y) + ∑ i, u.2 i = 1 from h.total,
      mul_one, rest]
    ring
  · intro x y
    have he := h.output x y
    unfold law residual at he
    simp only [law, PmSum.blend, ← mul_ite_zero, ← mul_sum]
    rw [add_assoc, ← mul_add, he, mul_div_cancel₀ _ hp.ne']
    ring

theorem worst_blend (u : Mix A) (hp : 0 ≤ rest a) :
    worst A (blend A a u) = rest a * worst A u := by
  have he (x) : mean A (blend A a u) x = rest a * mean A u x := by
    simp only [mean, blend, mul_sum, mul_assoc]
  apply le_antisymm
  · apply worst_le
    intro x
    rw [he]
    exact mul_le_mul_of_nonneg_left (mean_le u x) hp
  · obtain ⟨x, hx⟩ := worst_at A u
    rw [hx, ← he]
    exact mean_le _ _

theorem worst_trim (q : Mix A) (hp : 0 < rest a) :
    rest a * worst A (trim A q a) = worst A q := by
  rw [← worst_blend _ hp.le]
  congr 1
  apply Prod.ext
  · funext y
    simp only [blend, trim, mul_div_cancel₀ _ hp.ne']
    ring
  · funext i
    simp only [blend, trim, mul_div_cancel₀ _ hp.ne']

theorem Exact.rest_eq (h : Exact A ρ q) : rest q.1 = start A q := by
  unfold rest
  linarith [h.total]

theorem Exact.conditional_one (h : Exact A ρ q) (hp : 0 < rest q.1) :
    1 ≤ worst A (PmSum.trim A q q.1) := by
  apply le_of_mul_le_mul_left _ hp
  rw [worst_trim q hp, mul_one, h.rest_eq]
  exact h.start_le

/-- The shared-leaf inequality itself holds for arbitrary index sets
with specified convergent sums. Only one target row is needed. -/
theorem shared_mass {ι : Type*} {a d row : ι → ℝ} {A D C : ℝ}
    (ha : HasSum a A) (hd : HasSum d D) (hr : HasSum row 1)
    (hc : HasSum (fun y => min (a y) (d y)) C)
    (h : ∀ y, a y ≤ row y) (k : ∀ y, d y ≤ row y) :
    1 - C ≤ (1 - A) + (1 - D) := by
  have hi (y) : a y + d y ≤ min (a y) (d y) + row y := by
    rcases le_total (a y) (d y) with he | he
    · rw [min_eq_left he]
      exact add_le_add_left (k y) _
    · rw [min_eq_right he, add_comm]
      exact add_le_add_left (h y) _
  have hs : A + D ≤ C + 1 := hasSum_le hi (ha.add hd) (hc.add hr)
  linarith

theorem shared_bound {u : Mix D} (h : Exact A ρ q) (k : Exact D ρ u) :
    rest (fun y => min (q.1 y) (u.1 y)) ≤ worst A q + worst D u := by
  have hr : HasSum (ρ true) 1 := by
    simpa only [h.valid.total] using hasSum_fintype (ρ true)
  have hs := shared_mass (hasSum_fintype q.1) (hasSum_fintype u.1) hr
    (hasSum_fintype _) (h.below true) (k.below true)
  unfold rest
  linarith only [hs, h.start_le, k.start_le, h.total, k.total]

/- Draws include the free leaves. The conditional kernel below need only be
normalized at letters with positive probability under the auxiliary draw. -/
abbrev Draw (A : Menu Y) := Y ⊕ A.T

def mass (A : Menu Y) (q : Mix A) : Draw A → ℝ := Sum.elim q.1 q.2
def answer (A : Menu Y) (x : A.X) : Draw A → Y := Sum.elim id fun i => A.out i x
def probes (A : Menu Y) (x : A.X) : Draw A → ℝ :=
  Sum.elim (fun _ => 0) fun i => (A.reads i x : ℝ)

def emits (A : Menu Y) (x : A.X) (y : Y) (i : Draw A) : ℝ :=
  if answer A x i = y then 1 else 0

theorem Exact.mass_nn (h : Exact A ρ q) (i : Draw A) : 0 ≤ mass A q i := by
  cases i with
  | inl y => exact h.leaf y
  | inr t => exact h.tree t

theorem draw_mean (A : Menu Y) (q : Mix A) (x : A.X) :
    (∑ i, mass A q i * probes A x i) = mean A q x := by
  simp [Fintype.sum_sum_type, mass, probes, mean]

theorem draw_law (A : Menu Y) (q : Mix A) (x : A.X) (y : Y) :
    (∑ i, mass A q i * emits A x y i) = law A q x y := by
  simp [Fintype.sum_sum_type, mass, emits, answer, law]

theorem Exact.fiber (h : Exact A ρ q) (x : A.X) (y : Y) :
    (∑ i, if answer A x i = y then mass A q i else 0) = ρ (A.label x) y := by
  simpa [emits] using (draw_law A q x y).trans (h.output x y)

theorem Exact.atom (h : Exact A ρ q) (x : A.X) (i : Draw A) :
    mass A q i ≤ ρ (A.label x) (answer A x i) := by
  rw [← h.fiber]
  have he := single_le_sum
    (f := fun j => if answer A x j = answer A x i then mass A q j else 0)
    (fun j _ => ite_nonneg (h.mass_nn j) le_rfl) (mem_univ i)
  simpa using he

def post (A : Menu Y) (q : Mix A) (ρ : Rows Y) (b : Bool) (y : Y) (i : Draw A) :=
  if answer A (A.rep b) i = y then mass A q i / ρ b y else 0

theorem post_total (h : Exact A ρ q) {b : Bool} {y : Y} (hy : 0 < ρ b y) :
    ∑ i, post A q ρ b y i = 1 := by
  have he := h.fiber (A.rep b) y
  rw [A.realizes] at he
  have hi (i) : post A q ρ b y i =
      (if answer A (A.rep b) i = y then mass A q i else 0) / ρ b y := by
    unfold post
    split <;> simp
  simp only [hi, ← sum_div, he, div_self hy.ne']

theorem post_nn (h : Exact A ρ q) (b : Bool) (y : Y) (i : Draw A) :
    0 ≤ post A q ρ b y i :=
  ite_nonneg (div_nonneg (h.mass_nn i) (h.valid.nn b y)) le_rfl

theorem post_forces (b : Bool) (y : Y) (i : Draw A)
    (hi : 0 < post A q ρ b y i) : answer A (A.rep b) i = y := by
  by_contra hn
  simp [post, hn] at hi

variable {u : Mix D}

theorem restore_atom (h : Exact A ρ q) (k : Exact D ρ u) (v : D.X) (i : Draw A) :
    (∑ j, mass D u j * post A q ρ (D.label v) (answer D v j) i) = mass A q i := by
  let b := D.label v
  let y := answer A (A.rep b) i
  have hi (j) : mass D u j * post A q ρ (D.label v) (answer D v j) i =
      (if answer D v j = y then mass D u j else 0) * (mass A q i / ρ b y) := by
    by_cases he : answer D v j = y
    · unfold post
      rw [if_pos he, he]
      simp [y, b]
    · have hn : answer A (A.rep (D.label v)) i ≠ answer D v j := Ne.symm he
      simp [post, hn, he]
  simp only [hi, ← sum_mul, k.fiber]
  change ρ b y * (mass A q i / ρ b y) = _
  by_cases hz : ρ b y = 0
  · have hl := h.atom (A.rep b) i
    rw [A.realizes] at hl
    have h0 : mass A q i = 0 := le_antisymm (hl.trans_eq hz) (h.mass_nn i)
    simp [h0]
  · exact mul_div_cancel₀ _ hz

def chosen (A D : Menu Y) (q : Mix A) (u : Mix D) (ρ : Rows Y)
    (v : D.X) (f : Draw A → ℝ) :=
  ∑ j, mass D u j * ∑ i, post A q ρ (D.label v) (answer D v j) i * f i

theorem restore (h : Exact A ρ q) (k : Exact D ρ u)
    {p : D.X → ℝ} (hp : ∑ v, p v = 1) (f : Draw A → ℝ) :
    (∑ v, p v * chosen A D q u ρ v f) = ∑ i, mass A q i * f i := by
  have he (v) : chosen A D q u ρ v f = ∑ i, mass A q i * f i := by
    unfold chosen
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, restore_atom h k]
  simp only [he, ← sum_mul, hp, one_mul]

def forced (A D : Menu Y) (q : Mix A) (u : Mix D) (ρ : Rows Y)
    (v : Draw D → D.X) (y : Y) :=
  ∑ j, mass D u j * ∑ i, post A q ρ (D.label (v j)) (answer D (v j) j) i *
    emits A (A.rep (D.label (v j))) y i

theorem forced_law (h : Exact A ρ q) (k : Exact D ρ u)
    (d : D.X) (v : Draw D → D.X)
    (hv : ∀ j, 0 < mass D u j → answer D (v j) j = answer D d j) (y : Y) :
    forced A D q u ρ v y = ρ (D.label d) y := by
  rw [← k.fiber d y]
  apply sum_congr rfl
  intro j _
  rcases (k.mass_nn j).eq_or_lt with hz | hj
  · simp [← hz]
  have hy := hj.trans_le (k.atom (v j) j)
  let b := D.label (v j)
  let z := answer D (v j) j
  have he (i) : post A q ρ b z i * emits A (A.rep b) y i =
      post A q ρ b z i * (if z = y then 1 else 0) := by
    rcases (post_nn h b z i).eq_or_lt with hi | hi
    · simp [← hi]
    · simp only [emits, post_forces b z i hi]
  rw [← hv j hj]
  change mass D u j * (∑ i, post A q ρ b z i * emits A (A.rep b) y i) =
    if z = y then _ else _
  simp only [he, ← sum_mul]
  rw [post_total h hy]
  simp

/- A counterexample to replacing the product law on I by an adaptive
choice of a legal word. Both fixed-input experiments are fair. -/
namespace Example

def bit : Menu Bool where
  X := Bool
  T := Bool
  label := id
  rep := id
  realizes _ := rfl
  out i x := if x = i then true else false
  reads _ _ := 1
  starts _ _ := le_rfl

def fair : Rows Bool := fun _ _ => 1 / 2
def primary : Mix bit := (fun _ => 1 / 2, fun _ => 0)
def aux : Mix bit := (fun _ => 0, fun _ => 1 / 2)
def word : Draw bit → bit.X := Sum.elim (fun _ => false) id

def adaptiveTrue : ℝ :=
  ∑ j, mass bit aux j * ∑ i,
    post bit primary fair (bit.label (word j)) (answer bit (word j) j) i *
      emits bit false true i

theorem dependent_word :
    Exact bit fair primary ∧ Exact bit fair aux ∧
    (∀ j, 0 < mass bit aux j → answer bit (word j) j = true) ∧
    adaptiveTrue = 1 ∧ adaptiveTrue ≠ fair false true := by
  have expand (f : bit.T → ℝ) : (∑ i, f i) = f true + f false :=
    Fintype.sum_bool f
  have reply (i x : Bool) : bit.out i x = (if x = i then true else false) := rfl
  have hp : Exact bit fair primary := by
    constructor
    · intro y
      norm_num [primary]
    · exact fun _ => le_rfl
    · norm_num [start, primary, bit, Fintype.sum_bool]
    · intro x y
      simp [law, primary, fair]
  have hu : Exact bit fair aux := by
    constructor
    · exact fun _ => le_rfl
    · intro i
      norm_num [aux]
    · norm_num [start, aux, bit, Fintype.sum_bool]
    · intro x y
      change Bool at x
      cases x <;> cases y <;> norm_num [law, bit, aux, fair, expand, reply, Fintype.sum_bool]
  have he : adaptiveTrue = 1 := by
    norm_num [adaptiveTrue, bit, word, post, emits, answer, mass, aux, primary,
      fair, expand, reply, Fintype.sum_sum_type, Fintype.sum_bool]
  refine ⟨hp, hu, ?_, he, by rw [he]; norm_num [fair]⟩
  intro j
  cases j <;> simp [bit, aux, mass, word, answer]

end Example

/- Interfaces to physical implementations. No restriction is made on the
sizes of the four menus or on how their input sets are related. -/
structure Rates where
  w : ℝ
  s : ℝ
  t : ℝ
  L : ℝ
  H : ℝ

variable {r : Rates} {w s ε γ : ℝ}

def Normalized (M : Menu Y) (v : Mix M) :=
  (∀ y, 0 ≤ v.1 y) ∧ (∀ i, 0 ≤ v.2 i) ∧ (∑ y, v.1 y) + start M v = 1

theorem Exact.normalized (h : Exact A ρ q) : Normalized A q :=
  ⟨h.leaf, h.tree, h.total⟩

/-- The encoding prior is fixed before the physical mixture is supplied.
The simulation has to preserve all its laws, even for a mixture that
does not sample an experiment on the labels. -/
def Simulates (M A : Menu Y) (w s : ℝ) :=
  ∃ p : A.X → M.X → ℝ, (∀ x z, 0 ≤ p x z) ∧ (∀ x, ∑ z, p x z = 1) ∧
    (∀ x z, 0 < p x z → M.label z = A.label x) ∧
    ∀ v, Normalized M v → ∃ q, Normalized A q ∧
      (∀ x y, law A q x y = ∑ z, p x z * law M v z y) ∧
      ∀ x, w * mean A q x + s * start A q ≤ ∑ z, p x z * mean M v z

/-- One fixed decoding map also covers the dummy positive word on II. -/
def Implements (M A : Menu Y) (w s : ℝ) :=
  ∃ decode : M.X → A.X, (∀ z, A.label (decode z) = M.label z) ∧
    ∀ q, Normalized A q → ∃ v, Normalized M v ∧
      (∀ z y, law M v z y = law A q (decode z) y) ∧
      ∀ z, mean M v z ≤ w * mean A q (decode z) + s * start A q

theorem sim_lower {M : Menu Y} (hs : Simulates M A w s)
    (hm : Feasible M ρ) : fee A w s ρ ≤ price M ρ := by
  obtain ⟨v, hv, he, _⟩ := price_min hm
  obtain ⟨p, hn, ht, hp, sim⟩ := hs
  obtain ⟨q, ⟨ha, hb, hsum⟩, ho, hc⟩ := sim v hv.normalized
  have hq : Exact A ρ q := by
    refine ⟨ha, hb, hsum, fun x y => ?_⟩
    rw [ho]
    calc
      _ = ∑ z, p x z * ρ (A.label x) y := by
        apply sum_congr rfl
        intro z _
        rcases (hn x z).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [hv.output, hp x z h]
      _ = _ := by rw [← sum_mul, ht, one_mul]
  obtain ⟨_, _, _, hl⟩ := fee_min (A := A) (ρ := ρ) ⟨q, hq⟩ w s
  obtain ⟨x, hx⟩ := worst_at A q
  rw [he]
  refine (hl q hq).trans ?_
  rw [charge, hx]
  refine (hc x).trans (le_trans (sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (mean_le v z) (hn x z)) ?_)
  rw [← sum_mul, ht, one_mul]

theorem activation_identity (hs : Simulates F A w s) (hi : Implements F A w s)
    (hw : 0 ≤ w) (ha : Feasible A ρ) : price F ρ = fee A w s ρ := by
  obtain ⟨q, hq, he, _⟩ := fee_min ha w s
  obtain ⟨decode, hd, lift⟩ := hi
  obtain ⟨v, ⟨ha', hb, ht⟩, ho, hc⟩ := lift q hq.normalized
  have hv : Exact F ρ v := by
    refine ⟨ha', hb, ht, fun z y => ?_⟩
    rw [ho, hq.output, hd]
  refine le_antisymm (hv.upper.trans (worst_le ?_)) (sim_lower hs ⟨v, hv⟩)
  intro z
  rw [he, charge]
  exact (hc z).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (mean_le q (decode z)) hw) _)

def OnI (A D G : Menu Y) (r : Rates) (ρ : Rows Y)
    (q : Mix A) (u : Mix D) (v : Mix G) (z : G.X) :=
  ∃ (x : A.X) (p : D.X → ℝ), A.label x = G.label z ∧
    (∀ d, 0 ≤ p d) ∧ (∑ d, p d = 1) ∧
    (∀ y, law G v z y = ∑ d, p d * chosen A D q u ρ d (emits A x y)) ∧
    mean G v z ≤ r.s + r.w * ∑ d, p d * chosen A D q u ρ d (probes A x)

def OnII (A D G : Menu Y) (r : Rates) (ρ : Rows Y)
    (q : Mix A) (u : Mix D) (v : Mix G) (z : G.X) :=
  ∃ (d : D.X) (witness : Draw D → D.X) (cost : Draw D → ℝ),
    D.label d = G.label z ∧
    (∀ j, 0 < mass D u j → answer D (witness j) j = answer D d j) ∧
    (∀ y, law G v z y = forced A D q u ρ witness y) ∧
    mean G v z ≤ ∑ j, mass D u j * cost j ∧
    ∀ j, cost j ≤ r.L * probes D d j + r.H

def ImplementsChoice (A D G : Menu Y) (r : Rates) :=
  ∀ ρ q u, Exact A ρ q → Exact D ρ u →
    ∃ v : Mix G, Normalized G v ∧
      ∀ z, OnI A D G r ρ q u v z ∨ OnII A D G r ρ q u v z

theorem OnI.bound {v : Mix G} {z : G.X} (cert : OnI A D G r ρ q u v z)
    (hw : 0 ≤ r.w) (h : Exact A ρ q) (k : Exact D ρ u) :
    (∀ y, law G v z y = ρ (G.label z) y) ∧ mean G v z ≤ r.s + r.w * worst A q := by
  obtain ⟨x, p, he, _, hp, ho, hx⟩ := cert
  constructor
  · intro y
    rw [ho, restore h k hp, draw_law, h.output, he]
  · rw [restore h k hp, draw_mean] at hx
    exact hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left (mean_le q x) hw) _)

theorem OnII.bound {v : Mix G} {z : G.X} (cert : OnII A D G r ρ q u v z)
    (hl : 0 ≤ r.L) (h : Exact A ρ q) (k : Exact D ρ u) :
    (∀ y, law G v z y = ρ (G.label z) y) ∧ mean G v z ≤ r.L * worst D u + r.H := by
  obtain ⟨d, f, c, he, hf, ho, hd, hc⟩ := cert
  constructor
  · intro y
    rw [ho, forced_law h k d f hf, he]
  · have ht : (∑ j, mass D u j) = 1 := by
      simpa [Fintype.sum_sum_type, mass, start] using k.total
    calc
      _ ≤ ∑ j, mass D u j * c j := hd
      _ ≤ ∑ j, mass D u j * (r.L * probes D d j + r.H) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (k.mass_nn j)
      _ = r.L * mean D u d + r.H := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, ht, one_mul]
        rw [← draw_mean, mul_sum]
        congr 1
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (mean_le u d) hl) _

theorem choice_bound (hc : ImplementsChoice A D G r)
    (hw : 0 ≤ r.w) (hl : 0 ≤ r.L) (h : Exact A ρ q) (k : Exact D ρ u) :
    ∃ v, Exact G ρ v ∧
      worst G v ≤ max (r.s + r.w * worst A q) (r.L * worst D u + r.H) := by
  obtain ⟨v, ⟨ha, hb, ht⟩, hv⟩ := hc ρ q u h k
  refine ⟨v, ⟨ha, hb, ht, ?_⟩, worst_le ?_⟩
  · intro z
    exact (hv z).elim (fun a => (a.bound hw h k).1) (fun a => (a.bound hl h k).1)
  · intro z
    exact (hv z).elim (fun a => le_max_of_le_left (a.bound hw h k).2)
      (fun a => le_max_of_le_right (a.bound hl h k).2)

structure Bridge (A D F G : Menu Y) (r : Rates) : Prop where
  fromF : Simulates F A r.w r.s
  toF : Implements F A r.w r.s
  fromI : Simulates G A r.w r.s
  fromII : Simulates G D r.t 0
  choose : ImplementsChoice A D G r

/- Numerical interface to (9). L = e t / (e - 1), H = 2Je + 3Jcn. -/
def beta (ε γ : ℝ) := ε * γ / (8 * (1 + γ))

structure Budget (r : Rates) (ε γ : ℝ) : Prop where
  ep : 0 < ε
  half : ε ≤ 1 / 2
  gp : 0 < γ
  wp : 0 < r.w
  sn : 0 ≤ r.s
  ln : 0 ≤ r.L
  lower : (1 - ε) * γ * r.w ≤ r.t
  rate : r.L ≤ (1 - ε / 4) * γ * r.w
  setup : r.s ≤ beta ε γ * r.w
  overhead : r.H ≤ beta ε γ * r.w

theorem beta_le (he : 0 < ε) (hg : 0 < γ) : beta ε γ ≤ ε / 4 := by
  rw [beta, div_le_iff (by positivity : 0 < 8 * (1 + γ))]
  nlinarith [mul_pos he hg]

theorem beta_cancel (hg : 0 < γ) :
    beta ε γ * (1 + 1 / γ) = ε / 8 := by
  unfold beta
  field_simp
  ring

theorem price_nn (h : Feasible A ρ) : 0 ≤ price A ρ := by
  obtain ⟨q, hq, he, _⟩ := price_min h
  rw [he]
  exact hq.start_nn.trans hq.start_le

theorem comparison (b : Bridge A D F G r) (h : Budget r ε γ)
    (ha : Feasible A ρ) (hd : Feasible D ρ) :
    price F ρ = fee A r.w r.s ρ ∧
    r.w * price A ρ ≤ price F ρ ∧ price F ρ ≤ (r.w + r.s) * price A ρ ∧
    max (price F ρ) (r.t * price D ρ) ≤ price G ρ := by
  have hf := activation_identity b.fromF b.toF h.wp.le ha
  have hg : Feasible G ρ := by
    obtain ⟨q, hq⟩ := ha
    obtain ⟨u, hu⟩ := hd
    obtain ⟨v, hv, _⟩ := choice_bound b.choose h.wp.le h.ln hq hu
    exact ⟨v, hv⟩
  rw [hf]
  have ht : 0 ≤ r.t :=
    le_trans (mul_nonneg (mul_nonneg (by linarith [h.half]) h.gp.le) h.wp.le) h.lower
  have H := fee_bounds ha h.wp.le h.sn
  exact ⟨rfl, H.1, H.2, max_le (sim_lower b.fromI hg)
    ((fee_bounds hd ht le_rfl).1.trans (sim_lower b.fromII hg))⟩

theorem p_bound (hg : 0 < γ) {p c d : ℝ} (hp : p ≤ c + d) :
    p ≤ (1 + 1 / γ) * max c (γ * d) := by
  rw [add_mul, one_mul]
  refine hp.trans (add_le_add (le_max_left _ _) ?_)
  calc
    d = (1 / γ) * (γ * d) := by rw [← mul_assoc, div_mul_cancel₀ _ hg.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

theorem Budget.both (h : Budget r ε γ) {p c d Z : ℝ}
    (hp : 0 ≤ p) (hd : 0 ≤ d) (hz : 0 ≤ Z)
    (hc : p * c ≤ Z) (hg : γ * (p * d) ≤ Z)
    (hs : p ≤ (1 + 1 / γ) * Z) :
    p * max (r.s + r.w * c) (r.L * d + r.H) ≤ (1 + ε) * Z * r.w := by
  have he := h.ep
  have hγ := h.gp
  have hw := h.wp
  have hb : 0 ≤ beta ε γ := by unfold beta; positivity
  have hk {x : ℝ} (hx : x ≤ beta ε γ * r.w) : p * x ≤ ε * Z * r.w := by
    calc
      _ ≤ ((1 + 1 / γ) * Z) * (beta ε γ * r.w) :=
        (mul_le_mul_of_nonneg_left hx hp).trans
          (mul_le_mul_of_nonneg_right hs (mul_nonneg hb hw.le))
      _ = beta ε γ * (1 + 1 / γ) * Z * r.w := by ring
      _ ≤ _ := by
        rw [beta_cancel hγ]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hz) hw.le
  have hl : r.L ≤ γ * r.w :=
    h.rate.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hγ.le (by linarith)) hw.le)
  rcases le_total (r.L * d + r.H) (r.s + r.w * c) with H | H
  · rw [max_eq_left H]
    linarith only [hk h.setup, mul_le_mul_of_nonneg_right hc hw.le]
  · rw [max_eq_right H]
    linarith only [hk h.overhead, mul_le_mul_of_nonneg_right hg hw.le,
      mul_le_mul_of_nonneg_right hl (mul_nonneg hp hd)]

theorem Budget.active (h : Budget r ε γ) {c d : ℝ} (hc : 1 ≤ c)
    (hd : 0 ≤ d) (hg : γ * d ≤ c) :
    max (r.s + r.w * c) (r.L * d + r.H) ≤ r.s + r.w * c := by
  have he := h.ep
  have hw := h.wp
  have hp : 0 ≤ 1 - ε / 4 := by linarith [h.half]
  have hb := mul_le_mul_of_nonneg_right (beta_le he h.gp) hw.le
  apply max_le le_rfl
  linarith only [mul_le_mul_of_nonneg_right h.rate hd,
    mul_le_mul_of_nonneg_left hg (mul_nonneg hp hw.le),
    mul_le_mul_of_nonneg_left hc (mul_nonneg he.le hw.le), h.overhead, hb, h.sn]

theorem upper_max (b : Bridge A D F G r) (h : Budget r ε γ)
    (ha : Feasible A ρ) (hd : Feasible D ρ) :
    price G ρ ≤ (1 + ε) * max (price A ρ) (γ * price D ρ) * r.w := by
  obtain ⟨q, hq, eq, _⟩ := price_min ha
  obtain ⟨u, hu, eu, _⟩ := price_min hd
  let a : Y → ℝ := fun y => min (q.1 y) (u.1 y)
  have hk : Common ρ a :=
    ⟨fun y => le_min (hq.leaf y) (hu.leaf y),
      fun b y => (min_le_left _ _).trans (hq.below b y)⟩
  have hz : 0 ≤ max (price A ρ) (γ * price D ρ) := le_max_of_le_left (price_nn ha)
  rcases (hq.valid.rest_nn hk).eq_or_lt with hp | hp
  · obtain ⟨hv, he⟩ := hq.valid.free hk hp.symm G
    have hε := h.ep
    have hw := h.wp
    exact hv.upper.trans (he.trans_le (by positivity))
  obtain ⟨v, hv, hc⟩ := choice_bound b.choose h.wp.le h.ln
    (hq.trim (a := a) (fun y => min_le_left _ _) hp)
    (hu.trim (a := a) (fun y => min_le_right _ _) hp)
  have ht := hu.trim (a := a) (fun y => min_le_right _ _) hp
  refine (hv.blend hk hp).upper.trans ?_
  rw [worst_blend _ hp.le]
  refine (mul_le_mul_of_nonneg_left hc hp.le).trans
    (h.both hp.le (ht.start_nn.trans ht.start_le) hz ?_ ?_ ?_)
  · rw [worst_trim q hp, ← eq]
    exact le_max_left _ _
  · rw [worst_trim u hp, ← eu]
    exact le_max_right _ _
  · rw [eq, eu]
    exact p_bound h.gp (shared_bound hq hu)

/-- Equation (1), including the lower comparison with F. -/
theorem price_maximum (b : Bridge A D F G r) (h : Budget r ε γ)
    (ha : Feasible A ρ) (hd : Feasible D ρ) :
    price A ρ ≤ price F ρ / r.w ∧
    price F ρ / r.w ≤ (1 + ε) * price A ρ ∧
    max (price F ρ / r.w) ((1 - ε) * γ * price D ρ) ≤ price G ρ / r.w ∧
    price G ρ / r.w ≤ (1 + ε) * max (price A ρ) (γ * price D ρ) := by
  obtain ⟨_, hl, hu, hg⟩ := comparison b h ha hd
  have hs : r.s ≤ ε * r.w := h.setup.trans (mul_le_mul_of_nonneg_right
    ((beta_le h.ep h.gp).trans (by linarith [h.ep])) h.wp.le)
  have hg' := max_le_iff.mp hg
  refine ⟨(le_div_iff h.wp).mpr (by rw [mul_comm]; exact hl),
    (div_le_iff h.wp).mpr ?_, max_le (div_le_div_of_nonneg_right hg'.1 h.wp.le) ?_,
    (div_le_iff h.wp).mpr (upper_max b h ha hd)⟩
  · linarith only [hu, mul_le_mul_of_nonneg_right hs (price_nn ha)]
  · apply (le_div_iff h.wp).mpr
    linarith only [hg'.2, mul_le_mul_of_nonneg_right h.lower (price_nn hd)]

def ClosedUnderRemoval (S : Set (Rows Y)) :=
  ∀ ρ ∈ S, ∀ a, Common ρ a → 0 < rest a → residual ρ a ∈ S

/-- Only the residual after removing all free leaves of one fee optimizer
needs domination. The active tree is allowed to sample a constant row. -/
theorem equal_at (b : Bridge A D F G r) (h : Budget r ε γ)
    (ha : Feasible A ρ) (hd : Feasible D ρ)
    (dom : ∀ a, Common ρ a → 0 < rest a →
      Feasible D (residual ρ a) ∧ γ * price D (residual ρ a) ≤ price A (residual ρ a)) :
    price G ρ = price F ρ := by
  obtain ⟨hf, hl, _, hg⟩ := comparison b h ha hd
  refine le_antisymm ?_ ((max_le_iff.mp hg).1)
  obtain ⟨q, hq, he, _⟩ := fee_min ha r.w r.s
  have hk : Common ρ q.1 := ⟨hq.leaf, hq.below⟩
  rcases (hq.valid.rest_nn hk).eq_or_lt with hp | hp
  · obtain ⟨hv, hv'⟩ := hq.valid.free hk hp.symm G
    exact hv.upper.trans (hv'.trans_le ((mul_nonneg h.wp.le (price_nn ha)).trans hl))
  obtain ⟨hu, hdom⟩ := dom q.1 hk hp
  obtain ⟨u, ku, eu, _⟩ := price_min hu
  have kt := hq.trim (a := q.1) (fun _ => le_rfl) hp
  obtain ⟨v, hv, hc⟩ := choice_bound b.choose h.wp.le h.ln kt ku
  rw [eu] at hdom
  have hz := h.active (hq.conditional_one hp) (ku.start_nn.trans ku.start_le)
    (hdom.trans kt.upper)
  refine (hv.blend hk hp).upper.trans ?_
  rw [worst_blend _ hp.le, hf, he, charge]
  refine (mul_le_mul_of_nonneg_left (hc.trans hz) hp.le).trans_eq ?_
  rw [mul_add, mul_left_comm (rest q.1) r.w, worst_trim q hp, hq.rest_eq]
  ring

/-- Equation (2) for a family of arbitrary cardinality. -/
theorem equal_family (b : Bridge A D F G r) (h : Budget r ε γ)
    {S : Set (Rows Y)} (closed : ClosedUnderRemoval S)
    (feas : ∀ ρ ∈ S, Feasible A ρ ∧ Feasible D ρ)
    (dom : ∀ ρ ∈ S, γ * price D ρ ≤ price A ρ) :
    ∀ ρ ∈ S, price G ρ = price F ρ := by
  intro ρ hr
  obtain ⟨ha, hd⟩ := feas ρ hr
  refine equal_at b h ha hd fun a hk hp => ?_
  have ht := closed ρ hr a hk hp
  exact ⟨(feas _ ht).2, dom _ ht⟩

/- Uniform ratio bounds for the denominator of (3). A deterministic tree
reading the entire word can return any prescribed pair of letters. -/
def FullRead (A : Menu Y) (n : ℝ) :=
  ∀ y z : Y, ∃ i : A.T, ∀ x, A.out i x = (if A.label x then y else z) ∧
    (A.reads i x : ℝ) ≤ n

def overlap (ρ : Rows Y) := fun y => min (ρ true y) (ρ false y)
def variation (ρ : Rows Y) := rest (overlap ρ)

theorem Valid.overlap (h : Valid ρ) : Common ρ (PmSum.overlap ρ) := by
  refine ⟨fun y => le_min (h.nn true y) (h.nn false y), fun b y => ?_⟩
  cases b
  · exact min_le_right _ _
  · exact min_le_left _ _

theorem Valid.variation_pos (h : Valid ρ) (hne : ρ true ≠ ρ false) :
    0 < variation ρ := by
  rcases (h.rest_nn h.overlap).eq_or_lt with hz | hp
  · have he (b) : ρ b = PmSum.overlap ρ := by
      have hs : ∑ y, (ρ b y - PmSum.overlap ρ y) = 0 := by
        rw [sum_sub_distrib, h.total]
        exact hz.symm
      funext y
      exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun i _ => sub_nonneg.mpr (h.overlap.le b i))).mp hs y (mem_univ _))
    exact (hne ((he true).trans (he false).symm)).elim
  · exact hp

theorem variation_lower (ha : Feasible A ρ) : variation ρ ≤ price A ρ := by
  obtain ⟨q, hq, he, _⟩ := price_min ha
  rw [he]
  refine le_trans ?_ hq.start_le
  rw [← hq.rest_eq]
  exact sub_le_sub_left (sum_le_sum fun y _ =>
    le_min (hq.below true y) (hq.below false y)) _

/-- Aggregating possibly repeated tree indices preserves every expectation. -/
theorem aggregate {I J : Type} [Fintype I] [Fintype J]
    (pick : I → J) (p : I → ℝ) (f : J → ℝ) :
    (∑ j, (∑ i, if pick i = j then p i else 0) * f j) = ∑ i, p i * f (pick i) := by
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem full_sampler {n : ℝ} (hr : FullRead A n) (h : Valid ρ) :
    ∃ q, Exact A ρ q ∧ worst A q ≤ n := by
  choose tree ht using hr
  let pick : Y × Y → A.T := fun i => tree i.1 i.2
  let p : Y × Y → ℝ := fun i => ρ true i.1 * ρ false i.2
  let u : A.T → ℝ := fun t => ∑ i, if pick i = t then p i else 0
  have hn (i) : 0 ≤ p i := mul_nonneg (h.nn _ _) (h.nn _ _)
  have hs : ∑ i, p i = 1 := by
    simp only [p, Fintype.sum_prod_type, ← mul_sum, h.total, mul_one]
  have ha (f : A.T → ℝ) : (∑ j, u j * f j) = ∑ i, p i * f (pick i) :=
    aggregate pick p f
  have ho (x : A.X) (i : Y × Y) :
      A.out (pick i) x = (if A.label x then i.1 else i.2) := (ht i.1 i.2 x).1
  refine ⟨(0, u), ⟨fun _ => le_rfl, fun t => sum_nonneg
    (fun i _ => ite_nonneg (hn i) le_rfl), ?_, ?_⟩, worst_le ?_⟩
  · simpa [start, hs] using ha (fun _ => 1)
  · intro x y
    have he := ha (fun j => if A.out j x = y then 1 else 0)
    simp only [ho, mul_ite, mul_one, mul_zero] at he
    simp only [law, Pi.zero_apply, zero_add, he]
    cases hb : A.label x <;>
      simp [hb, Fintype.sum_prod_type, p, ← mul_sum, ← sum_mul, h.total]
  · intro x
    change (∑ j, u j * (A.reads j x : ℝ)) ≤ n
    rw [ha (fun j => (A.reads j x : ℝ))]
    calc
      _ ≤ ∑ i, p i * n := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ht i.1 i.2 x).2 (hn i)
      _ = n := by rw [← sum_mul, hs, one_mul]

theorem full_bounds {n : ℝ} (hr : FullRead A n) (h : Valid ρ) :
    Feasible A ρ ∧ variation ρ ≤ price A ρ ∧ price A ρ ≤ n * variation ρ := by
  obtain ⟨q, hq, _⟩ := full_sampler hr h
  refine ⟨⟨q, hq⟩, variation_lower ⟨q, hq⟩, ?_⟩
  unfold variation
  rcases (h.rest_nn h.overlap).eq_or_lt with hz | hp
  · obtain ⟨hu, he⟩ := h.free h.overlap hz.symm A
    rw [← hz, mul_zero]
    exact hu.upper.trans_eq he
  · obtain ⟨hu, he, hb⟩ := full_sampler hr (h.residual h.overlap hp)
    refine (he.blend h.overlap hp).upper.trans ?_
    rw [worst_blend _ hp.le, mul_comm n]
    exact mul_le_mul_of_nonneg_left hb hp.le

theorem constant_zero (h : Valid ρ) (he : ρ true = ρ false) (A : Menu Y) :
    price A ρ = 0 := by
  have hz : rest (overlap ρ) = 0 := by
    simp [rest, overlap, he, h.total]
  obtain ⟨hu, he'⟩ := h.free h.overlap hz A
  exact le_antisymm (hu.upper.trans_eq he') (price_nn ⟨_, hu⟩)

/- The four menus are now indexed by a common class of problems. Each
problem supplies a menu for every finite alphabet. The compatibility
relation can require F,G to use the same physical promise. -/
structure Experiment where
  Alphabet : Type
  [fa : Fintype Alphabet]
  rows : Rows Alphabet
  valid : Valid rows

attribute [instance] Experiment.fa

def Distinct (e : Experiment) := e.rows true ≠ e.rows false
def Small (k : ℕ) (e : Experiment) := Fintype.card e.Alphabet ≤ k

structure Model (I : Type*) where
  menu : I → (Y : Type) → [Fintype Y] → Menu Y
  length : I → ℝ
  pos : ∀ i, 0 < length i
  full : ∀ i (Y : Type) [Fintype Y], FullRead (menu i Y) (length i)

namespace Model
variable {I : Type*} (M : Model I) {k : ℕ}

def cost (i : I) (e : Experiment) := price (M.menu i e.Alphabet) e.rows
def ratio (i j : I) (e : Experiment) := M.cost j e / M.cost i e
def Tests (k : ℕ) (i j : I) : Set ℝ :=
  {z | ∃ e, Small k e ∧ Distinct e ∧ z = M.ratio i j e}

def denom (k : ℕ) (i j : I) := sSup (M.Tests k i j)

theorem cost_pos (i : I) {e : Experiment} (he : Distinct e) : 0 < M.cost i e :=
  (e.valid.variation_pos he).trans_le (full_bounds (M.full i _) e.valid).2.1

theorem ratio_bounds (i j : I) {e : Experiment} (he : Distinct e) :
    1 / M.length i ≤ M.ratio i j e ∧ M.ratio i j e ≤ M.length j := by
  have hi := M.cost_pos i he
  have h1 := (full_bounds (M.full i _) e.valid).2
  have h2 := (full_bounds (M.full j _) e.valid).2
  constructor
  · rw [ratio, div_le_div_iff (M.pos i) hi, one_mul, mul_comm (M.cost j e)]
    exact h1.2.trans (mul_le_mul_of_nonneg_left h2.1 (M.pos i).le)
  · rw [ratio, div_le_iff hi]
    exact h2.2.trans (mul_le_mul_of_nonneg_left h1.1 (M.pos j).le)

theorem tests_nonempty (hk : 2 ≤ k) (i j : I) : (M.Tests k i j).Nonempty := by
  let ρ : Rows Bool := fun b y => if b = y then 1 else 0
  have hv : Valid ρ := by
    refine ⟨fun b y => ite_nonneg zero_le_one le_rfl, fun b => ?_⟩
    simp [ρ]
  let e : Experiment := { Alphabet := Bool, rows := ρ, valid := hv }
  have hd : Distinct e := by
    intro he
    have h : ρ true true = ρ false true := congrFun he true
    simp [ρ] at h
  exact ⟨M.ratio i j e, e, by simpa [Small, e] using hk, hd, rfl⟩

theorem tests_bdd (k : ℕ) (i j : I) : BddAbove (M.Tests k i j) := by
  refine ⟨M.length j, ?_⟩
  rintro _ ⟨e, _, he, rfl⟩
  exact (M.ratio_bounds i j he).2

theorem denom_bounds (hk : 2 ≤ k) (i j : I) :
    1 / M.length i ≤ M.denom k i j ∧ M.denom k i j ≤ M.length j := by
  have hn := M.tests_nonempty hk i j
  refine ⟨?_, csSup_le hn ?_⟩
  · obtain ⟨z, hz⟩ := hn
    refine le_trans ?_ (le_csSup (M.tests_bdd k i j) hz)
    obtain ⟨e, _, hd, rfl⟩ := hz
    exact (M.ratio_bounds i j hd).1
  · rintro _ ⟨e, _, hd, rfl⟩
    exact (M.ratio_bounds i j hd).2

theorem denom_pos (hk : 2 ≤ k) (i j : I) : 0 < M.denom k i j :=
  (div_pos zero_lt_one (M.pos i)).trans_le (M.denom_bounds hk i j).1

def Dominates (k : ℕ) (i j : I) := ∀ e, Small k e → M.cost j e ≤ M.cost i e
def Agrees (k : ℕ) (i j : I) := ∀ e, Small k e → M.cost j e = M.cost i e

theorem normalize (hk : 2 ≤ k) (i j : I) (e : Experiment) (hs : Small k e) :
    (1 / M.denom k i j) * M.cost j e ≤ M.cost i e := by
  by_cases he : Distinct e
  · have hx : M.ratio i j e ≤ M.denom k i j :=
      le_csSup (M.tests_bdd k i j) ⟨e, hs, he, rfl⟩
    rw [ratio, div_le_iff (M.cost_pos i he)] at hx
    rw [div_mul_eq_mul_div, one_mul, div_le_iff (M.denom_pos hk i j), mul_comm]
    exact hx
  · have he' : e.rows true = e.rows false := not_not.mp he
    simp only [cost, constant_zero e.valid he', mul_zero, le_refl]

theorem denom_le_one (hk : 2 ≤ k) {i j : I} (h : M.Dominates k i j) :
    M.denom k i j ≤ 1 := by
  apply csSup_le (M.tests_nonempty hk i j)
  rintro _ ⟨e, hs, hd, rfl⟩
  rw [ratio, div_le_iff (M.cost_pos i hd), one_mul]
  exact h e hs

theorem denom_one (hk : 2 ≤ k) {i j : I} (h : M.Agrees k i j) :
    M.denom k i j = 1 := by
  refine le_antisymm (M.denom_le_one hk fun e he => (h e he).le) ?_
  obtain ⟨_, e, hs, hd, rfl⟩ := M.tests_nonempty hk i j
  have hx : M.ratio i j e ≤ M.denom k i j :=
    le_csSup (M.tests_bdd k i j) ⟨e, hs, hd, rfl⟩
  rwa [ratio, h e hs, div_self (M.cost_pos i hd).ne'] at hx

/-- A single physical realization must serve every finite alphabet. -/
def Uniform (R : I → I → Prop) :=
  ∀ (i j : I) (ε γ : ℝ), 0 < ε → ε ≤ 1 / 2 → 0 < γ →
    ∃ (f g : I) (r : Rates), R f g ∧ Budget r ε γ ∧
      ∀ (Y : Type) [Fintype Y],
        Bridge (M.menu i Y) (M.menu j Y) (M.menu f Y) (M.menu g Y) r

variable {R : I → I → Prop} {π : Experiment}

theorem approximate (build : M.Uniform R) (hk : 2 ≤ k) (ht : Distinct π)
    (i j : I) (he : 0 < ε) (hh : ε ≤ 1 / 2) :
    ∃ f g, R f g ∧ M.Agrees k f g ∧
      (1 - ε) * (M.ratio i j π / M.denom k i j) ≤ (1 + ε) * M.ratio f g π := by
  let γ := 1 / M.denom k i j
  have hγ : 0 < γ := div_pos zero_lt_one (M.denom_pos hk i j)
  obtain ⟨f, g, r, hfg, hb, hb'⟩ := build i j ε γ he hh hγ
  refine ⟨f, g, hfg, ?_, ?_⟩
  · intro e hs
    apply equal_at (hb' e.Alphabet) hb (full_bounds (M.full i _) e.valid).1
      (full_bounds (M.full j _) e.valid).1
    intro a ha hp
    have hv := e.valid.residual ha hp
    let e' : Experiment := { Alphabet := e.Alphabet, rows := residual e.rows a, valid := hv }
    exact ⟨(full_bounds (M.full j _) hv).1, M.normalize hk i j e' hs⟩
  · obtain ⟨_, hu, hl, _⟩ := price_maximum (hb' π.Alphabet) hb
      (full_bounds (M.full i _) π.valid).1 (full_bounds (M.full j _) π.valid).1
    have hi := M.cost_pos i ht
    have hf := M.cost_pos f ht
    have hg := M.cost_pos g ht
    have hl' : (1 - ε) * γ * M.cost j π ≤ M.cost g π / r.w := (max_le_iff.mp hl).2
    have hu' : M.cost f π / r.w / M.cost i π ≤ 1 + ε := (div_le_iff hi).mpr hu
    calc
      _ = (1 - ε) * γ * M.cost j π / M.cost i π := by
        simp only [ratio, γ, div_eq_mul_inv]
        ring
      _ ≤ M.cost g π / r.w / M.cost i π := div_le_div_of_nonneg_right hl' hi.le
      _ = M.ratio f g π * (M.cost f π / r.w / M.cost i π) := by
        rw [ratio, ← mul_div_assoc, ← mul_div_assoc, div_mul_cancel₀ _ hf.ne']
      _ ≤ M.ratio f g π * (1 + ε) :=
        mul_le_mul_of_nonneg_left hu' (div_nonneg hg.le hf.le)
      _ = _ := mul_comm _ _

theorem squeeze {x y : ℝ} (hx : 0 < x)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (1 - ε) * x ≤ (1 + ε) * y) : x ≤ y := by
  by_contra! hlt
  have hy : 0 < y := by linarith [h (1 / 2) (by norm_num) le_rfl]
  let δ := (x - y) / (2 * x)
  have hd : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  have hh : δ ≤ 1 / 2 := (div_le_iff (by positivity : 0 < 2 * x)).mpr (by linarith)
  have he : δ * (2 * x) = x - y := div_mul_cancel₀ _ (by positivity)
  linarith only [h δ hd hh, he, mul_lt_mul_of_pos_left hlt hd]

def ExactRatios (R : I → I → Prop) (k : ℕ) (π : Experiment) : Set ℝ :=
  {z | ∃ f g, R f g ∧ M.Agrees k f g ∧ z = M.ratio f g π}

def DominatedRatios (R : I → I → Prop) (k : ℕ) (π : Experiment) : Set ℝ :=
  {z | ∃ f g, R f g ∧ M.Dominates k f g ∧ z = M.ratio f g π}

def RelativeRatios (k : ℕ) (π : Experiment) : Set ℝ :=
  {z | ∃ i j, z = M.ratio i j π / M.denom k i j}

/-- Equality of upper cuts also detects unbounded ratios. R may, for
instance, require matched promises only in the two left-hand sets. -/
theorem same_bounds (build : M.Uniform R) (hk : 2 ≤ k) (ht : Distinct π) :
    upperBounds (M.ExactRatios R k π) = upperBounds (M.DominatedRatios R k π) ∧
    upperBounds (M.DominatedRatios R k π) = upperBounds (M.RelativeRatios k π) := by
  have h1 : upperBounds (M.DominatedRatios R k π) ⊆ upperBounds (M.ExactRatios R k π) := by
    rintro c hc _ ⟨f, g, hfg, h, rfl⟩
    exact hc ⟨f, g, hfg, fun e hs => (h e hs).le, rfl⟩
  have h2 : upperBounds (M.RelativeRatios k π) ⊆ upperBounds (M.DominatedRatios R k π) := by
    rintro c hc _ ⟨f, g, _, h, rfl⟩
    refine le_trans ?_ (hc ⟨f, g, rfl⟩)
    apply (le_div_iff (M.denom_pos hk f g)).mpr
    exact mul_le_of_le_one_right (div_nonneg (M.cost_pos g ht).le (M.cost_pos f ht).le)
      (M.denom_le_one hk h)
  have h3 : upperBounds (M.ExactRatios R k π) ⊆ upperBounds (M.RelativeRatios k π) := by
    rintro c hc _ ⟨i, j, rfl⟩
    refine squeeze (div_pos (div_pos (M.cost_pos j ht) (M.cost_pos i ht))
      (M.denom_pos hk i j)) ?_
    intro ε he hh
    obtain ⟨f, g, hfg, hf, hl⟩ := M.approximate build hk ht i j he hh
    exact hl.trans (mul_le_mul_of_nonneg_left (hc ⟨f, g, hfg, hf, rfl⟩) (by positivity))
  exact ⟨Set.Subset.antisymm (h3.trans h2) h1, Set.Subset.antisymm (h1.trans h3) h2⟩

theorem exact_nonempty [Nonempty I] (build : M.Uniform R) (hk : 2 ≤ k)
    (ht : Distinct π) : (M.ExactRatios R k π).Nonempty := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨f, g, hfg, ha, _⟩ := M.approximate build hk ht i i
    (ε := 1 / 2) (by norm_num) le_rfl
  exact ⟨_, f, g, hfg, ha, rfl⟩

theorem sup_of_bounds {S T : Set ℝ} (hs : S.Nonempty) (ht : T.Nonempty)
    (h : upperBounds S = upperBounds T) (hb : BddAbove T) : sSup S = sSup T := by
  have ha : BddAbove S := by unfold BddAbove; rw [h]; exact hb
  have fs : sSup S ∈ upperBounds T := by rw [← h]; exact fun _ hx => le_csSup ha hx
  have ft : sSup T ∈ upperBounds S := by rw [h]; exact fun _ hx => le_csSup hb hx
  exact le_antisymm (csSup_le hs (fun _ hx => ft hx)) (csSup_le ht (fun _ hx => fs hx))

/-- Equation (3) as a real supremum when finite. No maximum is required. -/
theorem same_sup [Nonempty I] (build : M.Uniform R) (hk : 2 ≤ k) (ht : Distinct π)
    (hb : BddAbove (M.RelativeRatios k π)) :
    sSup (M.ExactRatios R k π) = sSup (M.DominatedRatios R k π) ∧
    sSup (M.DominatedRatios R k π) = sSup (M.RelativeRatios k π) := by
  obtain ⟨h1, h2⟩ := M.same_bounds build hk ht
  have hn := M.exact_nonempty build hk ht
  obtain ⟨z, f, g, hfg, he, hz⟩ := M.exact_nonempty build hk ht
  have hd : (M.DominatedRatios R k π).Nonempty :=
    ⟨z, f, g, hfg, fun e hs => (he e hs).le, hz⟩
  have hr : (M.RelativeRatios k π).Nonempty := ⟨_, f, g, rfl⟩
  have hbd : BddAbove (M.DominatedRatios R k π) := by
    unfold BddAbove
    rw [h2]
    exact hb
  exact ⟨sup_of_bounds hn hd h1 hbd, sup_of_bounds hd hr h2 hb⟩

def extendedSup (S : Set ℝ) : EReal := sSup ((fun x : ℝ => (x : EReal)) '' S)

theorem extended_le {S T : Set ℝ} (hs : S.Nonempty)
    (h : upperBounds S ⊆ upperBounds T) : extendedSup T ≤ extendedSup S := by
  have hu : ∀ x ∈ S, (x : EReal) ≤ extendedSup S :=
    fun x hx => le_sSup ⟨x, hx, rfl⟩
  generalize extendedSup S = c at hu ⊢
  induction c
  · obtain ⟨x, hx⟩ := hs
    exact ((EReal.bot_lt_coe x).not_le (hu x hx)).elim
  · rename_i c
    have hc : c ∈ upperBounds S := fun x hx => EReal.coe_le_coe_iff.mp (hu x hx)
    apply sSup_le
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h hc hx)
  · exact le_top

/-- Equation (3) without any global boundedness hypothesis. -/
theorem same_extended_sup [Nonempty I] (build : M.Uniform R) (hk : 2 ≤ k)
    (ht : Distinct π) :
    extendedSup (M.ExactRatios R k π) = extendedSup (M.DominatedRatios R k π) ∧
    extendedSup (M.DominatedRatios R k π) = extendedSup (M.RelativeRatios k π) := by
  obtain ⟨h1, h2⟩ := M.same_bounds build hk ht
  have he := M.exact_nonempty build hk ht
  obtain ⟨z, f, g, hfg, ha, hz⟩ := M.exact_nonempty build hk ht
  have hd : (M.DominatedRatios R k π).Nonempty :=
    ⟨z, f, g, hfg, fun e hs => (ha e hs).le, hz⟩
  have hr : (M.RelativeRatios k π).Nonempty := ⟨_, f, g, rfl⟩
  exact ⟨le_antisymm (extended_le hd h1.ge) (extended_le he h1.le),
    le_antisymm (extended_le hr h2.ge) (extended_le hd h2.le)⟩

end Model
end PmSum

#print axioms PmSum.fee_min
#print axioms PmSum.fee_bounds
#print axioms PmSum.shared_mass
#print axioms PmSum.shared_bound
#print axioms PmSum.worst_trim
#print axioms PmSum.restore
#print axioms PmSum.forced_law
#print axioms PmSum.activation_identity
#print axioms PmSum.Example.dependent_word
#print axioms PmSum.OnI.bound
#print axioms PmSum.OnII.bound
#print axioms PmSum.choice_bound
#print axioms PmSum.comparison
#print axioms PmSum.Budget.active
#print axioms PmSum.Budget.both
#print axioms PmSum.price_maximum
#print axioms PmSum.equal_family
#print axioms PmSum.full_bounds
#print axioms PmSum.Model.denom_bounds
#print axioms PmSum.Model.denom_one
#print axioms PmSum.Model.approximate
#print axioms PmSum.Model.same_bounds
#print axioms PmSum.Model.same_sup
#print axioms PmSum.Model.same_extended_sup
