import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A public two-label affine head, before and after nucleus sampling

`true` is red. Each address returns a real value and has known unit weight.
The coupling argument uses arbitrary private probability spaces. The constructive
upper bound below counts even repeated requests.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section
namespace JumpLaw

abbrev Table (T : ℕ) := Fin T → ℝ

variable {T : ℕ}

def valid (v : Table T) : Prop := ∀ i, v i ∈ Set.Icc (0 : ℝ) 1

def mean (v : Table T) : ℝ := (∑ i, v i) / T

def spike (j : Fin T) : Table T := fun i => if i = j then 1 else 0

theorem valid_zero : valid (0 : Table T) := fun _ => ⟨le_rfl, zero_le_one⟩

theorem valid_spike (j : Fin T) : valid (spike j) := by
  intro i
  by_cases h : i = j <;> simp [spike, h]

@[simp] theorem mean_zero : mean (0 : Table T) = 0 := by simp [mean]

@[simp] theorem mean_spike (j : Fin T) : mean (spike j) = 1 / T := by
  simp [mean, spike]

theorem mean_unit_weights (v : Table T) :
    mean v = ∑ i, (1 / (∑ _ : Fin T, (1 : ℝ))) * v i := by
  simp [mean, Finset.sum_mul, div_eq_mul_inv, mul_comm]

theorem mean_valid (hT : 0 < T) {v : Table T} (hv : valid v) :
    mean v ∈ Set.Icc (0 : ℝ) 1 := by
  have ht : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hv i).1) ht.le, ?_⟩
  apply (div_le_iff ht).mpr
  simpa using (Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin T) _ => (hv i).2))

/-! ## One private tape and distinct reads -/

/-- The trace contains only the answer and the set of addresses ever visited. -/
structure Trace (T : ℕ) where
  answer : Bool
  seen : Finset (Fin T)

/-- After fixing the private tape, a well-founded adaptive real-valued query tree.
A subtree may ask for the same address again. -/
inductive Tree (T : ℕ) where
  | leaf : Bool → Tree T
  | ask : Fin T → (ℝ → Tree T) → Tree T

def Tree.run (v : Table T) : Tree T → Trace T
  | .leaf b => ⟨b, ∅⟩
  | .ask i next =>
    let t := (next (v i)).run v
    ⟨t.answer, insert i t.seen⟩

/-- An alternative table agreeing on the observed addresses gives the same trace. -/
theorem Tree.replay (v w : Table T) (t : Tree T)
    (h : ∀ i ∈ (t.run v).seen, w i = v i) : t.run w = t.run v := by
  induction t with
  | leaf _ => rfl
  | ask i next ih =>
    simp only [Tree.run, Finset.mem_insert] at h
    have e := ih (v i) (fun j hj => h j (Or.inr hj))
    simp only [Tree.run, h i (Or.inl rfl), e]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Rule (T : ℕ) (Ω : Type*) := Table T → Ω → Trace T

def bit (b : Bool) : ℝ := if b then 1 else 0

def red (A : Rule T Ω) (v : Table T) (ω : Ω) := bit (A v ω).answer

def hit (A : Rule T Ω) (v : Table T) (i : Fin T) (ω : Ω) : ℝ :=
  if i ∈ (A v ω).seen then 1 else 0

def cost (μ : Measure Ω) (A : Rule T Ω) (v : Table T) : ℝ :=
  ∫ ω, ((A v ω).seen.card : ℝ) ∂μ

/-- Locality is needed only from the base table, separately a.e. for each change. -/
def LocalAt (μ : Measure Ω) (A : Rule T Ω) (v : Table T) : Prop :=
  ∀ (i : Fin T) (w : Table T), valid w → (∀ j, j ≠ i → w j = v j) →
    ∀ᵐ ω ∂μ, i ∉ (A v ω).seen → (A w ω).answer = (A v ω).answer

theorem tree_local (μ : Measure Ω) (a : Ω → Tree T) (v : Table T) :
    LocalAt μ (fun w ω => (a ω).run w) v := by
  intro i w _ hw
  apply Filter.eventually_of_forall
  intro ω hn
  have hr := Tree.replay v w (a ω) (fun j hj => hw j (by
    intro he
    exact hn (he ▸ hj)))
  exact congrArg Trace.answer hr

/-- Bounded observable indicators are integrable on a probability space. -/
theorem integrable_bit {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : ∀ ω, f ω = 0 ∨ f ω = 1) : Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hf
  exact Filter.eventually_of_forall fun ω => by rcases h ω with e | e <;> simp [e]

/-- Exactness on each valid input. With a binary answer its red mass determines
the entire law. We use a.e. measurability to allow a.s. termination. -/
structure Exact (μ : Measure Ω) (A : Rule T Ω) (q : Table T → ℝ) : Prop where
  output : ∀ v, valid v → AEStronglyMeasurable (red A v) μ
  visits : ∀ v, valid v → ∀ i, AEStronglyMeasurable (hit A v i) μ
  law : ∀ v, valid v → ∫ ω, red A v ω ∂μ = q v

variable {A : Rule T Ω} {q : Table T → ℝ} {v : Table T}

theorem Exact.red_int (e : Exact μ A q) (hv : valid v) : Integrable (red A v) μ :=
  integrable_bit (e.output v hv) fun ω => by simp [red, bit]

theorem Exact.hit_int (e : Exact μ A q) (hv : valid v) (i : Fin T) :
    Integrable (hit A v i) μ :=
  integrable_bit (e.visits v hv i) fun ω => by by_cases h : i ∈ (A v ω).seen <;> simp [hit, h]

theorem Exact.blue_law (e : Exact μ A q) (hv : valid v) :
    ∫ ω, bit (!(A v ω).answer) ∂μ = 1 - q v := by
  have h : (fun ω => bit (!(A v ω).answer)) = fun ω => 1 - red A v ω := by
    funext ω
    unfold red
    cases (A v ω).answer <;> simp [bit]
  rw [h, integral_sub (integrable_const _) (e.red_int hv), e.law v hv]
  simp

theorem Exact.cost_eq (e : Exact μ A q) (hv : valid v) :
    cost μ A v = ∑ i, ∫ ω, hit A v i ω ∂μ := by
  rw [← integral_finset_sum _ (fun i _ => e.hit_int hv i)]
  unfold cost
  have h : (fun ω => ∑ i, hit A v i ω) = fun ω => ((A v ω).seen.card : ℝ) := by
    funext ω
    simp [hit, Finset.sum_boole]
  rw [h]

/-- A single changed row can shift either label's probability by at most
the base-table visit probability. No independence among visits is used. -/
theorem one_change (e : Exact μ A q) (hv : valid v) (hl : LocalAt μ A v)
    (i : Fin T) {w : Table T} (hw : valid w) (same : ∀ j, j ≠ i → w j = v j) :
    |q w - q v| ≤ ∫ ω, hit A v i ω ∂μ := by
  rw [← e.law w hw, ← e.law v hv, ← integral_sub (e.red_int hw) (e.red_int hv)]
  have hp : ∀ᵐ ω ∂μ, |red A w ω - red A v ω| ≤ hit A v i ω := by
    filter_upwards [hl i w hw same] with ω h
    by_cases hi : i ∈ (A v ω).seen
    · unfold red
      cases (A w ω).answer <;> cases (A v ω).answer <;> simp [bit, hit, hi]
    · simp [red, hit, hi, h hi]
  calc
    _ ≤ ∫ ω, |red A w ω - red A v ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun ω => red A w ω - red A v ω))
    _ ≤ _ := integral_mono_ae ((e.red_int hw).sub (e.red_int hv)).abs (e.hit_int hv i) hp

theorem sum_changes (e : Exact μ A q) (hv : valid v) (hl : LocalAt μ A v)
    (w : Fin T → Table T) (hw : ∀ i, valid (w i))
    (same : ∀ i j, j ≠ i → w i j = v j) :
    (∑ i, |q (w i) - q v|) ≤ cost μ A v := by
  rw [e.cost_eq hv]
  exact Finset.sum_le_sum fun i _ => one_change e hv hl i (hw i) (same i)

/-- Any binary law of a mean. The finite difference can go in either direction. -/
theorem mean_jump (f : ℝ → ℝ) (e : Exact μ A (fun w => f (mean w)))
    (hl : LocalAt μ A 0) :
    T * |f (1 / T) - f 0| ≤ cost μ A 0 := by
  have h := sum_changes e valid_zero hl spike valid_spike
    (fun i j hji => by simp [spike, hji])
  simpa using h


/-! ## Two logits and the shortest leading prefix -/

abbrev Pair := Bool → ℝ

def total (w : Pair) := w true + w false

def normalize (w : Pair) (c : Bool) := w c / total w

def law (w : Pair) : Prop := (∀ c, 0 ≤ w c) ∧ total w = 1

theorem normalize_law (w : Pair) (hw : ∀ c, 0 ≤ w c) (ht : 0 < total w) :
    law (normalize w) := by
  refine ⟨fun c => div_nonneg (hw c) ht.le, ?_⟩
  change w true / total w + w false / total w = 1
  rw [← add_div]
  exact div_self ht.ne'

def logits (b D x : ℝ) : Pair := fun c => if c then b - D * x else 0

def full (b D x : ℝ) := normalize (fun c => Real.exp (logits b D x c))

theorem full_law (b D x : ℝ) : law (full b D x) :=
  normalize_law _ (fun _ => (Real.exp_pos _).le) (add_pos (Real.exp_pos _) (Real.exp_pos _))

theorem full_red (b D x : ℝ) :
    full b D x true = Real.exp (b - D * x) / (Real.exp (b - D * x) + 1) := by
  simp [full, normalize, total, logits]

theorem full_blue (b D x : ℝ) :
    full b D x false = 1 / (Real.exp (b - D * x) + 1) := by
  simp [full, normalize, total, logits]

theorem full_log_odds (b D x : ℝ) :
    Real.log (full b D x true / full b D x false) = b - D * x := by
  rw [full_red, full_blue, one_div, div_inv_eq_mul, div_mul_cancel₀ _
    (add_pos (Real.exp_pos _) zero_lt_one).ne', Real.log_exp]

/-- Maximum minus minimum of the two changes in logits. -/
def osc (z : Pair) := max (z true) (z false) - min (z true) (z false)

theorem exact_width (b D x y : ℝ) (hD : 0 ≤ D) :
    osc (logits b D x - logits b D y) = D * |x - y| := by
  simp only [osc, Pi.sub_apply, logits, if_true, Bool.false_eq_true, if_false, sub_self]
  rw [show b - D * x - (b - D * y) = -(D * (x - y)) by ring,
    ← show |D * (x - y)| = D * |x - y| by rw [abs_mul, abs_of_nonneg hD]]
  -- The sign of the red change determines the order in the oscillation.
  rcases le_total 0 (D * (x - y)) with h | h
  · rw [max_eq_right (neg_nonpos.mpr h), min_eq_left (neg_nonpos.mpr h), abs_of_nonneg h]
    ring
  · rw [max_eq_left (neg_nonneg.mpr h), min_eq_right (neg_nonneg.mpr h), abs_of_nonpos h]
    ring

theorem width_bound (b D : ℝ) (hD : 0 ≤ D) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    osc (logits b D x - logits b D y) ≤ D := by
  rw [exact_width b D x y hD]
  have h : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  simpa using mul_le_mul_of_nonneg_left h hD

/-- Break ties in favor of red. -/
def first (w : Pair) : Bool := decide (w false ≤ w true)

/-- Keep the leader. Keep the runner-up exactly when the leader falls short. -/
def kept (p : ℝ) (w : Pair) (c : Bool) : ℝ :=
  if c = first w ∨ w (first w) < p then w c else 0

def nucleus (p : ℝ) (w : Pair) := normalize (kept p w)

theorem first_max (w : Pair) (c : Bool) : w c ≤ w (first w) := by
  by_cases h : w false ≤ w true
  · cases c <;> simp [first, h]
  · cases c <;> simp [first, h, (lt_of_not_ge h).le]

theorem nucleus_both {p : ℝ} {w : Pair} (hw : law w) (h : w (first w) < p) :
    nucleus p w = w := by
  have hk : kept p w = w := by funext c; simp [kept, h]
  funext c
  simp [nucleus, hk, normalize, hw.2]

theorem nucleus_one {p : ℝ} {w : Pair} (hp : 0 < p) (h : p ≤ w (first w)) :
    nucleus p w = fun c => if c = first w then 1 else 0 := by
  have hl := hp.trans_le h
  have ht : total (kept p w) = w (first w) := by
    cases e : first w <;> simp [total, kept, e, not_lt.mpr (e ▸ h : p ≤ w _)]
  funext c
  by_cases he : c = first w <;>
    simp [nucleus, normalize, ht, kept, he, not_lt.mpr h, hl.ne']

/-- The two available nonempty prefix lengths are one and two. The empty
prefix is too short because p is positive. Equality selects length one. -/
theorem shortest_prefix {p : ℝ} {w : Pair} (hp : 0 < p) (hp' : p ≤ 1) (hw : law w) :
    p ≤ total (kept p w) ∧ law (nucleus p w) ∧
    (kept p w (!first w) = if w (first w) < p then w (!first w) else 0) := by
  rcases lt_or_ge (w (first w)) p with h | h
  · have hk : kept p w = w := by funext c; simp [kept, h]
    rw [hk, hw.2, nucleus_both hw h]
    exact ⟨hp', hw, (if_pos h).symm⟩
  · rw [nucleus_one hp h]
    refine ⟨?_, ⟨fun c => by by_cases e : c = first w <;> simp [e], ?_⟩,
      by cases e : first w <;> simp [kept, e]⟩
    · cases e : first w <;> rw [e] at h <;> simp [total, kept, e, not_lt.mpr h, h]
    · cases first w <;> simp [total]

def oddsCut (p : ℝ) : ℝ := Real.log (p / (1 - p))

theorem cut_iff {p b D x : ℝ} (hp : 0 < p) (hp' : p < 1) :
    p ≤ full b D x true ↔ oddsCut p ≤ b - D * x := by
  have he := Real.exp_pos (b - D * x)
  have h1 := sub_pos.mpr hp'
  rw [full_red, le_div_iff (add_pos he zero_lt_one), oddsCut,
    Real.log_le_iff_le_exp (div_pos hp h1), div_le_iff h1]
  constructor <;> intro h <;> linarith

theorem red_leads {b D x : ℝ} (h : 0 < b - D * x) :
    full b D x false < full b D x true ∧ first (full b D x) = true := by
  have he := Real.exp_pos (b - D * x)
  have hl : full b D x false < full b D x true := by
    rw [full_red, full_blue, div_lt_div_right (add_pos he zero_lt_one)]
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr h
  exact ⟨hl, by simp [first, hl.le]⟩


/-! ## Straddling the cutoff -/

def center (p D : ℝ) (T : ℕ) := oddsCut p + D / (2 * T)

def target (p b D x : ℝ) := nucleus p (full b D x)

theorem centered_pair (p D : ℝ) (hT : 0 < T) :
    center p D T - D * 0 = oddsCut p + D / (2 * T) ∧
    center p D T - D * (1 / T) = oddsCut p - D / (2 * T) := by
  unfold center
  constructor
  · ring
  · field_simp
    ring

/-- Above half, a label clearing the threshold must be the unique leader. -/
theorem above_half {p : ℝ} {w : Pair} (hw : law w) (hp : 1 / 2 < p) (h : p ≤ w true) :
    first w = true := by
  have hs : w true + w false = 1 := hw.2
  have he : w false ≤ w true := by linarith
  simp [first, he]

/-- Strictly below the cutoff, red is either retained at its original mass
or discarded. This also covers a change of leader. -/
theorem below_cut {w : Pair} {p : ℝ} (hw : law w) (hp : 0 < p) (h : w true < p) :
    nucleus p w true < p := by
  rcases lt_or_ge (w (first w)) p with he | he
  · rwa [nucleus_both hw he]
  · have hn : true ≠ first w := fun e => h.not_le (e.symm ▸ he)
    rw [nucleus_one hp he]
    simpa [hn] using hp

theorem red_only {p b D x : ℝ} (hp : 1 / 2 < p) (hp' : p < 1)
    (hz : oddsCut p ≤ b - D * x) : target p b D x = bit := by
  have h0 : 0 < p := by linarith
  have hc : p ≤ full b D x true := (cut_iff h0 hp').mpr hz
  have he := above_half (full_law _ _ _) hp hc
  unfold target
  rw [nucleus_one h0 (by rwa [he]), he]
  rfl

theorem zero_law {p D : ℝ} (hT : 0 < T) (hp : 1 / 2 < p) (hp' : p < 1)
    (hD : 0 ≤ D) : target p (center p D T) D 0 = bit := by
  apply red_only hp hp'
  rw [(centered_pair p D hT).1]
  exact le_add_of_nonneg_right (by positivity)

theorem spike_below {p D : ℝ} (hT : 0 < T) (hp : 0 < p) (hp' : p < 1)
    (hD : 0 < D) : full (center p D T) D (1 / T) true < p := by
  apply lt_of_not_ge
  rw [ge_iff_le, cut_iff hp hp', (centered_pair p D hT).2]
  exact not_le_of_gt (sub_lt_self _ (by positivity))

/-- A cutoff crossing suffices. The weak inequality on the zero table is
intentional. The second inequality must be strict. -/
theorem straddle {p b D : ℝ} (hT : 0 < T) (hp : 1 / 2 < p) (hp' : p < 1)
    (hz : oddsCut p ≤ b) (hs : b - D * (1 / T) < oddsCut p)
    (e : Exact μ A (fun w => target p b D (mean w) true))
    (hl : LocalAt μ A 0) : T * (1 - p) < cost μ A 0 := by
  have h0 : 0 < p := by linarith
  have hred : target p b D 0 = bit := red_only hp hp' (by simpa using hz)
  have hblue : target p b D (1 / T) true < p :=
    below_cut (full_law _ _ _) h0 (lt_of_not_ge (fun h => hs.not_le ((cut_iff h0 hp').mp h)))
  have h := mean_jump (fun x => target p b D x true) e hl
  dsimp only at h
  rw [hred, show bit true = 1 from rfl] at h
  apply lt_of_lt_of_le _ h
  apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr hT)
  rw [abs_of_neg (sub_neg.mpr (hblue.trans hp'))]
  linarith

/-- The lower bound needs no upper bound on D. -/
theorem top_p_linear {p D : ℝ} (hT : 0 < T) (hp : 1 / 2 < p) (hp' : p < 1)
    (hD : 0 < D)
    (e : Exact μ A (fun w => target p (center p D T) D (mean w) true))
    (hl : LocalAt μ A 0) : T * (1 - p) < cost μ A 0 := by
  apply straddle hT hp hp' _ _ e hl
  · exact le_add_of_nonneg_right (by positivity)
  · rw [(centered_pair p D hT).2]
    exact sub_lt_self _ (by positivity)

theorem nine_cut : oddsCut (9 / 10) = Real.log 9 := by norm_num [oddsCut]

theorem log_nine_gt_one : 1 < Real.log 9 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3⁻¹ by norm_num)
  rw [Real.log_inv] at h
  have hthird : (3 : ℝ)⁻¹ < 1 / 2 := by norm_num
  rw [show (9 : ℝ) = 3 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h.trans_lt (sub_lt_sub_right hthird 1)]

def bookBias (D : ℝ) (T : ℕ) := Real.log 9 + D / (2 * T)

theorem book_center (D : ℝ) (T : ℕ) : bookBias D T = center (9 / 10) D T := by
  simp only [bookBias, center, nine_cut]

/-- Red remains strictly first on the
changed table, both labels survive, and blue has mass strictly above 1/10. -/
theorem book_pair {D : ℝ} (hT : 0 < T) (hD : 0 < D) (hu : D ≤ 1) :
    let b := bookBias D T
    target (9 / 10) b D 0 = bit ∧
    full b D (1 / T) false < full b D (1 / T) true ∧
    target (9 / 10) b D (1 / T) = full b D (1 / T) ∧
    1 / 10 < target (9 / 10) b D (1 / T) false := by
  dsimp only
  rw [book_center]
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd : D / (2 * T) ≤ 1 := (div_le_iff (by positivity : (0 : ℝ) < 2 * T)).mpr
    (by linarith)
  have hz : 0 < center (9 / 10) D T - D * (1 / T) := by
    rw [(centered_pair _ _ hT).2, nine_cut]
    linarith [log_nine_gt_one]
  have he := red_leads hz
  have hs := spike_below (p := 9 / 10) hT (by norm_num) (by norm_num) hD
  have hk := nucleus_both (full_law (center (9 / 10) D T) D (1 / T)) (p := 9 / 10)
    (by rwa [he.2])
  refine ⟨zero_law hT (by norm_num) (by norm_num) hD.le, he.1, hk, ?_⟩
  unfold target
  rw [hk]
  have h := (full_law (center (9 / 10) D T) D (1 / T)).2
  unfold total at h
  linarith

theorem book_linear {D : ℝ} (hT : 0 < T) (hD : 0 < D)
    (e : Exact μ A (fun w => target (9 / 10) (bookBias D T) D (mean w) true))
    (hl : LocalAt μ A 0) : (T : ℝ) / 10 < cost μ A 0 := by
  rw [book_center] at e
  have h := top_p_linear hT (p := 9 / 10) (by norm_num) (by norm_num) hD e hl
  linarith


/-! ## Constructive upper bounds

A program is built only out of terminal answers, addressed reads and draws
from known laws. The table enters the program *only* through the read node.
An evaluation certifies the expected terminal reward plus a charge per request.
The countably branching case requires an actual summation proof.
-/

inductive Program (T : ℕ) where
  | done : Bool → Program T
  | read : Fin T → (ℝ → Program T) → Program T
  | uniform : (Fin T → Program T) → Program T
  | toss : ℝ → Program T → Program T → Program T
  | count : (ℕ → ℝ) → (ℕ → Program T) → Program T

inductive Eval (v : Table T) (r : Pair) (d : ℝ) : Program T → ℝ → Prop where
  | done (c : Bool) : Eval v r d (.done c) (r c)
  | read {i : Fin T} {next : ℝ → Program T} {a : ℝ} (h : Eval v r d (next (v i)) a) :
      Eval v r d (.read i next) (d + a)
  | uniform {next : Fin T → Program T} {a : Fin T → ℝ} (hT : 0 < T)
      (h : ∀ i, Eval v r d (next i) (a i)) :
      Eval v r d (.uniform next) ((∑ i, a i) / T)
  | toss {p y n a b} (hp : p ∈ Set.Icc (0 : ℝ) 1)
      (hy : Eval v r d y a) (hn : Eval v r d n b) :
      Eval v r d (.toss p y n) (p * a + (1 - p) * b)
  | count {w a : ℕ → ℝ} {next : ℕ → Program T} {s : ℝ}
      (hw : ∀ n, 0 ≤ w n) (hm : HasSum w 1)
      (h : ∀ n, Eval v r d (next n) (a n)) (hs : HasSum (fun n => w n * a n) s) :
      Eval v r d (.count w next) s

theorem Eval.unique {r : Pair} {d a b : ℝ} {g : Program T}
    (ha : Eval v r d g a) (hb : Eval v r d g b) : a = b := by
  induction ha generalizing b with
  | done => cases hb; rfl
  | read _ ih => cases hb with
    | read h => rw [ih h]
  | uniform _ _ ih => cases hb with
    | uniform _ h => rw [funext (fun i => ih i (h i))]
  | toss _ _ _ iy ino => cases hb with
    | toss _ hy hn => rw [iy hy, ino hn]
  | count _ _ _ hs ih => cases hb with
    | count _ _ h ht =>
      rw [funext (fun i => ih i (h i))] at hs
      exact hs.unique ht

/-- A test has two continuations. Its success probability and mean request
count determine its action on any two continuation values. -/
abbrev Test (T : ℕ) := Program T → Program T → Program T

def Spec (v : Table T) (test : Test T) (p c : ℝ) : Prop :=
  ∀ ⦃r : Pair⦄ ⦃d a b : ℝ⦄ ⦃y n : Program T⦄,
    Eval v r d y a → Eval v r d n b →
    Eval v r d (test y n) (p * a + (1 - p) * b + d * c)

def rowCoin : Test T := fun y n =>
  .uniform (fun i => .read i (fun x => .toss x y n))

theorem row_spec (hT : 0 < T) (hv : valid v) : Spec v rowCoin (mean v) 1 := by
  intro r d a b y n hy hn
  have h : (∑ i, (d + (v i * a + (1 - v i) * b))) / T =
      mean v * a + (1 - mean v) * b + d * 1 := by
    simp only [mean, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [← h]
  exact Eval.uniform hT fun i => Eval.read (Eval.toss (hv i) hy hn)

def flipTest (t : Test T) : Test T := fun y n => t n y

theorem Spec.flip {t : Test T} {p c : ℝ} (h : Spec v t p c) :
    Spec v (flipTest t) (1 - p) c := by
  intro r d a b y n hy hn
  rw [sub_sub_cancel, add_comm ((1 - p) * a)]
  exact h hn hy

/-- Execute every trial, even after a failure. This deliberately counts repeats. -/
def every (t : Test T) : ℕ → Test T
  | 0 => fun y _ => y
  | k + 1 => fun y n => t (every t k y n) (every t k n n)

theorem Spec.every {t : Test T} {p c : ℝ} (h : Spec v t p c) (k : ℕ) :
    Spec v (JumpLaw.every t k) (p ^ k) (k * c) := by
  induction k with
  | zero =>
    intro r d a b y n hy _
    simpa [JumpLaw.every] using hy
  | succ k ih =>
    intro r d a b y n hy hn
    have H := h (ih hy hn) (ih hn hn)
    rw [JumpLaw.every, pow_succ, Nat.cast_succ]
    convert H using 1
    ring

def batch (w : ℕ → ℝ) (t : Test T) : Test T :=
  fun y n => .count w (fun k => every t k y n)

/-- A random batch uses the generating function for success and the first
moment for cost. Both series must converge. -/
theorem Spec.batch {t : Test T} {p c z m : ℝ} {w : ℕ → ℝ} (h : Spec v t p c)
    (hw : ∀ k, 0 ≤ w k) (hm : HasSum w 1)
    (hz : HasSum (fun k => w k * p ^ k) z)
    (hc : HasSum (fun k => w k * k) m) :
    Spec v (JumpLaw.batch w t) z (m * c) := by
  intro r d a b y n hy hn
  apply Eval.count hw hm (fun k => h.every k hy hn)
  exact ((hz.mul_right a).add ((hm.sub hz).mul_right b) |>.add
    ((hc.mul_right c).mul_left d)).congr_fun (fun k => by ring)


/-! ## Two public counts

In a block, toss a coin from a fresh uniform row a Poisson(D) number of times.
The block succeeds when all tosses succeed. Return red exactly when *none*
of a geometric number of independent blocks succeeds.
-/

def poisson (D : ℝ) (k : ℕ) : ℝ := Real.exp (-D) * (D ^ k / k.factorial)

theorem poisson_nonneg {D : ℝ} (hD : 0 ≤ D) (k : ℕ) : 0 ≤ poisson D k := by
  unfold poisson
  positivity

theorem poisson_pgf (D x : ℝ) :
    HasSum (fun k => poisson D k * x ^ k) (Real.exp (-D + D * x)) := by
  have h : HasSum (fun k : ℕ => (D * x) ^ k / k.factorial) (Real.exp (D * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ (D * x)
  rw [Real.exp_add]
  apply (h.mul_left (Real.exp (-D))).congr_fun
  intro k
  rw [poisson, mul_pow]
  ring

theorem poisson_mass (D : ℝ) : HasSum (poisson D) 1 := by
  simpa using poisson_pgf D 1

theorem poisson_mean (D : ℝ) : HasSum (fun k => poisson D k * k) D := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
  have h := (poisson_mass D).mul_left D
  rw [mul_one] at h
  apply h.congr_fun
  intro k
  simp only [poisson, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

def geo (r : ℝ) (k : ℕ) := (1 - r) * r ^ k

theorem geo_nonneg {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) (k : ℕ) : 0 ≤ geo r k :=
  mul_nonneg (sub_nonneg.mpr hu.le) (pow_nonneg hr _)

theorem geo_pgf {r x : ℝ} (hr : 0 ≤ r) (hu : r < 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun k => geo r k * x ^ k) ((1 - r) / (1 - r * x)) := by
  have h := hasSum_geometric_of_lt_one (mul_nonneg hr hx.1)
    ((mul_le_of_le_one_right hr hx.2).trans_lt hu)
  rw [div_eq_mul_inv]
  apply (h.mul_left (1 - r)).congr_fun
  intro k
  rw [geo, mul_pow, mul_assoc]

theorem geo_mass {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) : HasSum (geo r) 1 := by
  simpa [(sub_pos.mpr hu).ne'] using geo_pgf hr hu (x := 1) ⟨zero_le_one, le_rfl⟩

theorem geo_mean {r : ℝ} (hr : 0 ≤ r) (hu : r < 1) :
    HasSum (fun k => geo r k * k) (r / (1 - r)) := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one
    (r := r) (by rwa [Real.norm_eq_abs, abs_of_nonneg hr])
  have he : (1 - r) * (r / (1 - r) ^ 2) = r / (1 - r) := by
    have hn := (sub_pos.mpr hu).ne'
    field_simp
    ring
  rw [← he]
  apply (h.mul_left (1 - r)).congr_fun
  intro k
  unfold geo
  ring


/-- Parametrize the geometric distribution by its expected count. -/
def ratio (a : ℝ) := a / (1 + a)

theorem ratio_range {a : ℝ} (ha : 0 < a) : 0 ≤ ratio a ∧ ratio a < 1 := by
  have he := add_pos zero_lt_one ha
  exact ⟨(div_pos ha he).le, (div_lt_iff he).mpr (by linarith)⟩

theorem ratio_mean {a : ℝ} (ha : 0 < a) : ratio a / (1 - ratio a) = a := by
  rw [div_eq_iff (sub_pos.mpr (ratio_range ha).2).ne']
  unfold ratio
  field_simp

theorem ratio_pgf {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (1 - ratio a) / (1 - ratio a * (1 - x)) = 1 / (1 + a * x) := by
  have he : 1 - ratio a * (1 - x) = (1 + a * x) / (1 + a) := by
    unfold ratio
    field_simp
    ring
  rw [he]
  unfold ratio
  field_simp

def fullTest (b D : ℝ) : Test T :=
  batch (geo (ratio (Real.exp (D - b)))) (flipTest (batch (poisson D) rowCoin))

theorem red_identity (b D x : ℝ) :
    1 / (1 + Real.exp (D - b) * Real.exp (-D + D * x)) = full b D x true := by
  rw [full_red, ← Real.exp_add, show D - b + (-D + D * x) = -(b - D * x) by ring,
    Real.exp_neg]
  field_simp

/-- One fixed program works for every input. In particular its public count
laws never use the mean of the table. -/
theorem full_spec (hT : 0 < T) (hv : valid v) (b : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    Spec v (fullTest b D) (full b D (mean v) true) (Real.exp (D - b) * D) := by
  have block := (row_spec hT hv).batch (poisson_nonneg hD) (poisson_mass D)
    (poisson_pgf D (mean v)) (poisson_mean D)
  rw [mul_one] at block
  have hq := Real.exp_pos (-D + D * mean v)
  have hq1 : Real.exp (-D + D * mean v) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [mul_le_of_le_one_right hD (mean_valid hT hv).2]
  have ha := Real.exp_pos (D - b)
  obtain ⟨hr, hu⟩ := ratio_range ha
  have h := block.flip.batch (geo_nonneg hr hu) (geo_mass hr hu)
    (geo_pgf hr hu ⟨sub_nonneg.mpr hq1, sub_le_self _ hq.le⟩) (geo_mean hr hu)
  rw [ratio_pgf ha hq, red_identity, ratio_mean ha] at h
  exact h

/-- Read precisely one copy of every address in the list. The table passed
to the final computation consists of the observed values. -/
def scan (f : Table T → ℝ) : List (Fin T) → Table T → Test T
  | [], u => fun y n => .toss (f u) y n
  | i :: more, u => fun y n => .read i (fun x => scan f more (Function.update u i x) y n)

theorem scan_spec {f : Table T → ℝ} (hf : f v ∈ Set.Icc (0 : ℝ) 1)
    (l : List (Fin T)) (u : Table T) (h : ∀ i, i ∉ l → u i = v i) :
    Spec v (scan f l u) (f v) l.length := by
  induction l generalizing u with
  | nil =>
    have hu : u = v := funext fun i => h i (by simp)
    intro r d a b y n hy hn
    simpa [scan, hu] using Eval.toss hf hy hn
  | cons i l ih =>
    have he : ∀ j, j ∉ l → Function.update u i (v i) j = v j := by
      intro j hj
      by_cases hji : j = i
      · subst j
        exact Function.update_same _ _ _
      · rw [Function.update_noteq hji]
        exact h j (by simp [hji, hj])
    intro r d a b y n hy hn
    rw [scan, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hh := Eval.read (i := i) (next := fun x => scan f l (Function.update u i x) y n)
      (ih _ he hy hn)
    convert hh using 1
    ring

def topTest (p b D : ℝ) : Test T :=
  scan (fun w => target p b D (mean w) true) Finset.univ.toList 0

theorem top_spec (v : Table T) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (b D : ℝ) :
    Spec v (topTest p b D) (target p b D (mean v) true) T := by
  have h : law (target p b D (mean v)) :=
    (shortest_prefix hp hp' (full_law b D (mean v))).2.1
  have hu : target p b D (mean v) true ≤ 1 := by
    have hs := h.2
    unfold total at hs
    linarith [h.1 false]
  have hs := scan_spec (v := v) (f := fun w => target p b D (mean w) true)
    ⟨h.1 true, hu⟩ Finset.univ.toList 0 (by simp)
  simpa [topTest] using hs


/-! ## The separation on the very same head -/

def closeTest (t : Test T) := t (.done true) (.done false)

/-- Both terminal probabilities and expected requests, including repeats. -/
structure Delivers (v : Table T) (g : Program T) (w : Pair) (c : ℝ) : Prop where
  normalized : law w
  masses : ∀ color, Eval v (fun z => if z = color then 1 else 0) 0 g (w color)
  requests : Eval v (fun _ => 0) 1 g c

theorem Spec.delivers {t : Test T} {w : Pair} {c : ℝ} (hs : Spec v t (w true) c)
    (hw : law w) : Delivers v (closeTest t) w c := by
  have he (r : Pair) (d : ℝ) :
      Eval v r d (closeTest t) (w true * r true + (1 - w true) * r false + d * c) :=
    hs (Eval.done true) (Eval.done false)
  refine ⟨hw, ?_, ?_⟩
  · have hb : 1 - w true = w false := by
      have h := hw.2
      unfold total at h
      linarith
    intro color
    have hc := he (fun z => if z = color then 1 else 0) 0
    cases color <;> simpa [hb] using hc
  · simpa using he (fun _ => 0) 1

def fullBill (b D : ℝ) := Real.exp (D - b) * D

theorem full_upper (hT : 0 < T) (hv : valid v) (b : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    Delivers v (closeTest (fullTest b D)) (full b D (mean v)) (fullBill b D) :=
  Spec.delivers (full_spec hT hv b hD) (full_law _ _ _)

theorem top_upper (v : Table T) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (b D : ℝ) :
    Delivers v (closeTest (topTest p b D)) (target p b D (mean v)) T :=
  Spec.delivers (top_spec v hp hp' b D) (shortest_prefix hp hp' (full_law _ _ _)).2.1

theorem full_bill_lt (hT : 0 < T) {D : ℝ} (hD : 0 < D) (hu : D ≤ 1) :
    fullBill (bookBias D T) D < D := by
  have he : D < bookBias D T :=
    lt_add_of_lt_of_nonneg (hu.trans_lt log_nine_gt_one) (by positivity)
  exact mul_lt_of_lt_one_left hD (Real.exp_lt_one_iff.mpr (sub_neg.mpr he))

/-- This gap is independent of the algorithm. Strictness therefore persists
when taking an infimum over exact rules. -/
def floorBill (D : ℝ) (T : ℕ) :=
  (T : ℝ) * full (bookBias D T) D (1 / T) false

theorem floor_strict (hT : 0 < T) {D : ℝ} (hD : 0 < D) (hu : D ≤ 1) :
    (T : ℝ) / 10 < floorBill D T := by
  obtain ⟨_, _, he, h⟩ := book_pair hT hD hu
  rw [he] at h
  unfold floorBill
  rw [div_eq_mul_one_div]
  exact mul_lt_mul_of_pos_left h (Nat.cast_pos.mpr hT)

theorem floor_lower (hT : 0 < T) {D : ℝ} (hD : 0 < D) (hu : D ≤ 1)
    (e : Exact μ A (fun w => target (9 / 10) (bookBias D T) D (mean w) true))
    (hl : LocalAt μ A 0) : floorBill D T ≤ cost μ A 0 := by
  obtain ⟨h0, _, he, _⟩ := book_pair hT hD hu
  have h := mean_jump (fun x => target (9 / 10) (bookBias D T) D x true) e hl
  dsimp only at h
  rw [h0, he, show bit true = 1 from rfl] at h
  have hw := full_law (bookBias D T) D (1 / T)
  have hb : full (bookBias D T) D (1 / T) true - 1 =
      -full (bookBias D T) D (1 / T) false := by
    have hs := hw.2
    unfold total at hs
    linarith
  rw [hb, abs_neg, abs_of_nonneg (hw.1 false)] at h
  exact h

structure Separation (T : ℕ) (D : ℝ) : Prop where
  width : osc (logits (bookBias D T) D 1 - logits (bookBias D T) D 0) = D
  bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
    osc (logits (bookBias D T) D x - logits (bookBias D T) D y) ≤ D
  cheap : fullBill (bookBias D T) D < D
  soft : ∀ v : Table T, valid v →
    Delivers v (closeTest (fullTest (bookBias D T) D))
      (full (bookBias D T) D (mean v)) (fullBill (bookBias D T) D)
  scanAll : ∀ v : Table T, valid v →
    Delivers v (closeTest (topTest (9 / 10) (bookBias D T) D))
      (target (9 / 10) (bookBias D T) D (mean v)) T
  strict : (T : ℝ) / 10 < floorBill D T
  lower : ∀ {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {B : Rule T S}, Exact ν B (fun w => target (9 / 10) (bookBias D T) D (mean w) true) →
      LocalAt ν B 0 → floorBill D T ≤ cost ν B 0

theorem book_separation (hT : 0 < T) {D : ℝ} (hD : 0 < D) (hu : D ≤ 1) :
    Separation T D where
  width := by rw [exact_width _ _ _ _ hD.le]; simp
  bound := fun _ hx _ hy => width_bound _ _ hD.le hx hy
  cheap := full_bill_lt hT hD hu
  soft := fun _ hv => full_upper hT hv _ hD.le
  scanAll := fun v _ => top_upper v (by norm_num) (by norm_num) _ _
  strict := floor_strict hT hD hu
  lower := fun e hl => floor_lower hT hD hu e hl

/-- One width works simultaneously for all positive table sizes. Only the
public intercept is re-centered as the size changes. -/
theorem arbitrarily_small {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ D < ε ∧ D ≤ 1 ∧ ∀ T : ℕ, 0 < T → Separation T D := by
  let D := min (ε / 2) 1
  have hD : 0 < D := lt_min (by linarith) zero_lt_one
  have hu : D ≤ 1 := min_le_right _ _
  exact ⟨D, hD, lt_of_le_of_lt (min_le_left _ _) (by linarith), hu,
    fun _ hT => book_separation hT hD hu⟩

/-! ## What depends on the equality convention? -/

/-- A single intercept works for all sizes when equality keeps just the leader.
The centered witness above does not rely on equality at either input. -/
theorem fixed_head {D : ℝ} (hT : 0 < T) (hD : 0 < D) (hu : D ≤ 1) :
    fullBill (Real.log 9) D < D ∧
    (∀ w : Table T, valid w → Delivers w (closeTest (fullTest (Real.log 9) D))
      (full (Real.log 9) D (mean w)) (fullBill (Real.log 9) D)) ∧
    (∀ B : Rule T Ω, Exact μ B (fun w => target (9 / 10) (Real.log 9) D (mean w) true) →
      LocalAt μ B 0 → (T : ℝ) / 10 < cost μ B 0) := by
  have hz := hu.trans_lt log_nine_gt_one
  refine ⟨mul_lt_of_lt_one_left hD (Real.exp_lt_one_iff.mpr (sub_neg.mpr hz)),
    fun w hw => full_upper hT hw _ hD.le, ?_⟩
  intro B e hl
  have h := straddle hT (p := 9 / 10) (by norm_num) (by norm_num) nine_cut.le
    (D := D) (by rw [nine_cut]; exact sub_lt_self _ (by positivity)) e hl
  linarith

/-- Moving the intercept up by a full width makes the nucleus draw free.
The slope is unchanged. Even at the right endpoint a singleton suffices. -/
theorem no_crossing {D : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hv : valid v) :
    Delivers v (.done true) (target (9 / 10) (Real.log 9 + D) D (mean v)) 0 := by
  rw [red_only (by norm_num : (1 : ℝ) / 2 < 9 / 10) (by norm_num) (by
    rw [nine_cut]
    linarith [mul_le_of_le_one_right hD (mean_valid hT hv).2])]
  refine ⟨⟨fun c => by cases c <;> simp [bit], by simp [total, bit]⟩, ?_, Eval.done true⟩
  intro c
  cases c <;> exact Eval.done true

/-! ## A public-head counterpart of the infimum in (5)

For a fixed target, take the worst table for each exact local rule on a
common probability space. The space itself can vary with the rule.
-/

theorem Exact.cap (e : Exact μ A q) (hv : valid v) : cost μ A v ≤ T := by
  rw [e.cost_eq hv]
  calc
    _ ≤ ∑ _ : Fin T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : hit A v i ≤ fun _ => (1 : ℝ) := by
        intro ω
        unfold hit
        split <;> simp
      simpa using integral_mono (e.hit_int hv i) (integrable_const _) hh
    _ = _ := by simp

def risks (q : Table T → ℝ) : Set ℝ :=
  {c | ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S) (_ : IsProbabilityMeasure ν)
    (B : Rule T S), Exact ν B q ∧ (∀ w, valid w → LocalAt ν B w) ∧
      c = sSup (cost ν B '' {w | valid w})}

/-- A witness for nonemptiness in the tape model. Read every address and
then compare a common uniform draw with the desired red probability. -/
def readAll (q : Table T → ℝ) : Rule T ℝ := fun w u =>
  ⟨decide (u ∈ Set.Ioc 0 (q w)), Finset.univ⟩

theorem all_risk (q : Table T → ℝ) (hq : ∀ w, valid w → q w ∈ Set.Icc (0 : ℝ) 1) :
    (T : ℝ) ∈ risks q := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  letI : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hr (w : Table T) :
      red (readAll q) w = (Set.Ioc 0 (q w)).indicator (1 : ℝ → ℝ) := by
    funext u
    simp [red, bit, readAll, Set.indicator]
  have he : Exact ν (readAll q) q := by
    constructor
    · intro w _
      rw [hr]
      exact (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable
    · intro w _ i
      unfold hit
      simp only [readAll, Finset.mem_univ, if_true]
      exact aestronglyMeasurable_const
    · intro w hw
      rw [hr, integral_indicator_one measurableSet_Ioc]
      dsimp only [ν]
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc_right (hq w hw).2),
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (hq w hw).1]
  refine ⟨ℝ, inferInstance, ν, inferInstance, readAll q, he, ?_, ?_⟩
  · intro w _ i z _ _
    exact Filter.eventually_of_forall (fun _ hn => False.elim (hn (Finset.mem_univ _)))
  · have hc : cost ν (readAll q) 0 = T := by simp [cost, readAll]
    have hb : ∀ c ∈ cost ν (readAll q) '' {w | valid w}, c ≤ (T : ℝ) := by
      rintro _ ⟨w, hw, rfl⟩
      exact he.cap hw
    have hm : (T : ℝ) ∈ cost ν (readAll q) '' {w | valid w} := ⟨0, valid_zero, hc⟩
    exact le_antisymm (le_csSup ⟨T, hb⟩ hm) (csSup_le ⟨_, hm⟩ hb)

theorem public_minimax {D : ℝ} (hT : 0 < T) (hD : 0 < D) (hu : D ≤ 1) :
    let q : Table T → ℝ := fun w => target (9 / 10) (bookBias D T) D (mean w) true
    (T : ℝ) / 10 < sInf (risks q) ∧ sInf (risks q) ≤ T := by
  intro f
  have htop : (T : ℝ) ∈ risks f := by
    apply all_risk
    intro w _
    have hw := (top_upper w (by norm_num : (0 : ℝ) < 9 / 10)
      (by norm_num) (bookBias D T) D).normalized
    refine ⟨hw.1 true, ?_⟩
    have hs := hw.2
    unfold total at hs
    dsimp only [f]
    linarith [hw.1 false]
  have hl : ∀ c ∈ risks f, floorBill D T ≤ c := by
    rintro _ ⟨S, m, ν, hν, B, e, h, rfl⟩
    have hb : BddAbove (cost ν B '' {w | valid w}) := by
      refine ⟨T, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact e.cap hw
    exact (floor_lower hT hD hu e (h 0 valid_zero)).trans (le_csSup hb ⟨0, valid_zero, rfl⟩)
  exact ⟨(floor_strict hT hD hu).trans_le (le_csInf ⟨_, htop⟩ hl),
    csInf_le ⟨_, hl⟩ htop⟩

#print axioms mean_unit_weights
#print axioms Exact.blue_law
#print axioms one_change
#print axioms first_max
#print axioms width_bound
#print axioms straddle
#print axioms floor_lower
#print axioms full_spec
#print axioms public_minimax
#print axioms fixed_head
#print axioms no_crossing
#print axioms Tree.replay
#print axioms tree_local
#print axioms sum_changes
#print axioms mean_jump
#print axioms shortest_prefix
#print axioms full_log_odds
#print axioms top_p_linear
#print axioms book_pair
#print axioms book_linear
#print axioms Eval.unique
#print axioms full_upper
#print axioms top_upper
#print axioms book_separation
#print axioms arbitrarily_small

end JumpLaw
