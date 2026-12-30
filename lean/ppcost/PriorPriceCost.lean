import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the prior of a finite transcript experiment

One uniform draw is shared by the entire pruning. All masses are unconditional
and may vanish. Only the path estimate is external to the price comparison.
-/

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace PriorPriceCost

abbrev Weights := Bool → ℝ

def mix (p : ℝ) (w : Weights) : ℝ := (1 - p) * w false + p * w true

def cap (w : Weights) : ℝ :=
  if w true = 0 then 1 else min 1 (w false / w true)

def R (p q x : ℝ) : ℝ := ((1 - p) * x + p) / ((1 - q) * x + q)

structure Priors (p q : ℝ) : Prop where
  hp : 0 ≤ p
  hpq : p < q
  hq : q ≤ 1

variable {p q : ℝ}

lemma mix_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {w : Weights}
    (hw : ∀ b, 0 ≤ w b) : 0 ≤ mix r w :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (hw false)) (mul_nonneg hr.1 (hw true))

lemma cap_mem {w : Weights} (hw : ∀ b, 0 ≤ w b) : cap w ∈ Icc (0 : ℝ) 1 := by
  unfold cap
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_min zero_le_one (div_nonneg (hw false) (hw true)), min_le_left _ _⟩

lemma cap_high {w : Weights} (hw : ∀ b, 0 ≤ w b) (h : w true ≤ w false) :
    cap w = 1 := by
  unfold cap
  split
  · rfl
  · rename_i hn
    exact min_eq_left ((one_le_div (lt_of_le_of_ne (hw true) (Ne.symm hn))).2 h)

lemma cap_low {w : Weights} (hw : ∀ b, 0 ≤ w b) (h : w false < w true) :
    cap w * w true = w false := by
  have ht := (hw false).trans_lt h
  rw [cap, if_neg ht.ne', min_eq_right ((div_le_one ht).2 h.le), div_mul_cancel₀ _ ht.ne']

lemma gain_leaf {w : Weights} (hw : ∀ b, 0 ≤ w b) :
    w true * (1 - cap w) = max (w true - w false) 0 := by
  rcases le_or_lt (w true) (w false) with h | h
  · rw [cap_high hw h, max_eq_right (sub_nonpos.mpr h), sub_self, mul_zero]
  · rw [max_eq_left (sub_nonneg.mpr h.le), mul_sub, mul_one, mul_comm _ (cap w), cap_low hw h]

lemma Priors.den_pos (h : Priors p q) {x : ℝ} (hx : 0 ≤ x) :
    0 < (1 - q) * x + q :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.hq) hx) (h.hp.trans_lt h.hpq)

lemma Priors.R_mem (h : Priors p q) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    R p q x ∈ Icc (0 : ℝ) 1 := by
  have hd := h.den_pos hx.1
  constructor
  · exact div_nonneg
      (add_nonneg (mul_nonneg (sub_nonneg.mpr (h.hpq.le.trans h.hq)) hx.1) h.hp) hd.le
  · apply (div_le_one hd).2
    linarith only [mul_nonneg (sub_nonneg.mpr h.hpq.le) (sub_nonneg.mpr hx.2)]

theorem Priors.R_maps (h : Priors p q) : MapsTo (R p q) (Icc 0 1) (Icc 0 1) :=
  fun _ hx => h.R_mem hx

theorem Priors.R_mono (h : Priors p q) : MonotoneOn (R p q) (Icc 0 1) := by
  intro x hx y hy hxy
  apply (div_le_div_iff (h.den_pos hx.1) (h.den_pos hy.1)).2
  linarith only [mul_nonneg (sub_nonneg.mpr h.hpq.le) (sub_nonneg.mpr hxy)]

theorem R_one (p q : ℝ) : R p q 1 = 1 := by
  simp only [R, mul_one, sub_add_cancel, div_one]

/-- The local budget even when the likelihood ratio is undefined.
The extra cap b accounts for the thresholds on the strict ancestors. -/
theorem local_budget (h : Priors p q) {w : Weights} (hw : ∀ i, 0 ≤ w i) (b : ℝ) :
    min b (R p q (cap w)) * mix q w ≤ mix p w := by
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨(h.hp.trans h.hpq.le), h.hq⟩
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (mix_nonneg hq hw)).trans ?_
  rcases le_or_lt (w true) (w false) with he | he
  · refine (mul_le_of_le_one_left (mix_nonneg hq hw) (h.R_mem (cap_mem hw)).2).trans ?_
    unfold mix
    linarith only [mul_nonneg (sub_nonneg.mpr h.hpq.le) (sub_nonneg.mpr he)]
  · have hm (r : ℝ) : mix r w = ((1 - r) * cap w + r) * w true := by
      rw [add_mul, mul_assoc, cap_low hw he]
      rfl
    rw [hm q, ← mul_assoc, R, div_mul_cancel₀ _ (h.den_pos (cap_mem hw).1).ne', ← hm p]

/-- Distinct leaf occurrences represent distinct transcripts. Branching is local
to each query and may be unary. Only the original leaves carry input masses. -/
inductive Tree where
  | leaf (w : Weights) (hw : ∀ i, 0 ≤ w i)
  | ask (k : ℕ) (fee : ℝ) (hf : 0 ≤ fee) (next : Fin (k + 1) → Tree)

namespace Tree

def mass : Tree → Weights
  | leaf w _ => w
  | ask _ _ _ next => fun b => ∑ i, mass (next i) b

def Normal (t : Tree) : Prop := ∀ b, t.mass b = 1

def depth : Tree → ℕ
  | leaf _ _ => 0
  | ask _ _ _ next => (Finset.univ.sup fun i => depth (next i)) + 1

lemma mass_nonneg (t : Tree) : ∀ b, 0 ≤ t.mass b := by
  induction t with
  | leaf _ hw => exact hw
  | ask _ _ _ next ih =>
    intro b
    rw [mass]
    exact Finset.sum_nonneg fun i _ => ih i b

/-- Sum once per original transcript, exposing its query ratios in order,
total path fee and the two terminal masses. The terminal ratio is separate. -/
def leaves (f : List ℝ → ℝ → Weights → ℝ) : Tree → ℝ
  | leaf w _ => f [] 0 w
  | ask k fee hf next =>
      ∑ i, leaves (fun xs a w => f (cap (mass (ask k fee hf next)) :: xs) (fee + a) w) (next i)

def cost (p : ℝ) (t : Tree) := t.leaves fun _ a w => a * mix p w

def tv (t : Tree) := t.leaves fun _ _ w => |w true - w false| / 2

def gain (t : Tree) := t.leaves fun _ _ w => max (w true - w false) 0

lemma leaves_add (t : Tree) (f g : List ℝ → ℝ → Weights → ℝ) :
    (t.leaves fun xs a w => f xs a w + g xs a w) = t.leaves f + t.leaves g := by
  induction t generalizing f g with
  | leaf => rfl
  | ask k fee hf next ih =>
    simp only [leaves, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => ih i _ _

lemma leaves_scale (t : Tree) (r : ℝ) (f : List ℝ → ℝ → Weights → ℝ) :
    (t.leaves fun xs a w => r * f xs a w) = r * t.leaves f := by
  induction t generalizing f with
  | leaf => rfl
  | ask k fee hf next ih =>
    simp only [leaves, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ih i _

lemma leaves_mass (t : Tree) (b : Bool) :
    (t.leaves fun _ _ w => w b) = t.mass b := by
  induction t with
  | leaf => rfl
  | ask k fee hf next ih =>
    simp only [leaves, mass]
    exact Finset.sum_congr rfl fun i _ => ih i

lemma leaves_mix (t : Tree) (p : ℝ) :
    (t.leaves fun _ _ w => mix p w) = mix p t.mass := by
  simp only [mix, leaves_add, leaves_scale, leaves_mass]

theorem cost_mixture (p : ℝ) (t : Tree) :
    cost p t = (1 - p) * cost 0 t + p * cost 1 t := by
  unfold cost
  rw [← leaves_scale, ← leaves_scale, ← leaves_add]
  congr 1
  funext _ a w
  unfold mix
  ring

theorem cost_ask (p : ℝ) (k : ℕ) (fee : ℝ) (hf : 0 ≤ fee) (next : Fin (k + 1) → Tree) :
    cost p (ask k fee hf next) =
      fee * mix p (ask k fee hf next).mass + ∑ i, cost p (next i) := by
  have h := leaves_mix (ask k fee hf next) p
  rw [leaves] at h
  rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib, cost, leaves]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_mul, leaves_add, leaves_scale, cost]

theorem cost_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (t : Tree) : 0 ≤ cost p t := by
  induction t with
  | leaf => simp only [cost, leaves, zero_mul, le_refl]
  | ask k fee hf next ih =>
    rw [cost_ask]
    exact add_nonneg (mul_nonneg hf (mix_nonneg hp (mass_nonneg _)))
      (Finset.sum_nonneg fun i _ => ih i)

theorem tv_nonneg (t : Tree) : 0 ≤ tv t := by
  induction t with
  | leaf _ _ => exact div_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  | ask _ _ _ _ ih =>
    rw [tv, leaves]
    exact Finset.sum_nonneg fun i _ => ih i

/-- Subtrees need not be normalized. The imbalance term must be kept until
the root, including when only one side has positive mass. -/
theorem balance (t : Tree) : 2 * t.gain = 2 * t.tv + t.mass true - t.mass false := by
  induction t with
  | leaf w hw =>
    simp only [gain, tv, leaves, mass]
    rcases le_total (w false) (w true) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_right (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  | ask k fee hf next ih =>
    simp only [gain, tv, leaves, mass, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => ih i

theorem tv_eq_gain_iff (t : Tree) : t.tv = t.gain ↔ t.mass true = t.mass false := by
  constructor <;> intro he <;> linarith only [t.balance, he]

theorem tv_eq_gain {t : Tree} (hn : t.Normal) : t.tv = t.gain :=
  t.tv_eq_gain_iff.mpr ((hn true).trans (hn false).symm)

/-- Pruning can terminate here or keep the query with its original fee
and all answer slots. No renormalization or reweighting is allowed. -/
inductive Cuts : Tree → Tree → Prop
  | stop (t : Tree) : Cuts t (leaf t.mass t.mass_nonneg)
  | keep {k : ℕ} {fee : ℝ} {hf : 0 ≤ fee} {c d : Fin (k + 1) → Tree}
      (sub : ∀ i, Cuts (c i) (d i)) : Cuts (ask k fee hf c) (ask k fee hf d)

theorem Cuts.mass_eq {t r : Tree} (h : Cuts t r) : r.mass = t.mass := by
  induction h with
  | stop => rfl
  | keep _ ih =>
    funext b
    simp only [mass]
    exact Finset.sum_congr rfl fun i _ => congrFun (ih i) b

/-- An address specifies a reply at every retained query. -/
def atAddr (t : Tree) : List ℕ → Option Tree
  | [] => some t
  | j :: js =>
    match t with
    | leaf _ _ => none
    | ask k _ _ c => if h : j < k + 1 then atAddr (c ⟨j, h⟩) js else none

theorem Cuts.original_mass {t r : Tree} (h : Cuts t r) (addr : List ℕ) {v : Tree}
    (hv : r.atAddr addr = some v) :
    ∃ w, t.atAddr addr = some w ∧ v.mass = w.mass := by
  induction h generalizing addr with
  | stop t =>
    cases addr with
    | nil =>
      simp only [atAddr, Option.some.injEq] at hv
      exact ⟨t, by rw [atAddr], by rw [← hv]; rfl⟩
    | cons => simp [atAddr] at hv
  | @keep k fee hf c d sub ih =>
    cases addr with
    | nil =>
      simp only [atAddr, Option.some.injEq] at hv
      exact ⟨ask k fee hf c, by rw [atAddr], by rw [← hv]; exact (Cuts.keep sub).mass_eq⟩
    | cons j js =>
      by_cases hj : j < k + 1
      · simp only [atAddr, dif_pos hj] at hv ⊢
        exact ih ⟨j, hj⟩ js hv
      · simp [atAddr, hj] at hv

def prune (p q u : ℝ) : Tree → Tree
  | leaf w hw => leaf w hw
  | ask k fee hf c =>
    let t := ask k fee hf c
    if u ≤ R p q (cap t.mass) then ask k fee hf (fun i => prune p q u (c i))
    else leaf t.mass t.mass_nonneg

theorem prune_cuts (p q u : ℝ) (t : Tree) : Cuts t (prune p q u t) := by
  induction t with
  | leaf w hw => exact Cuts.stop (leaf w hw)
  | ask k fee hf c ih =>
    simp only [prune]
    split
    · exact Cuts.keep ih
    · exact Cuts.stop _

/-- xs lists only query ratios, in root-to-leaf order. s is the leaf ratio. -/
def stopped (p q u : ℝ) : List ℝ → ℝ → ℝ
  | [], s => 1 - s
  | x :: xs, s => if u ≤ R p q x then stopped p q u xs s else 1 - x

lemma weighted_mass (t : Tree) (a : ℝ) :
    t.mass true * a = t.leaves (fun _ _ w => w true * a) := by
  induction t with
  | leaf => rfl
  | ask _ _ _ _ ih =>
    simp only [mass, Finset.sum_mul, leaves]
    exact Finset.sum_congr rfl fun i _ => ih i

theorem gain_prune (p q u : ℝ) (t : Tree) :
    (prune p q u t).gain =
      t.leaves (fun xs _ w => w true * stopped p q u xs (cap w)) := by
  induction t with
  | leaf w hw => exact (gain_leaf hw).symm
  | ask k fee hf c ih =>
    let t := ask k fee hf c
    by_cases h : u ≤ R p q (cap t.mass)
    · simp only [prune, if_pos h, gain, leaves, stopped]
      exact Finset.sum_congr rfl fun i _ => ih i
    · have he : (prune p q u t).gain = t.mass true * (1 - cap t.mass) := by
        dsimp only [t] at h ⊢
        simp only [prune, if_neg h, gain, leaves]
        exact (gain_leaf (mass_nonneg _)).symm
      rw [he, weighted_mass]
      simp only [leaves, stopped, if_neg h]

theorem tv_prune {t : Tree} (hn : t.Normal) (p q u : ℝ) :
    (prune p q u t).tv =
      t.leaves (fun xs _ w => w true * stopped p q u xs (cap w)) := by
  have hn' : (prune p q u t).Normal :=
    fun b => (congrFun (prune_cuts p q u t).mass_eq b).trans (hn b)
  rw [tv_eq_gain hn', gain_prune]

theorem tv_original {t : Tree} (hn : t.Normal) :
    t.tv = t.leaves (fun _ _ w => w true * (1 - cap w)) := by
  rw [tv_eq_gain hn]
  suffices H : ∀ r : Tree, r.gain = r.leaves (fun _ _ w => w true * (1 - cap w)) from H t
  intro r
  induction r with
  | leaf _ hw => exact (gain_leaf hw).symm
  | ask _ _ _ _ ih =>
    simp only [gain, leaves]
    exact Finset.sum_congr rfl fun i _ => ih i

end Tree

/-- An unnormalized integral over the surviving interval of the common draw.
The integrability field prevents use of the default value for divergent integrals. -/
structure Area (b : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop where
  integrable : IntegrableOn f (Ioc 0 b)
  value : (∫ u in Ioc 0 b, f u) = v

namespace Area

variable {b r v y : ℝ} {f g : ℝ → ℝ}

lemma const (hb : 0 ≤ b) (a : ℝ) : Area b (fun _ => a) (b * a) := by
  refine ⟨integrableOn_const.mpr (Or.inr measure_Ioc_lt_top), ?_⟩
  rw [setIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hb, smul_eq_mul]

lemma add (hf : Area b f v) (hg : Area b g y) :
    Area b (fun u => f u + g u) (v + y) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable, hf.value, hg.value]

lemma scale (a : ℝ) (hf : Area b f v) : Area b (fun u => a * f u) (a * v) := by
  refine ⟨Integrable.const_mul hf.integrable a, ?_⟩
  rw [integral_mul_left, hf.value]

lemma sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {V : ι → ℝ}
    (h : ∀ i, Area b (F i) (V i)) :
    Area b (fun u => ∑ i, F i u) (∑ i, V i) := by
  have hh : ∀ i ∈ (Finset.univ : Finset ι), Integrable (F i) (volume.restrict (Ioc 0 b)) :=
    fun i _ => (h i).integrable
  refine ⟨integrable_finset_sum _ hh, ?_⟩
  rw [integral_finset_sum _ hh]
  exact Finset.sum_congr rfl fun i _ => (h i).value

/-- Split at the actual survival cutoff, also when r exceeds b. -/
lemma gate (hb : 0 ≤ b) (hr : 0 ≤ r) (a : ℝ) (hf : Area (min b r) f v) :
    Area b (fun u => if u ≤ r then f u else a) (v + (b - min b r) * a) := by
  let d := min b r
  have hd : 0 ≤ d := le_min hb hr
  have hdb : d ≤ b := min_le_left _ _
  let g := fun u => if u ≤ r then f u else a
  have hleft : EqOn g f (Ioc 0 d) :=
    fun _ hu => if_pos (hu.2.trans (min_le_right _ _))
  have hright : EqOn g (fun _ => a) (Ioc d b) := by
    intro u hu
    exact if_neg (fun hur => (not_lt_of_ge (le_min hu.2 hur)) hu.1)
  have il : IntegrableOn g (Ioc 0 d) :=
    hf.integrable.congr_fun hleft.symm measurableSet_Ioc
  have ic : IntegrableOn (fun _ : ℝ => a) (Ioc d b) :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have ir := ic.congr_fun hright.symm measurableSet_Ioc
  have hdj : Disjoint (Ioc 0 d) (Ioc d b) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  constructor
  · rw [← Ioc_union_Ioc_eq_Ioc hd hdb, integrableOn_union]
    exact ⟨il, ir⟩
  · rw [← Ioc_union_Ioc_eq_Ioc hd hdb, integral_union hdj measurableSet_Ioc il ir,
      setIntegral_congr measurableSet_Ioc hleft, setIntegral_congr measurableSet_Ioc hright,
      hf.value, setIntegral_const, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hdb),
      smul_eq_mul]

end Area

namespace Tree

/-- Expected q-cost on (0,b], with the same u used in every descendant.
This recurrence uses original masses even for thresholds below a previous one. -/
def bill (p q : ℝ) : Tree → ℝ → ℝ
  | leaf _ _, _ => 0
  | ask k fee hf c, b =>
    let w := (ask k fee hf c).mass
    let d := min b (R p q (cap w))
    d * (fee * mix q w) + ∑ i, bill p q (c i) d

lemma cost_prune_ask (p q u : ℝ) (k : ℕ) (fee : ℝ) (hf : 0 ≤ fee)
    (c : Fin (k + 1) → Tree) :
    cost q (prune p q u (ask k fee hf c)) =
      if u ≤ R p q (cap (ask k fee hf c).mass) then
        fee * mix q (ask k fee hf c).mass + ∑ i, cost q (prune p q u (c i))
      else 0 := by
  simp only [prune]
  split
  · rw [cost_ask, (Cuts.keep (hf := hf) (fun i => prune_cuts p q u (c i))).mass_eq]
  · simp only [cost, leaves, zero_mul]

theorem cost_area (h : Priors p q) (t : Tree) {b : ℝ} (hb : 0 ≤ b) :
    Area b (fun u => cost q (prune p q u t)) (t.bill p q b) := by
  induction t generalizing b with
  | leaf w hw =>
    simp only [bill, prune, cost, leaves, zero_mul]
    simpa only [mul_zero] using Area.const hb 0
  | ask k fee hf c ih =>
    let w := (ask k fee hf c).mass
    let r := R p q (cap w)
    have hr : 0 ≤ r := (h.R_mem (cap_mem (mass_nonneg (ask k fee hf c)))).1
    have hd := le_min hb hr
    have hs := Area.sum (F := fun i u => cost q (prune p q u (c i)))
      (V := fun i => bill p q (c i) (min b r)) (fun i => ih i hd)
    have ha := Area.gate hb hr 0 ((Area.const hd (fee * mix q w)).add hs)
    simp only [cost_prune_ask, bill]
    simpa only [mul_zero, add_zero] using ha

theorem bill_le_cost (h : Priors p q) (t : Tree) (b : ℝ) :
    t.bill p q b ≤ cost p t := by
  induction t generalizing b with
  | leaf => simp only [bill, cost, leaves, zero_mul, le_refl]
  | ask k fee hf c ih =>
    simp only [bill, cost_ask]
    apply add_le_add
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (local_budget h (mass_nonneg _) _) hf
    · exact Finset.sum_le_sum fun i _ => ih i _

theorem mean_cost_le (h : Priors p q) (t : Tree) :
    (∫ u in Ioc (0 : ℝ) 1, cost q (prune p q u t)) ≤ cost p t := by
  rw [(cost_area h t zero_le_one).value]
  exact bill_le_cost h t 1

/-- The finite-sum interchange for a path observable. Its dependence on all
previous ratios can be arbitrary. -/
lemma leaves_area (t : Tree) {b : ℝ}
    (F : List ℝ → ℝ → Weights → ℝ → ℝ) (V : List ℝ → ℝ → Weights → ℝ)
    (hv : ∀ xs a w, (∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) → Area b (F xs a w) (V xs a w)) :
    Area b (fun u => t.leaves (fun xs a w => F xs a w u)) (t.leaves V) := by
  induction t generalizing F V with
  | leaf w _ => exact hv [] 0 w (by simp)
  | ask k fee hf c ih =>
    let x := cap (ask k fee hf c).mass
    have hx := cap_mem (mass_nonneg (ask k fee hf c))
    let G := fun xs a w => F (x :: xs) (fee + a) w
    let W := fun xs a w => V (x :: xs) (fee + a) w
    have hh (i : Fin (k + 1)) :
        Area b (fun u => (c i).leaves (fun xs a w => G xs a w u)) ((c i).leaves W) := by
      apply ih i G W
      intro xs a w hxs
      apply hv
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hxs y hy
    simp only [leaves]
    exact Area.sum (F := fun i u => (c i).leaves (fun xs a w => G xs a w u))
      (V := fun i => (c i).leaves W) hh

/-- A one-dimensional interface for the path calculation. b is the length
of the interval still alive. The rest stops here and contributes 1 - x. -/
def pathPay (p q : ℝ) : List ℝ → ℝ → ℝ → ℝ
  | [], s, b => b * (1 - s)
  | x :: xs, s, b =>
    let d := min b (R p q x)
    pathPay p q xs s d + (b - d) * (1 - x)

theorem stopped_area (h : Priors p q) (xs : List ℝ) (s : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) :
    Area b (fun u => stopped p q u xs s) (pathPay p q xs s b) := by
  induction xs generalizing b with
  | nil => exact Area.const hb (1 - s)
  | cons x xs ih =>
    have hr := (h.R_mem (hx x (List.mem_cons_self _ _))).1
    have ht : ∀ y ∈ xs, y ∈ Icc (0 : ℝ) 1 :=
      fun y hy => hx y (List.mem_cons_of_mem _ hy)
    exact Area.gate hb hr (1 - x) (ih (le_min hb hr) ht)

theorem tv_area (h : Priors p q) {t : Tree} (hn : t.Normal) {b : ℝ} (hb : 0 ≤ b) :
    Area b (fun u => (prune p q u t).tv)
      (t.leaves fun xs _ w => w true * pathPay p q xs (cap w) b) := by
  simp only [tv_prune hn]
  apply leaves_area t (b := b) (fun xs _ w u => w true * stopped p q u xs (cap w))
  intro xs _ w hx
  exact Area.scale (w true) (stopped_area h xs (cap w) hb hx)

/-- The final coordinate is the terminal ratio. Values past the end are
irrelevant and are extended constantly. -/
def coord : List ℝ → ℝ → ℕ → ℝ
  | [], s, _ => s
  | x :: _, _, 0 => x
  | _ :: xs, s, i + 1 => coord xs s i

lemma coord_end (xs : List ℝ) (s : ℝ) : coord xs s xs.length = s := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma coord_mem {xs : List ℝ} {s : ℝ} (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (i : ℕ) : coord xs s i ∈ Icc (0 : ℝ) 1 := by
  induction xs generalizing i with
  | nil => exact hs
  | cons x xs ih =>
    cases i with
    | zero => exact hx x (List.mem_cons_self _ _)
    | succ i => exact ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) i

/-- Any index satisfying the first-failure specification agrees with the
actual tree payoff. No independence of different threshold tests is used. -/
theorem stopped_at (p q u : ℝ) (xs : List ℝ) (s : ℝ) (k : ℕ)
    (hk : k ≤ xs.length) (hpre : ∀ i < k, u ≤ R p q (coord xs s i))
    (hfail : k < xs.length → R p q (coord xs s k) < u) :
    stopped p q u xs s = 1 - coord xs s k := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      have hf : R p q x < u := hfail (Nat.succ_pos _)
      rw [stopped, if_neg (not_le.mpr hf), coord]
    | succ k =>
      have hx : u ≤ R p q x := hpre 0 (Nat.succ_pos _)
      rw [stopped, if_pos hx, coord]
      exact ih k (Nat.le_of_succ_le_succ hk)
        (fun i hi => hpre (i + 1) (Nat.succ_lt_succ hi))
        (fun hlt => hfail (Nat.succ_lt_succ hlt))

/-- The only external estimate. For nontrivial paths, give an index of
first failure (or the endpoint) and the lower bound on its mean payoff.
The interval is closed to match the path experiment. -/
def PathBound (n : ℕ) (p q A : ℝ) : Prop :=
  ∀ (d : ℕ) (x : ℕ → ℝ), d ≤ n → x 0 = 1 → (∀ i ≤ d, x i ∈ Icc (0 : ℝ) 1) →
    x d < 1 → ∃ k : ℝ → ℕ,
      (∀ u ∈ Icc (0 : ℝ) 1, k u ≤ d ∧ (∀ i < k u, u ≤ R p q (x i)) ∧
        (k u < d → R p q (x (k u)) < u)) ∧
      (1 - x d) * A ≤ ∫ u in Icc (0 : ℝ) 1, 1 - x (k u)

/-- A sharp check of the interface, independent of any partition estimates.
Every nontrivial trajectory of depth at most one survives the root. -/
theorem one_query_path (p q : ℝ) : PathBound 1 p q 1 := by
  intro d x hd hroot _ hend
  have hd1 : d = 1 := by
    have hne : d ≠ 0 := by
      intro hz
      rw [hz, hroot] at hend
      exact (lt_irrefl _ hend)
    exact le_antisymm hd (Nat.one_le_iff_ne_zero.mpr hne)
  subst d
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro u hu
    refine ⟨le_rfl, ?_, fun hl => False.elim (lt_irrefl 1 hl)⟩
    intro i hi
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi), hroot, R_one]
    exact hu.2
  · rw [← setIntegral_congr_set_ae Ioc_ae_eq_Icc, (Area.const zero_le_one (1 - x 1)).value,
      one_mul, mul_one]

lemma pathPay_nonneg (h : Priors p q) {xs : List ℝ} {s b : ℝ}
    (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) (hs : s ≤ 1) (hb : 0 ≤ b) :
    0 ≤ pathPay p q xs s b := by
  induction xs generalizing b with
  | nil => exact mul_nonneg hb (sub_nonneg.mpr hs)
  | cons x xs ih =>
    have hx' := hx x (List.mem_cons_self _ _)
    have hd := le_min hb (h.R_mem hx').1
    exact add_nonneg (ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hd)
      (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr hx'.2))

variable {n : ℕ} {A : ℝ}

theorem pathPay_ge (h : Priors p q) (hp : PathBound n p q A) {xs : List ℝ} {s : ℝ}
    (hd : xs.length ≤ n) (hr : coord xs s 0 = 1)
    (hx : ∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    A * (1 - s) ≤ pathPay p q xs s 1 := by
  rcases hs.2.eq_or_lt with he | hl
  · rw [he, sub_self, mul_zero]
    exact pathPay_nonneg h hx le_rfl zero_le_one
  obtain ⟨k, hk, havg⟩ := hp _ (coord xs s) hd hr (fun i _ => coord_mem hx hs i)
    (by rw [coord_end]; exact hl)
  have heq : EqOn (fun u => stopped p q u xs s) (fun u => 1 - coord xs s (k u)) (Icc 0 1) := by
    intro u hu
    exact stopped_at p q u xs s (k u) (hk u hu).1 (hk u hu).2.1 (hk u hu).2.2
  rw [coord_end] at havg
  rw [mul_comm A, ← (stopped_area h xs s zero_le_one hx).value,
    setIntegral_congr_set_ae Ioc_ae_eq_Icc, setIntegral_congr measurableSet_Icc heq]
  exact havg

/-- Induction transports only properties of paths realized by this tree.
The length bound is by maximum depth, with no padding of short branches. -/
lemma leaves_mono (t : Tree) (f g : List ℝ → ℝ → Weights → ℝ)
    (H : ∀ xs a w, xs.length ≤ t.depth → coord xs (cap w) 0 = cap t.mass →
      (∀ x ∈ xs, x ∈ Icc (0 : ℝ) 1) → (∀ b, 0 ≤ w b) → f xs a w ≤ g xs a w) :
    t.leaves f ≤ t.leaves g := by
  induction t generalizing f g with
  | leaf w hw => exact H [] 0 w le_rfl rfl (by simp) hw
  | ask k fee hf c ih =>
    simp only [leaves]
    apply Finset.sum_le_sum
    intro i _
    apply ih i
    intro xs a w hd _ hx hw
    refine H (cap (ask k fee hf c).mass :: xs) (fee + a) w ?_ rfl ?_ hw
    · simp only [List.length_cons, depth]
      exact Nat.succ_le_succ (hd.trans (Finset.le_sup
        (f := fun j => (c j).depth) (Finset.mem_univ i)))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact cap_mem (mass_nonneg _)
      · exact hx y hy

theorem mean_tv_ge (h : Priors p q) (hp : PathBound n p q A) {t : Tree}
    (hn : t.Normal) (hd : t.depth ≤ n) :
    A * t.tv ≤ ∫ u in Ioc (0 : ℝ) 1, (prune p q u t).tv := by
  rw [(tv_area h hn zero_le_one).value, tv_original hn, ← leaves_scale]
  apply leaves_mono
  intro xs _ w hl hr hx hw
  have hr' : coord xs (cap w) 0 = 1 :=
    hr.trans (cap_high t.mass_nonneg (by rw [hn true, hn false]))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pathPay_ge h hp (hl.trans hd) hr' hx (cap_mem hw)) (hw true)

/-- Transport a price certificate from all deterministic cuts back to the
original tree. The certificate need not come from an attained optimum. -/
theorem root_budget (h : Priors p q) (hp : PathBound n p q A) {t : Tree}
    (hn : t.Normal) (hd : t.depth ≤ n) {y : ℝ} (hy : 0 ≤ y)
    (fund : ∀ r, Cuts t r → y * r.tv ≤ cost q r) :
    A * y * t.tv ≤ cost p t := by
  have ht := (tv_area h hn zero_le_one).integrable
  have hc := (cost_area h t zero_le_one).integrable
  calc
    A * y * t.tv = y * (A * t.tv) := by ring
    _ ≤ y * ∫ u in Ioc (0 : ℝ) 1, (prune p q u t).tv :=
      mul_le_mul_of_nonneg_left (mean_tv_ge h hp hn hd) hy
    _ = ∫ u in Ioc (0 : ℝ) 1, y * (prune p q u t).tv := (integral_mul_left _ _).symm
    _ ≤ ∫ u in Ioc (0 : ℝ) 1, cost q (prune p q u t) :=
      setIntegral_mono_on (Integrable.const_mul ht y) hc measurableSet_Ioc
        (fun u _ => fund _ (prune_cuts p q u t))
    _ ≤ cost p t := mean_cost_le h t

/-- The set of experiments may be infinite. No optimizer or strict positivity
of the fees is required. -/
structure Family (n : ℕ) where
  trees : Set Tree
  normal : ∀ t ∈ trees, t.Normal
  depth_le : ∀ t ∈ trees, t.depth ≤ n
  closed : ∀ t ∈ trees, ∀ r, Cuts t r → r ∈ trees
  informative : ∃ t ∈ trees, 0 < t.tv

namespace Family

def ratios (F : Family n) (p : ℝ) : Set ℝ :=
  {v | ∃ t ∈ F.trees, 0 < t.tv ∧ cost p t / t.tv = v}

def price (F : Family n) (p : ℝ) : ℝ := sInf (F.ratios p)

lemma ratios_nonempty (F : Family n) (p : ℝ) : (F.ratios p).Nonempty := by
  obtain ⟨t, ht, htv⟩ := F.informative
  exact ⟨_, t, ht, htv, rfl⟩

lemma zero_lower (F : Family n) (hp : p ∈ Icc (0 : ℝ) 1) : 0 ∈ lowerBounds (F.ratios p) := by
  rintro _ ⟨t, _, ht, rfl⟩
  exact div_nonneg (cost_nonneg hp t) ht.le

theorem price_nonneg (F : Family n) (hp : p ∈ Icc (0 : ℝ) 1) : 0 ≤ F.price p :=
  le_csInf (F.ratios_nonempty p) (fun _ hv => F.zero_lower hp hv)

/-- The zero-variation cuts are outside the infimum, yet still satisfy
the undivided budget. -/
theorem price_budget (F : Family n) (hp : p ∈ Icc (0 : ℝ) 1) {t : Tree} (ht : t ∈ F.trees) :
    F.price p * t.tv ≤ cost p t := by
  rcases (tv_nonneg t).eq_or_lt with he | hl
  · rw [← he, mul_zero]
    exact cost_nonneg hp t
  · apply (le_div_iff hl).mp
    exact csInf_le (s := F.ratios p) ⟨0, F.zero_lower hp⟩ ⟨t, ht, hl, rfl⟩

/-- Lift the single-path guarantee to the infimum of cost / unweighted TV. -/
theorem price_comparison (F : Family n) (h : Priors p q) (hp : PathBound n p q A) :
    A * F.price q ≤ F.price p := by
  have hq : q ∈ Icc (0 : ℝ) 1 := ⟨h.hp.trans h.hpq.le, h.hq⟩
  apply le_csInf (F.ratios_nonempty p)
  rintro _ ⟨t, ht, htv, rfl⟩
  apply (le_div_iff htv).mpr
  exact root_budget h hp (F.normal t ht) (F.depth_le t ht) (F.price_nonneg hq)
    (fun r hr => F.price_budget hq (F.closed t ht r hr))

/-- Depth one gives the factor 1 without an external path hypothesis. -/
theorem price_one_query (F : Family 1) (h : Priors p q) : F.price q ≤ F.price p := by
  simpa only [one_mul] using F.price_comparison h (one_query_path p q)

end Family
end Tree
end PriorPriceCost

#print axioms PriorPriceCost.Priors.R_maps
#print axioms PriorPriceCost.Priors.R_mono
#print axioms PriorPriceCost.local_budget
#print axioms PriorPriceCost.Tree.cost_mixture
#print axioms PriorPriceCost.Tree.cost_ask
#print axioms PriorPriceCost.Tree.balance
#print axioms PriorPriceCost.Tree.tv_eq_gain_iff
#print axioms PriorPriceCost.Tree.Cuts.original_mass
#print axioms PriorPriceCost.Tree.prune_cuts
#print axioms PriorPriceCost.Tree.tv_original
#print axioms PriorPriceCost.Tree.tv_prune
#print axioms PriorPriceCost.Tree.cost_area
#print axioms PriorPriceCost.Tree.mean_cost_le
#print axioms PriorPriceCost.Tree.tv_area
#print axioms PriorPriceCost.Tree.stopped_at
#print axioms PriorPriceCost.Tree.mean_tv_ge
#print axioms PriorPriceCost.Tree.root_budget
#print axioms PriorPriceCost.Tree.Family.price_budget
#print axioms PriorPriceCost.Tree.Family.price_comparison
#print axioms PriorPriceCost.Tree.Family.price_one_query
