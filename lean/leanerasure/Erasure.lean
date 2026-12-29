import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.Real

/-!
# Fixed, Lemma 1 — the price of a feedback record

At each fork the next arguments of Flow are indexed by BOTH the fresh
report and the text child. Thus each recursive call represents a full
record prefix. The continuation may use that prefix, but no future report.
All sums are finite and all masses are real.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace Erasure

variable {I V S E A : Type}

structure Row (S : Type) [Fintype S] where
  val : S → ℝ
  nn : ∀ z, 0 ≤ val z
  total : ∑ z, val z = 1

instance [Fintype S] : CoeFun (Row S) (fun _ => S → ℝ) := ⟨Row.val⟩

structure Device (S : Type) [Fintype S] where
  a : Row S  -- unread
  b : Row S  -- already read

abbrev Rate := Set.Icc (0 : ℝ) 1
abbrev Report := Option Bool

/-- Blank, disclosed unread, disclosed read. -/
def reveal (d : Rate) : Device Report where
  a := ⟨fun z => match z with
      | none => 1 - d.val
      | some true => d.val
      | some false => 0,
    by rintro (_ | (_ | _)) <;> simp [sub_nonneg.mpr d.property.2, d.property.1],
    by simp [Fintype.sum_option, Fintype.sum_bool]⟩
  b := ⟨fun z => match z with
      | none => 1 - d.val
      | some true => 0
      | some false => d.val,
    by rintro (_ | (_ | _)) <;> simp [sub_nonneg.mpr d.property.2, d.property.1],
    by simp [Fintype.sum_option, Fintype.sum_bool]⟩

section Split
variable [Fintype S] [Fintype E]

def overlap (D : Device S) (z : S) : ℝ := min (D.a z) (D.b z)

def tv (D : Device S) : ℝ := (∑ z, |D.a z - D.b z|) / 2

lemma tv_overlap (D : Device S) : tv D = 1 - ∑ z, overlap D z := by
  have h : ∀ z, |D.a z - D.b z| = D.a z + D.b z - 2 * overlap D z := by
    intro z
    unfold overlap
    rcases le_total (D.a z) (D.b z) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  simp only [tv, h, sum_sub_distrib, sum_add_distrib, ← mul_sum, D.a.total, D.b.total]
  ring

def rate (D : Device S) : Rate :=
  ⟨tv D, div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num),
    by
      rw [tv_overlap]
      exact sub_le_self _ (sum_nonneg fun z _ => le_min (D.a.nn z) (D.b.nn z))⟩

theorem tv_reveal (d : Rate) : tv (reveal d) = d.val := by
  rw [tv_overlap, Fintype.sum_option, Fintype.sum_bool]
  simp [overlap, reveal, min_eq_left d.property.1, min_eq_right d.property.1]

/-- A zero component has a stochastic fallback, even off support. -/
def normalize (r : Row S) (f : S → ℝ) (hf : ∀ z, 0 ≤ f z) : Row S :=
  if h : ∑ z, f z = 0 then r
  else ⟨fun z => f z / ∑ z, f z,
    fun z => div_nonneg (hf z) (sum_nonneg fun j _ => hf j),
    by rw [← sum_div, div_self h]⟩

lemma normalize_spec (r : Row S) {f : S → ℝ} (hf : ∀ z, 0 ≤ f z)
    {m : ℝ} (hm : ∑ z, f z = m) (z : S) :
    m * (normalize r f hf) z = f z := by
  subst m
  unfold normalize
  split
  · rename_i h
    have hle : f z ≤ ∑ j, f j :=
      single_le_sum (f := f) (fun j _ => hf j) (mem_univ z)
    rw [h, zero_mul]
    exact le_antisymm (hf z) (hle.trans_eq h)
  · rename_i h
    exact mul_div_cancel₀ _ h

def splitRow (D : Device S) : Report → Row S
  | none => normalize D.a (overlap D) (fun z => le_min (D.a.nn z) (D.b.nn z))
  | some true => normalize D.a (fun z => D.a z - overlap D z)
      (fun _ => sub_nonneg.mpr (min_le_left _ _))
  | some false => normalize D.b (fun z => D.b z - overlap D z)
      (fun _ => sub_nonneg.mpr (min_le_right _ _))

/-- The postprocessing cannot depend on the input or the hidden flag. -/
structure Garbles (D : Device E) (W : Device S) (K : E → Row S) : Prop where
  unread : ∀ z, ∑ e, D.a e * K e z = W.a z
  paid : ∀ z, ∑ e, D.b e * K e z = W.b z

theorem erase_garbles (W : Device S) :
    Garbles (reveal (rate W)) W (splitRow W) := by
  have hc : ∑ z, overlap W z = 1 - (rate W).val := by
    change _ = 1 - tv W
    rw [tv_overlap, sub_sub_cancel]
  have ha : ∑ z, (W.a z - overlap W z) = (rate W).val := by
    rw [sum_sub_distrib, W.a.total, hc, sub_sub_cancel]
  have hb : ∑ z, (W.b z - overlap W z) = (rate W).val := by
    rw [sum_sub_distrib, W.b.total, hc, sub_sub_cancel]
  constructor <;> intro z <;>
    simp only [Fintype.sum_option, Fintype.sum_bool, reveal, splitRow,
      zero_mul, add_zero, zero_add, normalize_spec _ _ hc, normalize_spec _ _ ha,
      normalize_spec _ _ hb, add_sub_cancel]

/-! ## Which way can the simulation go? -/

lemma Row.le_one (r : Row S) (z : S) : r z ≤ 1 :=
  (single_le_sum (f := r.val) (fun j _ => r.nn j) (mem_univ z)).trans_eq r.total

def point [DecidableEq S] (z : S) : Row S :=
  ⟨fun j => if z = j then 1 else 0, by intro j; by_cases h : z = j <;> simp [h], by simp⟩

/-- A symbol that certifies the first row must use only outcomes impossible
under the second row. At full variation this exhausts the positive residual. -/
lemma saturate (p q : Row S) (K : S → Row E) (e : E)
    (hp : ∑ z, p z * K z e = 1 - ∑ z, min (p z) (q z))
    (hq : ∑ z, q z * K z e = 0) {z : S} (hz : q z ≠ 0) : p z ≤ q z := by
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (q.nn j) ((K j).nn e))).mp hq
  have hbound (j : S) (_ : j ∈ univ) : p j * K j e ≤ p j - min (p j) (q j) := by
    rcases mul_eq_zero.mp (hzero j (mem_univ j)) with h | h
    · rw [h, min_eq_right (p.nn j), sub_zero]
      exact mul_le_of_le_one_right (p.nn j) ((K j).le_one e)
    · rw [h, mul_zero]
      exact sub_nonneg.mpr (min_le_left _ _)
  have he := (sum_eq_sum_iff_of_le hbound).mp
    (by rw [hp, sum_sub_distrib, p.total]) z (mem_univ z)
  rw [(mul_eq_zero.mp (hzero z (mem_univ z))).resolve_left hz, mul_zero] at he
  exact (sub_eq_zero.mp he.symm).le.trans (min_le_right _ _)

/-- A genuinely noisy overlap is an obstruction to the reverse kernel. -/
def Neutral (W : Device S) : Prop :=
  ∀ z, W.a z = 0 ∨ W.b z = 0 ∨ W.a z = W.b z

def classify (W : Device S) (z : S) : Row Report :=
  point (if W.a z = 0 then some false else if W.b z = 0 then some true else none)

theorem reverse_iff (W : Device S) :
    (∃ K : S → Row Report, Garbles W (reveal (rate W)) K) ↔ Neutral W := by
  constructor
  · rintro ⟨K, h⟩ z
    by_cases ha : W.a z = 0
    · exact Or.inl ha
    by_cases hb : W.b z = 0
    · exact Or.inr (Or.inl hb)
    refine Or.inr (Or.inr (le_antisymm ?_ ?_))
    · apply saturate W.a W.b K (some true) _ (h.paid _) hb
      rw [h.unread]
      exact tv_overlap W
    · apply saturate W.b W.a K (some false) _ (h.unread _) ha
      rw [h.paid]
      simpa only [overlap, min_comm] using tv_overlap W
  · intro hn
    have rows (z : S) :
        (W.a z * classify W z none = overlap W z ∧
         W.a z * classify W z (some true) = W.a z - overlap W z ∧
         W.a z * classify W z (some false) = 0) ∧
        (W.b z * classify W z none = overlap W z ∧
         W.b z * classify W z (some true) = 0 ∧
         W.b z * classify W z (some false) = W.b z - overlap W z) := by
      by_cases ha : W.a z = 0
      · simp [classify, point, ha, overlap, min_eq_left (W.b.nn z)]
      by_cases hb : W.b z = 0
      · simp [classify, point, ha, hb, overlap, min_eq_right (W.a.nn z)]
      have h := ((hn z).resolve_left ha).resolve_left hb
      simp [classify, point, h, hb, overlap]
    have hc : 1 - (rate W).val = ∑ z, overlap W z := by
      change 1 - tv W = _
      rw [tv_overlap, sub_sub_cancel]
    have hu := fun z => (rows z).1
    have hp := fun z => (rows z).2
    refine ⟨classify W, ?_, ?_⟩
    · rintro (_ | (_ | _))
      · exact (sum_congr rfl fun z _ => (hu z).1).trans hc.symm
      · exact (sum_eq_zero fun z _ => (hu z).2.2)
      · rw [sum_congr rfl (fun z _ => (hu z).2.1), sum_sub_distrib, W.a.total]
        exact (tv_overlap W).symm
    · rintro (_ | (_ | _))
      · exact (sum_congr rfl fun z _ => (hp z).1).trans hc.symm
      · rw [sum_congr rfl (fun z _ => (hp z).2.2), sum_sub_distrib, W.b.total]
        exact (tv_overlap W).symm
      · exact (sum_eq_zero fun z _ => (hp z).2.1)

end Split

/-! ## The feedback polytope, unpacked one record at a time -/

/-- Branching and depth can vary arbitrarily. A label selects a device.
The root may be given the book's constant report. -/
inductive Tree (I V : Type) where
  | leaf
  | fork (u : V) (n : ℕ) (P : I → Row (Fin n)) (k : Fin n → Tree I V)

open Tree
variable [Fintype S] [Fintype E]

def Good (p : I → ℝ) (s : ℝ) : Prop := 0 ≤ s ∧ ∀ i, s ≤ p i

/-- Chapter 3 (2), before and after multiplying by the text row. -/
def enter (D : Device S) (p : I → ℝ) (s : ℝ) (z : S) (i : I) : ℝ :=
  D.b z * p i + (D.a z - D.b z) * s

def step {n : ℕ} (D : Device S) (P : I → Row (Fin n))
    (p : I → ℝ) (s : ℝ) (z : S) (v : Fin n) (i : I) : ℝ :=
  enter D p s z i * P i v

/-- Flow W t p s x means that x is achievable unread mass at delivery.
p and s are incoming joint masses, including the probability of the record.
r reserves unread child masses. b records delivered unread masses below them.
Each child checks its own demand inequalities for every input, even at zero. -/
def Flow (W : V → Device S) : Tree I V → (I → ℝ) → ℝ → ℝ → Prop
  | leaf, p, s, x => Good p s ∧ x = s
  | fork u n P k, p, s, x =>
    Good p s ∧ ∃ r b : S → Fin n → ℝ,
      (∀ z, ∑ v, r z v ≤ (W u).a z * s) ∧
      (∀ z v, Flow W (k v) (step (W u) P p s z v) (r z v) (b z v)) ∧
      x = ∑ z, ∑ v, b z v

def feasible (W : V → Device S) (t : Tree I V) (x : ℝ) : Prop :=
  Flow W t (fun _ => 1) 1 x

def Prices (W : V → Device S) (t : Tree I V) : Set ℝ :=
  {c | feasible W t (1 - c)}

lemma Flow.good {W : V → Device S} {t : Tree I V} {p : I → ℝ} {s x : ℝ}
    (h : Flow W t p s x) : Good p s := by
  cases t <;> exact h.1

theorem Flow.bounds {W : V → Device S} {t : Tree I V} {p : I → ℝ} {s x : ℝ}
    (h : Flow W t p s x) : 0 ≤ x ∧ x ≤ s := by
  induction t generalizing p s x with
  | leaf => rw [Flow] at h; exact h.2.symm ▸ And.intro h.1.1 le_rfl
  | fork u n P k ih =>
    rw [Flow] at h
    obtain ⟨_, r, b, supply, sub, rfl⟩ := h
    constructor
    · exact sum_nonneg fun z _ => sum_nonneg fun v _ => (ih v (sub z v)).1
    calc
      _ ≤ ∑ z, (W u).a z * s := sum_le_sum fun z _ =>
        (sum_le_sum fun v _ => (ih v (sub z v)).2).trans (supply z)
      _ = s := by rw [← sum_mul, (W u).a.total, one_mul]

/-! ## A garbling transports the whole feasible set of delivery masses -/

section Mix
variable [Fintype A]

def mix (c f : A → ℝ) : ℝ := ∑ a, c a * f a

def vectors (c : A → ℝ) (p : A → I → ℝ) (i : I) : ℝ := mix c (fun a => p a i)

lemma mix_good {c s : A → ℝ} {p : A → I → ℝ} (hc : ∀ a, 0 ≤ c a)
    (h : ∀ a, Good (p a) (s a)) : Good (vectors c p) (mix c s) :=
  ⟨sum_nonneg fun a _ => mul_nonneg (hc a) (h a).1,
   fun i => sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ((h a).2 i) (hc a)⟩

/-- A prior history a and the current old report e both have to be summed
out. No conditioning or division by the probability of the new record. -/
def extend (c : A → ℝ) (K : E → Row S) (z : S) (ae : A × E) : ℝ :=
  c ae.1 * K ae.2 z

lemma mix_step {D : Device E} {W : Device S} {K : E → Row S} (h : Garbles D W K)
    {n : ℕ} (P : I → Row (Fin n)) (c s : A → ℝ) (p : A → I → ℝ)
    (z : S) (v : Fin n) :
    vectors (extend c K z) (fun ae => step D P (p ae.1) (s ae.1) ae.2 v) =
      step W P (vectors c p) (mix c s) z v := by
  funext i
  unfold vectors mix step enter extend
  rw [Fintype.sum_prod_type, mul_sum, mul_sum, ← sum_add_distrib, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [← h.unread z, ← h.paid z, ← sum_sub_distrib, sum_mul, sum_mul,
      ← sum_add_distrib, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

lemma mix_supply {D : Device E} {W : Device S} {K : E → Row S} (h : Garbles D W K)
    {n : ℕ} {c s : A → ℝ} (hc : ∀ a, 0 ≤ c a) {r : A → E → Fin n → ℝ}
    (hr : ∀ a e, ∑ v, r a e v ≤ D.a e * s a) (z : S) :
    ∑ v, mix (extend c K z) (fun ae => r ae.1 ae.2 v) ≤ W.a z * mix c s := by
  unfold mix extend
  rw [sum_comm, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← h.unread z, sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hr a e) (mul_nonneg (hc a) ((K e).nn z))).trans_eq
    (by ring)

lemma mix_delivery {n : ℕ} (c : A → ℝ) (K : E → Row S) (b : A → E → Fin n → ℝ) :
    mix c (fun a => ∑ e, ∑ v, b a e v) =
      ∑ z, ∑ v, mix (extend c K z) (fun ae => b ae.1 ae.2 v) := by
  unfold mix extend
  simp only [Fintype.sum_prod_type]
  conv_rhs =>
    arg 2; ext z; rw [sum_comm]
  rw [sum_comm (s := (univ : Finset S))]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs =>
    arg 2; ext z; rw [sum_comm]
  rw [mul_sum, sum_comm (s := (univ : Finset S))]
  refine sum_congr rfl fun e _ => ?_
  simp only [← mul_sum]
  rw [← sum_mul, ← mul_sum, (K e).total, mul_one]

end Mix

/-- Strong induction statement. The old histories pooled into a new history
are indexed by A. Their coefficients need not sum to one. -/
theorem pool {D : V → Device E} {W : V → Device S} {K : V → E → Row S}
    (h : ∀ u, Garbles (D u) (W u) (K u)) (t : Tree I V)
    {A : Type} [Fintype A] (c : A → ℝ) (hc : ∀ a, 0 ≤ c a)
    (p : A → I → ℝ) (s x : A → ℝ) (flows : ∀ a, Flow D t (p a) (s a) (x a)) :
    Flow W t (vectors c p) (mix c s) (mix c x) := by
  induction t generalizing A with
  | leaf =>
    exact ⟨mix_good hc (fun a => (flows a).good), congrArg (mix c)
      (funext fun a => (flows a).2)⟩
  | fork u n P k ih =>
    refine ⟨mix_good hc (fun a => (flows a).good), ?_⟩
    choose r b supply next delivery using fun a => (flows a).2
    refine ⟨(fun z v => mix (extend c (K u) z) (fun ae => r ae.1 ae.2 v)),
      (fun z v => mix (extend c (K u) z) (fun ae => b ae.1 ae.2 v)),
      mix_supply (h u) hc supply, ?_, ?_⟩
    · intro z v
      rw [← mix_step (h u)]
      exact ih v (extend c (K u) z)
        (fun ae => mul_nonneg (hc ae.1) ((K u ae.2).nn z)) _ _ _
        (fun ae => next ae.1 ae.2 v)
    · rw [funext delivery]
      exact mix_delivery c (K u) b

theorem garble_flow {D : V → Device E} {W : V → Device S} {K : V → E → Row S}
    (h : ∀ u, Garbles (D u) (W u) (K u))
    {t : Tree I V} {p : I → ℝ} {s x : ℝ} (f : Flow D t p s x) :
    Flow W t p s x := by
  have hv : vectors (fun _ : Unit => (1 : ℝ)) (fun _ => p) = p := by
    funext i; simp [vectors, mix]
  simpa [hv, mix] using pool h t (fun _ : Unit => (1 : ℝ))
    (fun _ => zero_le_one) (fun _ => p) (fun _ => s) (fun _ => x) (fun _ => f)

theorem price_inclusion (W : V → Device S) (t : Tree I V) :
    Prices (fun u => reveal (rate (W u))) t ⊆ Prices W t :=
  fun _ f => garble_flow (fun u => erase_garbles (W u)) f

/-! ## Realizing the constraints by randomized decisions

A move is chosen separately at every (text, record, fresh report).
The unread lottery is input blind. Its none outcome buys the address.
Past and newly paid mass can then use one common input-indexed lottery. -/

structure Move (I : Type) (n : ℕ) where
  lottery : Row (Option (Fin n))
  paid : I → Row (Fin n)

section Moves
variable {n : ℕ}

def skipMass (D : Device S) (s : ℝ) (z : S) (a : Move I n) (v : Fin n) : ℝ :=
  D.a z * s * a.lottery (some v)

def paidMass (D : Device S) (p : I → ℝ) (s : ℝ) (z : S) (a : Move I n) (i : I) : ℝ :=
  D.b z * (p i - s) + D.a z * s * a.lottery none

def emitted (D : Device S) (p : I → ℝ) (s : ℝ) (z : S) (a : Move I n)
    (v : Fin n) (i : I) : ℝ :=
  skipMass D s z a v + paidMass D p s z a i * a.paid i v

lemma move_supply {s : ℝ} (hs : 0 ≤ s) (D : Device S) (z : S) (a : Move I n) :
    ∑ v, skipMass D s z a v ≤ D.a z * s := by
  unfold skipMass
  rw [← mul_sum]
  have h := a.lottery.total
  rw [Fintype.sum_option] at h
  exact mul_le_of_le_one_right (mul_nonneg (D.a.nn z) hs)
    ((le_add_of_nonneg_left (a.lottery.nn none)).trans_eq h)

lemma move_good {p : I → ℝ} {s : ℝ} (g : Good p s)
    (D : Device S) (z : S) (a : Move I n) (v : Fin n) :
    Good (emitted D p s z a v) (skipMass D s z a v) := by
  have h := mul_nonneg (D.a.nn z) g.1
  refine ⟨mul_nonneg h (a.lottery.nn _), fun i => le_add_of_nonneg_right ?_⟩
  exact mul_nonneg
    (add_nonneg (mul_nonneg (D.b.nn z) (sub_nonneg.mpr (g.2 i)))
      (mul_nonneg h (a.lottery.nn none))) ((a.paid i).nn v)

/-- Reserve exactly r for each text child. Allocate the unused supply to
the read outcome and normalize each residual separately, including zeros. -/
theorem realize_move (D : Device S) (P : I → Row (Fin n))
    (p : I → ℝ) (s : ℝ) (z : S) (r : Fin n → ℝ)
    (supply : ∑ v, r v ≤ D.a z * s) (child : ∀ v, Good (step D P p s z v) (r v)) :
    ∃ a : Move I n, (∀ v, skipMass D s z a v = r v) ∧
      ∀ v, emitted D p s z a v = step D P p s z v := by
  let f : Option (Fin n) → ℝ := fun o => match o with
    | none => D.a z * s - ∑ v, r v
    | some v => r v
  have hf : ∀ o, 0 ≤ f o := by
    rintro (_ | v)
    · exact sub_nonneg.mpr supply
    · exact (child v).1
  have ht : ∑ o, f o = D.a z * s := by rw [Fintype.sum_option]; exact sub_add_cancel _ _
  let l := normalize (point none) f hf
  have hl (o) : D.a z * s * l o = f o := normalize_spec _ hf ht o
  let residual (i : I) (v : Fin n) := step D P p s z v i - r v
  have hn (i v) : 0 ≤ residual i v := sub_nonneg.mpr ((child v).2 i)
  let a : Move I n := ⟨l, fun i => normalize (P i) (residual i) (hn i)⟩
  have hm (i : I) : ∑ v, residual i v = paidMass D p s z a i := by
    change ∑ v, (step D P p s z v i - r v) =
      D.b z * (p i - s) + D.a z * s * l none
    rw [sum_sub_distrib, hl]
    unfold step enter
    rw [← mul_sum, (P i).total]
    simp only [f]
    ring
  have free (v) : skipMass D s z a v = r v := hl (some v)
  refine ⟨a, free, fun v => funext fun i => ?_⟩
  have hr : paidMass D p s z a i * a.paid i v = residual i v :=
    normalize_spec (P i) (hn i) (hm i) v
  rw [emitted, free, hr]
  exact add_sub_cancel _ _

end Moves

/-- Count a read only on the none outcome of the unread lottery. -/
def bill (D : Device S) {n : ℕ} (s : ℝ) (a : S → Move I n)
    (b : S → Fin n → ℝ) : ℝ :=
  ∑ z, (D.a z * s * (a z).lottery none + ∑ v, b z v)

/-- Every unread arrival either buys now or survives to one child. -/
lemma bill_balance (D : Device S) {n : ℕ} (s : ℝ) (a : S → Move I n)
    (b : S → Fin n → ℝ) :
    bill D s a (fun z v => skipMass D s z (a z) v - b z v) =
      s - ∑ z, ∑ v, b z v := by
  have h : s = ∑ z, D.a z * s := by rw [← sum_mul, D.a.total, one_mul]
  calc
    _ = ∑ z, (D.a z * s - ∑ v, b z v) := by
      refine sum_congr rfl fun z _ => ?_
      have hl := (a z).lottery.total
      rw [Fintype.sum_option] at hl
      unfold skipMass
      rw [sum_sub_distrib, ← mul_sum, ← add_sub_assoc, ← mul_add, hl, mul_one]
    _ = _ := by rw [sum_sub_distrib, ← h]

/-- Operational version. Recursion passes the actual emitted masses.
The equation with step is the conditional text contract on each record.
The last argument now counts first reads, with no charge at delivery. -/
def Pays (W : V → Device S) : Tree I V → (I → ℝ) → ℝ → ℝ → Prop
  | leaf, _, _, c => c = 0
  | fork u n P k, p, s, c =>
    ∃ a : S → Move I n, ∃ b : S → Fin n → ℝ,
      (∀ z v, emitted (W u) p s z (a z) v = step (W u) P p s z v) ∧
      (∀ z v, Pays W (k v) (emitted (W u) p s z (a z) v)
        (skipMass (W u) s z (a z) v) (b z v)) ∧
      c = bill (W u) s a b

theorem flow_iff_pays (W : V → Device S) (t : Tree I V)
    {p : I → ℝ} {s x : ℝ} (g : Good p s) :
    Flow W t p s x ↔ Pays W t p s (s - x) := by
  induction t generalizing p s x with
  | leaf => simp [Flow, Pays, g, sub_eq_zero, eq_comm]
  | fork u n P k ih =>
    rw [Flow, Pays]
    constructor
    · rintro ⟨_, r, b, supply, sub, rfl⟩
      choose a free send using fun z => realize_move (W u) P p s z (r z)
        (supply z) (fun v => (sub z v).good)
      refine ⟨a, fun z v => skipMass (W u) s z (a z) v - b z v, send, ?_,
        (bill_balance (W u) s a b).symm⟩
      intro z v
      simp only [send, free]
      exact (ih v (sub z v).good).mp (sub z v)
    · rintro ⟨a, b, send, sub, payment⟩
      let r := fun z => skipMass (W u) s z (a z)
      let y := fun z v => r z v - b z v
      refine ⟨g, r, y, fun z => move_supply g.1 (W u) z (a z), ?_, ?_⟩
      · intro z v
        rw [← send]
        apply (ih v (move_good g (W u) z (a z) v)).mpr
        change Pays _ _ _ (r z v) (r z v - (r z v - b z v))
        rw [sub_sub_cancel]
        exact sub z v
      · have h := bill_balance (W u) s a y
        have he : (fun z v => skipMass (W u) s z (a z) v - y z v) = b := by
          funext z v
          exact sub_sub_cancel _ _
        rw [he, ← payment] at h
        exact sub_right_inj.mp h

theorem prices_operational (W : V → Device S) (t : Tree I V) (c : ℝ) :
    c ∈ Prices W t ↔ Pays W t (fun _ => 1) 1 c := by
  change Flow W t (fun _ => 1) 1 (1 - c) ↔ _
  rw [flow_iff_pays W t ⟨zero_le_one, fun _ => le_rfl⟩, sub_sub_cancel]

/-- Direct comparison for the first-read bill, also below a fixed history. -/
theorem garble_pays {D : V → Device E} {W : V → Device S} {K : V → E → Row S}
    (h : ∀ u, Garbles (D u) (W u) (K u)) {t : Tree I V} {p : I → ℝ} {s c : ℝ}
    (g : Good p s) (f : Pays D t p s c) : Pays W t p s c := by
  have e (x : ℝ) : s - (s - x) = x := sub_sub_cancel _ _
  have hd : Flow D t p s (s - c) := (flow_iff_pays D t g).mpr (by rw [e]; exact f)
  simpa only [e] using (flow_iff_pays W t g).mp (garble_flow h hd)

/-! ## Feasible greedy flow for every channel -/

variable [Fintype I] [Nonempty I]

def least (p : I → ℝ) : ℝ := univ.inf' univ_nonempty p

lemma least_le (p : I → ℝ) (i : I) : least p ≤ p i :=
  inf'_le p (mem_univ i)

lemma le_least {p : I → ℝ} {x : ℝ} (h : ∀ i, x ≤ p i) : x ≤ least p :=
  le_inf' _ _ (fun i _ => h i)

lemma least_eq (p : I → ℝ) : ∃ i, least p = p i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty p
  exact ⟨i, hi⟩

@[simp] lemma least_const (x : ℝ) : least (fun _ : I => x) = x :=
  (least_eq (fun _ : I => x)).choose_spec

lemma least_scale {a : ℝ} (ha : 0 ≤ a) (p : I → ℝ) :
    least (fun i => a * p i) = a * least p := by
  obtain ⟨i, hi⟩ := least_eq p
  exact le_antisymm ((least_le _ i).trans_eq (congrArg (a * ·) hi.symm))
    (le_least fun j => mul_le_mul_of_nonneg_left (least_le p j) ha)

lemma step_nn {D : Device S} {n : ℕ} {P : I → Row (Fin n)} {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (z : S) (v : Fin n) (i : I) :
    0 ≤ step D P p (least p) z v i := by
  apply mul_nonneg _ ((P i).nn v)
  have h : 0 ≤ D.b z * (p i - least p) + D.a z * least p :=
    add_nonneg (mul_nonneg (D.b.nn z) (sub_nonneg.mpr (least_le p i)))
      (mul_nonneg (D.a.nn z) (le_least hp))
  unfold enter
  linarith only [h]

/-- Charge all children to one input minimizing the entering mass. -/
lemma greedy_supply (D : Device S) {n : ℕ} (P : I → Row (Fin n))
    (p : I → ℝ) (z : S) :
    ∑ v, least (step D P p (least p) z v) ≤ D.a z * least p := by
  obtain ⟨i, hi⟩ := least_eq p
  calc
    _ ≤ ∑ v, step D P p (least p) z v i := sum_le_sum fun v _ => least_le _ i
    _ = _ := by
      unfold step enter
      rw [← mul_sum, (P i).total, ← hi]
      ring

def greedy (W : V → Device S) : Tree I V → (I → ℝ) → ℝ
  | leaf, p => least p
  | fork u _ P k, p =>
    ∑ z, ∑ v, greedy W (k v) (step (W u) P p (least p) z v)

theorem greedy_flow (W : V → Device S) (t : Tree I V)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    Flow W t p (least p) (greedy W t p) := by
  induction t generalizing p with
  | leaf => exact ⟨⟨le_least hp, least_le p⟩, rfl⟩
  | fork u n P k ih =>
    refine ⟨⟨le_least hp, least_le p⟩, (fun z v => least (step (W u) P p (least p) z v)),
      (fun z v => greedy W (k v) (step (W u) P p (least p) z v)),
      greedy_supply _ _ _, ?_, rfl⟩
    exact fun z v => ih v (step_nn hp z v)

theorem greedy_feasible (W : V → Device S) (t : Tree I V) :
    feasible W t (greedy W t (fun _ => 1)) := by
  simpa [feasible] using greedy_flow W t (p := fun _ => 1) (fun _ => zero_le_one)

/-- If the report rules out unread runs, no positive delivery below that
report can be charged to unread supply, even if the total masses are large. -/
lemma zero_report {n : ℕ} {r b : Fin n → ℝ} (hr : ∑ v, r v ≤ 0)
    (hb : ∀ v, 0 ≤ b v ∧ b v ≤ r v) : ∑ v, b v = 0 :=
  le_antisymm ((sum_le_sum fun v _ => (hb v).2).trans hr)
    (sum_nonneg fun v _ => (hb v).1)

/-- The argument works for any row pair with no intermediate adverse signal. -/
def Favorable (W : V → Device S) : Prop :=
  ∀ u z, (W u).a z = 0 ∨ (W u).b z ≤ (W u).a z

lemma reveal_favorable (d : V → Rate) : Favorable (fun u => reveal (d u)) := by
  rintro u (_ | (_ | _))
  · exact Or.inr le_rfl
  · exact Or.inl rfl
  · exact Or.inr (d u).property.1

/-- Pointwise order is required only at the current record. It need not
survive a disclosure of a past read. -/
theorem greedy_dominates {W : V → Device S} (hw : Favorable W)
    {t : Tree I V} {p q : I → ℝ} {s x : ℝ}
    (h : Flow W t p s x) (hpq : ∀ i, p i ≤ q i) : x ≤ greedy W t q := by
  induction t generalizing p q s x with
  | leaf =>
    rw [greedy, h.2]
    exact le_least fun i => (h.good.2 i).trans (hpq i)
  | fork u n P k ih =>
    rw [Flow] at h
    obtain ⟨good, r, b, supply, sub, rfl⟩ := h
    have hs : s ≤ least q := le_least fun i => (good.2 i).trans (hpq i)
    rw [greedy]
    refine sum_le_sum fun z _ => ?_
    rcases hw u z with hz | hz
    · have hz' : ∑ v, r z v ≤ 0 := by simpa [hz] using supply z
      rw [zero_report hz' (fun v => (sub z v).bounds)]
      have hq : ∀ i, 0 ≤ q i := fun i => (good.1.trans (good.2 i)).trans (hpq i)
      exact sum_nonneg fun v _ => (greedy_flow W (k v) (step_nn hq z v)).bounds.1
    · refine sum_le_sum fun v _ => ih v (sub z v) (fun i => ?_)
      exact mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left (hpq i) ((W u).b.nn z))
        (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hz))) ((P i).nn v)

def survival (d : V → Rate) (t : Tree I V) :=
  greedy (fun u => reveal (d u)) t (fun _ => 1)

theorem erasure_minimum (d : V → Rate) (t : Tree I V) :
    IsLeast (Prices (fun u => reveal (d u)) t) (1 - survival d t) := by
  constructor
  · change feasible _ _ (1 - (1 - survival d t))
    rw [sub_sub_cancel]
    exact greedy_feasible _ _
  · intro c hc
    have h : 1 - c ≤ survival d t :=
      greedy_dominates (reveal_favorable d)
        (show Flow _ t (fun _ => 1) 1 (1 - c) from hc) (fun _ => le_rfl)
    linarith only [h]

/-! ## Attainment for an arbitrary finite device

Witnesses at one level fit in a compact box whenever incoming supply is at
most one. The unrestricted Flow predicate remains homogeneous. -/

section Closed
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma closed_all {J : Type} {F : X → J → Prop}
    (h : ∀ j, IsClosed {x | F x j}) : IsClosed {x | ∀ j, F x j} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

private lemma closed_both {F G : X → Prop}
    (h : IsClosed {x | F x}) (g : IsClosed {x | G x}) :
    IsClosed {x | F x ∧ G x} := h.inter g

private lemma closed_witness [CompactSpace X] [T2Space X] [CompactSpace Y]
    {F : X → Y → Prop} (h : IsClosed {w : X × Y | F w.1 w.2}) :
    IsClosed {x | ∃ y, F x y} := by
  have he : {x | ∃ y, F x y} = Prod.fst '' {w : X × Y | F w.1 w.2} := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨(x,y), hy, rfl⟩, fun ⟨w, hw, he⟩ => he ▸ ⟨w.2, hw⟩⟩
  rw [he]
  exact (h.isCompact.image continuous_fst).isClosed

private abbrev Box (S : Type) (n : ℕ) := S → Fin n → Rate × Rate

private lemma box_iff {W : V → Device S} {u : V} {n : ℕ}
    {P : I → Row (Fin n)} {k : Fin n → Tree I V} {p : I → ℝ} {s x : ℝ} (hs : s ≤ 1) :
    Flow W (fork u n P k) p s x ↔
    Good p s ∧ ∃ a : Box S n,
      (∀ z, ∑ v, (a z v).1.val ≤ (W u).a z * s) ∧
      (∀ z v, Flow W (k v) (step (W u) P p s z v) (a z v).1.val (a z v).2.val) ∧
      x = ∑ z, ∑ v, (a z v).2.val := by
  rw [Flow]
  refine and_congr_right fun good => ⟨?_, ?_⟩
  · rintro ⟨r, b, supply, sub, delivery⟩
    have hr (z : S) (v : Fin n) : r z v ≤ 1 := by
      have ha := (W u).a.le_one z
      calc
        _ ≤ ∑ w, r z w := single_le_sum (f := r z)
          (fun w _ => (sub z w).good.1) (mem_univ v)
        _ ≤ (W u).a z * s := supply z
        _ ≤ s := mul_le_of_le_one_left good.1 ha
        _ ≤ 1 := hs
    exact ⟨fun z v => (⟨r z v, (sub z v).good.1, hr z v⟩,
      ⟨b z v, (sub z v).bounds.1, (sub z v).bounds.2.trans (hr z v)⟩),
      supply, sub, delivery⟩
  · rintro ⟨a, supply, sub, delivery⟩
    exact ⟨fun z v => (a z v).1.val, fun z v => (a z v).2.val, supply, sub, delivery⟩

private lemma box_cont {n : ℕ} (z : S) (v : Fin n) :
    Continuous (fun w : X × Box S n => w.2 z v) :=
  (continuous_apply v).comp ((continuous_apply z).comp continuous_snd)

/-- Closedness with continuously varying incoming and delivered masses.
All history variables eliminated at a fork live in its own compact box. -/
theorem flow_closed (W : V → Device S) (t : Tree I V)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (p : X → I → ℝ) (s x : X → ℝ)
    (hp : ∀ i, Continuous fun a => p a i) (hs : Continuous s) (hx : Continuous x)
    (cap : ∀ a, s a ≤ 1) : IsClosed {a | Flow W t (p a) (s a) (x a)} := by
  induction t generalizing X with
  | leaf =>
    simp only [Flow, Good]
    exact closed_both (closed_both (isClosed_le continuous_const hs)
      (closed_all fun i => isClosed_le hs (hp i))) (isClosed_eq hx hs)
  | fork u n P k ih =>
    simp only [box_iff (cap _), Good]
    apply closed_both
    · exact closed_both (isClosed_le continuous_const hs)
        (closed_all fun i => isClosed_le hs (hp i))
    apply closed_witness
    have cr (z : S) (v : Fin n) :
        Continuous (fun w : X × Box S n => (w.2 z v).1.val) :=
      continuous_subtype_val.comp (box_cont z v).fst
    have cb (z : S) (v : Fin n) :
        Continuous (fun w : X × Box S n => (w.2 z v).2.val) :=
      continuous_subtype_val.comp (box_cont z v).snd
    refine closed_both (closed_all fun z => isClosed_le
      (continuous_finset_sum _ fun v _ => cr z v)
      (continuous_const.mul (hs.comp continuous_fst))) (closed_both ?_ ?_)
    · refine closed_all fun z => closed_all fun v => ih v _ _ _ ?_ (cr z v) (cb z v)
        (fun w => (w.2 z v).1.property.2)
      intro i
      exact ((continuous_const.mul ((hp i).comp continuous_fst)).add
        (continuous_const.mul (hs.comp continuous_fst))).mul continuous_const
    · exact isClosed_eq (hx.comp continuous_fst)
        (continuous_finset_sum _ fun z _ => continuous_finset_sum _ fun v _ => cb z v)

end Closed

theorem price_attained (W : V → Device S) (t : Tree I V) :
    ∃ c, IsLeast (Prices W t) c := by
  let F : Set Rate := {x | feasible W t x.val}
  have compact : IsCompact F :=
    (flow_closed W t (fun _ : Rate => fun _ => 1) (fun _ => 1) Subtype.val
      (fun _ => continuous_const) continuous_const continuous_subtype_val
      (fun _ => le_rfl)).isCompact
  have nonempty : F.Nonempty := by
    have g := greedy_feasible W t
    exact ⟨⟨_, Flow.bounds g⟩, g⟩
  obtain ⟨a, ha, best⟩ := compact.exists_isMaxOn nonempty continuous_subtype_val.continuousOn
  refine ⟨1 - a.val, ?_, ?_⟩
  · change feasible _ _ (1 - (1 - a.val))
    rw [sub_sub_cancel]
    exact ha
  · intro c hc
    have f : feasible W t (1 - c) := hc
    have h : 1 - c ≤ a.val := best (show (⟨1 - c, Flow.bounds f⟩ : Rate) ∈ F from f)
    linarith only [h]

/-- Both optima are attained. The comparison holds at finite cost and
requires no limiting perturbation of the prescribed input rows. -/
theorem fixed_comparison (W : V → Device S) (t : Tree I V) :
    ∃ c, IsLeast (Prices W t) c ∧
      IsLeast (Prices (fun u => reveal (rate (W u))) t)
        (1 - survival (fun u => rate (W u)) t) ∧
      c ≤ 1 - survival (fun u => rate (W u)) t := by
  obtain ⟨c, hc⟩ := price_attained W t
  have he := erasure_minimum (fun u => rate (W u)) t
  exact ⟨c, hc, he, hc.2 (price_inclusion W t he.1)⟩

/-! ## The two surviving reports -/

def run (d : V → Rate) (t : Tree I V) (p : I → ℝ) : ℝ :=
  greedy (fun u => reveal (d u)) t p

/-- What remains after factoring out the probability of a report. -/
def follow {n : ℕ} (q : I → ℝ) (P : I → Row (Fin n)) (v : Fin n) (i : I) :=
  q i * P i v

def edge {n : ℕ} (P : I → Row (Fin n)) (v : Fin n) (i : I) := P i v

lemma greedy_scale (W : V → Device S) (t : Tree I V) (q : I → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    greedy W t (fun i => a * q i) = a * greedy W t q := by
  induction t generalizing q with
  | leaf => exact least_scale ha q
  | fork u n P k ih =>
    rw [greedy, greedy, least_scale ha, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← ih v]
    congr 1
    funext i
    unfold step enter
    ring

/-- Only a blank continues the old vector. Unread disclosure resets it
to its minimum. A paid disclosure contributes zero by the supply bound. -/
theorem run_fork (d : V → Rate) (u : V) {n : ℕ} (P : I → Row (Fin n))
    (k : Fin n → Tree I V) {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) :
    run d (fork u n P k) q =
      (1 - (d u).val) * (∑ v, run d (k v) (follow q P v)) +
      (d u).val * (least q * ∑ v, run d (k v) (edge P v)) := by
  let W := fun u => reveal (d u)
  let m := step (W u) P q (least q)
  have dead : ∑ v, greedy W (k v) (m (some false) v) = 0 := by
    have h : ∑ v, least (m (some false) v) ≤ 0 := by
      simpa only [W, reveal, zero_mul, m] using greedy_supply (W u) P q (some false)
    exact zero_report h fun v => (greedy_flow W (k v) (step_nn hq (some false) v)).bounds
  change greedy W (fork u n P k) q = _
  rw [greedy, Fintype.sum_option, Fintype.sum_bool, dead, add_zero]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold run
    rw [← greedy_scale _ _ _ (sub_nonneg.mpr (d u).property.2)]
    change greedy W _ _ = greedy W _ _
    congr 1
    funext i
    simp only [W, reveal, step, enter, follow]
    ring
  · rw [← mul_assoc, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    unfold run
    rw [← greedy_scale _ _ _ (mul_nonneg (d u).property.1 (le_least hq))]
    change greedy W _ _ = greedy W _ _
    congr 1
    funext i
    simp only [W, reveal, step, enter, edge]
    ring

/-! ## One independent Bernoulli trial per fork occurrence

The mask stores outcomes even in subtrees not visited. Identical labels
at two vertices share a rate only. They have distinct coordinates. -/

def Mask : Tree I V → Type
  | leaf => Unit
  | fork _ n _ k => Bool × ((v : Fin n) → Mask (k v))

instance maskFinite : (t : Tree I V) → Fintype (Mask t)
  | leaf => inferInstanceAs (Fintype Unit)
  | fork _ n _ k => by
    letI : ∀ v, Fintype (Mask (k v)) := fun v => maskFinite (k v)
    exact inferInstanceAs (Fintype (Bool × ((v : Fin n) → Mask (k v))))

def coin (d : Rate) (b : Bool) := if b then d.val else 1 - d.val

def weight (d : V → Rate) : (t : Tree I V) → Mask t → ℝ
  | leaf, _ => 1
  | fork u _ _ k, (b, m) => coin (d u) b * ∏ v, weight d (k v) (m v)

lemma weight_nn (d : V → Rate) (t : Tree I V) (m : Mask t) : 0 ≤ weight d t m := by
  induction t with
  | leaf => exact zero_le_one
  | fork u n P k ih =>
    obtain ⟨b, m⟩ := m
    have hb : 0 ≤ coin (d u) b := by
      cases b
      · exact sub_nonneg.mpr (d u).property.2
      · exact (d u).property.1
    exact mul_nonneg hb (prod_nonneg fun v _ => ih v (m v))

lemma mask_sum {n : ℕ} {u : V} {P : I → Row (Fin n)} {k : Fin n → Tree I V}
    (F : Mask (fork u n P k) → ℝ) :
    ∑ m, F m = ∑ b : Bool, ∑ m : (v : Fin n) → Mask (k v), F (b, m) :=
  Fintype.sum_prod_type

lemma weight_total (d : V → Rate) (t : Tree I V) : ∑ m, weight d t m = 1 := by
  induction t with
  | leaf =>
    change ∑ _ : Unit, (1 : ℝ) = 1
    simp
  | fork u n P k ih =>
    rw [mask_sum]
    simp only [weight, ← mul_sum, ← Fintype.prod_sum (fun v => weight d (k v)), ih,
      prod_const_one, mul_one, Fintype.sum_bool, coin]
    simp

/-- Integrate all siblings out of a dependent product, retaining coordinate j.
The other factors may have zeros. -/
lemma marginal {J : Type} [Fintype J] [DecidableEq J]
    {B : J → Type} [∀ i, Fintype (B i)]
    (w : ∀ i, B i → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (j : J) (F : B j → ℝ) :
    ∑ m : (i : J) → B i, (∏ i, w i (m i)) * F (m j) = ∑ a, w j a * F a := by
  let h := Function.update w j (fun a => w j a * F a)
  have he (m : (i : J) → B i) :
      (∏ i, w i (m i)) * F (m j) = ∏ i, h i (m i) := by
    rw [← mul_prod_erase _ (fun i => w i (m i)) (mem_univ j),
        ← mul_prod_erase _ (fun i => h i (m i)) (mem_univ j)]
    have hrest : ∏ i ∈ univ.erase j, h i (m i) = ∏ i ∈ univ.erase j, w i (m i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [show h i = w i from Function.update_noteq (mem_erase.mp hi).1 _ _]
    rw [hrest, show h j = _ from Function.update_same _ _ _]
    ring
  simp only [he, ← Fintype.prod_sum h]
  rw [prod_eq_single j]
  · simp [h]
  · intro i _ hi
    rw [show h i = w i from Function.update_noteq hi _ _]
    exact hw i
  · simp

lemma mean_children {J : Type} [Fintype J] [DecidableEq J]
    {B : J → Type} [∀ i, Fintype (B i)]
    (w : ∀ i, B i → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (F : ∀ i, B i → ℝ) (a b : ℝ) :
    ∑ m : (i : J) → B i, (a * ∏ i, w i (m i)) * (b * ∑ i, F i (m i)) =
      a * (b * ∑ i, ∑ c, w i c * F i c) := by
  have he (m : (i : J) → B i) :
      (a * ∏ i, w i (m i)) * (b * ∑ i, F i (m i)) =
        a * (b * ∑ i, (∏ l, w l (m l)) * F i (m i)) := by
    rw [← mul_sum]
    ring
  simp only [he]
  rw [← mul_sum, ← mul_sum, sum_comm]
  simp only [marginal w hw]

/-- Recolor by actual coin outcomes. A false label gives a deterministic
blank, a true label a perfect report of the flag. -/
def mark : (t : Tree I V) → Mask t → Tree I Bool
  | leaf, _ => leaf
  | fork _ n P k, (b, m) => fork b n P (fun v => mark (k v) (m v))

def sure : Bool → Rate
  | false => ⟨0, le_rfl, zero_le_one⟩
  | true => ⟨1, zero_le_one, le_rfl⟩

def value (t : Tree I V) (m : Mask t) := run sure (mark t m)

theorem mask_minimum (t : Tree I V) (m : Mask t) :
    IsLeast (Prices (fun b => reveal (sure b)) (mark t m))
      (1 - value t m (fun _ => 1)) := erasure_minimum sure (mark t m)

lemma value_fork {u : V} {n : ℕ} {P : I → Row (Fin n)} {k : Fin n → Tree I V}
    (b : Bool) (m : (v : Fin n) → Mask (k v)) {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) :
    value (fork u n P k) (b, m) q =
      if b then least q * ∑ v, value (k v) (m v) (edge P v)
      else ∑ v, value (k v) (m v) (follow q P v) := by
  unfold value
  rw [mark, run_fork _ _ _ _ hq]
  cases b <;> simp [sure]

lemma follow_nn {q : I → ℝ} (hq : ∀ i, 0 ≤ q i)
    {n : ℕ} (P : I → Row (Fin n)) (v : Fin n) (i : I) :
    0 ≤ follow q P v i := mul_nonneg (hq i) ((P i).nn v)

/-- No coin is observed in advance by the optimizing flow on the left.
The right side sums over entire trees of independent coin outcomes. -/
theorem mean_perfect (d : V → Rate) (t : Tree I V)
    {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) :
    run d t q = ∑ m, weight d t m * value t m q := by
  induction t generalizing q with
  | leaf =>
    change least q = ∑ _ : Unit, (1 : ℝ) * least q
    simp
  | fork u n P k ih =>
    rw [run_fork _ _ _ _ hq, mask_sum, Fintype.sum_bool, add_comm]
    have h0 (v : Fin n) := ih v (follow_nn hq P v)
    have h1 (v : Fin n) := ih v (q := edge P v) (fun i => (P i).nn v)
    simp only [value_fork _ _ hq, weight, coin, Bool.false_eq_true, if_false, if_true, h0, h1]
    have hw := fun v => weight_total d (k v)
    congr 1
    · exact (mean_children (fun v => weight d (k v)) hw
        (fun v m => value (k v) m (edge P v)) (d u).val (least q)).symm
    · simpa only [one_mul] using (mean_children (fun v => weight d (k v)) hw
        (fun v m => value (k v) m (follow q P v)) (1 - (d u).val) 1).symm

/-! ## Checkpoint products, directly from edge rows -/

abbrev Block (I : Type) := List (I → ℝ)
abbrev Route (I : Type) := List (Bool × (I → ℝ))

/-- Each outgoing edge carries its vector of transition probabilities and
the keep bit of its source. This sum counts leaf occurrences, including
distinct leaves whose vectors happen to be equal. -/
def overLeaves : Tree I Bool → (Route I → ℝ) → ℝ
  | leaf, F => F []
  | fork b _ P k, F => ∑ v, overLeaves (k v) (fun r => F ((b, edge P v) :: r))

lemma overLeaves_mul (t : Tree I Bool) (a : ℝ) (F : Route I → ℝ) :
    overLeaves t (fun r => a * F r) = a * overLeaves t F := by
  induction t generalizing F with
  | leaf => rfl
  | fork b n P k ih =>
    rw [overLeaves, overLeaves, mul_sum]
    exact sum_congr rfl fun v _ => ih v (fun r => F ((b, edge P v) :: r))

/-- Close the current block before leaving a retained vertex. At a leaf
the unfinished block closes unconditionally. An empty block costs factor 1. -/
def blocks (openBlock : Block I) : Route I → List (Block I)
  | [] => [openBlock]
  | (b, p) :: r =>
      if b then openBlock :: blocks [p] r else blocks (openBlock ++ [p]) r

def joint (l : Block I) (i : I) : ℝ := (l.map (fun p => p i)).prod

def payout (l : Block I) (r : Route I) : ℝ :=
  ((blocks l r).map (fun block => least (joint block))).prod

def checkpointProduct (t : Tree I Bool) : ℝ := overLeaves t (payout [])

lemma joint_one (p : I → ℝ) : joint [p] = p := by
  funext i
  simp [joint]

lemma joint_append (l : Block I) {n : ℕ} (P : I → Row (Fin n)) (v : Fin n) :
    joint (l ++ [edge P v]) = follow (joint l) P v := by
  funext i
  simp [joint, follow, edge]

/-- Within a block the same input is used throughout the product. The
minimum over inputs is taken only at the end of that block. -/
theorem perfect_product (t : Tree I Bool) (l : Block I)
    (hl : ∀ i, 0 ≤ joint l i) :
    run sure t (joint l) = overLeaves t (payout l) := by
  induction t generalizing l with
  | leaf => simp [run, greedy, overLeaves, payout, blocks]
  | fork b n P k ih =>
    rw [run_fork _ _ _ _ hl, overLeaves]
    cases b with
    | false =>
      simp only [sure, sub_zero, one_mul, zero_mul, add_zero]
      refine sum_congr rfl fun v _ => ?_
      rw [← joint_append]
      exact ih v _ (by rw [joint_append]; exact follow_nn hl P v)
    | true =>
      simp only [sure, sub_self, zero_mul, zero_add, one_mul]
      rw [mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have h := ih v [edge P v] (by rw [joint_one]; exact fun i => (P i).nn v)
      rw [joint_one] at h
      rw [h, ← overLeaves_mul]
      simp [payout, blocks]

theorem value_product (t : Tree I V) (m : Mask t) :
    value t m (fun _ => 1) = checkpointProduct (mark t m) := by
  have h : joint (I := I) [] = (fun _ => 1) := by funext _; simp [joint]
  rw [← h]
  exact perfect_product (mark t m) [] (by rw [h]; exact fun _ => zero_le_one)

/-- Chapter 2 (3) on the tree with exactly the marked checkpoints. -/
theorem checkpoint_minimum (t : Tree I V) (m : Mask t) :
    IsLeast (Prices (fun b => reveal (sure b)) (mark t m))
      (1 - checkpointProduct (mark t m)) := by
  rw [← value_product]
  exact mask_minimum t m

def average (d : V → Rate) (t : Tree I V) : ℝ :=
  ∑ m, weight d t m * checkpointProduct (mark t m)

theorem random_checkpoints (d : V → Rate) (t : Tree I V) :
    survival d t = average d t := by
  unfold survival average
  simpa only [value_product, run] using mean_perfect d t (q := fun _ => 1)
    (fun _ => zero_le_one)

/-- Fixed, Lemma 1. All three quantities refer to the same tree and the
same family of input-specific transition rows. -/
theorem fixed_lemma_one (W : V → Device S) (t : Tree I V) :
    let d := fun u => rate (W u)
    ∃ c, IsLeast (Prices W t) c ∧
      IsLeast (Prices (fun u => reveal (d u)) t) (1 - average d t) ∧
      c ≤ 1 - average d t := by
  dsimp only
  rw [← random_checkpoints]
  exact fixed_comparison W t

-- Kernel dependency audit of the comparison, its semantics and the product law.
#print axioms tv_reveal
#print axioms erase_garbles
#print axioms reverse_iff
#print axioms pool
#print axioms garble_flow
#print axioms price_inclusion
#print axioms prices_operational
#print axioms garble_pays
#print axioms greedy_flow
#print axioms greedy_dominates
#print axioms erasure_minimum
#print axioms price_attained
#print axioms fixed_comparison
#print axioms run_fork
#print axioms weight_nn
#print axioms weight_total
#print axioms mean_perfect
#print axioms perfect_product
#print axioms checkpoint_minimum
#print axioms random_checkpoints
#print axioms fixed_lemma_one

end Erasure
end
