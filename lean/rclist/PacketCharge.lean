import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The control-packet inequality

The tree is allowed to repeat probes. Sets record *distinct* queried coordinates.
A Boolean leaf marks membership in an arbitrary event on the completed path.
The randomized theorem integrates over a shared private tape.
-/

noncomputable section
open Finset
open scoped Classical

namespace PacketCharge

/-! Uniform finite expectations. -/

def bit (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma bit_yes {P : Prop} (h : P) : bit P = 1 := if_pos h
@[simp] lemma bit_no {P : Prop} (h : ¬P) : bit P = 0 := if_neg h

lemma bit_nn (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> simp
lemma bit_le (P : Prop) : bit P ≤ 1 := by unfold bit; split <;> simp

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_yes hp, bit_yes (h hp)]
  · rw [bit_no hp]; exact bit_nn _

def avg {A : Type} [Fintype A] (f : A → ℝ) := (∑ x, f x) / Fintype.card A

section Expectations
variable {A B : Type} [Fintype A] [Fintype B]

lemma size_pos (A : Type) [Fintype A] [Nonempty A] : (0 : ℝ) < Fintype.card A := by
  exact_mod_cast (Fintype.card_pos (α := A))

lemma avg_mono {f g : A → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

@[simp] lemma avg_const [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (size_pos A).ne'

lemma avg_scale (c : ℝ) (f : A → ℝ) :
    avg (fun x => c * f x) = c * avg f := by
  rw [avg, avg, ← mul_sum, mul_div_assoc]

lemma avg_add (f g : A → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, avg, avg, sum_add_distrib, add_div]

lemma avg_sub (f g : A → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg, avg, avg, sum_sub_distrib, sub_div]

lemma avg_sum (s : Finset B) (f : A → B → ℝ) :
    avg (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, avg (fun x => f x y) := by
  simp only [avg]; rw [sum_comm, sum_div]

lemma avg_comm (f : A → B → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg (fun x => f x y)) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

lemma avg_prod (f : A × B → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_mul_eq_div_div, div_right_comm]

lemma avg_abs (f : A → ℝ) : |avg f| ≤ avg (fun x => |f x|) := by
  rw [avg, avg, abs_div, abs_of_nonneg (show (0:ℝ) ≤ Fintype.card A from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

lemma avg_eq (a : A) : avg (fun x => bit (x = a)) = 1 / Fintype.card A := by
  simp [avg, bit]

/-- Replace one coordinate of a uniform function by a fresh uniform letter.
The exchange with the discarded letter is a bijection, even for adaptive observables. -/
lemma resample [DecidableEq A] [Nonempty B] (a : A) (f : (A → B) → ℝ) :
    avg (fun z => avg (fun x => f (Function.update z a x))) = avg f := by
  let swap : (A → B) × B → (A → B) × B :=
    fun p => (Function.update p.1 a p.2, p.1 a)
  have hinv : Function.Involutive swap := by
    rintro ⟨z,x⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  let g : (A → B) × B → ℝ := fun p => f p.1
  have h : avg (fun p => g (swap p)) = avg g := by
    unfold avg
    congr 1
    exact Equiv.sum_comp (Function.Involutive.toPerm swap hinv) g
  rw [avg_prod, avg_prod g] at h
  simpa only [swap, g, avg_const] using h

lemma avg_eval [DecidableEq A] [Nonempty B] (a : A) (b : B) :
    avg (fun z : A → B => bit (z a = b)) = 1 / Fintype.card B := by
  rw [← resample a]
  simp only [Function.update_same, avg_eq, avg_const]

end Expectations

/-! Runs and prefix truncation. -/

inductive Tree (Q : Type) where
  | leaf (event : Bool)
  | ask (q : Q) (next : Bool → Tree Q)

namespace Tree
variable {Q : Type} [DecidableEq Q]

def run (x : Q → Bool) : Tree Q → Finset Q → Finset Q × Bool
  | leaf a, s => (s, a)
  | ask q k, s => run x (k (x q)) (insert q s)

/-- Test the cap *before* taking another probe. -/
def cut (low : Finset Q → Prop) (x : Q → Bool) : Tree Q → Finset Q → Finset Q
  | leaf _, s => s
  | ask q k, s => if low s then cut low x (k (x q)) (insert q s) else s

variable (low : Finset Q → Prop) (x y : Q → Bool) (t : Tree Q) (s : Finset Q)

lemma run_extends : s ⊆ (run x t s).1 := by
  induction t generalizing s with
  | leaf => exact Subset.rfl
  | ask q k ih => exact (subset_insert q s).trans (ih (x q) _)

lemma cut_extends : s ⊆ cut low x t s := by
  induction t generalizing s with
  | leaf => exact Subset.rfl
  | ask q k ih =>
    rw [cut]; split
    · exact (subset_insert q s).trans (ih (x q) _)
    · exact Subset.rfl

lemma run_agree (h : ∀ q ∈ (run x t s).1, x q = y q) :
    run x t s = run y t s := by
  induction t generalizing s with
  | leaf => rfl
  | ask q k ih =>
    rw [run] at h
    have he := h q (run_extends x (k (x q)) _ (mem_insert_self q s))
    rw [run, run, ← he]
    exact ih _ _ h

/-- The stopping rule may use observed zero locations. Two cuts can be
compared if their stopping tests agree on every common observation. -/
lemma cut_agree (other : Finset Q → Prop)
    (locality : ∀ p, (∀ q ∈ p, x q = y q) → (low p ↔ other p))
    (h : ∀ q ∈ cut low x t s, q ∈ cut other y t s → x q = y q) :
    cut low x t s = cut other y t s := by
  induction t generalizing s with
  | leaf => rfl
  | ask q k ih =>
    have eq := locality s fun a ha =>
      h a (cut_extends low x _ _ ha) (cut_extends other y _ _ ha)
    by_cases l : low s
    · rw [cut, if_pos l, cut, if_pos (eq.mp l)] at h
      have he := h q (cut_extends low x (k (x q)) _ (mem_insert_self q s))
        (cut_extends other y (k (y q)) _ (mem_insert_self q s))
      rw [← he] at h
      rw [cut, if_pos l, cut, if_pos (eq.mp l), ← he]
      exact ih _ _ h
    · simp only [cut, if_neg l, if_neg (mt eq.mpr l)]

lemma cut_complete (h : low (cut low x t s)) :
    (run x t s).1 = cut low x t s := by
  induction t generalizing s with
  | leaf => rfl
  | ask q k ih =>
    rw [cut] at h ⊢
    split at h
    · rename_i l
      rw [if_pos l, run]
      exact ih _ _ h
    · contradiction

/-- A witness prefix for a *particular* counted coordinate. Agreement on
this prefix suffices to issue the query. Its answer can already differ. -/
lemma before {a : Q} (ha : a ∈ cut low x t s) (hs : a ∉ s) :
    ∃ p, s ⊆ p ∧ low p ∧ ∀ y : Q → Bool, (∀ q ∈ p, x q = y q) → a ∈ (run y t s).1 := by
  induction t generalizing s with
  | leaf => exact False.elim (hs ha)
  | ask q k ih =>
    rw [cut] at ha
    split at ha
    · rename_i l
      by_cases eq : a = q
      · subst a
        exact ⟨s, Subset.rfl, l, fun y _ => run_extends y (k (y q)) _ (mem_insert_self q s)⟩
      · obtain ⟨p,sub,hp,h⟩ := ih (x q) _ ha (by simp [eq, hs])
        exact ⟨p,(subset_insert q s).trans sub,hp,fun y hy => by
          rw [run]
          have hq : x q = y q := by
            exact hy q (sub (mem_insert_self q s))
          rw [← hq]
          exact h y hy⟩
    · exact False.elim (hs ha)

end Tree

/-! A uniform hidden draw can change the control answers only at bad probes.
We need marginal bounds, with no independence between bad probes. -/

section Prefix
open Tree
variable {Q Ω : Type} [DecidableEq Q] [Fintype Ω] [Nonempty Ω]

def mass (w : Q → ℝ) (s : Finset Q) := ∑ q ∈ s, w q

def meets (bad : Ω → Q → Prop) (s : Finset Q) (u : Ω) := ∃ q ∈ s, bad u q

def low (r : Q → ℝ) (s : Finset Q) := mass r s < 1/2

variable (x : Q → Bool) (y : Ω → Q → Bool) (bad : Ω → Q → Prop)
  (r : Q → ℝ) (t : Tree Q)
  (same : ∀ u q, ¬bad u q → x q = y u q)
  (rate : ∀ q, avg (fun u => bit (bad u q)) ≤ r q)

lemma union_bound (s : Finset Q) :
    avg (fun u => bit (meets bad s u)) ≤ mass r s := by
  calc
    _ ≤ avg (fun u => ∑ q ∈ s, bit (bad u q)) := by
      refine avg_mono fun u => ?_
      by_cases h : meets bad s u
      · rw [bit_yes h]
        obtain ⟨q,hq,hb⟩ := h
        exact (bit_yes hb).ge.trans (single_le_sum (f := fun a => bit (bad u a))
          (fun _ _ => bit_nn _) hq)
      · rw [bit_no h]
        exact sum_nonneg fun _ _ => bit_nn _
    _ ≤ _ := by
      rw [avg_sum]
      exact sum_le_sum fun q _ => rate q

theorem capped_hit :
    avg (fun u => bit (meets bad (run (y u) t ∅).1 u)) ≤
      2 * mass r (cut (low r) x t ∅) := by
  let s := cut (low r) x t ∅
  by_cases h : low r s
  · have hrun : (run x t ∅).1 = s := cut_complete _ _ _ _ h
    have hu := union_bound bad r rate s
    have hn : 0 ≤ mass r s := by
      have h0 := avg_mono (fun u => bit_nn (meets bad s u))
      rw [avg_const] at h0
      exact h0.trans hu
    refine le_trans ?_ (hu.trans (show mass r s ≤ 2 * mass r s by linarith))
    refine avg_mono fun u => bit_mono fun hit => ?_
    by_contra hn'
    have he : run x t ∅ = run (y u) t ∅ := by
      apply run_agree
      intro q hq
      exact same u q fun hb => hn' ⟨q,hrun ▸ hq,hb⟩
    rw [← he, hrun] at hit
    exact hn' hit
  · have hb := avg_mono (fun u => bit_le (meets bad (run (y u) t ∅).1 u))
    rw [avg_const] at hb
    unfold low at h
    exact hb.trans (show 1 ≤ 2 * mass r s by linarith)

theorem prefix_reach {a : Q} (ha : a ∈ cut (low r) x t ∅) :
    1/2 ≤ avg (fun u => bit (a ∈ (run (y u) t ∅).1)) := by
  obtain ⟨p,_,hp,step⟩ := before _ _ _ _ ha (by simp)
  have hu := union_bound bad r rate p
  have h := avg_mono (f := fun _ : Ω => (1:ℝ))
      (g := fun u => bit (meets bad p u) + bit (a ∈ (run (y u) t ∅).1)) (by
    intro u
    dsimp only
    by_cases h : meets bad p u
    · rw [bit_yes h]
      exact le_add_of_nonneg_right (bit_nn _)
    · have hr := step (y u) (fun q hq => same u q fun hb => h ⟨q,hq,hb⟩)
      rw [bit_no h, bit_yes hr, zero_add])
  rw [avg_const, avg_add] at h
  unfold low at hp
  linarith

lemma mass_univ [Fintype Q] (w : Q → ℝ) (s : Finset Q) :
    mass w s = ∑ q, w q * bit (q ∈ s) := by
  simp [mass, bit, mul_ite, sum_ite_mem]

theorem capped_cost [Fintype Q] (w : Q → ℝ) (hw : ∀ q, 0 ≤ w q) :
    mass w (cut (low r) x t ∅) ≤
      2 * avg (fun u => mass w (run (y u) t ∅).1) := by
  simp only [mass_univ]
  rw [avg_sum, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [avg_scale, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hw q)
  by_cases h : q ∈ cut (low r) x t ∅
  · rw [bit_yes h]
    linarith [prefix_reach x y bad r t same rate h]
  · rw [bit_no h]
    have h0 := avg_mono (fun u => bit_nn (q ∈ (run (y u) t ∅).1))
    rw [avg_const] at h0
    exact mul_nonneg (by norm_num) h0

end Prefix

/-! Row counting by an exchange of two candidate zero positions. -/

section Row
open Tree
variable {R Q : Type} [Fintype R] [DecidableEq Q]

/-- The diagonal contributes twice when the two candidate positions coincide. -/
theorem row_count (seen : R → R → Prop)
    (cross : ∀ a b, seen a a → seen a b ∨ seen b a) :
    ((Fintype.card R : ℝ) + 1) * avg (fun a => bit (seen a a)) ≤
      2 * avg (fun a => ∑ b, bit (seen a b)) := by
  have pair (a b : R) :
      bit (seen a a) + (if b = a then bit (seen a a) else 0) ≤
        bit (seen a b) + bit (seen b a) := by
    by_cases e : b = a
    · subst b; simp
    rw [if_neg e, add_zero]
    by_cases h : seen a a
    · rcases cross a b h with h' | h'
      · rw [bit_yes h, bit_yes h']
        exact le_add_of_nonneg_right (bit_nn _)
      · rw [bit_yes h, bit_yes h']
        exact le_add_of_nonneg_left (bit_nn _)
    · rw [bit_no h]
      exact add_nonneg (bit_nn _) (bit_nn _)
  have total := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => pair a b
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq', mem_univ, if_true, ← mul_sum] at total
  rw [sum_comm (f := fun a b => bit (seen b a))] at total
  unfold avg
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [add_mul, one_mul, two_mul]
  exact total

/-- A causal stopping rule suffices. No hypothetical all-ones row is needed. -/
theorem stopped_row (t : Tree Q) (pos : R → Q) (x : R → Q → Bool)
    (go : R → Finset Q → Prop)
    (outside : ∀ a b q, q ≠ pos a → q ≠ pos b → x a q = x b q)
    (locality : ∀ a b p, (∀ q ∈ p, x a q = x b q) → (go a p ↔ go b p)) :
    ((Fintype.card R : ℝ) + 1) *
      avg (fun a => bit (pos a ∈ cut (go a) (x a) t ∅)) ≤
    2 * avg (fun a => ∑ b, bit (pos b ∈ cut (go a) (x a) t ∅)) := by
  refine row_count (fun a b => pos b ∈ cut (go a) (x a) t ∅) ?_
  intro a b h
  dsimp only at h ⊢
  by_cases ha : pos b ∈ cut (go a) (x a) t ∅
  · exact Or.inl ha
  right
  by_contra hb
  have he := cut_agree (go a) (x a) (x b) t ∅ (go b) (locality a b)
    (fun q hq hq' => outside a b q (fun e => hb (e ▸ hq')) (fun e => ha (e ▸ hq)))
  exact hb (he ▸ h)

end Row

/-! The two packet laws. Use the same alphabet S for packet indices,
row indices and column indices. D indexes matrices, L indexes bits in a cell. -/

abbrev Zeros (S D : Type) := S × D × S → S
abbrev Draw (S D : Type) := (D → Bool) × (D → S)
abbrev Coins (S D : Type) := S → Draw S D
abbrev Query (S D L : Type) := ((S × D × S) × S) ⊕ (S × (D → Bool) × L)
abbrev Payload (S D L : Type) := S → (D → S → S) → Draw S D → L → Bool

section Packet
open Tree
variable {S D L : Type} [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]

local notation "N" => (Fintype.card S : ℝ)

variable (v : Payload S D L) (z : Zeros S D) (e : Coins S D) (i : S)

def owner : Query S D L → S
  | .inl ((j,_,_),_) => j
  | .inr (j,_,_) => j

/-- The payload may use all local randomness, including the original zeros. -/
def yes : Query S D L → Bool
  | .inl ((j,d,r),k) =>
    if k = z (j,d,r) then decide ((e j).1 d = true ∧ (e j).2 d = r) else true
  | .inr (j,a,l) =>
    if (e j).1 = a then v j (fun d r => z (j,d,r)) (e j) l else false

def blank : Query S D L → Bool
  | .inl m => yes v z e (.inl m)
  | .inr (j,a,l) => if j = i then false else yes v z e (.inr (j,a,l))

/-- Only the designated packet has its original zeros and a blank table. -/
def control : Query S D L → Bool
  | .inl ((j,d,r),k) =>
    if j = i then decide (k ≠ z (j,d,r)) else yes v z e (.inl ((j,d,r),k))
  | .inr (j,a,l) => if j = i then false else yes v z e (.inr (j,a,l))

def bad (x : Query S D L → Bool) (p : Draw S D) : Query S D L → Prop
  | .inl ((j,d,r),k) =>
    j = i ∧ x (.inl ((j,d,r),k)) = false ∧ p.1 d = true ∧ p.2 d = r
  | .inr (j,a,_) => j = i ∧ p.1 = a

def risk (x : Query S D L → Bool) : Query S D L → ℝ
  | .inl ((j,d,r),k) =>
    if j = i then (1 / (2*N)) * bit (x (.inl ((j,d,r),k)) = false) else 0
  | .inr (j,_,_) => if j = i then 1 / N^2 else 0

def fee (q : Query S D L) := bit (owner q = i)

lemma control_same (p : Draw S D) (q : Query S D L)
    (h : ¬bad i (control v z e i) p q) :
    control v z e i q = yes v z (Function.update e i p) q := by
  rcases q with ⟨⟨j,d,r⟩,k⟩ | ⟨j,a,l⟩
  · by_cases hj : j = i
    · subst j
      by_cases hk : k = z (i,d,r)
      · simp [bad, control, hk] at h
        simpa [control, yes, hk] using h
      · simp [control, yes, hk]
    · simp [control, yes, hj, Function.update_noteq]
  · by_cases hj : j = i
    · subst j
      simp [bad] at h
      simp [control, yes, h]
    · simp [control, yes, hj, Function.update_noteq]

lemma erased_rate (d : D) (r : S) :
    avg (fun p : Draw S D => bit (p.1 d = true ∧ p.2 d = r)) = 1 / (2*N) := by
  have factor (a : D → Bool) (b : D → S) :
      bit (a d = true ∧ b d = r) = bit (a d = true) * bit (b d = r) := by
    by_cases h : a d = true <;> simp [h]
  rw [avg_prod]
  simp only [factor, avg_scale, avg_eval]
  have move (a : D → Bool) :
      bit (a d = true) * (1/N) = (1/N) * bit (a d = true) := mul_comm _ _
  simp only [move, avg_scale, avg_eval, Fintype.card_bool, Nat.cast_ofNat]
  rw [one_div, one_div, one_div, mul_inv_rev]

lemma bad_rate (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2)
    (x : Query S D L → Bool) (q : Query S D L) :
    avg (fun p => bit (bad i x p q)) = risk i x q := by
  rcases q with ⟨⟨j,d,r⟩,k⟩ | ⟨j,a,l⟩
  · by_cases hj : j = i
    · subst j
      by_cases hx : x (.inl ((i,d,r),k)) = false <;>
        simp [bad, risk, hx, erased_rate]
    · simp [bad, risk, hj]
  · by_cases hj : j = i
    · subst j
      rw [avg_prod]
      simp [bad, risk, avg_eq, Fintype.card_fun, cells]
    · simp [bad, risk, hj]

lemma risk_local (x y : Query S D L → Bool) (s : Finset (Query S D L))
    (h : ∀ q ∈ s, x q = y q) :
    low (risk i x) s ↔ low (risk i y) s := by
  have he : mass (risk i x) s = mass (risk i y) s := by
    apply sum_congr rfl
    rintro (⟨⟨j,d,r⟩,k⟩ | ⟨j,a,l⟩) hq
    · simp only [risk, h _ hq]
    · rfl
  unfold low
  rw [he]

variable (t : Tree (Query S D L))

def probes := (run (yes v z e) t ∅).1
def stopped := cut (low (risk i (control v z e i))) (control v z e i) t ∅
def exposure := mass (risk i (control v z e i)) (stopped v z e i t)
def hit (a : D → Bool) (s : Finset (Query S D L)) :=
  ∃ l, Sum.inr (i,a,l) ∈ s

/-- A fixed background, with new coins in just packet i. -/
theorem control_hit (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2) :
    avg (fun p : Draw S D =>
      bit (hit i p.1 (probes v z (Function.update e i p) t))) ≤
    2 * exposure v z e i t := by
  let x := control v z e i
  let y := fun p => yes v z (Function.update e i p)
  refine le_trans ?_ (capped_hit x y (bad i x) (risk i x) t
    (control_same v z e i) (fun q => (bad_rate i cells x q).le))
  refine avg_mono fun p => bit_mono ?_
  rintro ⟨l,hl⟩
  exact ⟨.inr (i,p.1,l), hl, by simp [bad]⟩

theorem control_cost (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2) :
    mass (fee i) (stopped v z e i t) ≤ 2 * avg (fun p : Draw S D =>
      mass (fee i) (probes v z (Function.update e i p) t)) := by
  let x := control v z e i
  let y := fun p => yes v z (Function.update e i p)
  exact capped_cost x y (bad i x) (risk i x) t (control_same v z e i)
    (fun q => (bad_rate i cells x q).le) (fee i) (fun _ => bit_nn _)

/-- Only a probe to the live cell can distinguish blanking from the yes run. -/
lemma coupling :
    |bit ((run (yes v z e) t ∅).2 = true) -
      bit ((run (blank v z e i) t ∅).2 = true)| ≤
    bit (hit i (e i).1 (probes v z e t)) := by
  by_cases h : hit i (e i).1 (probes v z e t)
  · rw [bit_yes h, abs_sub_le_iff]
    constructor <;> exact (sub_le_self _ (bit_nn _)).trans (bit_le _)
  have he : run (yes v z e) t ∅ = run (blank v z e i) t ∅ := by
    apply run_agree
    rintro (m | ⟨j,a,l⟩) hm
    · rfl
    · by_cases hj : j = i
      · subst j
        have ha : (e i).1 ≠ a := fun eq => h ⟨l, by rw [eq]; exact hm⟩
        simp [blank, yes, ha]
      · simp [blank, hj]
  rw [he, sub_self, abs_zero, bit_no h]

def found (s : Finset (Query S D L)) :=
  ∑ d, ∑ r, bit (Sum.inl ((i,d,r),z (i,d,r)) ∈ s)

def matrixReads (s : Finset (Query S D L)) :=
  ∑ d, ∑ r, ∑ k, bit (Sum.inl ((i,d,r),k) ∈ s)

def tableReads (s : Finset (Query S D L)) :=
  ∑ a, ∑ l, bit (Sum.inr (i,a,l) ∈ s)

lemma fee_split (s : Finset (Query S D L)) :
    mass (fee i) s = matrixReads i s + tableReads i s := by
  rw [mass_univ, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  congr 1 <;> rw [sum_eq_single i]
  all_goals first
    | intro j _ hj; simp [fee, owner, hj]
    | simp [fee, owner, matrixReads, tableReads]

lemma risk_split (s : Finset (Query S D L)) :
    mass (risk i (control v z e i)) s =
      (1/(2*N)) * found z i s + (1/N^2) * tableReads i s := by
  rw [mass_univ, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  have select (a b : S) (c : ℝ) : bit (a = b) * c = if a = b then c else 0 := by
    by_cases e' : a = b <;> simp [e']
  congr 1 <;> rw [sum_eq_single i]
  all_goals first
    | intro j _ hj; simp [risk, hj]
    | simp only [risk, control, if_true, decide_eq_false_iff_not, ne_eq, not_not,
        found, tableReads, mul_assoc, select, ← mul_sum, sum_ite_eq', mem_univ] <;> simp

/-- Resampling one row cannot leak through the payload of another packet. -/
lemma control_outside (d : D) (r a b : S) (q : Query S D L)
    (ha : q ≠ .inl ((i,d,r),a)) (hb : q ≠ .inl ((i,d,r),b)) :
    control v (Function.update z (i,d,r) a) e i q =
    control v (Function.update z (i,d,r) b) e i q := by
  rcases q with ⟨⟨j,m,s⟩,k⟩ | ⟨j,c,l⟩
  · by_cases h : (j,m,s) = (i,d,r)
    · obtain ⟨rfl,rfl,rfl⟩ : j = i ∧ m = d ∧ s = r := by simpa using h
      simp at ha hb
      simp [control, ha, hb]
    · simp only [control, yes, Function.update_noteq h]
  · by_cases h : j = i
    · simp [control,h]
    · have hn (m : D) (s : S) : (j,m,s) ≠ (i,d,r) := by simp [h]
      simp only [control, yes, Function.update_noteq (hn _ _)]

theorem packet_row (d : D) (r : S) :
    (N+1) * avg (fun u => bit (Sum.inl ((i,d,r),u (i,d,r)) ∈ stopped v u e i t)) ≤
    2 * avg (fun u => ∑ k, bit (Sum.inl ((i,d,r),k) ∈ stopped v u e i t)) := by
  rw [← resample (i,d,r), ← resample (i,d,r) (fun u : Zeros S D =>
    ∑ k, bit (Sum.inl ((i,d,r),k) ∈ stopped v u e i t)), ← avg_scale, ← avg_scale]
  refine avg_mono fun z => ?_
  simp only [Function.update_same, stopped]
  let x := fun a => control v (Function.update z (i,d,r) a) e i
  exact stopped_row t (fun a => .inl ((i,d,r),a)) x (fun a => low (risk i (x a)))
    (control_outside v z e i d r) (fun a b => risk_local i (x a) (x b))

theorem zero_count :
    (N+1) * avg (fun u => found u i (stopped v u e i t)) ≤
    2 * avg (fun u => matrixReads i (stopped v u e i t)) := by
  unfold found matrixReads
  rw [avg_sum, avg_sum, mul_sum, mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [avg_sum, avg_sum, mul_sum, mul_sum]
  exact sum_le_sum fun r _ => packet_row v e i t d r

theorem exposure_cost :
    avg (fun u => exposure v u e i t) ≤
    (1/N^2) * avg (fun u => mass (fee i) (stopped v u e i t)) := by
  simp only [exposure, risk_split, fee_split, avg_add, avg_scale]
  rw [mul_add]
  refine add_le_add ?_ le_rfl
  have hz := zero_count v e i t
  have hn : 0 ≤ avg (fun u => found u i (stopped v u e i t)) := by
    rw [← avg_const (A := Zeros S D) 0]
    exact avg_mono fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => bit_nn _
  have hp := size_pos S
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, one_mul,
    div_le_div_iff (by positivity) (by positivity)]
  have hk : N * avg (fun u => found u i (stopped v u e i t)) ≤
      2 * avg (fun u => matrixReads i (stopped v u e i t)) := by linarith
  linarith only [mul_le_mul_of_nonneg_left hk hp.le]

/-- Integrate the inequalities over an independent background. The stopped
run is shared across the *fresh* draw, never conditioned on a yes path. -/
lemma hit_at_zeros (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2) :
    avg (fun c => bit (hit i (c i).1 (probes v z c t))) ≤
    2 * avg (fun c => exposure v z c i t) := by
  rw [← resample i, ← avg_scale]
  refine avg_mono fun c => ?_
  simp only [Function.update_same]
  exact control_hit v z c i t cells

lemma cost_at_zeros (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2) :
    avg (fun c => mass (fee i) (stopped v z c i t)) ≤
    2 * avg (fun c => mass (fee i) (probes v z c t)) := by
  conv_rhs => rw [← resample i, ← avg_scale]
  exact avg_mono fun c => control_cost v z c i t cells

theorem packet_charge (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2) :
    avg (fun u => avg (fun c => bit (hit i (c i).1 (probes v u c t)))) ≤
    (4/N^2) * avg (fun u => avg (fun c => mass (fee i) (probes v u c t))) := by
  have h := avg_mono fun u => hit_at_zeros v u i t cells
  have r := avg_mono fun c => exposure_cost v c i t
  have k := avg_mono fun u => cost_at_zeros v u i t cells
  rw [avg_scale] at h k
  rw [avg_scale, avg_comm, avg_comm (fun c u => mass (fee i) (stopped v u c i t))] at r
  refine h.trans ((mul_le_mul_of_nonneg_left r (by norm_num)).trans ?_)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left k (show 0 ≤ 1/N^2 by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

def lawY (f : (Query S D L → Bool) → ℝ) :=
  avg (fun u => avg (fun c => f (yes v u c)))

def lawZ (f : (Query S D L → Bool) → ℝ) :=
  avg (fun j => avg (fun u => avg (fun c => f (blank v u c j))))

def event (x : Query S D L → Bool) := bit ((run x t ∅).2 = true)
def reads (x : Query S D L → Bool) : ℝ := (run x t ∅).1.card

lemma fee_total (s : Finset (Query S D L)) : ∑ j, mass (fee j) s = (s.card : ℝ) := by
  unfold mass fee
  rw [sum_comm]
  have inner (q : Query S D L) : ∑ j, bit (owner q = j) = 1 := by
    simp [bit, eq_comm (a := owner q)]
  simp [inner]

lemma total_cost :
    avg (fun j => avg (fun u => avg (fun c => mass (fee j) (probes v u c t)))) =
      lawY v (reads t) / N := by
  unfold lawY
  rw [avg_comm]
  simp_rw [avg_comm (fun j c => mass (fee j) (probes v _ c t))]
  have point (u : Zeros S D) (c : Coins S D) :
      avg (fun j => mass (fee j) (probes v u c t)) = (1/N) * reads t (yes v u c) := by
    rw [avg, fee_total, one_div, inv_mul_eq_div]
    rfl
  simp only [point, avg_scale]
  rw [one_div, inv_mul_eq_div]

/-- Equation (5) for each fixed tape. -/
theorem deterministic (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2) :
    |lawY v (event t) - lawZ v (event t)| ≤ (4/N^3) * lawY v (reads t) := by
  unfold lawZ
  rw [← avg_const (A := S) (lawY v (event t)), ← avg_sub]
  refine (avg_abs _).trans ?_
  calc
    _ ≤ avg (fun j => (4/N^2) *
        avg (fun u => avg (fun c => mass (fee j) (probes v u c t)))) := by
      refine avg_mono fun j => ?_
      dsimp only [lawY]
      rw [← avg_sub]
      refine (avg_abs _).trans (le_trans ?_ (packet_charge v j t cells))
      refine avg_mono fun u => ?_
      rw [← avg_sub]
      exact (avg_abs _).trans (avg_mono fun c => coupling v u c j t)
    _ = _ := by rw [avg_scale, total_cost]; ring

end Packet

/-! Unbounded adaptive trees and a private tape. A history lists the latest
query first. A left action stops with the event bit. A right action asks
another question. Unrolling uses a dummy leaf only when fuel is exhausted. -/

abbrev History (Q : Type) := List (Q × Bool)
abbrev Policy (Q : Type) := History Q → Bool ⊕ Q

namespace Policy
open Tree
variable {Q : Type} [DecidableEq Q] (p : Policy Q) (x : Q → Bool)

def unroll : ℕ → History Q → Tree Q
  | 0, _ => leaf false
  | n+1, h =>
    match p h with
    | .inl a => leaf a
    | .inr q => ask q fun b => unroll n ((q,b) :: h)

def stops : ℕ → History Q → Prop
  | 0, _ => False
  | n+1, h =>
    match p h with
    | .inl _ => True
    | .inr q => stops n ((q,x q) :: h)

def halts := ∃ n, stops p x n []

/-- On nonterminating paths this default is used only as a null-set extension. -/
def result : Finset Q × Bool :=
  if h : halts p x then run x (unroll p h.choose []) ∅ else (∅,false)

def flag : ℝ := bit ((result p x).2 = true)
def cost : ℝ := (result p x).1.card

theorem stable {n m : ℕ} (h : History Q) (s : Finset Q)
    (done : stops p x n h) (le : n ≤ m) :
    run x (unroll p m h) s = run x (unroll p n h) s := by
  induction n generalizing m h s with
  | zero => exact False.elim done
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ m =>
      cases ha : p h with
      | inl a => simp only [unroll, ha]
      | inr q =>
        simp only [stops, ha] at done
        simp only [unroll, ha, run]
        exact ih _ _ done (Nat.le_of_succ_le_succ le)

/-- On a single good tape, finitely many inputs permit a common finite
unrolling. The depth may depend on that tape. -/
theorem common_tree [Fintype Q] (h : ∀ x, halts p x) :
    ∃ t : Tree Q, ∀ x, run x t ∅ = result p x := by
  let depth := fun x => (h x).choose
  refine ⟨unroll p (univ.sup depth) [], fun x => ?_⟩
  rw [result, dif_pos (h x)]
  exact stable p x [] ∅ (h x).choose_spec (le_sup (f := depth) (mem_univ x))

end Policy

open MeasureTheory

section Integration
variable {Ω A : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype A]

lemma int_avg {f : A → Ω → ℝ} (h : ∀ a, Integrable (f a) μ) :
    Integrable (fun ω => avg (fun a => f a ω)) μ :=
  (integrable_finset_sum (f := f) univ (fun a _ => h a)).div_const _

lemma avg_integral {f : A → Ω → ℝ} (h : ∀ a, Integrable (f a) μ) :
    avg (fun a => ∫ ω, f a ω ∂μ) = ∫ ω, avg (fun a => f a ω) ∂μ := by
  unfold avg
  rw [integral_div, integral_finset_sum _ (fun a _ => h a)]

/-- Integration of a two-sided pointwise inequality. -/
lemma integrate_gap {f g k : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hk : Integrable k μ) (c : ℝ)
    (bound : ∀ᵐ ω ∂μ, |f ω - g ω| ≤ c * k ω) :
    |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ| ≤ c * ∫ ω, k ω ∂μ := by
  rw [← integral_sub hf hg, ← integral_mul_left]
  refine le_trans ?_ (integral_mono_ae (hf.sub hg).abs (hk.const_mul c) bound)
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := μ) (fun ω => f ω - g ω)

end Integration

namespace Policy
open Tree
variable {Q Ω : Type} [Fintype Q] [DecidableEq Q] [MeasurableSpace Ω]

/-- Measurability of the individual actions, including the terminal event. -/
def measurableActions (p : Ω → Policy Q) :=
  ∀ h a, MeasurableSet {ω | p ω h = a}

variable (p : Ω → Policy Q) (hm : measurableActions p) (x : Q → Bool)

lemma finite_test (test : Finset Q × Bool → Prop) (n : ℕ) (h : History Q) (s : Finset Q) :
    MeasurableSet {ω | stops (p ω) x n h ∧ test (run x (unroll (p ω) n h) s)} := by
  induction n generalizing h s with
  | zero => simp [stops]
  | succ n ih =>
    let pass : Bool ⊕ Q → Ω → Prop := fun a ω => match a with
      | .inl b => test (s,b)
      | .inr q => stops (p ω) x n ((q,x q) :: h) ∧
          test (run x (unroll (p ω) n ((q,x q) :: h)) (insert q s))
    have he : {ω | stops (p ω) x (n+1) h ∧
        test (run x (unroll (p ω) (n+1) h) s)} =
        ⋃ a, {ω | p ω h = a} ∩ {ω | pass a ω} := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, exists_eq_left']
      cases e : p ω h <;> simp [pass, stops, unroll, e, run]
    rw [he]
    refine MeasurableSet.iUnion fun a => (hm h a).inter ?_
    cases a with
    | inl b => by_cases hb : test (s,b) <;> simp [pass, hb]
    | inr q => exact ih _ _

lemma result_at {u : Policy Q} {n : ℕ} (done : stops u x n []) :
    result u x = run x (unroll u n []) ∅ := by
  have h : halts u x := ⟨n,done⟩
  rw [result, dif_pos h]
  rcases le_total n h.choose with le | le
  · exact stable u x [] ∅ done le
  · exact (stable u x [] ∅ h.choose_spec le).symm

lemma result_measurable (f : Finset Q × Bool → ℝ) :
    Measurable (fun ω => f (result (p ω) x)) := by
  have halting : MeasurableSet {ω | halts (p ω) x} := by
    unfold halts
    rw [Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => by
      simpa using finite_test p hm x (fun _ => True) n [] ∅
  intro s _
  let test := fun r => f r ∈ s
  have he : (fun ω => f (result (p ω) x)) ⁻¹' s =
      (⋃ n, {ω | stops (p ω) x n [] ∧ test (run x (unroll (p ω) n []) ∅)}) ∪
      ({ω | halts (p ω) x}ᶜ ∩ {_ω : Ω | test (∅,false)}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_compl_iff]
    constructor
    · intro h
      by_cases d : halts (p ω) x
      · exact Or.inl ⟨d.choose, d.choose_spec, by rw [← result_at x d.choose_spec]; exact h⟩
      · rw [result, dif_neg d] at h
        exact Or.inr ⟨d,h⟩
    · rintro (⟨n,hn,ht⟩ | ⟨d,ht⟩)
      · rw [result_at x hn]; exact ht
      · rw [result, dif_neg d]; exact ht
  rw [he]
  refine (MeasurableSet.iUnion fun n => finite_test p hm x test n [] ∅).union
    (halting.compl.inter ?_)
  by_cases h : test (∅,false) <;> simp [h]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The event is measurable, and its indicator integrates to its probability. -/
lemma event_probability :
    (μ {ω | (result (p ω) x).2 = true}).toReal = ∫ ω, flag (p ω) x ∂μ := by
  have he : {ω | (result (p ω) x).2 = true} =
      (fun ω => flag (p ω) x) ⁻¹' {(1:ℝ)} := by
    ext ω
    by_cases h : (result (p ω) x).2 = true <;> simp [flag,h]
  have hs : MeasurableSet {ω | (result (p ω) x).2 = true} := by
    rw [he]
    exact (result_measurable p hm x (fun r => bit (r.2 = true))) (measurableSet_singleton _)
  rw [← integral_indicator_one hs]
  rfl

lemma int_flag : Integrable (fun ω => flag (p ω) x) μ := by
  refine (integrable_const (μ := μ) (1:ℝ)).mono'
    (result_measurable p hm x (fun r => bit (r.2 = true))).aestronglyMeasurable ?_
  exact Filter.eventually_of_forall fun ω => by
    rw [Real.norm_eq_abs, flag, abs_of_nonneg (bit_nn _)]
    exact bit_le _

lemma int_cost : Integrable (fun ω => cost (p ω) x) μ := by
  refine (integrable_const (μ := μ) (Fintype.card Q : ℝ)).mono'
    (result_measurable p hm x (fun r => r.1.card)).aestronglyMeasurable ?_
  exact Filter.eventually_of_forall fun ω => by
    simp only [cost, Real.norm_eq_abs, Nat.abs_cast]
    exact_mod_cast card_le_univ (result (p ω) x).1

end Policy

section Random
open Policy
variable {S D L Ω : Type} [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

variable (v : Payload S D L) {μ : Measure Ω}
  {f : (Query S D L → Bool) → Ω → ℝ} (hf : ∀ x, Integrable (f x) μ)

lemma int_Y : Integrable (fun ω => lawY v (fun x => f x ω)) μ :=
  int_avg fun u => int_avg fun c => hf (yes v u c)

lemma int_Z : Integrable (fun ω => lawZ v (fun x => f x ω)) μ :=
  int_avg fun j => int_avg fun u => int_avg fun c => hf (blank v u c j)

lemma exchange_Y :
    lawY v (fun x => ∫ ω, f x ω ∂μ) = ∫ ω, lawY v (fun x => f x ω) ∂μ := by
  unfold lawY
  simp_rw [avg_integral (fun c => hf (yes v _ c))]
  exact avg_integral (fun u => int_avg fun c => hf (yes v u c))

lemma exchange_Z :
    lawZ v (fun x => ∫ ω, f x ω ∂μ) = ∫ ω, lawZ v (fun x => f x ω) ∂μ := by
  unfold lawZ
  simp_rw [avg_integral (fun c => hf (blank v _ c _)),
    avg_integral (fun u => int_avg fun c => hf (blank v u c _))]
  exact avg_integral (fun j => int_avg fun u => int_avg fun c => hf (blank v u c j))

/-- Equation (5) with an arbitrary independent private probability space.
Halting is required almost surely on each legal bit string, separately.
Neither a depth bound nor an expected total number of steps is assumed. -/
theorem randomized (cells : 2 ^ Fintype.card D = Fintype.card S ^ 2)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → Policy (Query S D L))
    (hm : measurableActions p) (halt : ∀ x, ∀ᵐ ω ∂μ, halts (p ω) x) :
    |lawY v (fun x => (μ {ω | (result (p ω) x).2 = true}).toReal) -
     lawZ v (fun x => (μ {ω | (result (p ω) x).2 = true}).toReal)| ≤
    (4 / (Fintype.card S : ℝ)^3) * lawY v (fun x => ∫ ω, cost (p ω) x ∂μ) := by
  simp_rw [event_probability p hm _ μ]
  have ha := fun x => int_flag p hm x μ
  have hc := fun x => int_cost p hm x μ
  rw [exchange_Y v ha, exchange_Z v ha, exchange_Y v hc]
  refine integrate_gap (int_Y v ha) (int_Z v ha) (int_Y v hc) _ ?_
  have good : ∀ᵐ ω ∂μ, ∀ x, halts (p ω) x := ae_all_iff.mpr halt
  refine good.mono fun ω h => ?_
  obtain ⟨t, ht⟩ := common_tree (p ω) h
  have ev : (fun x => flag (p ω) x) = event t := by
    funext x
    rw [flag, event, ht]
  have cr : (fun x => cost (p ω) x) = reads t := by
    funext x
    rw [cost, reads, ht]
  rw [ev, cr]
  exact deterministic v t cells

end Random

/-! A pointwise refutation of the uncapped cost comparison at b = 2.
All four headers are tried before any non-header bit. -/

namespace Uncapped
open Tree

abbrev Q := Query Bool Bool (Fin 5)

def cell (a b : Bool) (l : Fin 5) : Q :=
  .inr (false, (fun d => if d then b else a), l)

def trial (a b : Bool) (l : Fin 5) (rest : Tree Q) : Tree Q :=
  ask (cell a b l) (fun answer => if answer then leaf true else rest)

def witness : Tree Q :=
  trial false false 0 <| trial false true 0 <| trial true false 0 <| trial true true 0 <|
  trial false false 1 <| trial false false 2 <| trial false false 3 <| trial false false 4 <|
  trial false true 1 (leaf false)

theorem fails (v : Payload Bool Bool (Fin 5))
    (header : ∀ j rows p, v j rows p 0 = true)
    (z : Zeros Bool Bool) (e : Coins Bool Bool) :
    2 * mass (fee false) (probes v z e witness) <
      mass (fee false) (run (control v z e false) witness ∅).1 := by
  have answer (a b : Bool) :
      yes v z e (cell a b 0) =
        decide ((e false).1 false = a ∧ (e false).1 true = b) := by
    have eq : (e false).1 = (fun d => if d then b else a) ↔
        (e false).1 false = a ∧ (e false).1 true = b := by
      constructor
      · intro he; rw [he]; exact ⟨rfl, rfl⟩
      · rintro ⟨h,k⟩; funext d; cases d
        · exact h
        · exact k
    simp [cell, yes, header, eq]
  have short : (probes v z e witness).card ≤ 4 := by
    cases h : (e false).1 false <;> cases k : (e false).1 true <;>
      simp [probes, witness, trial, run, answer, h, k] <;> decide
  have cheap : mass (fee false) (probes v z e witness) ≤ 4 := by
    calc
      _ ≤ ∑ _q ∈ probes v z e witness, (1:ℝ) :=
        sum_le_sum (fun _ _ => bit_le _)
      _ = ((probes v z e witness).card : ℝ) := by simp
      _ ≤ 4 := by exact_mod_cast short
  let s := (run (fun _ => false) witness ∅).1
  have blank_path : (run (control v z e false) witness ∅).1 = s := rfl
  have count : (run (fun _ => false) witness ∅).1.card = 9 := by decide
  change s.card = 9 at count
  have expensive : mass (fee false) s = 9 := by
    have all : ∀ q ∈ s, fee false q = 1 := by
      simp [s, witness, trial, run, fee, cell, owner]
    unfold mass
    rw [sum_congr rfl all, sum_const, count]
    norm_num
  rw [blank_path, expensive]
  linarith

end Uncapped

#print axioms Uncapped.fails
#print axioms stopped_row
#print axioms capped_hit
#print axioms capped_cost
#print axioms packet_charge
#print axioms deterministic
#print axioms Policy.event_probability
#print axioms randomized

end PacketCharge
