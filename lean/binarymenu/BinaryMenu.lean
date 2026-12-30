import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A price certificate for binary questions

All arrays are finite and real. Rows of A correspond to inputs, rows of N to
questions, and their common columns to entire message classes. We keep the
singleton columns. The mass equations A q = 1 supply their missing pivots.
-/

set_option autoImplicit false

open Finset
noncomputable section
namespace BinaryMenu

variable {B I J K : Type*}

def dot [Fintype B] (x y : B → ℝ) : ℝ := ∑ b, x b * y b

def mv [Fintype B] (A : I → B → ℝ) (x : B → ℝ) : I → ℝ :=
  fun i => dot (A i) x

def tr (A : I → B → ℝ) : B → I → ℝ := fun b i => A i b

def move (x d : B → ℝ) (t : ℝ) : B → ℝ := fun b => x b + t * d b

section Algebra
variable [Fintype B] [Fintype I]

theorem dot_mv (A : I → B → ℝ) (w : I → ℝ) (x : B → ℝ) :
    dot w (mv A x) = dot (mv (tr A) w) x := by
  unfold mv tr dot
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  ring

theorem dot_add (w x y : B → ℝ) :
    dot w (x + y) = dot w x + dot w y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

theorem dot_sub (w x y : B → ℝ) :
    dot w (x - y) = dot w x - dot w y := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem dot_move (w x d : B → ℝ) (t : ℝ) :
    dot w (move x d t) = dot w x + t * dot w d := by
  simp only [dot, move, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem dot_unit [DecidableEq B] (w : B → ℝ) (j : B) :
    dot w (fun i => if i = j then 1 else 0) = w j := by
  simp [dot]

end Algebra

variable [Fintype B] [Fintype I] [Fintype J]

/-- Indexed inverse identities. D contains one change of class frequencies
per omitted question. U accounts for the input mass equations. -/
structure Inverse [DecidableEq B] [DecidableEq J]
    (A : I → B → ℝ) (N : J → B → ℝ) where
  D : J → B → ℝ
  U : I → B → ℝ
  recover : ∀ b a, dot (tr D b) (tr N a) + dot (tr U b) (tr A a) =
    if a = b then 1 else 0
  select : ∀ j, mv N (D j) = fun i => if i = j then 1 else 0
  conserve : ∀ j, mv A (D j) = 0

section Inversion
variable [DecidableEq B] [DecidableEq J]
variable {A : I → B → ℝ} {N : J → B → ℝ}

theorem Inverse.reconstruct (R : Inverse A N) (q : B → ℝ) (b : B) :
    dot (tr R.D b) (mv N q) + dot (tr R.U b) (mv A q) = q b := by
  rw [dot_mv, dot_mv]
  change (∑ a, dot (tr N a) (tr R.D b) * q a) +
    (∑ a, dot (tr A a) (tr R.U b) * q a) = _
  rw [← sum_add_distrib]
  have h (a : B) : dot (tr N a) (tr R.D b) + dot (tr A a) (tr R.U b) =
      if a = b then 1 else 0 := by
    simpa only [dot, mul_comm] using R.recover b a
  simp_rw [← add_mul, h]
  simp

theorem Inverse.injective (R : Inverse A N) {q q' : B → ℝ}
    (hN : mv N q = mv N q') (hA : mv A q = mv A q') : q = q' := by
  funext b
  rw [← R.reconstruct q b, ← R.reconstruct q' b, hN, hA]

end Inversion

/-- An encoder chooses frequencies and a cost budget before seeing a question.
The acceptance predicates are independent across questions conditional on q. -/
structure Menu (I B J : Type*) where
  encode : (B → ℝ) → ℝ → Prop
  accept : J → (B → ℝ) → Prop
  A : I → B → ℝ
  N : J → B → ℝ
  limit : J → ℝ
  beta : B → ℝ
  w : J → ℝ
  W : ℝ
  intercept : ℝ

namespace Menu
variable (M : Menu I B J)

def Feasible (s : Set J) (q : B → ℝ) (c : ℝ) : Prop :=
  M.encode q c ∧ ∀ j ∈ s, M.accept j q

def costs (s : Set J) : Set ℝ := {c | ∃ q, M.Feasible s q c}

def OnPlane (q : B → ℝ) (c : ℝ) : Prop :=
  M.W * c + dot M.beta q = M.intercept

structure Laws : Prop where
  scale : 0 < M.W
  weights : ∀ j, 0 < M.w j
  expansion : M.beta = mv (tr M.N) M.w
  balance : ∀ q c, M.encode q c → mv M.A q = 1
  support : ∀ q c, M.encode q c → M.intercept ≤ M.W * c + dot M.beta q
  loss : ∀ q j, M.accept j q → mv M.A q = 1 → mv M.N q j ≤ M.limit j

structure Tight (q : B → ℝ) (c : ℝ) : Prop where
  code : M.encode q c
  answers : ∀ j, M.accept j q
  plane : M.OnPlane q c
  binding : mv M.N q = M.limit

variable {M} {x q : B → ℝ} {c f : ℝ}

theorem Laws.value (L : M.Laws) (q : B → ℝ) :
    dot M.beta q = dot M.w (mv M.N q) := by
  rw [dot_mv, L.expansion]

/-- The slack in each question bound is separately priced. -/
theorem gap (L : M.Laws) (T : M.Tight x c) (h : M.Feasible Set.univ q f) :
    (∀ j, 0 ≤ M.limit j - mv M.N q j) ∧
    dot M.w (M.limit - mv M.N q) ≤ M.W * (f - c) := by
  have b := L.balance q f h.1
  have low := L.support q f h.1
  have eq := T.plane
  unfold OnPlane at eq
  rw [L.value] at low
  rw [L.value, T.binding] at eq
  refine ⟨fun j => sub_nonneg.mpr (L.loss q j (h.2 j (Set.mem_univ j)) b), ?_⟩
  rw [dot_sub, mul_sub]
  linarith only [eq, low]

theorem optimal (L : M.Laws) (T : M.Tight x c) :
    IsLeast (M.costs Set.univ) c := by
  refine ⟨⟨x, T.code, fun j _ => T.answers j⟩, ?_⟩
  rintro f ⟨q, h⟩
  obtain ⟨hs, hg⟩ := gap L T h
  have p : 0 ≤ dot M.w (M.limit - mv M.N q) :=
    sum_nonneg fun j _ => mul_nonneg (L.weights j).le (hs j)
  apply sub_nonneg.mp
  apply (mul_le_mul_iff_of_pos_left L.scale).mp
  rw [mul_zero]
  exact p.trans hg

theorem all_binding (L : M.Laws) (T : M.Tight x c)
    (h : M.Feasible Set.univ q c) : mv M.N q = M.limit := by
  obtain ⟨hs, hg⟩ := gap L T h
  rw [sub_self, mul_zero] at hg
  have p (j : J) (_ : j ∈ univ) : 0 ≤ M.w j * ((M.limit - mv M.N q) j) :=
    mul_nonneg (L.weights j).le (hs j)
  have hz := (sum_eq_zero_iff_of_nonneg p).mp (le_antisymm hg (sum_nonneg p))
  funext j
  have hj := (mul_eq_zero.mp (hz j (mem_univ j))).resolve_left (L.weights j).ne'
  exact (sub_eq_zero.mp hj).symm

variable [DecidableEq B] [DecidableEq J]

theorem unique_frequencies (L : M.Laws) (T : M.Tight x c)
    (R : Inverse M.A M.N) (h : M.Feasible Set.univ q c) : q = x :=
  R.injective ((all_binding L T h).trans T.binding.symm)
    ((L.balance q c h.1).trans (L.balance x c T.code).symm)

theorem deletion_cost (L : M.Laws) (T : M.Tight x c)
    (R : Inverse M.A M.N) (j : J) (t : ℝ)
    (hf : M.OnPlane (move x (R.D j) t) f) : f = c - t * M.w j / M.W := by
  have hD : dot M.beta (R.D j) = M.w j := by
    rw [L.value, R.select, dot_unit]
  have eq := T.plane
  unfold OnPlane at hf eq
  rw [dot_move, hD] at hf
  apply mul_left_cancel₀ L.scale.ne'
  rw [mul_sub, mul_div_cancel₀ _ L.scale.ne']
  linarith only [hf, eq]

/-- A common positive step for all retained questions, with no assumed
comparison of prices. -/
def Deletions (M : Menu I B J) (R : Inverse M.A M.N) (x : B → ℝ) : Prop :=
  ∀ j, ∃ t > (0 : ℝ), ∃ f, M.encode (move x (R.D j) t) f ∧
    M.OnPlane (move x (R.D j) t) f ∧ ∀ i, i ≠ j → M.accept i (move x (R.D j) t)

structure Certificate (M : Menu I B J) (x : B → ℝ) (c : ℝ) : Prop where
  least : IsLeast (M.costs Set.univ) c
  unique : ∀ q, M.Feasible Set.univ q c → q = x
  saving : ∀ (s : Set J) (j : J), j ∉ s → ∃ t > (0 : ℝ),
    c - t * M.w j / M.W ∈ M.costs s ∧ c - t * M.w j / M.W < c
  preserves : ∀ s : Set J, IsLeast (M.costs s) c ↔ s = Set.univ

theorem certificate (L : M.Laws) (T : M.Tight x c)
    (R : Inverse M.A M.N) (H : M.Deletions R x) : M.Certificate x c := by
  have save (s : Set J) (j : J) (hj : j ∉ s) : ∃ t > (0 : ℝ),
      c - t * M.w j / M.W ∈ M.costs s ∧ c - t * M.w j / M.W < c := by
    obtain ⟨t, ht, f, enc, plane, ok⟩ := H j
    refine ⟨t, ht, ?_, sub_lt_self _ (div_pos (mul_pos ht (L.weights j)) L.scale)⟩
    rw [← deletion_cost L T R j t plane]
    exact ⟨_, enc, fun i hi => ok i fun e => hj (e ▸ hi)⟩
  refine ⟨optimal L T, fun _ h => unique_frequencies L T R h, save, ?_⟩
  intro s
  constructor
  · intro least
    apply Set.eq_univ_of_forall
    intro j
    by_contra hj
    obtain ⟨_, _, hf, hlt⟩ := save s j hj
    exact hlt.not_le (least.2 hf)
  · rintro rfl
    exact optimal L T

end Menu

/-! ## The binary decoder and its supporting inequality -/

namespace Binary

/-- Total mass answering one in each class. This is equation (1). -/
def Answers (A : I → B → ℝ) (q : B → ℝ) (p : I → ℝ) : Prop :=
  ∃ u : B → ℝ, (∀ b, 0 ≤ u b ∧ u b ≤ q b) ∧ mv A u = p

/-- A randomized binary rule assigns a conditional probability to each class. -/
def Randomized (A : I → B → ℝ) (q : B → ℝ) (p : I → ℝ) : Prop :=
  ∃ r : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) ∧ mv A (fun b => q b * r b) = p

variable {A : I → B → ℝ} {q : B → ℝ} {p : I → ℝ}

theorem answers_iff_randomized (hq : ∀ b, 0 ≤ q b) :
    Answers A q p ↔ Randomized A q p := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨fun b => u b / q b, ?_, ?_⟩
    · intro b
      refine ⟨div_nonneg (hu b).1 (hq b), ?_⟩
      rcases (hq b).eq_or_lt with he | hp
      · simp [← he]
      · exact (div_le_iff hp).mpr (by simpa using (hu b).2)
    · apply congrArg (mv A)
      funext b
      rcases (hq b).eq_or_lt with he | hp
      · have hz := le_antisymm ((hu b).2.trans he.ge) (hu b).1
        simp [hz]
      · exact mul_div_cancel₀ _ hp.ne'
  · rintro ⟨r, hr, rfl⟩
    refine ⟨_, fun b => ⟨mul_nonneg (hq b) (hr b).1, ?_⟩, rfl⟩
    simpa using mul_le_mul_of_nonneg_left (hr b).2 (hq b)

theorem probability_bounds (hA : ∀ i b, 0 ≤ A i b) (h1 : mv A q = 1)
    (h : Answers A q p) (i : I) : 0 ≤ p i ∧ p i ≤ 1 := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨sum_nonneg fun b _ => mul_nonneg (hA i b) (hu b).1, ?_⟩
  calc
    mv A u i ≤ mv A q i :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hu b).2 (hA i b)
    _ = 1 := congrFun h1 i

def posPart (v : I → ℝ) : I → ℝ := fun i => max (v i) 0
def negPart (v : I → ℝ) : I → ℝ := fun i => max (-v i) 0

def score (A : I → B → ℝ) (v : I → ℝ) : B → ℝ := mv (tr A) v

def loss (A : I → B → ℝ) (v : I → ℝ) : B → ℝ :=
  fun b => min (score A (posPart v) b) (score A (negPart v) b)

def limit (v p : I → ℝ) : ℝ := dot (negPart v) 1 + dot v p

theorem score_diff (A : I → B → ℝ) (v : I → ℝ) (b : B) :
    score A v b = score A (posPart v) b - score A (negPart v) b := by
  have h : v = posPart v - negPart v := by
    funext i
    simp only [posPart, negPart, Pi.sub_apply]
    rcases le_total (v i) 0 with hn | hp
    · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn), zero_sub, neg_neg]
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), sub_zero]
  exact (congrArg (dot (tr A b)) h).trans (dot_sub _ _ _)

theorem loss_bound (v : I → ℝ) (h1 : mv A q = 1) (h : Answers A q p) :
    dot (loss A v) q ≤ limit v p := by
  obtain ⟨u, hu, rfl⟩ := h
  unfold limit
  rw [← h1, dot_mv, dot_mv]
  change (∑ b, loss A v b * q b) ≤
    (∑ b, score A (negPart v) b * q b) + ∑ b, score A v b * u b
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  have h0 := mul_le_mul_of_nonneg_right
    (min_le_right (score A (posPart v) b) (score A (negPart v) b))
    (sub_nonneg.mpr (hu b).2)
  have h1' := mul_le_mul_of_nonneg_right
    (min_le_left (score A (posPart v) b) (score A (negPart v) b)) (hu b).1
  rw [score_diff A v b]
  unfold loss
  linarith only [h0, h1']

/-- A minimizing rule, with an interior choice on every tie. -/
def rate (s : ℝ) : ℝ := if s < 0 then 1 else if 0 < s then 0 else 1 / 2

def base (A : I → B → ℝ) (v : I → ℝ) (q : B → ℝ) : B → ℝ :=
  fun b => q b * rate (score A v b)

theorem rate_bounds (s : ℝ) : 0 ≤ rate s ∧ rate s ≤ 1 := by
  unfold rate
  split_ifs <;> constructor <;> norm_num

theorem base_answers (A : I → B → ℝ) (v : I → ℝ) (hq : ∀ b, 0 ≤ q b) :
    Answers A q (mv A (base A v q)) :=
  (answers_iff_randomized hq).mpr ⟨_, fun b => rate_bounds (score A v b), rfl⟩

/-- The identity is linear in q, so it also applies to signed changes in mass. -/
theorem base_loss (A : I → B → ℝ) (v : I → ℝ) (q : B → ℝ) :
    dot (loss A v) q = dot (negPart v) (mv A q) + dot v (mv A (base A v q)) := by
  rw [dot_mv, dot_mv]
  change (∑ b, loss A v b * q b) =
    (∑ b, score A (negPart v) b * q b) + ∑ b, score A v b * base A v q b
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  simp only [loss, base, rate, score_diff A v b]
  split_ifs with hneg hpos
  · rw [min_eq_left (sub_neg.mp hneg).le]
    ring
  · rw [min_eq_right (sub_pos.mp hpos).le]
    ring
  · have he := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [min_eq_left (sub_nonpos.mp he.le), he, sub_eq_zero.mp he]
    ring

theorem base_binding (v : I → ℝ) (h1 : mv A q = 1) :
    dot (loss A v) q = limit v (mv A (base A v q)) := by
  rw [base_loss, h1]
  rfl

end Binary

/-! ## A common radius for finitely many linear changes

The open cube includes perturbations of both signs. No normed-space
infrastructure or continuity assumptions on the acceptance sets are needed.
-/

def Around (P : (K → ℝ) → Prop) : Prop :=
  ∃ r > (0 : ℝ), ∀ t, (∀ k, |t k| < r) → P t

namespace Around
variable {P Q : (K → ℝ) → Prop}

theorem mono (h : Around P) (f : ∀ t, P t → Q t) : Around Q := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, fun t ht => f t (h t ht)⟩

theorem both (hp : Around P) (hq : Around Q) : Around (fun t => P t ∧ Q t) := by
  obtain ⟨r, hr, hp⟩ := hp
  obtain ⟨s, hs, hq⟩ := hq
  exact ⟨min r s, lt_min hr hs, fun t ht =>
    ⟨hp t fun k => (ht k).trans_le (min_le_left _ _),
     hq t fun k => (ht k).trans_le (min_le_right _ _)⟩⟩

theorem all {P : B → (K → ℝ) → Prop} (h : ∀ b, Around (P b)) :
    Around (fun t => ∀ b, P b t) := by
  classical
  suffices ∀ s : Finset B, Around (fun t => ∀ b ∈ s, P b t) by
    exact (this univ).mono fun _ hs b => hs b (mem_univ b)
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ _ b hb => False.elim (not_mem_empty b hb)⟩
  | @insert b s _ ih =>
    apply ((h b).both ih).mono
    intro t ht a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ht.1
    · exact ht.2 a ha

variable [Fintype K]

theorem small_dot (d : K → ℝ) {r : ℝ} (hr : 0 < r) :
    Around (fun t => |dot d t| < r) := by
  classical
  suffices ∀ s : Finset K, ∀ ε > (0 : ℝ),
      Around (fun t : K → ℝ => |∑ k ∈ s, d k * t k| < ε) from this univ r hr
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    exact ⟨1, zero_lt_one, fun _ _ => by simpa using hε⟩
  | @insert k s hk ih =>
    intro ε hε
    have term : Around (fun t : K → ℝ => |d k * t k| < ε / 2) := by
      by_cases hz : d k = 0
      · exact ⟨1, zero_lt_one, fun _ _ => by simpa [hz] using half_pos hε⟩
      · have hd := abs_pos.mpr hz
        refine ⟨ε / 2 / |d k|, div_pos (half_pos hε) hd, fun t ht => ?_⟩
        change |d k * t k| < ε / 2
        rw [abs_mul, mul_comm]
        exact (lt_div_iff hd).mp (ht k)
    apply (term.both (ih _ (half_pos hε))).mono
    intro t ht
    rw [sum_insert hk]
    exact (abs_add _ _).trans_lt ((add_lt_add ht.1 ht.2).trans_eq (add_halves ε))

theorem positive {a : ℝ} (ha : 0 < a) (d : K → ℝ) :
    Around (fun t => 0 < a + dot d t) := by
  apply (small_dot d ha).mono
  intro t ht
  rw [add_comm]
  exact neg_lt_iff_pos_add.mp (abs_lt.mp ht).1

end Around

variable [Fintype K]

/-- Apply several signed changes, with coefficient t k on change d k. -/
def mix (x : B → ℝ) (d : K → B → ℝ) (t : K → ℝ) : B → ℝ :=
  fun b => x b + dot (tr d b) t

theorem mv_mix (A : I → B → ℝ) (x : B → ℝ) (d : K → B → ℝ) (t : K → ℝ) :
    mv A (mix x d t) = mix (mv A x) (fun k => mv A (d k)) t := by
  funext i
  change dot (A i) (x + mv (tr d) t) = _
  rw [dot_add, dot_mv]
  have comm (k : K) : dot (d k) (A i) = dot (A i) (d k) := by
    simp only [dot, mul_comm]
  change dot (A i) x + dot (fun k => dot (d k) (A i)) t = _
  simp_rw [comm]
  rfl

theorem mix_step [DecidableEq K] (x : B → ℝ) (d : K → B → ℝ) (t : K → ℝ)
    (k : K) (s : ℝ) :
    mix x d (move t (fun l => if l = k then 1 else 0) s) = move (mix x d t) (d k) s := by
  funext b
  simp only [mix, move, dot_move, dot_unit, tr, add_assoc]

namespace Binary

/-- The full perpendicular subspace is generated by the tie indicators.
Coefficients are unrestricted real numbers and vanish off the ties. -/
def TiesSpan (A : I → B → ℝ) (v : I → ℝ) : Prop :=
  ∀ r, dot v r = 0 → ∃ z : B → ℝ, mv A z = r ∧ ∀ b, score A v b ≠ 0 → z b = 0

variable {A : I → B → ℝ} {v : I → ℝ}

/-- First-order correction on ties. The change is signed, with no box
constraints at this stage. -/
theorem lift_change (span : TiesSpan A v) {d : B → ℝ} {e : I → ℝ}
    (bal : mv A d = 0) (eq : dot (loss A v) d = dot v e) :
    ∃ u, mv A u = e ∧ ∀ b, score A v b ≠ 0 → u b = base A v d b := by
  have perp : dot v (e - mv A (base A v d)) = 0 := by
    rw [dot_sub, ← eq, base_loss, bal]
    simp [dot]
  obtain ⟨z, hz, off⟩ := span _ perp
  refine ⟨z + base A v d, ?_, fun b hb => by simp [off b hb]⟩
  funext i
  change dot (A i) _ = _
  rw [dot_add]
  change mv A z i + mv A (base A v d) i = _
  rw [hz, Pi.sub_apply, sub_add_cancel]

/-- On a tie, both answers initially have slack. Off a tie the conditional
rule is fixed, so only the class mass needs to remain positive. -/
theorem local_box {x : B → ℝ} (hx : ∀ b, 0 < x b)
    (d u : K → B → ℝ) (off : ∀ k b, score A v b ≠ 0 → u k b = base A v (d k) b) :
    Around (fun t => ∀ b, 0 ≤ mix (base A v x) u t b ∧
      mix (base A v x) u t b ≤ mix x d t b) := by
  apply Around.all
  intro b
  by_cases hb : score A v b = 0
  · have h₀ : 0 < base A v x b := by
      simp [base, rate, hb]
      exact hx b
    have h₁ : 0 < x b - base A v x b := by
      simp only [base, rate, hb, lt_self_iff_false, if_false, ← mul_div_assoc, mul_one]
      linarith only [hx b]
    apply ((Around.positive h₀ (tr u b)).both
      (Around.positive h₁ (tr d b - tr u b))).mono
    intro t ht
    refine ⟨ht.1.le, ?_⟩
    have sub : dot (tr d b - tr u b) t = dot (tr d b) t - dot (tr u b) t := by
      simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]
    have h := ht.2
    rw [sub] at h
    unfold mix
    linarith only [h]
  · apply (Around.positive (hx b) (tr d b)).mono
    intro t ht
    have eq : mix (base A v x) u t b = mix x d t b * rate (score A v b) := by
      simp only [mix, add_mul, base, dot, sum_mul, tr, off _ b hb]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [eq]
    obtain ⟨lo, hi⟩ := rate_bounds (score A v b)
    exact ⟨mul_nonneg ht.le lo, by simpa [mix] using mul_le_mul_of_nonneg_left hi ht.le⟩

/-- Simultaneous local feasibility for an arbitrary finite list of directions.
Directions on which this question need not be answered can be disabled. -/
theorem local_answers {x : B → ℝ} (hx : ∀ b, 0 < x b) (span : TiesSpan A v)
    (d : K → B → ℝ) (e : K → I → ℝ) (active : K → Prop)
    (bal : ∀ k, mv A (d k) = 0)
    (eq : ∀ k, active k → dot (loss A v) (d k) = dot v (e k)) :
    Around (fun t => (∀ k, ¬active k → t k = 0) →
      Answers A (mix x d t) (mix (mv A (base A v x)) e t)) := by
  classical
  have lift (k : K) : ∃ u, (active k → mv A u = e k) ∧
      ∀ b, score A v b ≠ 0 → u b = base A v (d k) b := by
    by_cases hk : active k
    · obtain ⟨u, hu, ho⟩ := lift_change span (bal k) (eq k hk)
      exact ⟨u, fun _ => hu, ho⟩
    · exact ⟨base A v (d k), fun h => (hk h).elim, fun _ _ => rfl⟩
  choose u hu ho using lift
  apply (local_box hx d u ho).mono
  intro t box zero
  refine ⟨_, box, ?_⟩
  rw [mv_mix]
  funext i
  simp only [mix, tr, dot]
  congr 1
  apply sum_congr rfl
  intro k _
  by_cases h : active k
  · rw [hu k h]
  · simp [zero k h]

end Binary

/-! ## A fixed encoder and a varying menu -/

structure Encoder (I B : Type*) [Fintype B] where
  encode : (B → ℝ) → ℝ → Prop
  A : I → B → ℝ
  beta : B → ℝ
  W : ℝ
  intercept : ℝ
  scale : 0 < W
  balance : ∀ q c, encode q c → mv A q = 1
  support : ∀ q c, encode q c → intercept ≤ W * c + dot beta q

namespace Encoder
variable (E : Encoder I B)

def Attains (q : B → ℝ) (c : ℝ) : Prop :=
  E.encode q c ∧ E.W * c + dot E.beta q = E.intercept

/-- Local equality of the encoder price on the affine mass plane. -/
def Local (x : B → ℝ) : Prop :=
  Around (fun d => mv E.A d = 0 → ∃ c, E.Attains (x + d) c)

variable {E} {x : B → ℝ}

theorem Local.along (h : E.Local x) (d : K → B → ℝ) (bal : ∀ k, mv E.A (d k) = 0) :
    Around (fun t => ∃ c, E.Attains (mix x d t) c) := by
  obtain ⟨r, hr, hh⟩ := h
  have close : Around (fun t => ∀ b, |dot (tr d b) t| < r) :=
    Around.all fun b => Around.small_dot _ hr
  apply close.mono
  intro t ht
  apply hh (mv (tr d) t) ht
  funext i
  change dot (E.A i) (mv (tr d) t) = 0
  rw [dot_mv]
  have zero (k : K) : mv (tr (tr d)) (E.A i) k = 0 := by
    have hi : dot (E.A i) (d k) = 0 := congrFun (bal k) i
    simpa only [dot, mv, tr, mul_comm] using hi
  simp [dot, zero]

end Encoder

namespace Binary
variable (E : Encoder I B) (v : J → I → ℝ) (w : J → ℝ)

def rows (A : I → B → ℝ) (v : J → I → ℝ) : J → B → ℝ :=
  fun j => loss A (v j)

def menu (p : J → I → ℝ) : Menu I B J where
  encode := E.encode
  accept := fun j q => Answers E.A q (p j)
  A := E.A
  N := rows E.A v
  limit := fun j => limit (v j) (p j)
  beta := E.beta
  w := w
  W := E.W
  intercept := E.intercept

def center (x : B → ℝ) : J → I → ℝ := fun j => mv E.A (base E.A (v j) x)

theorem menu_laws (p : J → I → ℝ) (hw : ∀ j, 0 < w j)
    (expansion : E.beta = mv (tr (rows E.A v)) w) : (menu E v w p).Laws where
  scale := E.scale
  weights := hw
  expansion := expansion
  balance := E.balance
  support := E.support
  loss := fun _ j h h1 => loss_bound (v j) h1 h

/-! Each (j, some i) changes one answer probability. The extra coordinate
(j, none) permits an independent excess over the bound of question j. -/

variable [DecidableEq I] [DecidableEq J] [DecidableEq B]

def direction (R : Inverse E.A (rows E.A v)) : J × Option I → B → ℝ
  | (j, none) => R.D j
  | (j, some i) => fun b => v j i * R.D j b

def target (j : J) (k : J × Option I) (i : I) : ℝ :=
  if (j, some i) = k then 1 else 0

theorem direction_balance (R : Inverse E.A (rows E.A v)) (k : J × Option I) :
    mv E.A (direction E v R k) = 0 := by
  rcases k with ⟨j, _ | i⟩
  · exact R.conserve j
  · funext a
    have h : dot (E.A a) (R.D j) = 0 := congrFun (R.conserve j) a
    change dot (E.A a) (fun b => v j i * R.D j b) = 0
    simp only [dot, mul_left_comm (E.A a _) (v j i), ← mul_sum]
    exact mul_eq_zero_of_right _ h

theorem direction_loss (R : Inverse E.A (rows E.A v)) (j : J)
    (k : J × Option I) (hk : k ≠ (j, none)) :
    dot (loss E.A (v j)) (direction E v R k) = dot (v j) (target j k) := by
  have unit (l : J) : dot (loss E.A (v j)) (R.D l) = if j = l then 1 else 0 :=
    congrFun (R.select l) j
  rcases k with ⟨l, _ | i⟩
  · have ne : j ≠ l := by rintro rfl; exact hk rfl
    rw [direction, unit]
    simp [target, dot, ne]
  · have scale : dot (loss E.A (v j)) (direction E v R (l, some i)) =
        v l i * dot (loss E.A (v j)) (R.D l) := by
      simp only [direction, dot, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [scale, unit]
    by_cases he : j = l
    · subst l
      simp [target, dot]
    · simp [target, dot, he]

def param (p : J → I → ℝ) : J × Option I → ℝ
  | (_, none) => 0
  | (j, some i) => p j i

theorem targets_eq (p₀ p : J → I → ℝ) (j : J) :
    mix (p₀ j) (target j) (param (p - p₀)) = p j := by
  funext i
  simp [mix, tr, dot, target, param]

theorem binding_mix {x : B → ℝ} (h1 : mv E.A x = 1)
    (R : Inverse E.A (rows E.A v)) (p : J → I → ℝ) :
    let t := param (p - center E v x)
    mv (rows E.A v) (mix x (direction E v R) t) = fun j => limit (v j) (p j) := by
  intro t
  rw [mv_mix]
  funext j
  change dot (loss E.A (v j)) x +
    (∑ k, dot (loss E.A (v j)) (direction E v R k) * t k) = limit (v j) (p j)
  have change_sum :
      (∑ k, dot (loss E.A (v j)) (direction E v R k) * t k) =
      dot (v j) (mv (tr (target j)) t) := by
    rw [dot_mv]
    apply sum_congr rfl
    intro k _
    by_cases hk : k = (j, none)
    · subst k
      simp [t, param]
    · rw [direction_loss E v R j k hk]
      simp only [dot, mv, tr, mul_comm]
  rw [change_sum, base_binding _ h1]
  unfold limit
  rw [add_assoc, ← dot_add]
  have hp : mv E.A (base E.A (v j) x) + mv (tr (target j)) t = p j :=
    targets_eq (center E v x) p j
  rw [hp]

/-- Every question whose deletion coordinate is zero can actually be
answered. The same cube works for all encoders and decoders used below. -/
theorem joint_realization {x : B → ℝ} (hx : ∀ b, 0 < x b)
    (loc : E.Local x) (R : Inverse E.A (rows E.A v))
    (span : ∀ j, TiesSpan E.A (v j)) :
    Around (fun t : J × Option I → ℝ =>
      (∃ c, E.Attains (mix x (direction E v R) t) c) ∧
      ∀ j, t (j, none) = 0 → Answers E.A (mix x (direction E v R) t)
        (mix (center E v x j) (target j) t)) := by
  apply (loc.along (direction E v R) (direction_balance E v R)).both
  apply Around.all
  intro j
  apply (local_answers hx (span j) (direction E v R) (target j)
    (fun k => k ≠ (j, none)) (direction_balance E v R) (direction_loss E v R j)).mono
  intro t ht hj
  apply ht
  intro k hk
  rw [not_not.mp hk]
  exact hj

/-- A whole cube of menus is certified. Even the size of the feasible
deletion step can be chosen uniformly throughout this cube. -/
theorem neighborhood {x : B → ℝ} (hx : ∀ b, 0 < x b) (h1 : mv E.A x = 1)
    (loc : E.Local x) (R : Inverse E.A (rows E.A v))
    (span : ∀ j, TiesSpan E.A (v j))
    (hw : ∀ j, 0 < w j) (expansion : E.beta = mv (tr (rows E.A v)) w) :
    ∃ r > (0 : ℝ), ∀ p : J → I → ℝ, (∀ j i, |p j i - center E v x j i| < r) →
      ∃ q c, (menu E v w p).Tight q c ∧ (menu E v w p).Certificate q c ∧
        ∀ (j : J) (s : ℝ), 0 < s → s < r →
          (menu E v w p).Feasible {i | i ≠ j}
            (move q (R.D j) s) (c - s * w j / E.W) := by
  obtain ⟨r, hr, good⟩ := joint_realization E v hx loc R span
  refine ⟨r, hr, ?_⟩
  intro p hp
  let t := param (p - center E v x)
  let q := mix x (direction E v R) t
  have small : ∀ k, |t k| < r := by
    rintro ⟨j, _ | i⟩
    · simpa [t, param] using hr
    · exact hp j i
  obtain ⟨⟨c, enc, plane⟩, answers⟩ := good t small
  have tight : (menu E v w p).Tight q c := by
    refine ⟨enc, ?_, plane, binding_mix E v h1 R p⟩
    intro j
    have h := answers j rfl
    dsimp only [t] at h
    rw [targets_eq] at h
    exact h
  have step (j : J) (s : ℝ) (hs : 0 < s) (hsr : s < r) :
      ∃ f, E.Attains (move q (R.D j) s) f ∧
        ∀ i, i ≠ j → Answers E.A (move q (R.D j) s) (p i) := by
    let t' := move t (fun k => if k = (j, none) then 1 else 0) s
    have small' (k) : |t' k| < r := by
      by_cases hk : k = (j, none)
      · subst k
        simpa [t', move, t, param, abs_of_pos hs] using hsr
      · simpa [t', move, hk] using small k
    have h := good t' small'
    dsimp only [t'] at h
    rw [mix_step, direction] at h
    obtain ⟨⟨f, hf⟩, ha⟩ := h
    refine ⟨f, hf, ?_⟩
    intro i hi
    have ans := ha i (by simp [move, t, param, hi])
    have fixed : target i (j, none) = (0 : I → ℝ) := by
      funext a
      simp [target]
    rw [mix_step, fixed] at ans
    dsimp only [t] at ans
    rw [targets_eq] at ans
    have still : move (p i) 0 s = p i := by funext a; simp [move]
    rw [still] at ans
    exact ans
  have laws := menu_laws E v w p hw expansion
  refine ⟨q, c, tight, Menu.certificate laws tight R ?_, ?_⟩
  · intro j
    obtain ⟨f, ⟨he, heq⟩, ha⟩ := step j _ (half_pos hr) (half_lt_self hr)
    exact ⟨_, half_pos hr, f, he, heq, ha⟩
  · intro j s hs hsr
    obtain ⟨f, ⟨he, heq⟩, ha⟩ := step j s hs hsr
    have cost : f = c - s * w j / E.W := Menu.deletion_cost laws tight R j s heq
    rw [← cost]
    exact ⟨he, ha⟩

/-- Shrink the cube by half. Nonnegative incidence and the mass equations
then guarantee strictly positive probabilities of both answers everywhere. -/
theorem interior {x : B → ℝ} (hx : ∀ b, 0 < x b) (h1 : mv E.A x = 1)
    (loc : E.Local x) (R : Inverse E.A (rows E.A v))
    (span : ∀ j, TiesSpan E.A (v j))
    (hw : ∀ j, 0 < w j) (expansion : E.beta = mv (tr (rows E.A v)) w)
    (nonneg : ∀ i b, 0 ≤ E.A i b) :
    ∃ r > (0 : ℝ), ∀ p : J → I → ℝ, (∀ j i, |p j i - center E v x j i| < r) →
      (∀ j i, 0 < p j i ∧ p j i < 1) ∧
      ∃ q c, (menu E v w p).Tight q c ∧ (menu E v w p).Certificate q c := by
  obtain ⟨r, hr, cube⟩ := neighborhood E v w hx h1 loc R span hw expansion
  have half := half_pos hr
  refine ⟨r / 2, half, ?_⟩
  intro p hp
  obtain ⟨q, c, tight, cert, _⟩ := cube p fun j i => (hp j i).trans (half_lt_self hr)
  refine ⟨?_, q, c, tight, cert⟩
  intro j i
  have bound (s : ℝ) (lo : -(r / 2) ≤ s) (hi : s ≤ r / 2) :
      0 ≤ p j i + s ∧ p j i + s ≤ 1 := by
    have inside (l : J) (a : I) : |p l a + s - center E v x l a| < r := by
      obtain ⟨hl, hu⟩ := abs_lt.mp (hp l a)
      exact abs_lt.mpr ⟨by linarith only [hl, lo], by linarith only [hu, hi]⟩
    obtain ⟨y, f, h, _⟩ := cube (fun l a => p l a + s) inside
    exact probability_bounds nonneg (E.balance y f h.code) (h.answers j) i
  have lower := (bound _ le_rfl (neg_le_self half.le)).1
  have upper := (bound _ (neg_le_self half.le) le_rfl).2
  constructor <;> linarith only [lower, upper, half]

end Binary


/-! ## Finite mixtures of codes

The lower support inequality can be checked one deterministic code at a
time. For local equality only the positive support of one mixture matters.
The model may include other codes with slack and zero initial probability.
-/

theorem dot_const (a : I → ℝ) (s : ℝ) :
    dot a (fun _ => s) = dot a 1 * s := by
  simp [dot, sum_mul]

theorem const_dot (s : ℝ) (m : K → ℝ) :
    dot (fun _ => s) m = s * dot 1 m := by
  simp [dot, mul_sum]

theorem dot_mix (a x : B → ℝ) (d : K → B → ℝ) (t : K → ℝ) :
    dot a (mix x d t) = dot a x + dot (fun k => dot a (d k)) t :=
  congrFun (mv_mix (fun _ : Unit => a) x d t) ()

def Distribution (m : K → ℝ) : Prop := (∀ k, 0 ≤ m k) ∧ dot 1 m = 1

/-- A column is one code. The input weight vector a supports the maximum
of the expected lengths, and the intercept bounds each weighted code. -/
structure Codebook (I B K : Type*) [Fintype I] [Fintype B] where
  A : I → B → ℝ
  blocks : B → K → ℝ
  len : I → K → ℝ
  a : I → ℝ
  beta : B → ℝ
  intercept : ℝ
  weights : ∀ i, 0 ≤ a i
  scale : 0 < dot a 1
  cover : ∀ k, mv A (tr blocks k) = 1
  lower : ∀ k, intercept ≤ dot (tr len k) a + dot (tr blocks k) beta

namespace Codebook
variable (C : Codebook I B K)

def value (k : K) : ℝ := dot (tr C.len k) C.a + dot (tr C.blocks k) C.beta

def Encodes (q : B → ℝ) (c : ℝ) : Prop :=
  ∃ m, Distribution m ∧ mv C.blocks m = q ∧ ∀ i, mv C.len m i ≤ c

theorem weighted (m : K → ℝ) : dot C.value m =
    dot C.a (mv C.len m) + dot C.beta (mv C.blocks m) := by
  rw [dot_mv, dot_mv]
  simp only [value, mv, dot, add_mul, sum_add_distrib]

theorem balance {q : B → ℝ} {c : ℝ} (enc : C.Encodes q c) : mv C.A q = 1 := by
  obtain ⟨m, hm, rfl, _⟩ := enc
  funext i
  change dot (C.A i) (mv C.blocks m) = 1
  rw [dot_mv]
  have cover : mv (tr C.blocks) (C.A i) = 1 := by
    funext k
    have hi : dot (C.A i) (tr C.blocks k) = 1 := congrFun (C.cover k) i
    simpa only [mv, dot, mul_comm] using hi
  rw [cover, hm.2]

theorem support {q : B → ℝ} {c : ℝ} (enc : C.Encodes q c) :
    C.intercept ≤ dot C.a 1 * c + dot C.beta q := by
  obtain ⟨m, hm, rfl, budget⟩ := enc
  calc
    C.intercept = dot (fun _ => C.intercept) m := by rw [const_dot, hm.2, mul_one]
    _ ≤ dot C.value m :=
      sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (C.lower k) (hm.1 k)
    _ = dot C.a (mv C.len m) + dot C.beta (mv C.blocks m) := C.weighted m
    _ ≤ dot C.a 1 * c + dot C.beta (mv C.blocks m) := by
      rw [← dot_const]
      exact add_le_add (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (budget i) (C.weights i)) le_rfl

def encoder : Encoder I B where
  encode := C.Encodes
  A := C.A
  W := dot C.a 1
  beta := C.beta
  intercept := C.intercept
  scale := C.scale
  balance := fun _ _ => C.balance
  support := fun _ _ => C.support

theorem attains {m : K → ℝ} {c : ℝ} (hm : Distribution m)
    (equal : mv C.len m = fun _ => c)
    (tight : ∀ k, m k ≠ 0 → C.value k = C.intercept) :
    C.encoder.Attains (mv C.blocks m) c := by
  refine ⟨⟨m, hm, rfl, fun i => (congrFun equal i).le⟩, ?_⟩
  change dot C.a 1 * c + dot C.beta (mv C.blocks m) = C.intercept
  rw [← dot_const, ← equal, ← C.weighted]
  calc
    dot C.value m = dot (fun _ => C.intercept) m := by
      apply sum_congr rfl
      intro k _
      by_cases hk : m k = 0
      · simp [hk]
      · rw [tight k hk]
    _ = C.intercept := by rw [const_dot, hm.2, mul_one]

variable [DecidableEq B] [DecidableEq J]
variable {N : J → B → ℝ}

/-- Data to check by finite linear algebra on the codes used at the center.
No required amount of improvement occurs in these hypotheses. -/
structure Lift (R : Inverse C.A N) (m : K → ℝ) where
  cost : ℝ
  z : J → K → ℝ
  g : J → ℝ
  dist : Distribution m
  equal : mv C.len m = fun _ => cost
  tight : ∀ k, m k ≠ 0 → C.value k = C.intercept
  supported : ∀ k, m k = 0 → ∀ j, z j k = 0
  total : ∀ j, dot 1 (z j) = 0
  classes : ∀ j, mv C.blocks (z j) = R.D j
  uniform : ∀ j, mv C.len (z j) = fun _ => g j

variable {C}
variable {R : Inverse C.A N} {m : K → ℝ}

theorem Lift.along (L : C.Lift R m) :
    Around (fun t => ∃ c, C.encoder.Attains (mix (mv C.blocks m) R.D t) c) := by
  have signs : Around (fun t => ∀ k, 0 ≤ mix m L.z t k ∧
      (m k = 0 → mix m L.z t k = 0)) := by
    apply Around.all
    intro k
    rcases (L.dist.1 k).eq_or_lt with hk | hk
    · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
      have zero : mix m L.z t k = 0 := by
        simp [mix, tr, dot, L.supported k hk.symm, hk.symm]
      exact ⟨zero.ge, fun _ => zero⟩
    · apply (Around.positive hk (tr L.z k)).mono
      exact fun _ ht => ⟨ht.le, fun he => (hk.ne' he).elim⟩
  apply signs.mono
  intro t ht
  have hq : mv C.blocks (mix m L.z t) = mix (mv C.blocks m) R.D t := by
    rw [mv_mix, funext L.classes]
  refine ⟨L.cost + dot L.g t, ?_⟩
  rw [← hq]
  apply C.attains
  · refine ⟨fun k => (ht k).1, ?_⟩
    rw [dot_mix, L.dist.2, funext L.total]
    simp [dot]
  · rw [mv_mix, L.equal, funext L.uniform]
    rfl
  · exact fun k h => L.tight k fun hz => h ((ht k).2 hz)

/-- Every sufficiently small balanced change, including all singleton
components, is realized by a nonnegative mixture with equal input costs. -/
theorem Lift.local_plane (L : C.Lift R m) : C.encoder.Local (mv C.blocks m) := by
  obtain ⟨r, hr, along⟩ := L.along
  have close : Around (fun d => ∀ j, |dot (N j) d| < r) :=
    Around.all fun j => Around.small_dot _ hr
  apply close.mono
  intro d hd bal
  have zero : mv C.A d = 0 := bal
  have freq : mv C.blocks m + d = mix (mv C.blocks m) R.D (mv N d) := by
    funext b
    have ident := R.reconstruct d b
    rw [zero] at ident
    have h0 : dot (tr R.U b) 0 = 0 := by simp [dot]
    rw [h0, add_zero] at ident
    exact congrArg (mv C.blocks m b + ·) ident.symm
  rw [freq]
  exact along (mv N d) hd

/-- End-to-end version for a finite codebook. Its input data contain no
local price or decoder feasibility assumption. -/
theorem binary_menu [DecidableEq I]
    (v : J → I → ℝ) (w : J → ℝ)
    (S : Inverse C.A (Binary.rows C.A v)) (L : C.Lift S m)
    (positive : ∀ b, 0 < mv C.blocks m b) (nonneg : ∀ i b, 0 ≤ C.A i b)
    (span : ∀ j, Binary.TiesSpan C.A (v j)) (hw : ∀ j, 0 < w j)
    (expansion : C.beta = mv (tr (Binary.rows C.A v)) w) :
    ∃ r > (0 : ℝ), ∀ p : J → I → ℝ,
      (∀ j i, |p j i - Binary.center C.encoder v (mv C.blocks m) j i| < r) →
      (∀ j i, 0 < p j i ∧ p j i < 1) ∧
      ∃ q c, (Binary.menu C.encoder v w p).Tight q c ∧
        (Binary.menu C.encoder v w p).Certificate q c := by
  have h1 := C.balance (q := mv C.blocks m) (c := L.cost)
    ⟨m, L.dist, rfl, fun i => (congrFun L.equal i).le⟩
  exact Binary.interior C.encoder v w positive h1 L.local_plane S span hw expansion nonneg

/-- At the nominal menu the unique frequencies and the optimal price are
those of the supplied mixture, including its singleton frequencies. -/
theorem center_certificate [DecidableEq I]
    (v : J → I → ℝ) (w : J → ℝ)
    (S : Inverse C.A (Binary.rows C.A v)) (L : C.Lift S m)
    (positive : ∀ b, 0 < mv C.blocks m b)
    (span : ∀ j, Binary.TiesSpan C.A (v j)) (hw : ∀ j, 0 < w j)
    (expansion : C.beta = mv (tr (Binary.rows C.A v)) w) :
    (Binary.menu C.encoder v w (Binary.center C.encoder v (mv C.blocks m))).Certificate
      (mv C.blocks m) L.cost := by
  let x := mv C.blocks m
  let p := Binary.center C.encoder v x
  have h := C.attains L.dist L.equal L.tight
  have h1 := C.balance h.1
  have tight : (Binary.menu C.encoder v w p).Tight x L.cost :=
    ⟨h.1, fun j => Binary.base_answers C.A (v j) (fun b => (positive b).le),
     h.2, funext fun j => Binary.base_binding (v j) h1⟩
  obtain ⟨r, hr, cube⟩ :=
    Binary.neighborhood C.encoder v w positive h1 L.local_plane S span hw expansion
  obtain ⟨q, c, _, cert, _⟩ := cube p (by intro j i; simpa [p, x] using hr)
  have eq := cert.least.unique (Menu.optimal (Binary.menu_laws C.encoder v w p hw expansion) tight)
  subst c
  have same := cert.unique x ⟨tight.code, fun j _ => tight.answers j⟩
  rw [← same] at cert
  exact cert

end Codebook

/-! ## Why equality alone fails

Three inputs share one class. The test compares the first two inputs.
Changing just the third target by any nonzero amount preserves equality
and cannot be implemented. This concerns a single decoder test in isolation.
-/
namespace Obstruction

def incidence : Option Bool → Unit → ℝ := fun _ _ => 1

def compareTwo : Option Bool → ℝ
  | some true => 1
  | some false => -1
  | none => 0

def requested (t : ℝ) : Option Bool → ℝ
  | some _ => 1 / 2
  | none => 1 / 2 + t

theorem equality_without_answers (t : ℝ) (ht : t ≠ 0) (small : |t| < 1 / 2) :
    mv incidence 1 = 1 ∧ (∀ i, 0 < requested t i ∧ requested t i < 1) ∧
    dot (Binary.loss incidence compareTwo) 1 = Binary.limit compareTwo (requested t) ∧
    ¬ Binary.Answers incidence 1 (requested t) ∧ ¬ Binary.TiesSpan incidence compareTwo := by
  have constant (u : Unit → ℝ) : mv incidence u none = mv incidence u (some true) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [mv, dot, incidence]
  · intro i
    obtain ⟨lo, hi⟩ := abs_lt.mp small
    cases i <;> simp only [requested] <;> constructor <;> linarith only [lo, hi]
  · norm_num [Binary.loss, Binary.score, mv, tr, dot, Binary.limit, Binary.posPart,
      Binary.negPart, compareTwo, requested, incidence, Fintype.sum_option, Fintype.sum_bool]
  · rintro ⟨u, _, hu⟩
    have h := constant u
    rw [hu] at h
    simp only [requested] at h
    exact ht (by linarith only [h])
  · intro span
    let r : Option Bool → ℝ := fun i => if i = none then 1 else 0
    have perp : dot compareTwo r = 0 := by
      simp [dot, compareTwo, r, Fintype.sum_option, Fintype.sum_bool]
    obtain ⟨u, hu, _⟩ := span r perp
    have h := constant u
    rw [hu] at h
    simp [r] at h

end Obstruction

#print axioms Menu.gap
#print axioms Menu.unique_frequencies
#print axioms Menu.certificate
#print axioms Binary.answers_iff_randomized
#print axioms Binary.loss_bound
#print axioms Binary.local_answers
#print axioms Binary.neighborhood
#print axioms Binary.interior
#print axioms Codebook.support
#print axioms Codebook.Lift.local_plane
#print axioms Codebook.binary_menu
#print axioms Codebook.center_certificate
#print axioms Obstruction.equality_without_answers

end BinaryMenu
end
