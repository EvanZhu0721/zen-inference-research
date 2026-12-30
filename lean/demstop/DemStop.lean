import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace DemStop

/-!
Finite virtual pilots, stopped costs and a high-bit-first prefix cache.
See monograph/review/demjoint/proof.md §5. All expectations are finite sums.
-/

structure Law (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : ∑ ω, mass ω = 1

variable {Ω H : Type*} [Fintype Ω]

namespace Law

variable (P : Law Ω) (f g : Ω → ℝ) (c : ℝ)

def avg (f : Ω → ℝ) := ∑ ω, P.mass ω * f ω

theorem mono (h : ∀ ω, f ω ≤ g ω) : P.avg f ≤ P.avg g :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

@[simp] theorem const : P.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, P.total, one_mul]

theorem add : P.avg (fun ω => f ω + g ω) = P.avg f + P.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub : P.avg (fun ω => f ω - g ω) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem scale : P.avg (fun ω => c * f ω) = c * P.avg f := by
  simp only [avg, mul_sum, mul_left_comm c]

theorem exchange {ι : Type*} (s : Finset ι) (u : ι → Ω → ℝ) :
    P.avg (fun ω => ∑ j ∈ s, u j ω) = ∑ j ∈ s, P.avg (u j) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem sq_avg_le : (P.avg f) ^ 2 ≤ P.avg (fun ω => f ω ^ 2) := by
  have h := P.mono (fun _ => 0) (fun ω => f ω ^ 2 - 2 * P.avg f * f ω + P.avg f ^ 2)
    fun ω => by dsimp only; linarith only [sq_nonneg (f ω - P.avg f)]
  rw [P.const, P.add, P.const, P.sub, P.scale] at h
  linarith

end Law

/-- A deterministic table on complete virtual histories. The label at j describes
the information available strictly before the pilot at j. -/
structure Table (Ω H : Type*) where
  before : ℕ → Ω → H
  pass : ℕ → Ω → Bool
  a : ℕ → Ω → ℝ
  b : ℕ → Ω → ℝ
  s : ℕ → Ω → ℝ

namespace Table

variable (X : Table Ω H) (K : ℕ)

/-- Only the old pass decisions need to be recoverable from the label. -/
def Records : Prop :=
  ∀ j, j < K → ∀ ω ν, X.before j ω = X.before j ν →
    ∀ t, t < j → X.pass t ω = X.pass t ν

structure Update : Prop where
  start : ∀ ω, X.a 0 ω = 0
  step : ∀ j, j < K → ∀ ω, X.a (j+1) ω = if X.pass j ω then X.b j ω else X.a j ω

def gap (j : ℕ) (ω : Ω) : ℝ :=
  (if X.pass j ω then X.b j ω ^ 2 + X.s j ω ^ 2 - X.a j ω ^ 2 / 2 else 0) - 160

def fee (j : ℕ) (ω : Ω) : ℝ :=
  if X.pass j ω then X.a j ω ^ 2 / 2 + X.s j ω ^ 2 else 0

def energy (j : ℕ) (ω : Ω) : ℝ :=
  if X.pass j ω then X.a j ω ^ 2 + X.b j ω ^ 2 + X.s j ω ^ 2 else 0

def bill (n : ℕ) (ω : Ω) : ℝ :=
  X.a n ω ^ 2 + ∑ j ∈ range n, X.fee j ω

/-- The multiplier for row j is constant on each pre-row cell. -/
structure Stop (σ : Ω → ℕ) : Prop where
  bound : ∀ ω, σ ω < K
  known : ∀ j, j < K → ∀ ω ν, X.before j ω = X.before j ν → (j ≤ σ ω ↔ j ≤ σ ν)

structure First (i : ℕ) (σ : Ω → ℕ) : Prop where
  bound : ∀ ω, σ ω < K
  after : ∀ ω, i ≤ σ ω
  hit : ∀ ω, X.pass (σ ω) ω = true
  early : ∀ ω j, i ≤ j → j < σ ω → X.pass j ω = false

variable {X K} {i : ℕ} {σ : Ω → ℕ}

theorem exists_first (reach : ∀ ω, ∃ j, i ≤ j ∧ j < K ∧ X.pass j ω = true) :
    ∃ σ, X.First K i σ := by
  refine ⟨fun ω => Nat.find (reach ω), fun ω => (Nat.find_spec (reach ω)).2.1,
    fun ω => (Nat.find_spec (reach ω)).1, fun ω => (Nat.find_spec (reach ω)).2.2, ?_⟩
  intro ω j hij hj
  have hjK := lt_trans hj (Nat.find_spec (reach ω)).2.1
  exact Bool.eq_false_iff.mpr fun h => Nat.find_min (reach ω) hj ⟨hij, hjK, h⟩

theorem First.stop (F : X.First K i σ) (R : X.Records K) : X.Stop K σ := by
  refine ⟨F.bound, ?_⟩
  have transfer : ∀ j, j < K → ∀ ω ν, X.before j ω = X.before j ν →
      j ≤ σ ω → j ≤ σ ν := by
    intro j hj ω ν eq hw
    by_contra! hv
    have h := R j hj ω ν eq _ hv
    rw [F.hit, F.early ω _ (F.after ν) (lt_of_lt_of_le hv hw)] at h
    contradiction
  exact fun j hj ω ν eq => ⟨transfer j hj ω ν eq, transfer j hj ν ω eq.symm⟩

variable [DecidableEq H] (P : Law Ω)

/-- (Q) in unnormalized form on every pre-pilot cell, including null cells. -/
def Q (X : Table Ω H) (K : ℕ) : Prop :=
  ∀ j, j < K → ∀ h, P.avg (fun ω => if X.before j ω = h then X.gap j ω else 0) ≤ 0

variable {P} [Fintype H]

/-- The only step at which predictability is needed. -/
theorem gated_Q (q : Q P X K) (S : X.Stop K σ) {j : ℕ} (hj : j < K) :
    P.avg (fun ω => if j ≤ σ ω then X.gap j ω else 0) ≤ 0 := by
  classical
  let A (h : H) := ∃ ν, X.before j ν = h ∧ j ≤ σ ν
  let f (h : H) (ω : Ω) := if A h then
    (if X.before j ω = h then X.gap j ω else 0) else 0
  have split : (fun ω => if j ≤ σ ω then X.gap j ω else 0) =
      (fun ω => ∑ h, f h ω) := by
    funext ω
    have e : A (X.before j ω) ↔ j ≤ σ ω := by
      constructor
      · rintro ⟨ν, he, hn⟩
        exact (S.known j hj ν ω he).mp hn
      · exact fun hw => ⟨ω, rfl, hw⟩
    rw [sum_eq_single (X.before j ω)]
    · simp [f, e]
    · intro h _ hn
      simp [f, Ne.symm hn]
    · simp
  rw [split, P.exchange]
  apply sum_nonpos
  intro h _
  by_cases ha : A h
  · simpa only [f, if_pos ha] using q j hj h
  · simp [f, ha]

theorem stopped_Q (q : Q P X K) (S : X.Stop K σ) :
    P.avg (fun ω => ∑ j ∈ range (σ ω + 1), X.gap j ω) ≤ 0 := by
  let f (j : ℕ) (ω : Ω) := if j ≤ σ ω then X.gap j ω else 0
  have e : (fun ω => ∑ j ∈ range (σ ω + 1), X.gap j ω) =
      (fun ω => ∑ j ∈ range K, f j ω) := by
    funext ω
    have h : (range K).filter (fun j => j ≤ σ ω) = range (σ ω + 1) := by
      ext j
      have := S.bound ω
      simp only [mem_filter, mem_range]
      omega
    rw [← h, sum_filter]
  rw [e, P.exchange]
  exact sum_nonpos fun _ hj => gated_Q q S (mem_range.mp hj)

/-- The potential is evaluated after the last paid row. -/
theorem telescope (u : X.Update K) (ω : Ω) {n : ℕ} (hn : n ≤ K) :
    X.bill n ω = (∑ j ∈ range n, X.gap j ω) + 160 * n := by
  induction n with
  | zero => simp [bill, u.start]
  | succ n ih =>
    specialize ih (by omega)
    unfold bill at ih ⊢
    rw [sum_range_succ, sum_range_succ, u.step n hn]
    cases h : X.pass n ω <;> simp only [fee, gap, h, Bool.false_eq_true,
      ite_false, ite_true, Nat.cast_add, Nat.cast_one] at ih ⊢ <;> linarith

/-- The exact slack in the factor-four step, on each path. -/
theorem energy_identity (u : X.Update K) (ω : Ω) {n : ℕ} (hn : n ≤ K) :
    (∑ j ∈ range n, X.energy j ω) + 3 * (X.a n ω ^ 2 +
      ∑ j ∈ range n, if X.pass j ω then X.s j ω ^ 2 else 0) = 4 * X.bill n ω := by
  induction n with
  | zero => simp [bill, u.start]
  | succ n ih =>
    specialize ih (by omega)
    unfold bill at ih ⊢
    simp only [sum_range_succ, u.step n hn]
    cases h : X.pass n ω <;> simp only [energy, fee, h, Bool.false_eq_true,
      ite_false, ite_true] at ih ⊢ <;> linarith

theorem V1 (u : X.Update K) (q : Q P X K) (S : X.Stop K σ) :
    P.avg (fun ω => X.bill (σ ω + 1) ω) ≤ 160 * P.avg (fun ω => (σ ω + 1 : ℕ)) := by
  have e := funext fun ω => telescope u ω (Nat.succ_le_of_lt (S.bound ω))
  rw [e, P.add, P.scale]
  exact add_le_of_nonpos_left (stopped_Q q S)

theorem V2 (u : X.Update K) (q : Q P X K) (S : X.Stop K σ) :
    P.avg (fun ω => ∑ j ∈ range (σ ω + 1), X.energy j ω) ≤
      640 * P.avg (fun ω => (σ ω + 1 : ℕ)) := by
  apply le_trans (b := P.avg (fun ω => 4 * X.bill (σ ω + 1) ω))
  · apply P.mono
    intro ω
    have e := energy_identity u ω (Nat.succ_le_of_lt (S.bound ω))
    have h : 0 ≤ ∑ j ∈ range (σ ω + 1), if X.pass j ω then X.s j ω ^ 2 else 0 := by
      apply sum_nonneg
      intro j _
      split <;> positivity
    linarith [sq_nonneg (X.a (σ ω + 1) ω)]
  · rw [P.scale]
    linarith [V1 u q S]

end Table

/-! ### A family where selecting the passing row breaks (Q) -/
namespace Selection

/-- The two histories agree before row zero. Row one always passes. -/
def pilots (r : ℝ) : Table Bool Bool where
  before j ω := if j = 0 then false else ω
  pass j ω := if j = 0 then ω else true
  a _ _ := 0
  b _ _ := 0
  s j _ := if j = 0 then r else 0

def row (ω : Bool) : ℕ := if ω then 0 else 1

def coin (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1) : Law Bool where
  mass ω := if ω then p else 1 - p
  nonneg ω := by cases ω <;> simp [hp, hu]
  total := by simp [Fintype.sum_bool]

/-- Failure of the selected-cell inequality despite correct pre-row bounds. -/
def Violation (r p : ℝ) : Prop :=
  ∃ P : Law Bool, P.mass true = p ∧ (pilots r).Records 2 ∧ (pilots r).Update 2 ∧
    (pilots r).First 2 0 row ∧ Table.Q P (pilots r) 2 ∧
    ¬ (∀ ω ν, (pilots r).before 0 ω = (pilots r).before 0 ν →
        (row ω = 0 ↔ row ν = 0)) ∧
    0 < P.avg (fun ω => if row ω = 0 then (pilots r).gap 0 ω else 0)

/-- Any sufficiently rare pass works, even retaining its probability factor. -/
theorem postselection {r p : ℝ} (hr : 160 < r ^ 2) (hp : 0 < p)
    (e : p * r ^ 2 ≤ 160) : Violation r p := by
  have hu : p ≤ 1 := by nlinarith
  refine ⟨coin p hp.le hu, rfl, ?_, ⟨fun _ => rfl, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j _ ω ν he t ht
    have hj : j ≠ 0 := by omega
    simp [pilots, hj] at he
    rw [he]
  · intro j _ ω
    simp [pilots]
  · intro ω
    cases ω <;> decide
  · exact fun _ => Nat.zero_le _
  · intro ω
    cases ω <;> rfl
  · intro ω j _ hj
    cases ω <;> simp [row] at hj
    have : j = 0 := by omega
    simp [pilots, this]
  · intro j hj h
    have j01 : j = 0 ∨ j = 1 := by omega
    rcases j01 with rfl | rfl <;> cases h <;>
      simp [Law.avg, Fintype.sum_bool, Table.gap, coin, pilots] <;> linarith
  · intro h
    have := h true false rfl
    simp [row] at this
  · simp [Law.avg, Fintype.sum_bool, Table.gap, coin, pilots, row]
    exact mul_pos hp (sub_pos.mpr hr)

/-- Normalize a nonzero shock to ±1. With zero old sum, the energy is the
number of shocks. All assignments of their signs give the same decision. -/
def passes {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Bool) : Prop :=
  (S.card : ℝ) ≤ 1 ∧ |∑ j ∈ S, (if z j then (1 : ℝ) else -1)| ≤ 1

theorem pass_iff {n : ℕ} (S : Finset (Fin n)) (z : Fin n → Bool) :
    passes S z ↔ S.card ≤ 1 := by
  constructor
  · intro h
    exact_mod_cast h.1
  · intro h
    rcases h.eq_or_lt with he | hl
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp he
      cases hz : z j <;> simp [passes, hz]
    · have he : S = ∅ := card_eq_zero.mp (by omega)
      simp [passes, he]

/-- Uniform subsets are the support masks of independent half-probability
shocks. Signs can be forgotten by pass_iff. -/
def passFraction (n : ℕ) : ℝ :=
  let masks := (univ : Finset (Fin n)).powerset
  ((masks.filter fun S => S.card ≤ 1).card : ℝ) / masks.card

theorem fraction (n : ℕ) : passFraction n = ((n : ℝ) + 1) / 2 ^ n := by
  let U : Finset (Fin n) := univ
  let one (j : Fin n) : Finset (Fin n) := {j}
  have eq : (U.powerset.filter fun S => S.card ≤ 1) = insert ∅ (U.image one) := by
    ext S
    simp only [U, mem_filter, mem_powerset, subset_univ, true_and,
      mem_insert, mem_image, mem_univ, one]
    constructor
    · intro h
      rcases h.eq_or_lt with he | hl
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp he
        exact Or.inr ⟨j, hj.symm⟩
      · exact Or.inl (card_eq_zero.mp (by omega))
    · rintro (rfl | ⟨j, hj⟩)
      · simp
      · rw [← hj]; simp
  have hn : ∅ ∉ U.image one := by simp [one]
  have hi : Function.Injective one := by
    intro x y h
    simpa [one] using h
  change (((U.powerset.filter fun S => S.card ≤ 1).card : ℝ) / U.powerset.card) = _
  rw [eq, card_insert_of_not_mem hn, card_image_of_injective _ hi, card_powerset]
  simp [U]

/-- The first-row parameters of the half-shock law violate postselection
for every n > 320. The second row merely ensures stopping. -/
theorem sparse {n : ℕ} (hn : 320 < n) :
    Violation (Real.sqrt ((n : ℝ) / 2)) (passFraction n) := by
  have growth : ∀ m : ℕ, 6 ≤ m → (m + 1) * m ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      nlinarith
  have hs : (Real.sqrt ((n : ℝ) / 2)) ^ 2 = (n : ℝ) / 2 :=
    Real.sq_sqrt (by positivity)
  have hn' : (320 : ℝ) < n := by exact_mod_cast hn
  rw [fraction]
  apply postselection
  · rw [hs]; linarith
  · positivity
  · rw [hs, div_mul_eq_mul_div, div_le_iff (by positivity : (0 : ℝ) < 2 ^ n)]
    have h : ((n : ℝ) + 1) * n ≤ 2 ^ n := by exact_mod_cast growth n (by omega)
    linarith [show (0 : ℝ) ≤ 2 ^ n by positivity]

end Selection

/-! ### Cost of comparing high bits -/
namespace Binary

/-- Width of a fixed-length binary code for M valid indices. -/
structure Width (M q : ℕ) : Prop where
  fits : M ≤ 2 ^ q
  least : ∀ t, t < q → 2 ^ t < M

/-- The first t bits, interpreted as an integer with leading zeros allowed. -/
def high (q t j : ℕ) := j / 2 ^ (q - t)

private theorem finished (q i j : ℕ) :
    ∃ t, high q t j < high q t i ∨ t = q := ⟨q, Or.inr rfl⟩

/-- Read until the known high bits certify a later index, or exhaust the word. -/
def need (q i j : ℕ) := Nat.find (finished q i j)

variable {q i j t M : ℕ}

theorem need_le (q i j : ℕ) : need q i j ≤ q :=
  Nat.find_min' (finished q i j) (Or.inr rfl)

theorem need_full (h : i ≤ j) : need q i j = q := by
  apply (Nat.find_spec (finished q i j)).resolve_left
  exact not_lt_of_ge (Nat.div_le_div_right h)

theorem need_lt_certifies (h : j < i) :
    high q (need q i j) j < high q (need q i j) i := by
  change high q (Nat.find _) j < high q (Nat.find _) i
  rcases Nat.find_spec (finished q i j) with done | eq
  · exact done
  · rw [eq]
    simpa [high] using h

/-- All raw completions of the paid prefix compare later even after clamping. -/
theorem certifies_clamped (h : j < i) (hi : i < M) {v : ℕ}
    (agree : high q (need q i j) v = high q (need q i j) i) :
    j < min v (M - 1) := by
  have hv := need_lt_certifies (q := q) h
  rw [← agree] at hv
  have : j < v := by
    by_contra! hn
    exact (not_lt_of_ge (Nat.div_le_div_right hn)) hv
  omega

private theorem truncate_high {u : ℕ} (hu : u ≤ t) (ht : t ≤ q) (n : ℕ) :
    high q u n = high q t n / 2 ^ (t - u) := by
  unfold high
  rw [Nat.div_div_eq_div_mul, ← pow_add, show q - t + (t - u) = q - u by omega]

/-- For a smaller row index the unpaid comparison is exactly prefix equality. -/
theorem need_tail (h : j < i) :
    t < need q i j ↔ t < q ∧ high q t j = high q t i := by
  constructor
  · intro ht
    refine ⟨lt_of_lt_of_le ht (need_le q i j), le_antisymm (Nat.div_le_div_right h.le) ?_⟩
    exact le_of_not_gt fun e => Nat.find_min (finished q i j) ht (Or.inl e)
  · rintro ⟨ht, he⟩
    by_contra! hn
    have hh := need_lt_certifies (q := q) h
    rw [truncate_high hn ht.le j, truncate_high hn ht.le i, he] at hh
    exact lt_irrefl _ hh

/-- An equal high prefix lies in a single interval of size 2^(q-t). -/
theorem count_high (q i t : ℕ) :
    ((range i).filter (fun j => high q t j = high q t i)).card ≤ 2 ^ (q - t) := by
  let d := 2 ^ (q - t)
  let l := d * high q t i
  have h : (range i).filter (fun j => high q t j = high q t i) ⊆ Ico l (l + d) := by
    intro j hj
    have e := (mem_filter.mp hj).2
    dsimp only [l]
    rw [← e, mem_Ico]
    constructor
    · rw [mul_comm]
      exact Nat.div_mul_le_self j d
    · rw [← Nat.mul_succ]
      exact Nat.lt_mul_div_succ j (show 0 < d by dsimp only [d]; positivity)
  simpa [Nat.card_Ico, d] using card_le_card h

/-- Exact finite-layer identity for squared comparison lengths. -/
private theorem sq_layers (q m : ℕ) (hm : m ≤ q) :
    m ^ 2 = ∑ t ∈ range q, if t < m then 2 * t + 1 else 0 := by
  rw [← sum_filter]
  have eq : (range q).filter (fun t => t < m) = range m := by
    ext t
    simp only [mem_filter, mem_range]
    omega
  rw [eq]
  clear hm eq
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ← ih]; ring

theorem dyadic_sum (q : ℕ) :
    (∑ t ∈ range q, (2 * t + 1) * 2 ^ (q - t)) + (4 * q + 6) = 6 * 2 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [sum_range_succ]
    have eq : (∑ t ∈ range q, (2 * t + 1) * 2 ^ (q + 1 - t)) =
        (∑ t ∈ range q, (2 * t + 1) * 2 ^ (q - t)) * 2 := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t ht
      have := mem_range.mp ht
      rw [show q + 1 - t = q - t + 1 by omega, pow_succ, mul_assoc]
    rw [eq, show q + 1 - q = 1 by omega, pow_one, pow_succ]
    omega

theorem prefix_sq (width : Width M q) (hi : i < M) :
    (∑ j ∈ range i, need q i j ^ 2) ≤ 12 * M := by
  simp_rw [sq_layers q _ (need_le q i _)]
  rw [sum_comm]
  calc
    _ ≤ ∑ t ∈ range q, (2 * t + 1) * 2 ^ (q - t) := by
      apply sum_le_sum
      intro t ht
      have eq : (range i).filter (fun j => t < need q i j) =
          (range i).filter (fun j => high q t j = high q t i) := by
        ext j
        simp only [mem_filter, mem_range]
        by_cases hj : j < i
        · simp [hj, need_tail hj, mem_range.mp ht]
        · simp [hj]
      rw [← sum_filter, eq, sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (count_high q i t)
    _ ≤ 12 * M := by
      have hpow : 2 ^ q ≤ 2 * M := by
        cases q with
        | zero => simp; omega
        | succ q =>
          have := width.least q (by omega)
          rw [pow_succ]
          omega
      have := dyadic_sum q
      omega

/-- The selected-row weight can depend on the realized stopping index n. -/
def weight (q i n j : ℕ) : ℝ :=
  if j < i then need q i j else if j = n then q else 0

theorem weight_sq (width : Width M q) (hi : i < M) {n : ℕ} (hin : i ≤ n) :
    (∑ j ∈ range (n + 1), weight q i n j ^ 2) ≤ 12 * (M : ℝ) + (q : ℝ) ^ 2 := by
  have e : ∀ j, weight q i n j ^ 2 =
      (if j < i then (need q i j : ℝ) ^ 2 else 0) +
      (if j = n then (q : ℝ) ^ 2 else 0) := by
    intro j
    by_cases h : j < i
    · simp [weight, h, show j ≠ n by omega]
    · by_cases hj : j = n <;> simp [weight, h, hj, not_lt.mpr hin]
  have eq : (range (n+1)).filter (fun j => j < i) = range i := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  simp_rw [e]
  rw [sum_add_distrib, ← sum_filter, eq, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  apply add_le_add_right
  exact_mod_cast prefix_sq width hi

/-- Elementary consequences of using a minimal width. -/
theorem Width.linear (width : Width M q) : q ≤ M ∧ q ^ 2 ≤ 4 * M := by
  have exp : ∀ t : ℕ, t + 1 ≤ 2 ^ t ∧ t ^ 2 ≤ 2 * 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ 2 t]
      constructor
      · omega
      · nlinarith [ih.1, ih.2]
  cases q with
  | zero => simp
  | succ q =>
    have hm := width.least q (by omega)
    have h := (exp (q + 1)).2
    rw [pow_succ 2 q] at h
    have := (exp q).1
    omega

end Binary

/-! ### Pricing arbitrary, possibly retrospective weights after stopping -/
namespace Table

variable {X : Table Ω H} {P : Law Ω} {K : ℕ} {σ : Ω → ℕ}

def factor (X : Table Ω H) (j : ℕ) (ω : Ω) : ℝ :=
  if X.pass j ω then 2 * X.a j ω + X.b j ω + 2 * X.s j ω else 0

theorem factor_sq (X : Table Ω H) (j : ℕ) (ω : Ω) :
    X.factor j ω ^ 2 ≤ 9 * X.energy j ω := by
  cases h : X.pass j ω
  · simp [factor, energy, h]
  · simp only [factor, energy, h, ite_true]
    linarith only [sq_nonneg (X.a j ω - 2 * X.b j ω),
      sq_nonneg (2 * X.a j ω - 2 * X.s j ω), sq_nonneg (2 * X.b j ω - X.s j ω)]

def weighted (X : Table Ω H) (σ : Ω → ℕ) (w : Ω → ℕ → ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ range (σ ω + 1), w ω j * X.factor j ω

variable [DecidableEq H] [Fintype H]

/-- Unlike the multiplier in gated_Q, w may depend on the entire pilot history. -/
theorem weighted_bound (u : X.Update K) (q : Q P X K) (S : X.Stop K σ)
    {w : Ω → ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ ω, (∑ j ∈ range (σ ω + 1), w ω j ^ 2) ≤ B) :
    P.avg (X.weighted σ w) ≤ 3 * Real.sqrt (640 * K * B) := by
  have point (ω : Ω) : X.weighted σ w ω ^ 2 ≤
      B * 9 * ∑ j ∈ range (σ ω + 1), X.energy j ω := by
    apply (sum_mul_sq_le_sq_mul_sq (range (σ ω + 1)) (w ω) (fun j => X.factor j ω)).trans
    rw [mul_assoc B, mul_sum _ _ (9 : ℝ)]
    apply mul_le_mul (hw ω) _ (sum_nonneg fun _ _ => sq_nonneg _) hB
    exact sum_le_sum (fun j _ => factor_sq X j ω)
  have htime : P.avg (fun ω => ((σ ω + 1 : ℕ) : ℝ)) ≤ K := by
    apply le_trans (b := P.avg (fun _ => (K : ℝ)))
    · apply P.mono
      intro ω
      exact_mod_cast Nat.succ_le_of_lt (S.bound ω)
    · exact (P.const _).le
  have he := (V2 u q S).trans (mul_le_mul_of_nonneg_left htime (by norm_num))
  have h := (P.sq_avg_le _).trans (P.mono _ _ point)
  rw [P.scale] at h
  have hsq : (P.avg (X.weighted σ w) / 3) ^ 2 ≤ 640 * K * B := by
    linarith only [h, mul_le_mul_of_nonneg_left he hB]
  linarith only [Real.le_sqrt_of_sq_le hsq]

end Table

/-! ### Incremental reads and the tail after the stop -/
namespace Cache

/-- r j is the total prefix length demanded at row j. -/
def kept (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => max (kept r n) (r n)

def digits (r : ℕ → ℕ) (n : ℕ) := ∑ j ∈ range n, (r j - kept r j)

theorem digits_eq (r : ℕ → ℕ) (n : ℕ) : digits r n = kept r n := by
  unfold digits
  induction n with
  | zero => simp [kept]
  | succ n ih =>
    rw [sum_range_succ, ih, kept]
    omega

theorem upper {r : ℕ → ℕ} {n v : ℕ} (hv : ∀ j, j < n → r j ≤ v) :
    kept r n ≤ v := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [kept]
    exact max_le (ih fun j hj => hv j (by omega)) (hv n (by omega))

theorem lower {r : ℕ → ℕ} {n j : ℕ} (hj : j < n) : r j ≤ kept r n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [kept]
    by_cases he : j = n
    · rw [he]; exact le_max_right _ _
    · exact le_max_of_le_left (ih (by omega))

theorem sum_upper (r : ℕ → ℕ) (n : ℕ) : kept r n ≤ ∑ j ∈ range n, r j := by
  rw [← digits_eq, digits]
  exact sum_le_sum (fun _ _ => Nat.sub_le _ _)

end Cache

/-- The main experiment may have a different finite law given each pilot history.
An inactive path cannot return. Size is the magnitude of the marked first leaf. -/
structure Main (Ω Λ : Type*) [Fintype Λ] where
  law : Ω → Law Λ
  live : ℕ → Ω → Λ → Bool
  size : Λ → ℝ
  radius : ℕ → ℝ
  growing : Monotone radius
  alive_before : ∀ ω x j t, t ≤ j → live j ω x = true → live t ω x = true

variable {Λ : Type*} [Fintype Λ]

namespace Main

variable (Y : Main Ω Λ) (X : Table Ω H) (q i : ℕ)

def covered (j : ℕ) (ω : Ω) (x : Λ) : Prop :=
  Y.live j ω x = true ∧ Y.size x ≤ Y.radius j

instance (j : ℕ) (ω : Ω) (x : Λ) : Decidable (Y.covered j ω x) := by
  unfold covered
  infer_instance

def mass (j : ℕ) (ω : Ω) : ℝ :=
  (Y.law ω).avg fun x => if Y.covered j ω x then 1 else 0

/-- Joint mass of a large first leaf and a live path at the first test. -/
def tail (i : ℕ) (ω : Ω) : ℝ :=
  (Y.law ω).avg fun x => if Y.radius i < Y.size x ∧ Y.live 0 ω x then 1 else 0

def request (ω : Ω) (x : Λ) (j : ℕ) : ℕ :=
  if X.pass j ω then (if Y.covered j ω x then Binary.need q i j else 0) else 0

theorem request_le (ω : Ω) (x : Λ) (j : ℕ) : Y.request X q i ω x j ≤ q := by
  unfold request
  split
  · split
    · exact Binary.need_le _ _ _
    · omega
  · omega

variable {X Y i} {σ : Ω → ℕ} {K M : ℕ}

/-- If a non-tail path compares later, it was live and covered at the hit.
Consequently its word was already complete. Dead paths never cause a charge. -/
theorem cache_cut (F : X.First K i σ) (ω : Ω) (x : Λ) :
    Cache.digits (Y.request X q i ω x) K ≤
      Cache.kept (Y.request X q i ω x) (σ ω + 1) +
      q * (if Y.radius i < Y.size x ∧ Y.live 0 ω x then 1 else 0) := by
  rw [Cache.digits_eq]
  split
  · rw [mul_one]
    exact (Cache.upper fun j _ => Y.request_le X q i ω x j).trans (Nat.le_add_left _ _)
  next small =>
    rw [mul_zero, add_zero]
    apply Cache.upper
    intro j _
    by_cases he : j ≤ σ ω
    · exact Cache.lower (Nat.lt_succ_of_le he)
    by_cases hj : Y.covered j ω x
    · have hs : Y.size x ≤ Y.radius i := le_of_not_gt fun ht =>
        small ⟨ht, Y.alive_before ω x j 0 (Nat.zero_le _) hj.1⟩
      have cov : Y.covered (σ ω) ω x :=
        ⟨Y.alive_before ω x j (σ ω) (by omega) hj.1, hs.trans (Y.growing (F.after ω))⟩
      have h := Cache.lower (r := Y.request X q i ω x) (Nat.lt_succ_self (σ ω))
      have eq : Y.request X q i ω x (σ ω) = q := by
        simp [request, F.hit, cov, Binary.need_full (F.after ω)]
      rw [eq] at h
      exact (Y.request_le X q i ω x j).trans h
    · simp [request, hj]

/-- This hypothesis concerns all main paths, without conditioning on being alive. -/
def MassBound (Y : Main Ω Λ) (X : Table Ω H) (σ : Ω → ℕ) (δ : ℝ) : Prop :=
  ∀ ω j, j ≤ σ ω → X.pass j ω = true →
    Y.mass j ω ≤ δ * (2 * X.a j ω + X.b j ω + 2 * X.s j ω)

variable {δ : ℝ}

theorem request_bound (F : X.First K i σ) (h : Y.MassBound X σ δ)
    (ω : Ω) {j : ℕ} (hj : j ≤ σ ω) :
    (Y.law ω).avg (fun x => (Y.request X q i ω x j : ℝ)) ≤
      δ * (Binary.weight q i (σ ω) j * X.factor j ω) := by
  by_cases hp : X.pass j ω = true
  · have eq : (Binary.need q i j : ℝ) = Binary.weight q i (σ ω) j := by
      by_cases hji : j < i
      · simp [Binary.weight, hji]
      · have hge := le_of_not_gt hji
        have he : j = σ ω := by
          by_contra! hn
          rw [F.early ω _ hge (by omega)] at hp
          contradiction
        simp [Binary.weight, hji, he, F.after ω, Binary.need_full (F.after ω),
          not_lt.mpr (F.after ω)]
    have e : (fun x => (Y.request X q i ω x j : ℝ)) =
        (fun x => (Binary.need q i j : ℝ) * (if Y.covered j ω x then 1 else 0)) := by
      funext x
      by_cases c : Y.covered j ω x <;> simp [request, hp, c]
    rw [e, Law.scale, ← eq, Table.factor, if_pos hp, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (h ω j hj hp) (by positivity)
  · simp [request, Table.factor, hp]

theorem through (F : X.First K i σ) (h : Y.MassBound X σ δ) (ω : Ω) :
    (Y.law ω).avg (fun x => (Cache.kept (Y.request X q i ω x) (σ ω + 1) : ℝ)) ≤
      δ * X.weighted σ (fun ν => Binary.weight q i (σ ν)) ω := by
  let r (j : ℕ) (x : Λ) := (Y.request X q i ω x j : ℝ)
  apply le_trans (b := (Y.law ω).avg (fun x => ∑ j ∈ range (σ ω + 1), r j x))
  · apply Law.mono
    intro x
    dsimp only [r]
    exact_mod_cast Cache.sum_upper (Y.request X q i ω x) (σ ω + 1)
  · rw [Law.exchange, Table.weighted, mul_sum]
    exact sum_le_sum fun _ hj => request_bound q F h ω (Nat.le_of_lt_succ (mem_range.mp hj))

/-- Expected count of newly fetched binary digits in the entire schedule. -/
def reads (q : ℕ) (P : Law Ω) (Y : Main Ω Λ) (X : Table Ω H) (i K : ℕ) :=
  P.avg fun ω => (Y.law ω).avg fun x => (Cache.digits (Y.request X q i ω x) K : ℝ)

variable {P : Law Ω} {q} [DecidableEq H] [Fintype H]

theorem before_bound (width : Binary.Width M q) (hi : i < M)
    (R : X.Records K) (u : X.Update K) (Q : Table.Q P X K) (F : X.First K i σ)
    (hd : 0 ≤ δ) (h : Y.MassBound X σ δ) :
    P.avg (fun ω => (Y.law ω).avg fun x =>
      (Cache.kept (Y.request X q i ω x) (σ ω + 1) : ℝ)) ≤
      3 * δ * Real.sqrt (640 * K * (12 * M + (q : ℝ) ^ 2)) := by
  have hw := Table.weighted_bound u Q (F.stop R)
    (w := fun ω => Binary.weight q i (σ ω))
    (B := 12 * (M : ℝ) + (q : ℝ) ^ 2) (by positivity)
    (fun ω => Binary.weight_sq width hi (F.after ω))
  apply (P.mono _ _ (through q F h)).trans
  rw [P.scale, mul_comm 3 δ, mul_assoc]
  exact mul_le_mul_of_nonneg_left hw hd

/-- The all-row bound charges the suffix only to the unconditional marked tail. -/
theorem read_bound (width : Binary.Width M q) (hi : i < M)
    (R : X.Records K) (u : X.Update K) (Q : Table.Q P X K) (F : X.First K i σ)
    (hd : 0 ≤ δ) (h : Y.MassBound X σ δ) :
    reads q P Y X i K ≤ 3 * δ * Real.sqrt (640 * K * (12 * M + (q : ℝ) ^ 2)) +
      q * P.avg (Y.tail i) := by
  let cost (ω : Ω) (x : Λ) := (Cache.kept (Y.request X q i ω x) (σ ω + 1) : ℝ)
  have point (ω : Ω) :
      (Y.law ω).avg (fun x => (Cache.digits (Y.request X q i ω x) K : ℝ)) ≤
        (Y.law ω).avg (cost ω) + q * Y.tail i ω := by
    rw [tail, ← Law.scale, ← Law.add]
    apply Law.mono
    intro x
    dsimp only [cost]
    have hh := cache_cut (Y := Y) q F ω x
    by_cases htail : Y.radius i < Y.size x ∧ Y.live 0 ω x
    · rw [if_pos htail] at hh ⊢
      exact_mod_cast hh
    · rw [if_neg htail] at hh ⊢
      exact_mod_cast hh
  unfold reads
  apply (P.mono _ _ point).trans
  rw [P.add, P.scale]
  exact add_le_add_right (before_bound width hi R u Q F hd h) _

/-- One explicit linear constant for M ≤ K and tail mass at most δ. -/
theorem read_linear (width : Binary.Width M q) (hi : i < M) (hMK : M ≤ K)
    (R : X.Records K) (u : X.Update K) (Q : Table.Q P X K) (F : X.First K i σ)
    (hd : 0 ≤ δ) (h : Y.MassBound X σ δ) (htail : P.avg (Y.tail i) ≤ δ) :
    reads q P Y X i K ≤ 305 * δ * K := by
  apply (read_bound width hi R u Q F hd h).trans
  have hq : (q : ℝ) ≤ K := by exact_mod_cast width.linear.1.trans hMK
  have hs : (q : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by exact_mod_cast width.linear.2
  have hm : (M : ℝ) ≤ K := by exact_mod_cast hMK
  have hsq : Real.sqrt (640 * K * (12 * M + (q : ℝ) ^ 2)) ≤ (304 / 3 : ℝ) * K := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have e : 12 * (M : ℝ) + (q : ℝ) ^ 2 ≤ 16 * K := by linarith
    linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) K),
      sq_nonneg (K : ℝ)]
  linarith only [mul_le_mul_of_nonneg_left hsq hd,
    mul_le_mul_of_nonneg_left htail (Nat.cast_nonneg (α := ℝ) q),
    mul_le_mul_of_nonneg_right hq hd]

/-! ### Sufficient model inputs for the main comparison and the late suffix -/

/-- Signed main averages on the old and new bands before merging. Means
and centered second moments are computed under the full main experiment. -/
def Bands (Y : Main Ω Λ) (X : Table Ω H) (σ : Ω → ℕ) (δ : ℝ) : Prop :=
  ∀ ω j, j ≤ σ ω → X.pass j ω = true →
    ∃ f g : Λ → ℝ,
      Y.mass j ω ≤ (Y.law ω).avg (fun x => |f x|) + (Y.law ω).avg (fun x => |g x|) ∧
      |(Y.law ω).avg f| ≤ δ * X.a j ω ∧
      |(Y.law ω).avg f + (Y.law ω).avg g| ≤ δ * X.b j ω ∧
      (Y.law ω).avg (fun x => (f x - (Y.law ω).avg f) ^ 2) ≤ (δ * X.s j ω) ^ 2 ∧
      (Y.law ω).avg (fun x => (g x - (Y.law ω).avg g) ^ 2) ≤ (δ * X.s j ω) ^ 2 ∧
      0 ≤ X.s j ω

theorem abs_avg (L : Law Λ) (f : Λ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (v : L.avg (fun x => (f x - L.avg f) ^ 2) ≤ c ^ 2) :
    L.avg (fun x => |f x|) ≤ |L.avg f| + c := by
  have h := L.sq_avg_le (fun x => |f x - L.avg f|)
  simp only [sq_abs] at h
  have e : L.avg (fun x => |f x - L.avg f|) ≤ c := by nlinarith
  have t := L.mono (fun x => |f x|) (fun x => |L.avg f| + |f x - L.avg f|)
    (fun x => by simpa using abs_add (L.avg f) (f x - L.avg f))
  rw [L.add, L.const] at t
  exact t.trans (add_le_add_left e _)

theorem Bands.mass_bound (b : Y.Bands X σ δ) (hd : 0 ≤ δ) : Y.MassBound X σ δ := by
  intro ω j hj hp
  obtain ⟨f, g, h, hf, hfg, vf, vg, hs⟩ := b ω j hj hp
  have hg : |(Y.law ω).avg g| ≤ |(Y.law ω).avg f + (Y.law ω).avg g| +
      |(Y.law ω).avg f| := by
    simpa using abs_sub ((Y.law ω).avg f + (Y.law ω).avg g) ((Y.law ω).avg f)
  linarith only [h, hf, hfg, hg, abs_avg _ _ (mul_nonneg hd hs) vf,
    abs_avg _ _ (mul_nonneg hd hs) vg]

/-- Either the anchor covers the support, or initialization is dominated by
the first absolute tail moment and the anchor is large relative to the variance. -/
def TailInput (Y : Main Ω Λ) (i : ℕ) (δ : ℝ) : Prop :=
  (∀ x, Y.size x ≤ Y.radius i) ∨
  (0 < Y.radius i ∧ ∀ ω,
    Y.tail i ω ≤ (Y.law ω).avg (fun x => if Y.radius i < Y.size x then Y.size x else 0) ∧
    (Y.law ω).avg (fun x => Y.size x ^ 2) ≤ δ * Y.radius i)

theorem TailInput.bound (h : Y.TailInput i δ) (P : Law Ω) (hd : 0 ≤ δ) :
    P.avg (Y.tail i) ≤ δ := by
  apply le_trans (b := P.avg (fun _ => δ)) _ (P.const δ).le
  apply P.mono
  intro ω
  rcases h with support | ⟨ha, moments⟩
  · simpa [tail, fun x => not_lt.mpr (support x)] using hd
  · apply (moments ω).1.trans
    apply le_of_mul_le_mul_left _ ha
    rw [← Law.scale, mul_comm (Y.radius i) δ]
    apply le_trans _ (moments ω).2
    apply Law.mono
    intro x
    split
    next hx => simpa [sq] using mul_le_mul_of_nonneg_right hx.le (ha.trans hx).le
    next => simp [sq_nonneg]

end Main

/-! ### From conditional fourth moments and the pilot test to (Q) -/
namespace Pilot

/-- Population signed means in units of δ, the normalized second moment,
and the three statistics on a single pre-row cell. -/
structure Cell (Ω : Type*) where
  old : ℝ
  current : ℝ
  v : ℝ
  nonneg : 0 ≤ v
  oldTest : Ω → ℝ
  currentTest : Ω → ℝ
  energyTest : Ω → ℝ

namespace Cell

variable (c : Cell Ω)

def r := max |c.current| c.v
def d := 1 + |c.old| / 16
def oldError (ω : Ω) := |c.oldTest ω - c.old|

/-- The choice is fixed on the cell. Energy wins a tie. -/
def error (ω : Ω) :=
  if c.v < |c.current| then |c.currentTest ω - c.current| else |c.energyTest ω - c.v|

def accepts (ω : Ω) : Prop :=
  c.energyTest ω ≤ 1 + |c.oldTest ω| / 16 ∧
  (c.current ≠ 0 → |c.currentTest ω| ≤ 1 + |c.oldTest ω| / 16)

theorem test (ω : Ω) (ok : c.accepts ω) :
    c.r ≤ c.d + c.error ω + c.oldError ω / 16 := by
  have ho : |c.oldTest ω| ≤ c.oldError ω + |c.old| := by
    simpa [oldError] using abs_add (c.oldTest ω - c.old) c.old
  unfold r d error
  split
  next h =>
    rw [max_eq_left h.le]
    have hn : c.current ≠ 0 := abs_pos.mp (c.nonneg.trans_lt h)
    have he : |c.current| ≤ |c.currentTest ω - c.current| + |c.currentTest ω| := by
      simpa using abs_sub (c.currentTest ω - c.current) (c.currentTest ω)
    linarith only [he, ho, ok.2 hn]
  next h =>
    rw [max_eq_right (le_of_not_gt h)]
    linarith only [neg_le_abs (c.energyTest ω - c.v), ho, ok.1]

theorem near (h : c.r ≤ 2 * c.d) :
    |c.current| ^ 2 + c.v - |c.old| ^ 2 / 2 ≤ 7 := by
  have hb := (le_max_left |c.current| c.v).trans h
  have hv := (le_max_right |c.current| c.v).trans h
  have hs := pow_le_pow_left (abs_nonneg c.current) hb 2
  unfold d at hs hv
  linarith only [hs, hv, sq_nonneg (|c.old| - 1), sq_nonneg |c.old|]

/-- Two applications of the weighted square inequality give the fourth power.
No independence between the two errors is used. -/
private theorem fourth (x y : ℝ) :
    (16*x + y)^4 ≤ 17^3 * (16*x^4 + y^4) := by
  have h1 : (16*x+y)^2 ≤ 17*(16*x^2+y^2) := by
    linarith only [sq_nonneg (x-y)]
  have h2 : (16*x^2+y^2)^2 ≤ 17*(16*x^4+y^4) := by
    linarith only [sq_nonneg (x^2-y^2)]
  linarith only [pow_le_pow_left (sq_nonneg _) h1 2, h2]

/-- With large r a pass forces a large error. Clearing denominators keeps
the numerical slack visible in the final expectation. -/
theorem far (ω : Ω) (h : 2 * c.d < c.r) (ok : c.accepts ω) :
    (8192 * c.r ^ 2) * (|c.current| ^ 2 + c.v - |c.old| ^ 2 / 2) ≤
      3 * 17^3 * (16 * c.error ω ^ 4 + c.oldError ω ^ 4) := by
  have hr : 2 < c.r := by unfold d at h; linarith [abs_nonneg c.old]
  have he : 8 * c.r ≤ 16 * c.error ω + c.oldError ω := by
    linarith only [c.test ω ok, h]
  have he4 := pow_le_pow_left (by linarith : 0 ≤ 8 * c.r) he 4
  have hcost : |c.current| ^ 2 + c.v - |c.old| ^ 2 / 2 ≤ 3 / 2 * c.r ^ 2 := by
    have hb : |c.current| ≤ c.r := le_max_left _ _
    have hv : c.v ≤ c.r := le_max_right _ _
    nlinarith only [hr, hv, pow_le_pow_left (abs_nonneg c.current) hb 2,
      sq_nonneg |c.old|]
  linarith only [mul_le_mul_of_nonneg_left hcost (sq_nonneg c.r),
    he4, fourth (c.error ω) (c.oldError ω)]

end Cell

variable [DecidableEq H]

def mask (X : Table Ω H) (j : ℕ) (h : H) (ω : Ω) : ℝ :=
  if X.before j ω = h then 1 else 0

def Fourth (P : Law Ω) (w : Ω → ℝ) (v : ℝ) (e : Ω → ℝ) : Prop :=
  P.avg (fun ω => w ω * e ω ^ 4) ≤ (4 * v + 3 * v ^ 2) * P.avg w

/-- The fourth moments are pre-row inputs, with no restriction to passes.
Only the old statistic and the population-selected statistic are needed. -/
def Inputs (P : Law Ω) (X : Table Ω H) (K : ℕ) : Prop :=
  ∀ j, j < K → ∀ h, ∃ c : Cell Ω,
    (∀ ω, X.before j ω = h →
      X.a j ω = |c.old| ∧ X.b j ω = |c.current| ∧ X.s j ω ^ 2 = c.v ∧
      (X.pass j ω = true → c.accepts ω)) ∧
    Fourth P (mask X j h) c.v c.error ∧ Fourth P (mask X j h) c.v c.oldError

theorem Inputs.Q {P : Law Ω} {X : Table Ω H} {K : ℕ} (data : Inputs P X K) :
    Table.Q P X K := by
  intro j hj h
  obtain ⟨c, vals, e1, e2⟩ := data j hj h
  by_cases near : c.r ≤ 2 * c.d
  · apply le_trans _ (P.const 0).le
    apply P.mono
    intro ω
    by_cases hh : X.before j ω = h
    · obtain ⟨ha, hb, hv, _⟩ := vals ω hh
      rw [if_pos hh, Table.gap, ha, hb, hv]
      split <;> linarith only [c.near near]
    · simp [hh]
  have far := lt_of_not_ge near
  have hr : 2 < c.r := by unfold Cell.d at far; linarith [abs_nonneg c.old]
  let w := mask X j h
  let f (ω : Ω) := if X.before j ω = h then X.gap j ω else 0
  let D := 8192 * c.r ^ 2
  have hD : 0 < D := by
    dsimp only [D]
    have : 0 < c.r := by linarith
    positivity
  have point (ω : Ω) : D * f ω ≤
      3 * 17^3 * (16 * (w ω * c.error ω ^ 4) + w ω * c.oldError ω ^ 4) -
      (160 * D) * w ω := by
    by_cases hh : X.before j ω = h
    · obtain ⟨ha, hb, hv, ok⟩ := vals ω hh
      simp only [f, w, mask, hh, if_true, one_mul, mul_one, Table.gap, ha, hb, hv]
      split
      next hp =>
        dsimp only [D]
        linarith only [c.far ω far (ok hp)]
      next => linarith only [show (0 : ℝ) ≤ c.error ω ^ 4 by positivity,
        show (0 : ℝ) ≤ c.oldError ω ^ 4 by positivity]
    · simp [w, mask, f, hh]
  have hw : 0 ≤ P.avg w := by
    apply (P.const 0).symm.le.trans
    apply P.mono
    intro ω
    simp only [w, mask]
    split <;> norm_num
  have hv : c.v ≤ c.r := le_max_right _ _
  have cost : 4 * c.v + 3 * c.v ^ 2 ≤ 5 * c.r ^ 2 := by
    nlinarith only [hr, hv, pow_le_pow_left c.nonneg hv 2]
  have lim := mul_le_mul_of_nonneg_right cost hw
  have h1 : P.avg (fun ω => w ω * c.error ω ^ 4) ≤ 5 * c.r ^ 2 * P.avg w :=
    le_trans e1 lim
  have h2 : P.avg (fun ω => w ω * c.oldError ω ^ 4) ≤ 5 * c.r ^ 2 * P.avg w :=
    le_trans e2 lim
  have hsum := P.mono _ _ point
  rw [P.scale, P.sub, P.scale, P.add, P.scale, P.scale] at hsum
  change P.avg f ≤ 0
  apply le_of_mul_le_mul_left _ hD
  dsimp only [D] at hsum ⊢
  linarith only [hsum, h1, h2, mul_nonneg (sq_nonneg c.r) hw]

end Pilot

/-- Finite model corollary. The comparison rule is evaluated on a fixed valid
word. Neither the stopping index nor the first-hit probability is an input. -/
theorem finite_reader [Fintype H] [DecidableEq H] {P : Law Ω} {X : Table Ω H}
    {Y : Main Ω Λ} {δ : ℝ} {i M K q : ℕ}
    (width : Binary.Width M q) (hi : i < M) (hMK : M ≤ K) (hd : 0 ≤ δ)
    (R : X.Records K) (u : X.Update K) (pilots : Pilot.Inputs P X K)
    (reach : ∀ ω, ∃ j, i ≤ j ∧ j < K ∧ X.pass j ω = true)
    (bands : ∀ σ, X.First K i σ → Y.Bands X σ δ)
    (tail : Y.TailInput i δ) :
    Main.reads q P Y X i K ≤ 305 * δ * K := by
  obtain ⟨σ, F⟩ := Table.exists_first reach
  exact Main.read_linear width hi hMK R u pilots.Q F hd
    ((bands σ F).mass_bound hd) (tail.bound P hd)

#print axioms Pilot.Inputs.Q
#print axioms Table.First.stop
#print axioms Table.gated_Q
#print axioms Table.telescope
#print axioms Table.energy_identity
#print axioms Table.V1
#print axioms Table.V2
#print axioms Selection.postselection
#print axioms Selection.pass_iff
#print axioms Selection.sparse
#print axioms Binary.need_tail
#print axioms Binary.certifies_clamped
#print axioms Binary.prefix_sq
#print axioms Binary.weight_sq
#print axioms Table.weighted_bound
#print axioms Cache.digits_eq
#print axioms Main.cache_cut
#print axioms Main.before_bound
#print axioms Main.read_bound
#print axioms Main.read_linear
#print axioms finite_reader

end DemStop
