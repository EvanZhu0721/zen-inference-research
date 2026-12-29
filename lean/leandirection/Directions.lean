import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite adaptive experiments with a hidden sign table. All masses and costs are real.
A query selects one coordinate. The returned sign has conditional mean c times
that coordinate. The private bit is absent from this interface.
-/
open Finset
noncomputable section
namespace Direction

def sign (z : Bool) : ℝ := if z then 1 else -1

@[simp] theorem sign_sq (z : Bool) : sign z ^ 2 = 1 := by cases z <;> norm_num [sign]
@[simp] theorem sign_abs (z : Bool) : |sign z| = 1 := by cases z <;> simp [sign]

def coin (x : ℝ) (z : Bool) := (1 + x * sign z) / 2

theorem coin_ok {x : ℝ} (hx : |x| ≤ 1) (z : Bool) : 0 ≤ coin x z := by
  have h := (abs_le.mp hx)
  cases z <;> simp [coin, sign] <;> linarith

theorem coins (x : ℝ) : coin x true + coin x false = 1 := by
  simp [coin, sign]
  ring

theorem mul_ok {x k : ℝ} (hx : |x| ≤ 1) (hk : |k| ≤ 1) : |x*k| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul hx hk (abs_nonneg _) zero_le_one).trans (by simp)

/-- An impossible branch is assigned mean zero by real division. -/
def nextMean (x k : ℝ) := (x + k) / (1 + x*k)

theorem update_info {x k : ℝ} (hx : |x| ≤ 1) (hk : |k| ≤ 1) :
    |nextMean x k| ≤ 1 ∧ (1+x*k) * nextMean x k = x+k := by
  have h : 0 ≤ 1+x*k := by linarith [(abs_le.mp (mul_ok hx hk)).1]
  have hab : |x+k| ≤ 1+x*k := by
    obtain ⟨a,b⟩ := abs_le.mp hx
    obtain ⟨d,e⟩ := abs_le.mp hk
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg (show 0 ≤ 1+x by linarith) (show 0 ≤ 1+k by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr e)]
  unfold nextMean
  rcases h.eq_or_lt with h0|hpos
  · have hsum : x+k = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    simp [hsum]
  · rw [abs_div, abs_of_pos hpos]
    exact ⟨(div_le_iff hpos).mpr (by simpa using hab), mul_div_cancel₀ _ hpos.ne'⟩

/-- Multiplying out Bayes' rule avoids singular denominators at perfect accuracy. -/
theorem branch_risk {x k : ℝ} (hx : |x| ≤ 1) (hk : |k| ≤ 1) :
    (1-x*k)*(1-x^2)*(1-k^2) ≤ (1+x*k)*(1-nextMean x k ^ 2) := by
  obtain ⟨ha,hb⟩ := update_info hx hk
  have eq : (1+x*k)^2 * (1-nextMean x k ^ 2) = (1-x^2)*(1-k^2) := by
    rw [mul_sub, ← mul_pow, hb]
    ring
  have h : 0 ≤ (1+x*k)*(1-nextMean x k ^ 2) :=
    mul_nonneg (by linarith [(abs_le.mp (mul_ok hx hk)).1])
      (sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr ha))
  rw [mul_assoc (1-x*k), ← eq]
  linarith only [mul_nonneg (sq_nonneg (x*k)) h]

theorem pay_one {x c : ℝ} (hx : |x| ≤ 1) (hc : |c| ≤ 1) :
    1-x^2 ≤ c^2 + coin (c*x) true * (1-nextMean x c ^ 2) +
      coin (c*x) false * (1-nextMean x (-c) ^ 2) := by
  simp only [coin, sign, if_true, Bool.false_eq_true, if_false]
  linarith only [branch_risk hx hc, branch_risk hx (show |-c| ≤ 1 by simpa using hc),
    sq_nonneg (x*c)]

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Table (I : Type) := I → Bool

def Valid (m : I → ℝ) := ∀ i, |m i| ≤ 1
def mass (m : I → ℝ) (a : Table I) := ∏ i, coin (m i) (a i)
def avg (m : I → ℝ) (f : Table I → ℝ) := ∑ a, mass m a * f a
def risk (m : I → ℝ) := ∑ i, (1 - m i ^ 2)
def score (a y : Table I) := ∑ i, sign (a i)*sign (y i)

theorem mass_ok {m : I → ℝ} (hm : Valid m) (a : Table I) : 0 ≤ mass m a :=
  prod_nonneg fun i _ => coin_ok (hm i) _

theorem mass_total (m : I → ℝ) : ∑ a, mass m a = 1 := by
  have h := sum_prod_piFinset (univ : Finset Bool) (fun i : I => coin (m i))
  rw [Fintype.piFinset_univ] at h
  simpa only [Fintype.sum_bool, coins, prod_const_one] using h

@[simp] theorem avg_const (m : I → ℝ) (t : ℝ) : avg m (fun _ => t) = t := by
  rw [avg, ← sum_mul, mass_total, one_mul]

theorem avg_mono {m : I → ℝ} (hm : Valid m) {f g : Table I → ℝ} (h : ∀ a, f a ≤ g a) :
    avg m f ≤ avg m g := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (mass_ok hm a)

theorem avg_add (m : I → ℝ) (f g : Table I → ℝ) :
    avg m (fun a => f a + g a) = avg m f + avg m g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_scale (m : I → ℝ) (r : ℝ) (f : Table I → ℝ) :
    avg m (fun a => r * f a) = r * avg m f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def upd (m : I → ℝ) (i : I) (k : ℝ) :=
  Function.update m i (nextMean (m i) k)

theorem upd_ok {m : I → ℝ} (hm : Valid m) (i : I) {k : ℝ} (hk : |k| ≤ 1) :
    Valid (upd m i k) := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [upd] using (update_info (hm i) hk).1
  simpa [upd, Function.update_noteq h] using hm j

theorem bayes {m : I → ℝ} (hm : Valid m) (i : I) {c : ℝ} (hc : |c| ≤ 1)
    (z : Bool) (f : Table I → ℝ) :
    avg m (fun a => coin (c*sign (a i)) z * f a) =
      coin (c*m i) z * avg (upd m i (c*sign z)) f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, ← mul_assoc]
  have hk : |c*sign z| ≤ 1 := by simpa [abs_mul] using hc
  have h := (update_info (hm i) hk).2
  have localEq : coin (m i) (a i) * coin (c*sign (a i)) z =
      coin (c*m i) z * coin (nextMean (m i) (c*sign z)) (a i) := by
    unfold coin
    linarith only [congrArg (fun t => t * sign (a i)) h,
      congrArg (fun t => m i*c*sign z*t) (sign_sq (a i))]
  unfold mass
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
    (fun j => coin (upd m i (c*sign z) j) (a j)) (mem_univ i)]
  have rest : (∏ j ∈ univ.erase i, coin (upd m i (c*sign z) j) (a j)) =
      ∏ j ∈ univ.erase i, coin (m j) (a j) := by
    apply prod_congr rfl
    intro j hj
    rw [upd, Function.update_noteq (mem_erase.mp hj).1]
  rw [rest, upd, Function.update_same, mul_assoc _ (coin (m i) (a i)), localEq]
  ring

def flipAt (i : I) (a : Table I) : Table I := Function.update a i (!(a i))

theorem flip_twice (i : I) : Function.Involutive (flipAt i) := by
  intro a
  funext j
  by_cases h : j = i
  · subst j
    simp [flipAt]
  simp [flipAt, Function.update_noteq h]

/-- Resample a single independent coordinate. The involution pairs its two values. -/
theorem resample (m : I → ℝ) (i : I) (f : Table I → ℝ) :
    avg m f = avg m (fun a =>
      coin (m i) true * f (Function.update a i true) +
      coin (m i) false * f (Function.update a i false)) := by
  let e := (flip_twice i).toPerm
  let diff := fun a => mass m a * f a - mass m a *
    (coin (m i) true * f (Function.update a i true) +
     coin (m i) false * f (Function.update a i false))
  have cancel : ∀ a, diff a + diff (e a) = 0 := by
    intro a
    have rest : (∏ j ∈ univ.erase i, coin (m j) (e a j)) =
        ∏ j ∈ univ.erase i, coin (m j) (a j) := by
      apply prod_congr rfl
      intro j hj
      change coin (m j) (Function.update a i (!(a i)) j) = _
      rw [Function.update_noteq (mem_erase.mp hj).1]
    dsimp only [diff, mass]
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul univ
      (fun j => coin (m j) (e a j)) (mem_univ i), rest]
    have he : e a = Function.update a i (!(a i)) := rfl
    rw [he, Function.update_same, Function.update_idem, Function.update_idem]
    cases hv : a i
    · have ha : Function.update a i false = a := by rw [← hv, Function.update_eq_self]
      simp only [ha, Bool.not_false, coin, sign, if_true, Bool.false_eq_true, if_false]
      ring
    · have ha : Function.update a i true = a := by rw [← hv, Function.update_eq_self]
      simp only [ha, Bool.not_true, coin, sign, if_true, Bool.false_eq_true, if_false]
      ring
  have h : ∑ a, (diff a + diff (e a)) = 0 := sum_eq_zero fun a _ => cancel a
  rw [sum_add_distrib, Equiv.sum_comp] at h
  have hd : ∑ a, diff a = 0 := by linarith
  exact sub_eq_zero.mp ((sum_sub_distrib ..).symm.trans hd)

def partialScore (s : Finset I) (a y : Table I) :=
  ∑ i ∈ s, sign (a i)*sign (y i)

theorem insert_score {s : Finset I} {i : I} (hi : i ∉ s) (a y : Table I) (z : Bool) :
    partialScore (insert i s) (Function.update a i z) y =
      sign z * sign (y i) + partialScore s a y := by
  unfold partialScore
  rw [sum_insert hi, Function.update_same]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_noteq (show j ≠ i from fun h => hi (h ▸ hj))]

/-- First and second moments under the product posterior, with arbitrary output signs. -/
theorem moments (m : I → ℝ) (y : Table I) (s : Finset I) :
    avg m (fun a => partialScore s a y) = ∑ i ∈ s, m i * sign (y i) ∧
    avg m (fun a => partialScore s a y ^ 2) =
      (∑ i ∈ s, (1-m i ^ 2)) + (∑ i ∈ s, m i * sign (y i)) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp [partialScore, avg]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    constructor
    · rw [resample m i]
      simp only [insert_score hi]
      have he : ∀ u : ℝ, coin (m i) true * (sign true * sign (y i) + u) +
          coin (m i) false * (sign false * sign (y i) + u) = m i * sign (y i) + u := by
        intro u
        simp only [coin, sign, if_true, Bool.false_eq_true, if_false]
        ring
      simp only [he, avg_add, avg_const, ih.1]
    · rw [resample m i]
      simp only [insert_score hi]
      have he : ∀ u : ℝ, coin (m i) true * (sign true * sign (y i) + u)^2 +
          coin (m i) false * (sign false * sign (y i) + u)^2 =
          1 + (2*m i*sign (y i))*u + u^2 := by
        intro u
        cases y i <;> norm_num [coin, sign] <;> ring
      simp only [he, avg_add, avg_const, avg_scale, ih.1, ih.2]
      linarith only [congrArg (fun t => m i ^ 2 * t) (sign_sq (y i))]

theorem risk_query {m : I → ℝ} (hm : Valid m) (i : I) {c : ℝ} (hc : |c| ≤ 1) :
    risk m ≤ c^2 + coin (c*m i) true * risk (upd m i c) +
      coin (c*m i) false * risk (upd m i (-c)) := by
  let r := ∑ j ∈ univ.erase i, (1-m j^2)
  have hr (k : ℝ) : risk (upd m i k) = 1-nextMean (m i) k ^ 2 + r := by
    unfold risk
    rw [← add_sum_erase _ _ (mem_univ i), upd, Function.update_same]
    congr 1
    exact sum_congr rfl fun j hj => by rw [Function.update_noteq (mem_erase.mp hj).1]
  rw [hr, hr, risk, ← add_sum_erase _ _ (mem_univ i)]
  change 1 - m i ^ 2 + r ≤ _
  linarith only [pay_one (hm i) hc, congrArg (fun t => t * r) (coins (c*m i))]


/-- A post-read kernel may use the whole true table and have zero charged work. -/
structure Law (I : Type) [Fintype I] [DecidableEq I] where
  prob : Table I → ℝ
  nonneg : ∀ y, 0 ≤ prob y
  total : ∑ y, prob y = 1

/-- Free randomization, adaptive noisy probes, and exactly two ways to stop. -/
inductive Tree (I : Type) [Fintype I] [DecidableEq I]
  | emit (y : Table I)
  | read (post : Table I → Bool → Law I)
  | random (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (l r : Tree I)
  | ask (i : I) (yes no : Tree I)

structure Stats (I : Type) where
  hit : ℝ
  pre : ℝ
  free : Table I → ℝ
  paid : Bool → Table I → ℝ

def combine (p q fee : ℝ) (l r : Stats I) : Stats I :=
  ⟨p*l.hit + q*r.hit, fee + p*l.pre + q*r.pre,
   fun y => p*l.free y + q*r.free y, fun h y => p*l.paid h y + q*r.paid h y⟩

def run (c : ℝ) (a : Table I) : Tree I → Stats I
  | .emit y => ⟨0, 0, fun t => if y = t then 1 else 0, fun _ _ => 0⟩
  | .read post => ⟨1, 0, fun _ => 0, fun h => (post a h).prob⟩
  | .random p _ _ l r => combine p (1-p) 0 (run c a l) (run c a r)
  | .ask i l r => combine (coin (c*sign (a i)) true) (coin (c*sign (a i)) false)
      1 (run c a l) (run c a r)

theorem run_paid {c : ℝ} (hc : |c| ≤ 1) (a : Table I) (h : Bool) (y : Table I)
    (t : Tree I) : 0 ≤ (run c a t).paid h y := by
  induction t with
  | emit => exact le_rfl
  | read post => exact (post a h).nonneg y
  | random p lo hi _ _ hl hr =>
    exact add_nonneg (mul_nonneg lo hl) (mul_nonneg (sub_nonneg.mpr hi) hr)
  | ask i _ _ hl hr =>
    have ha : |c*sign (a i)| ≤ 1 := by simpa [abs_mul] using hc
    exact add_nonneg (mul_nonneg (coin_ok ha _) hl) (mul_nonneg (coin_ok ha _) hr)

def bill (c : ℝ) (a : Table I) (s : Stats I) :=
  Fintype.card I * s.hit + c^2 * s.pre + ∑ y, s.free y * score a y ^ 2

theorem bill_combine (c : ℝ) (a : Table I) (p q fee : ℝ) (l r : Stats I) :
    bill c a (combine p q fee l r) =
      c^2 * fee + p * bill c a l + q * bill c a r := by
  simp only [bill, combine, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

/-- A fixed terminal output pays its posterior second moment. At a read we
charge n, even if all subsequent operations are freely available. -/
theorem adaptive {c : ℝ} (hc : |c| ≤ 1) (t : Tree I) (m : I → ℝ) (hm : Valid m) :
    risk m ≤ avg m (fun a => bill c a (run c a t)) := by
  induction t generalizing m with
  | emit y =>
    have h : ∀ a, bill c a (run c a (.emit y)) = partialScore univ a y ^ 2 := by
      intro a
      simp [bill, run, score, partialScore, ite_mul]
    simp only [h, (moments m y univ).2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  | read post =>
    simp only [run, bill, mul_one, mul_zero, add_zero, zero_mul, sum_const_zero, avg_const]
    calc
      risk m ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun i _ => sub_le_self _ (sq_nonneg _)
      _ = _ := by simp
  | random p lo hi l r hl hr =>
    simp only [run, bill_combine, mul_zero, zero_add, avg_add, avg_scale]
    linarith only [mul_le_mul_of_nonneg_left (hl m hm) lo,
      mul_le_mul_of_nonneg_left (hr m hm) (sub_nonneg.mpr hi)]
  | ask i l r hl hr =>
    simp only [run, bill_combine, mul_one, avg_add, avg_const]
    rw [bayes hm i hc true, bayes hm i hc false]
    have ht : c*sign true = c := by simp [sign]
    have hf : c*sign false = -c := by simp [sign]
    rw [ht, hf]
    have ha := mul_ok hc (hm i)
    exact (risk_query hm i hc).trans (add_le_add
      (add_le_add_left (mul_le_mul_of_nonneg_left
        (hl _ (upd_ok hm i hc)) (coin_ok ha true)) _)
      (mul_le_mul_of_nonneg_left
        (hr _ (upd_ok hm i (show |-c| ≤ 1 by simpa using hc))) (coin_ok ha false)))

def goalLaw (b : ℝ) (a : Table I) (h : Bool) :=
  mass (fun i => b * sign h * sign (a i))

def Exact (t : Tree I) (c b : ℝ) :=
  ∀ (a : Table I) (h : Bool) (y : Table I),
    (run c a t).free y + (run c a t).paid h y = goalLaw b a h y

def overlap (b : ℝ) (a y : Table I) :=
  min (goalLaw b a true y) (goalLaw b a false y)

theorem dominated {c b : ℝ} {t : Tree I} (hc : |c| ≤ 1) (he : Exact t c b)
    (a y : Table I) : (run c a t).free y ≤ overlap b a y := by
  have h (z : Bool) : (run c a t).free y ≤ goalLaw b a z y := by
    rw [← he a z y]
    exact le_add_of_nonneg_right (run_paid hc a z y t)
  exact le_min (h true) (h false)

def fair (f : Table I → ℝ) := avg (fun _ => 0) f
def pRead (t : Tree I) (c : ℝ) := fair fun a => (run c a t).hit
def work (t : Tree I) (c : ℝ) := fair fun a => (run c a t).pre
def Budget (t : Tree I) (c B : ℝ) := ∀ a, (run c a t).pre ≤ B

theorem valid_zero : Valid (fun _ : I => 0) := by intro _; simp

/-- The overlap test with actual average work and no division by dimension. -/
theorem overlap_test {c b : ℝ} {t : Tree I} (hc : |c| ≤ 1) (he : Exact t c b) :
    (Fintype.card I : ℝ) ≤ Fintype.card I * pRead t c + c^2 * work t c +
      fair (fun a : Table I => ∑ y, overlap b a y * score a y ^ 2) := by
  have h := adaptive hc t _ valid_zero
  have h0 : risk (fun _ : I => 0) = Fintype.card I := by simp [risk]
  rw [h0] at h
  simp only [bill, avg_add, avg_scale] at h
  exact h.trans (add_le_add_left (avg_mono valid_zero fun a =>
    sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (dominated hc he a y) (sq_nonneg _)) _)


def walk (s : Finset I) (y : Table I) := ∑ i ∈ s, sign (y i)
def total (y : Table I) := walk univ y
def tilt (b : ℝ) (y : Table I) := ∏ i, (1 + b * sign (y i))
def factor (b : ℝ) (y : Table I) := min (tilt b y) (tilt (-b) y)

def align (a y : Table I) : Table I := fun i => y i == a i

theorem align_twice (a : Table I) : Function.Involutive (align a) := by
  intro y
  funext i
  simp only [align]
  cases y i <;> cases a i <;> rfl

theorem aligned (a y : Table I) (i : I) :
    sign (align a y i) = sign (a i)*sign (y i) := by
  simp only [align]
  cases a i <;> cases y i <;> norm_num [sign]

theorem goal_factor (b : ℝ) (h : Bool) (a y : Table I) :
    goalLaw b a h y = mass (fun _ => 0) (align a y) * tilt (b*sign h) (align a y) := by
  unfold goalLaw mass tilt
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [aligned]
  unfold coin
  ring

/-- The prior average of the overlap term equals the same fair-walk expectation
for every fixed table. This keeps both endpoints, even at ties. -/
theorem fixed_table (b : ℝ) (a : Table I) :
    (∑ y, overlap b a y * score a y ^ 2) =
      fair (fun y : Table I => factor b y * total y ^ 2) := by
  unfold fair avg
  rw [← Equiv.sum_comp (align_twice a).toPerm (fun y =>
    mass (fun _ => 0) y * (factor b y * total y ^ 2))]
  apply sum_congr rfl
  intro y _
  change _ = mass (fun _ => 0) (align a y) * (factor b (align a y) * total (align a y) ^ 2)
  have h : total (align a y) = score a y := by simp only [total, walk, aligned, score]
  rw [h, overlap, goal_factor, goal_factor, factor, ← mul_assoc,
    mul_min_of_nonneg _ _ (mass_ok valid_zero _)]
  simp [sign]

theorem work_le {t : Tree I} {c B : ℝ} (hb : Budget t c B) : work t c ≤ B :=
  (avg_mono valid_zero hb).trans_eq (avg_const _ B)

/-- Equation (2) for arbitrary finite index sets and finite decision trees. -/
theorem prepaid {c b B : ℝ} {t : Tree I} (hn : 0 < Fintype.card I)
    (hc : |c| ≤ 1) (he : Exact t c b) (hb : Budget t c B) :
    1 - fair (fun y : Table I => factor b y * total y ^ 2) / Fintype.card I ≤
      pRead t c + c^2 * B / Fintype.card I := by
  have h := overlap_test hc he
  simp only [fixed_table, fair, avg_const] at h
  have hn' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hn
  unfold fair
  field_simp
  apply div_le_div_of_nonneg_right _ hn'.le
  linarith only [h, mul_le_mul_of_nonneg_left (work_le hb) (sq_nonneg c)]

/-- The quadratic envelope is valid globally on the nonnegative half-line. -/
theorem exp_envelope {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1-x+x^2/2 := by
  rw [Real.exp_neg, ← one_div, div_le_iff (Real.exp_pos _)]
  have hp : 0 ≤ 1-x+x^2/2 := by linarith [sq_nonneg (x-1)]
  linarith only [mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hx) hp,
    sq_nonneg (x^2)]

theorem tilt_le {b : ℝ} (hb : |b| ≤ 1) (y : Table I) :
    tilt b y ≤ Real.exp (b * total y) := by
  rw [total, walk, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro i _
    have h : |b * sign (y i)| ≤ 1 := by simpa [abs_mul] using hb
    linarith [(abs_le.mp h).1]
  intro i _
  linarith only [Real.add_one_le_exp (b * sign (y i))]

theorem factor_le {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) (y : Table I) :
    factor b y ≤ 1 - b * |total y| + (b*|total y|)^2/2 := by
  have hb : |b| ≤ 1 := by rwa [abs_of_nonneg h0]
  refine le_trans ?_ (exp_envelope (mul_nonneg h0 (abs_nonneg _)))
  rcases le_total 0 (total y) with h|h
  · rw [abs_of_nonneg h, ← neg_mul]
    exact (min_le_right ..).trans (tilt_le (by simpa using hb) _)
  · rw [abs_of_nonpos h, mul_neg, neg_neg]
    exact (min_le_left ..).trans (tilt_le hb _)


/-! Fair-walk moments by symmetrizing one step. We only need a lower bound
on the third moment. This route does not require a binomial parity identity. -/

theorem avg_sub (m : I → ℝ) (f g : Table I → ℝ) :
    avg m (fun a => f a - g a) = avg m f - avg m g := by
  simp only [avg, mul_sub, sum_sub_distrib]

def restSum (i : I) (y : Table I) := walk (univ.erase i) y

theorem total_update (y : Table I) (i : I) (z : Bool) :
    total (Function.update y i z) = sign z + restSum i y := by
  unfold total walk restSum
  rw [← add_sum_erase _ _ (mem_univ i), Function.update_same]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_noteq (mem_erase.mp hj).1]

/-- The test on a re-randomized site is a centered difference, with all other
coordinates fixed. This remains true for a singleton index type. -/
theorem difference (i : I) (f g : ℝ → ℝ) :
    fair (fun y => sign (y i) * f (total y) - g (total y)) =
    fair (fun y => (f (restSum i y+1) - f (restSum i y-1) -
      (g (restSum i y+1) + g (restSum i y-1))) / 2) := by
  unfold fair
  rw [resample _ i]
  congr 1
  funext y
  simp only [Function.update_same, total_update, coin, zero_mul, sign, if_true,
    Bool.false_eq_true, if_false]
  rw [add_comm 1, show -1 + restSum i y = restSum i y - 1 by ring]
  ring

theorem aggregate (f g : ℝ → ℝ) :
    (∑ i : I, fair (fun y => sign (y i) * f (total y) - g (total y))) =
    fair (fun y : Table I => total y * f (total y) - Fintype.card I * g (total y)) := by
  unfold fair avg
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  rfl

theorem recurrence (f g : ℝ → ℝ)
    (h : ∀ x, f (x+1) - f (x-1) = g (x+1) + g (x-1)) :
    fair (fun y : Table I => total y * f (total y)) =
      Fintype.card I * fair (fun y : Table I => g (total y)) := by
  have hh := aggregate (I := I) f g
  have hz : ∀ i : I, fair (fun y => sign (y i) * f (total y) - g (total y)) = 0 := by
    intro i
    rw [difference]
    simp only [h, sub_self, zero_div, fair, avg_const]
  simp only [hz, sum_const_zero] at hh
  simp only [fair, avg_sub, avg_scale] at hh
  exact sub_eq_zero.mp hh.symm

def moment (I : Type) [Fintype I] [DecidableEq I] (j : ℕ) :=
  fair (fun y : Table I => |total y| ^ j)

theorem second (I : Type) [Fintype I] [DecidableEq I] :
    moment I 2 = (Fintype.card I : ℝ) := by
  have h := recurrence (I := I) (fun x => x) (fun _ => 1) (by intro x; ring)
  simp only [moment, sq_abs]
  simp only [pow_two]
  simpa only [fair, avg_const, mul_one] using h

theorem fourth (I : Type) [Fintype I] [DecidableEq I] :
    moment I 4 = 3 * (Fintype.card I : ℝ)^2 - 2 * Fintype.card I := by
  have h := recurrence (I := I) (fun x => x^3) (fun x => 3*x^2-2) (by intro x; ring)
  have h2 : avg (fun _ => 0) (fun y : Table I => total y^2) = Fintype.card I := by
    simpa only [moment, fair, sq_abs] using second I
  simp only [fair, avg_sub, avg_scale, avg_const, h2] at h
  have he (x : ℝ) : |x|^4 = x * x^3 := by
    rw [show 4 = 2*2 from rfl, pow_mul, sq_abs]
    ring
  simpa only [moment, he, fair] using h.trans (show
    (Fintype.card I : ℝ)*(3 * Fintype.card I - 2) =
      3*(Fintype.card I : ℝ)^2-2*Fintype.card I by ring)

def polarity (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

theorem polar (x : ℝ) : x * polarity x = |x| := by
  rcases lt_trichotomy x 0 with h|h|h
  · simp [polarity, h, not_lt.mpr h.le, abs_of_neg h]
  · simp [h, polarity]
  · simp [polarity, h, abs_of_pos h]

def cubicTest (k x : ℝ) := x*|x| + k*polarity x

theorem difference_bound (k x : ℝ) (hk : 0 ≤ k) (hk' : k = 1 ∨ |x| = 1) :
    2*|x+1| + 2*|x-1| ≤ cubicTest k (x+1) - cubicTest k (x-1) := by
  have h : polarity (x-1) ≤ polarity (x+1) := by
    unfold polarity
    split_ifs <;> linarith
  unfold cubicTest
  rcases le_or_lt 1 x with h1|h1
  · rw [abs_of_nonneg (show 0 ≤ x+1 by linarith), abs_of_nonneg (show 0 ≤ x-1 by linarith)]
    linarith only [mul_le_mul_of_nonneg_left h hk]
  rcases le_or_lt x (-1) with h2|h2
  · rw [abs_of_nonpos (show x+1 ≤ 0 by linarith), abs_of_nonpos (show x-1 ≤ 0 by linarith)]
    linarith only [mul_le_mul_of_nonneg_left h hk]
  have hk1 := hk'.resolve_right (ne_of_lt (abs_lt.mpr ⟨h2, h1⟩))
  have ha : 0 < x+1 := by linarith
  have hb : x-1 < 0 := by linarith
  rw [hk1, abs_of_pos ha, abs_of_neg hb]
  simp only [polarity, ha, hb, not_lt.mpr hb.le, if_true, if_false]
  linarith [sq_nonneg x]

/-- For n = 2, omitting the correction is essential. The other sign has
absolute value one, regardless of the position chosen. -/
theorem third (hn : 2 ≤ Fintype.card I) :
    (5/3 : ℝ)*Fintype.card I * moment I 1 ≤ moment I 3 := by
  let k : ℝ := if Fintype.card I = 2 then 0 else 1
  have hk : 0 ≤ k := by dsimp only [k]; split <;> norm_num
  have hrest (i : I) (y : Table I) : k = 1 ∨ |restSum i y| = 1 := by
    by_cases ht : Fintype.card I = 2
    · right
      have hc : (univ.erase i).card = 1 := by rw [card_erase_of_mem (mem_univ i), card_univ, ht]
      obtain ⟨j,hj⟩ := card_eq_one.mp hc
      simp [restSum, walk, hj]
    left
    simp [k, ht]
  have hh (i : I) : 0 ≤ fair (fun y => sign (y i) * cubicTest k (total y) -
      2 * |total y|) := by
    rw [difference i (cubicTest k) (fun x => 2*|x|)]
    unfold fair
    apply (avg_const (fun _ : I => 0) 0).symm.le.trans
    exact avg_mono valid_zero fun y => div_nonneg
      (sub_nonneg.mpr (difference_bound _ _ hk (hrest i y))) (by norm_num)
  have h := sum_nonneg (s := univ) fun i _ => hh i
  rw [aggregate (cubicTest k) (fun x => 2 * |x|)] at h
  have he (x : ℝ) : x*cubicTest k x = |x|^3 + k*|x| := by
    rw [cubicTest, mul_add, ← mul_assoc, ← sq, mul_left_comm x k, polar,
      show |x|^3 = x^2 * |x| by rw [pow_succ, sq_abs]]
  simp only [he, fair, avg_sub, avg_scale, avg_add] at h
  have hm : 0 ≤ moment I 1 := by
    unfold moment fair
    apply (avg_const (fun _ : I => 0) 0).symm.le.trans
    exact avg_mono valid_zero fun _ => pow_nonneg (abs_nonneg _) _
  have hb : k ≤ (Fintype.card I : ℝ) / 3 := by
    dsimp only [k]
    split
    · positivity
    · have h3 : (3 : ℝ) ≤ Fintype.card I := by
        exact_mod_cast (show 3 ≤ Fintype.card I by omega)
      linarith
  have hc := mul_le_mul_of_nonneg_right hb hm
  simp only [moment, fair, pow_one] at hc ⊢
  linarith only [h, hc]


/-- A polynomial minorant replaces the interpolation step. -/
theorem first_bound (hn : 0 < Fintype.card I) :
    Real.sqrt (Fintype.card I) / Real.sqrt 3 ≤ moment I 1 := by
  let n : ℝ := Fintype.card I
  have hn' : 0 < n := by dsimp only [n]; exact_mod_cast hn
  let u := Real.sqrt n
  let t := Real.sqrt 3 * u
  have hu : 0 < u := Real.sqrt_pos.mpr hn'
  have hu2 : u^2 = n := Real.sq_sqrt hn'.le
  have ht : t^2 = 3*n := by
    dsimp only [t]
    rw [mul_pow, hu2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have poly (x : ℝ) : (9*n)*|x|^2 ≤ |x|^4 + (6*n*t)*|x|^1 := by
    have h := mul_nonneg (sq_nonneg (|x|-t))
      (show 0 ≤ |x| * (|x|+2*t) by dsimp only [t]; positivity)
    have hn2 : n = t^2/3 := by linarith only [ht]
    rw [hn2]
    linarith only [h]
  have h := avg_mono valid_zero fun y : Table I => poly (total y)
  simp only [avg_add, avg_scale] at h
  change 9*n*moment I 2 ≤ moment I 4 + 6*n*t*moment I 1 at h
  rw [second, fourth] at h
  change 9*n*n ≤ 3*n^2-2*n+6*n*t*moment I 1 at h
  change u / Real.sqrt 3 ≤ _
  rw [div_le_iff (by positivity : 0 < Real.sqrt 3)]
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 6) hn') hu)
  dsimp only [t] at h
  linarith only [h, hn', congrArg (fun x => 6*n*x) hu2]

theorem envelope_mean (I : Type) [Fintype I] [DecidableEq I]
    {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    fair (fun y : Table I => factor b y * total y ^ 2) ≤
      moment I 2 - b*moment I 3 + (b^2/2)*moment I 4 := by
  have hh (y : Table I) : factor b y * total y^2 ≤
      |total y|^2 - b * |total y|^3 + (b^2/2)*|total y|^4 := by
    have h := mul_le_mul_of_nonneg_right (factor_le h0 h1 y) (sq_nonneg |total y|)
    rw [← sq_abs]
    linarith only [h]
  have h := avg_mono valid_zero hh
  simp only [avg_add, avg_sub, avg_scale] at h
  exact h

def linear (I : Type) [Fintype I] [DecidableEq I] (b : ℝ) := b * moment I 1

/-- Equation (3) with alpha equal to b times the square root of the horizon.
No budget at any other noise level is needed in this theorem. -/
theorem excess {t : Tree I} {c b B : ℝ} (hn : 2 ≤ Fintype.card I)
    (hc : |c| ≤ 1) (h0 : 0 ≤ b) (h1 : b ≤ 1) (he : Exact t c b) (hb : Budget t c B) :
    2*(b*Real.sqrt (Fintype.card I))/(3*Real.sqrt 3) -
        3*(b*Real.sqrt (Fintype.card I))^2/2 ≤
      pRead t c - linear I b + c^2 * B / Fintype.card I := by
  have hp : 0 < Fintype.card I := by omega
  have hn' : (0 : ℝ) < Fintype.card I := by exact_mod_cast hp
  have h := overlap_test hc he
  simp only [fixed_table, fair, avg_const] at h
  have env := envelope_mean I h0 h1
  rw [second, fourth] at env
  unfold fair at env
  have h3 := mul_le_mul_of_nonneg_left (third hn) h0
  have h2 := mul_le_mul_of_nonneg_left (work_le hb) (sq_nonneg c)
  have h4 := mul_nonneg (sq_nonneg b) hn'.le
  have hv : 2*b*moment I 1/3 - 3 * (b * Real.sqrt (Fintype.card I))^2 / 2 ≤
      pRead t c - linear I b + c^2 * B / Fintype.card I := by
    rw [mul_pow, Real.sq_sqrt hn'.le, linear]
    apply le_of_mul_le_mul_right _ hn'
    rw [add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith only [h, env, h3, h2, h4]
  apply le_trans _ hv
  apply sub_le_sub_right
  rw [show 2 * (b*Real.sqrt (Fintype.card I))/(3*Real.sqrt 3) =
    2*b*(Real.sqrt (Fintype.card I)/Real.sqrt 3)/3 by ring]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (first_bound hp) (by positivity)) (by norm_num)


/-- A rational lower bound on the coefficient in (3). -/
theorem slope {α : ℝ} (ha : 0 ≤ α) :
    3*α/8 ≤ 2*α/(3*Real.sqrt 3) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hu : 9*Real.sqrt 3 ≤ 16 := by nlinarith [sq_nonneg (Real.sqrt 3 - 16/9)]
  rw [le_div_iff (by positivity : 0 < 3*Real.sqrt 3)]
  linarith only [mul_le_mul_of_nonneg_right hu ha]

theorem chosen_cost {n r B c : ℝ} (hn : 0 < n) (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : 0 ≤ B) (he : c = n*r/(8*(n*r+B))) :
    n*r^2/(48*(n*r+B)) + c^2*B/n ≤ 2*(r*c)/(3*Real.sqrt 3)-3*(r*c)^2/2 := by
  have hc : 0 < c := by rw [he]; positivity
  have eq := (eq_div_iff (by positivity : 8*(n*r+B) ≠ 0)).mp he
  have hterm : n*r^2/(48*(n*r+B)) = r*c/6 := by
    rw [div_eq_iff (by positivity : 48*(n*r+B) ≠ 0)]
    linarith only [congrArg (fun x => r*x) eq]
  rw [hterm]
  refine le_trans ?_ (sub_le_sub_right (slope (mul_pos hr hc).le) _)
  apply le_of_mul_le_mul_right _ hn
  rw [add_mul, div_mul_cancel₀ _ hn.ne']
  have h1 := mul_le_mul_of_nonneg_left hr1 (show 0 ≤ n*r*c^2 by positivity)
  have h2 := mul_nonneg (sq_nonneg c) hb
  linarith only [h1, h2, congrArg (fun x => c*x) eq, show 0 < n*r*c by positivity]

/-- The adversary chooses a single noise level and then one actual table.
The uniform budget quantifier precedes these choices. -/
theorem hard_table {d r B : ℝ} (hn : 2 ≤ Fintype.card I) (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : r = d*Real.sqrt (Fintype.card I)) (hr1 : r ≤ 1) (hb : 0 ≤ B)
    (family : ℝ → Tree I)
    (he : ∀ c, 0 < c → c ≤ 1 → Exact (family c) c (d*c))
    (hw : ∀ c, 0 < c → c ≤ 1 → Budget (family c) c B) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c = Fintype.card I*r/(8*(Fintype.card I*r+B)) ∧
      ∃ a, Fintype.card I*r^2/(48*(Fintype.card I*r+B)) ≤
        (run c a (family c)).hit - linear I (d*c) := by
  have hn' : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast (show 0 < Fintype.card I by omega)
  have hr0 : 0 < r := by rw [hr]; positivity
  let c := Fintype.card I*r/(8*(Fintype.card I*r+B))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_iff (by positivity : 0 < 8*(Fintype.card I*r+B))]
    linarith [mul_pos hn' hr0]
  refine ⟨c, hc, hc1, rfl, ?_⟩
  have h := excess hn (show |c| ≤ 1 by rwa [abs_of_pos hc]) (mul_pos hd hc).le
    ((mul_le_mul hd1 hc1 hc.le zero_le_one).trans (by norm_num))
    (he c hc hc1) (hw c hc hc1)
  rw [show d*c*Real.sqrt (Fintype.card I) = r*c by rw [hr]; ring] at h
  obtain ⟨a, _, ha⟩ := exists_max_image (univ : Finset (Table I))
    (fun a => (run c a (family c)).hit) univ_nonempty
  have hav : pRead (family c) c ≤ (run c a (family c)).hit :=
    (avg_mono valid_zero (fun z => ha z (mem_univ z))).trans_eq (avg_const _ _)
  exact ⟨a, by linarith only [hav, h, chosen_cost hn' hr0 hr1 hb (c := c) rfl]⟩

def Cap (t : Tree I) (c p : ℝ) := ∀ a, (run c a t).hit ≤ p

theorem cap_mean {t : Tree I} {c p : ℝ} (h : Cap t c p) : pRead t c ≤ p :=
  (avg_mono valid_zero h).trans_eq (avg_const _ p)

/-- Any read cap with small drift forces pre-read work on this one experiment. -/
theorem cap_cost {t : Tree I} {c b B τ α : ℝ} (hn : 2 ≤ Fintype.card I)
    (hc : |c| ≤ 1) (h0 : 0 ≤ b) (h1 : b ≤ 1) (he : Exact t c b) (hb : Budget t c B)
    (ha : α = b*Real.sqrt (Fintype.card I)) (ha1 : α ≤ 1/16)
    (hp : Cap t c (linear I b + τ)) :
    Fintype.card I * (α/4 - τ) ≤ c^2 * B := by
  have h := excess hn hc h0 h1 he hb
  rw [← ha] at h
  have ha0 : 0 ≤ α := by rw [ha]; positivity
  have hn' : (0 : ℝ) < Fintype.card I := by
    exact_mod_cast (show 0 < Fintype.card I by omega)
  rw [mul_comm, ← le_div_iff hn']
  linarith only [h, slope ha0, cap_mean hp, mul_le_mul_of_nonneg_left ha1 ha0, ha0]

theorem exact_cost {t : Tree I} {d B τ r : ℝ} (hn : 2 ≤ Fintype.card I)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (he : Exact t 1 d) (hb : Budget t 1 B)
    (hr : r = d*Real.sqrt (Fintype.card I)) (hr1 : r ≤ 1/16) (ht : τ ≤ r/8)
    (hp : Cap t 1 (linear I d + τ)) : Fintype.card I * r / 8 ≤ B := by
  have h := cap_cost hn (by simp) hd hd1 he hb hr hr1 hp
  linarith only [h, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

/-- In the noisy instance the two replies are ±s. Their variance is
s²(1-c²), bounded by s² even though the mean can be much smaller. -/
theorem reply_variance (s c : ℝ) (a : Bool) :
    (∑ z, coin (c*sign a) z * (s*sign z - s*c*sign a)^2) =
      s^2 * (1-c^2) ∧ s^2 * (1-c^2) ≤ s^2 := by
  constructor
  · rw [Fintype.sum_bool]
    cases a <;> norm_num [coin, sign] <;> ring
  linarith only [sq_nonneg (s*c)]

theorem variance_cost {t : Tree I} {d s c B τ r : ℝ} (hn : 2 ≤ Fintype.card I)
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 < τ)
    (hr : r = d*Real.sqrt (Fintype.card I)) (hr0 : 0 < r) (hr1 : r ≤ 1/16)
    (hc : c = 8*τ/(r*s)) (hc1 : c ≤ 1)
    (he : Exact t c (d*s*c)) (hb : Budget t c B)
    (hp : Cap t c (linear I (d*s*c) + τ)) :
    Fintype.card I * s^2 * r^2 / (64*τ) ≤ B := by
  have hc0 : 0 < c := by rw [hc]; positivity
  have eq := (eq_div_iff (mul_pos hr0 hs).ne').mp hc
  have hh : 8*τ = d*s*c*Real.sqrt (Fintype.card I) := by rw [← eq, hr]; ring
  have ha : 8*τ ≤ 1/16 := by
    rw [← eq]
    have h := mul_le_mul hc1 (mul_le_mul_of_nonneg_left hs1 hr0.le) (mul_pos hr0 hs).le
      zero_le_one
    linarith only [hr1, h]
  have h1 : d*s*c ≤ 1 := by
    have h := mul_le_mul (mul_le_mul hd1 hs1 hs.le zero_le_one) hc1 hc0.le
      (show (0:ℝ) ≤ 1*1 by norm_num)
    simpa using h
  have h := cap_cost hn (show |c| ≤ 1 by rwa [abs_of_pos hc0])
    (by positivity : 0 ≤ d*s*c) h1 he hb hh ha hp
  rw [div_le_iff (by positivity : 0 < 64*τ)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (r*s)),
    congrArg (fun x => x^2*B) eq]

theorem infeasible {n r s τ B : ℝ} (hn : 0 ≤ n) (hr : 0 < r) (hs : 0 < s)
    (hs1 : s ≤ 1) (ht : 0 < τ) (hi : 1 < 8*τ/(r*s)) (hb : n*r/8 ≤ B) :
    n*s^2*r^2/(64*τ) ≤ B := by
  rw [lt_div_iff (mul_pos hr hs)] at hi
  apply le_trans _ hb
  rw [div_le_iff (by positivity : 0 < 64*τ)]
  have h : r*s^2 ≤ 8*τ := by
    linarith only [hi, mul_le_mul_of_nonneg_left hs1 (mul_pos hr hs).le]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hn hr.le)]

#print axioms Direction.adaptive
#print axioms Direction.prepaid
#print axioms Direction.excess
#print axioms Direction.hard_table
#print axioms Direction.exact_cost
#print axioms Direction.reply_variance
#print axioms Direction.variance_cost
#print axioms Direction.infeasible


/-! Two sites. This section includes explicit tree descriptions in the ideal
real model. All inequalities are proved symbolically in b, c and the cap p. -/

theorem free_total (t : Tree I) (c : ℝ) (a : Table I) :
    (∑ y, (run c a t).free y) = 1 - (run c a t).hit := by
  induction t with
  | emit y => simp [run]
  | read post => simp [run]
  | random p lo hi l r hl hr =>
    simp only [run, combine, sum_add_distrib, ← mul_sum, hl, hr]
    ring
  | ask i l r hl hr =>
    simp only [run, combine, sum_add_distrib, ← mul_sum, hl, hr]
    linarith only [coins (c*sign (a i))]

theorem pre_nonneg {c : ℝ} (hc : |c| ≤ 1) (a : Table I) (t : Tree I) :
    0 ≤ (run c a t).pre := by
  induction t with
  | emit => exact le_rfl
  | read => exact le_rfl
  | random p lo hi _ _ hl hr =>
    exact add_nonneg (add_nonneg le_rfl (mul_nonneg lo hl))
      (mul_nonneg (sub_nonneg.mpr hi) hr)
  | ask i _ _ hl hr =>
    have ha : |c*sign (a i)| ≤ 1 := by simpa [abs_mul] using hc
    exact add_nonneg (add_nonneg zero_le_one (mul_nonneg (coin_ok ha _) hl))
      (mul_nonneg (coin_ok ha _) hr)

namespace Pair

abbrev Path := Table Bool
def pair (x y : Bool) : Path := fun i => if i then x else y

def pairEquiv : Bool × Bool ≃ Path where
  toFun z := pair z.1 z.2
  invFun y := (y true, y false)
  left_inv _ := rfl
  right_inv y := by funext i; cases i <;> rfl

theorem sum_pair (f : Path → ℝ) :
    ∑ y, f y = f (pair true true) + f (pair true false) +
      (f (pair false true) + f (pair false false)) := by
  rw [← Equiv.sum_comp pairEquiv f, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem pair_overlap {b : ℝ} (h0 : 0 ≤ b) :
    fair (fun y : Path => factor b y * total y ^ 2) = 2*(1-b)^2 := by
  have h : (1-b)*(1-b) ≤ (1+b)*(1+b) := by linarith
  unfold fair avg
  rw [sum_pair]
  norm_num [mass, coin, factor, tilt, total, walk, Fintype.prod_bool, Fintype.sum_bool,
    pair, sign, min_def, sub_eq_add_neg] at *
  split_ifs <;> linarith

theorem minimum_hit {t : Tree Bool} {c b : ℝ} (hc : |c| ≤ 1)
    (h0 : 0 ≤ b) (he : Exact t c b) (a : Path) : b ≤ (run c a t).hit := by
  have hs : (∑ y, overlap b a y) = 1-b := by
    have hv : ∀ y, overlap b a y = mass (fun _ => 0) (align a y) * factor b (align a y) := by
      intro y
      rw [overlap, goal_factor, goal_factor, factor, mul_min_of_nonneg _ _ (mass_ok valid_zero _)]
      simp [sign]
    simp only [hv]
    have heq := Equiv.sum_comp (align_twice a).toPerm
      (fun y => mass (fun _ => 0) y * factor b y)
    refine heq.trans ?_
    rw [sum_pair]
    norm_num [mass, coin, factor, tilt, Fintype.prod_bool, pair, sign, min_def]
    split_ifs <;> linarith
  have h := sum_le_sum (s := univ) fun y _ => dominated hc he a y
  rw [free_total, hs] at h
  linarith

def weight (c b p : ℝ) := max 0 (2*b-b^2-p) / c^2

theorem lower {t : Tree Bool} {c b p B : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h0 : 0 ≤ b) (he : Exact t c b) (hp : Cap t c p) (hb : Budget t c B) :
    2 * weight c b p ≤ B := by
  have hc' : |c| ≤ 1 := by rwa [abs_of_pos hc]
  have h := overlap_test hc' he
  simp only [fixed_table, pair_overlap h0, Fintype.card_bool, Nat.cast_ofNat] at h
  rw [fair, avg_const] at h
  have hc2 := mul_le_mul_of_nonneg_left (work_le hb) (sq_nonneg c)
  have hn := (pre_nonneg hc' (pair true true) t).trans (hb _)
  unfold weight
  rw [← mul_div_assoc, div_le_iff (by positivity : 0 < c^2)]
  rcases le_total 0 (2*b-b^2-p) with hpos|hneg
  · rw [max_eq_right hpos]
    linarith only [h, cap_mean hp, hc2]
  · rw [max_eq_left hneg, mul_zero]
    exact mul_nonneg hn (sq_nonneg _)

def fairBit (l r : Tree Bool) := Tree.random (1/2) (by norm_num) (by norm_num) l r

def linked (z : Bool) := fairBit (.emit (pair true z)) (.emit (pair false (!z)))
def idle := fairBit (linked true) (linked false)
def follow (z : Bool) := Tree.ask false (linked (!z)) (linked z)
def probe := Tree.ask true (follow true) (follow false)

def parity (y : Path) := sign (y true)*sign (y false)
def product (a y : Path) := parity a * parity y

theorem pair_eq (x z y u : Bool) : pair x z = pair y u ↔ x = y ∧ z = u := by
  constructor
  · intro h
    exact ⟨congrFun h true, congrFun h false⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem linked_free (c : ℝ) (a : Path) (z : Bool) (y : Path) :
    (run c a (linked z)).free y = (1 + sign z * parity y)/4 := by
  obtain ⟨⟨x,u⟩,rfl⟩ := pairEquiv.surjective y
  change (run c a (linked z)).free (pair x u) = (1+sign z * parity (pair x u))/4
  cases z <;> cases x <;> cases u <;>
    norm_num [run, linked, fairBit, combine, parity, pair, sign, pair_eq]

theorem fair_free (l r : Tree Bool) (c : ℝ) (a y : Path) :
    (run c a (fairBit l r)).free y = (1/2)*(run c a l).free y +
      (1-1/2)*(run c a r).free y := rfl

theorem ask_free (i : Bool) (l r : Tree Bool) (c : ℝ) (a y : Path) :
    (run c a (.ask i l r)).free y = coin (c*sign (a i)) true * (run c a l).free y +
      coin (c*sign (a i)) false * (run c a r).free y := rfl

theorem idle_free (c : ℝ) (a y : Path) : (run c a idle).free y = 1/4 := by
  rw [idle, fair_free, linked_free, linked_free]
  norm_num [sign]
  ring

theorem probe_free (c : ℝ) (a y : Path) :
    (run c a probe).free y = (1 - c^2 * product a y)/4 := by
  simp only [probe, follow, ask_free, linked_free, product, parity, coin, sign,
    Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false]
  ring

theorem probe_cost (c : ℝ) (a y : Path) (h : Bool) :
    (run c a probe).hit = 0 ∧ (run c a probe).pre = 2 ∧
    (run c a probe).paid h y = 0 ∧ (run c a idle).hit = 0 ∧
    (run c a idle).pre = 0 ∧ (run c a idle).paid h y = 0 := by
  norm_num [probe, follow, idle, linked, fairBit, run, combine, coin, sign]
  ring


def shared (c b p : ℝ) (a y : Path) :=
  (1-p-weight c b p*c^2*product a y)/4

theorem shared_sum (c b p : ℝ) (a : Path) : ∑ y, shared c b p a y = 1-p := by
  rw [sum_pair]
  norm_num [shared, product, parity, pair, sign]
  ring

theorem shared_le {c b p : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hbp : b ≤ p)
    (hp : p ≤ 1) (a : Path) (h : Bool) (y : Path) :
    shared c b p a y ≤ goalLaw b a h y := by
  let x := sign h * sign (a true) * sign (y true)
  let z := sign h * sign (a false) * sign (y false)
  have hx : x = 1 ∨ x = -1 := by
    have h2 : x^2 = 1 := by simp [x, mul_pow]
    exact (sq_eq_one_iff).mp h2
  have hz : z = 1 ∨ z = -1 := by
    have h2 : z^2 = 1 := by simp [z, mul_pow]
    exact (sq_eq_one_iff).mp h2
  have hprod : product a y = x*z := by
    unfold product parity
    dsimp only [x,z]
    linarith only [congrArg (fun t => t * sign (a true) * sign (y true) *
      sign (a false) * sign (y false)) (sign_sq h)]
  have hgoal : goalLaw b a h y = (1+b*x)*(1+b*z)/4 := by
    rw [goalLaw, mass, Fintype.prod_bool]
    dsimp only [coin,x,z]
    ring
  rw [shared, hprod, hgoal, weight, div_mul_cancel₀ _ (by positivity : c^2 ≠ 0)]
  have hm : max 0 (2*b-b^2-p) ≤ p-b^2 :=
    max_le (by nlinarith [mul_le_mul_of_nonneg_left (hbp.trans hp) hb]) (by linarith)
  have hl := le_max_right (0:ℝ) (2*b-b^2-p)
  rcases hx with hx|hx <;> rcases hz with hz|hz <;> rw [hx,hz] <;> linarith

def residual {c b p : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hbp : b ≤ p)
    (hp : p ≤ 1) (hp0 : 0 < p) (a : Path) (h : Bool) : Law Bool where
  prob y := (goalLaw b a h y - shared c b p a y)/p
  nonneg y := div_nonneg (sub_nonneg.mpr (shared_le hc hb hbp hp a h y)) hp0.le
  total := by
    rw [← sum_div, sum_sub_distrib, shared_sum, goalLaw, mass_total]
    exact (div_eq_iff hp0.ne').mpr (by ring)

/-- First choose the two-probe branch, then the read branch conditionally.
This order also handles a read cap of one. -/
theorem attainable {c b p : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (hbp : b ≤ p)
    (hp : p ≤ 1) (hw : weight c b p ≤ 1-p) :
    ∃ t : Tree Bool, Exact t c b ∧ ∀ a, (run c a t).hit = p ∧
        (run c a t).pre = 2 * weight c b p := by
  rcases (hb.trans hbp).eq_or_lt with hzero|hp0
  · have hb0 : b = 0 := by linarith
    subst b
    subst p
    refine ⟨idle, ?_, ?_⟩
    · intro a h y
      rw [idle_free, (probe_cost c a y h).2.2.2.2.2]
      norm_num [goalLaw, mass, Fintype.prod_bool, coin]
    intro a
    obtain ⟨_,_,_,hi,hw',_⟩ := probe_cost c a a true
    simp [hi, hw', weight]
  let w := weight c b p
  have hw0 : 0 ≤ w := div_nonneg (le_max_left _ _) (sq_nonneg _)
  have hw1 : w ≤ 1 := by dsimp only [w]; linarith
  have hd : 0 < 1-w := by dsimp only [w]; linarith
  let q := p/(1-w)
  have hq0 : 0 ≤ q := div_nonneg hp0.le hd.le
  have hq1 : q ≤ 1 := (div_le_iff hd).mpr (by dsimp only [w] at *; linarith)
  have hq : (1-w)*q = p := mul_div_cancel₀ _ hd.ne'
  let post := residual hc hb hbp hp hp0
  let t := Tree.random w hw0 hw1 probe (.random q hq0 hq1 (.read post) idle)
  have hf (a y : Path) : (run c a t).free y = shared c b p a y := by
    change w*(run c a probe).free y + (1-w)*(q*0 + (1-q)*(run c a idle).free y) = _
    rw [probe_free, idle_free, shared]
    change _ = (1-p-w*c^2*product a y)/4
    linarith only [hq]
  refine ⟨t, ?_, ?_⟩
  · intro a h y
    rw [hf]
    obtain ⟨_,_,hz,_,_,hi⟩ := probe_cost c a y h
    change _ + (w*(run c a probe).paid h y + (1-w)*
      (q*(post a h).prob y + (1-q)*(run c a idle).paid h y)) = _
    rw [hz, hi, mul_zero, mul_zero, add_zero, zero_add, ← mul_assoc, hq]
    change _ + p*((goalLaw b a h y - shared c b p a y)/p) = _
    rw [mul_div_cancel₀ _ hp0.ne']
    ring
  intro a
  obtain ⟨h1,h2,_,h3,h4,_⟩ := probe_cost c a a true
  change w*(run c a probe).hit + (1-w)*(q*1+(1-q)*(run c a idle).hit) = p ∧
    0 + w*(run c a probe).pre + (1-w)*(0 + q*0 + (1-q)*(run c a idle).pre) = 2*w
  rw [h1,h2,h3,h4]
  constructor <;> linarith only [hq]

theorem optimum {c b p : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hb : 0 ≤ b) (hbp : b ≤ p)
    (hp : p ≤ 1) (hw : weight c b p ≤ 1-p) :
    IsLeast {B : ℝ | ∃ t : Tree Bool, Exact t c b ∧ Cap t c p ∧ Budget t c B}
      (2 * weight c b p) := by
  constructor
  · obtain ⟨t,ht,hcost⟩ := attainable hc hb hbp hp hw
    exact ⟨t, ht, fun a => (hcost a).1.le, fun a => (hcost a).2.le⟩
  rintro B ⟨t,ht,hr,hw'⟩
  exact lower hc hc1 hb ht hr hw'

theorem perfect {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    IsLeast {B : ℝ | ∃ t : Tree Bool, Exact t 1 b ∧ Cap t 1 b ∧ Budget t 1 B}
      (2*b*(1-b)) := by
  have hw : weight 1 b b = b*(1-b) := by
    simp only [weight, one_pow, div_one]
    rw [max_eq_right (by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb1)] : 0 ≤ 2*b-b^2-b)]
    ring
  rw [mul_assoc, ← hw]
  exact optimum zero_lt_one le_rfl hb le_rfl hb1 (by rw [hw]; nlinarith [sq_nonneg (1-b)])

/-- This threshold holds even where the two-probe construction for a
positive work budget might not be available. -/
theorem zero_threshold {c b p : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hp : p ≤ 1) :
    (∃ t : Tree Bool, Exact t c b ∧ Cap t c p ∧ Budget t c 0) ↔ 2*b-b^2 ≤ p := by
  constructor
  · rintro ⟨t,he,hcap,hbudget⟩
    have h := lower hc hc1 hb he hcap hbudget
    rw [weight, ← mul_div_assoc, div_le_iff (by positivity : 0 < c^2)] at h
    linarith only [h, le_max_right (0:ℝ) (2*b-b^2-p)]
  intro h
  have hbp : b ≤ p := by linarith [mul_nonneg hb (sub_nonneg.mpr hb1)]
  have hw : weight c b p = 0 := by
    rw [weight, max_eq_left (sub_nonpos.mpr h), zero_div]
  obtain ⟨t,he,hcost⟩ := attainable hc hb hbp hp (by rw [hw]; linarith)
  exact ⟨t,he,fun a => (hcost a).1.le,fun a => by rw [(hcost a).2,hw,mul_zero]⟩

#print axioms Direction.Pair.zero_threshold
#print axioms Direction.Pair.minimum_hit
#print axioms Direction.Pair.lower
#print axioms Direction.Pair.attainable
#print axioms Direction.Pair.optimum
#print axioms Direction.Pair.perfect

end Pair


/-- Removing the horizon restriction would make the uniform gap false.
A single position needs no pre-read queries, even at the linear read cap. -/
def point (x : Table I) : Law I where
  prob y := if x = y then 1 else 0
  nonneg y := by dsimp only; split <;> norm_num
  total := by simp

theorem one_site {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ t : Tree Unit, ∀ c : ℝ, Exact t c b ∧
      ∀ a, (run c a t).hit = b ∧ (run c a t).pre = 0 := by
  let post := fun (a : Table Unit) (h : Bool) => point (fun _ : Unit => h == a ())
  let u : Tree Unit := .random (1/2) (by norm_num) (by norm_num)
    (.emit (fun _ => true)) (.emit (fun _ => false))
  refine ⟨.random b hb hb1 (.read post) u, fun c => ⟨?_, ?_⟩⟩
  · intro a h y
    have e (x : Bool) : ((fun _ : Unit => x) = y) ↔ x = y () :=
      ⟨fun hxy => congrFun hxy (), fun hxy => funext fun i => by cases i; exact hxy⟩
    simp only [u, post, run, combine, point, e, goalLaw, mass, Fintype.prod_unique,
      show (default : Unit) = () from rfl, coin]
    cases a () <;> cases y () <;> cases h <;> norm_num [sign] <;> ring
  intro a
  simp [run, u, combine]

theorem one_linear (b : ℝ) : linear Unit b = b := by
  have ht : ∀ y : Table Unit, |total y| = 1 := by
    intro y
    simp [total, walk, Fintype.sum_unique]
  simp only [linear, moment, ht, one_pow, fair, avg_const, mul_one]

#print axioms Direction.one_linear
#print axioms Direction.one_site
end Direction
