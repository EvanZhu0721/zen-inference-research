import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators

/-!
# Simulating adaptive draws from a finite menu

All expectations are finite sums. A world fixes the original word, not a
prior. A reader may branch on every returned name and on private coins.
Only completed, previously unopened cells are draws. The simulator pays
for fresh tapes, caches roots, and switches permanently to exact inventory
sampling after the first full read.
-/

noncomputable section
namespace QTCompression

variable {Y T Z I A G : Type}

structure Law [Fintype Y] (p : Y → ℝ) : Prop where
  nn : ∀ y, 0 ≤ p y
  unit : ∑ y, p y = 1

def avg [Fintype Y] (p f : Y → ℝ) : ℝ := ∑ y, p y * f y

def mix (e x y : ℝ) : ℝ := (1 - e) * x + e * y

section Expectations
variable [Fintype Y] {p q : Y → ℝ}

theorem avg_add (p f g : Y → ℝ) :
    avg p (fun y => f y + g y) = avg p f + avg p g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_const (hp : Law p) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg, ← Finset.sum_mul, hp.unit, one_mul]

theorem avg_le (hp : Law p) {f g : Y → ℝ} (h : ∀ y, 0 < p y → f y ≤ g y) :
    avg p f ≤ avg p g := by
  apply Finset.sum_le_sum
  intro y _
  rcases (hp.nn y).eq_or_lt with hz | hpos
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (h y hpos) hpos.le

theorem avg_eq (hp : Law p) {f g : Y → ℝ} (h : ∀ y, 0 < p y → f y = g y) :
    avg p f = avg p g :=
  le_antisymm (avg_le hp fun y hy => (h y hy).le) (avg_le hp fun y hy => (h y hy).ge)

theorem avg_nn (hp : Law p) {f : Y → ℝ} (h : ∀ y, 0 < p y → 0 ≤ f y) :
    0 ≤ avg p f := by
  rw [← avg_const hp 0]
  exact avg_le hp h

theorem avg_mix (p q f : Y → ℝ) (e : ℝ) :
    avg (fun y => mix e (p y) (q y)) f = mix e (avg p f) (avg q f) := by
  simp only [avg, mix, Finset.mul_sum, add_mul, mul_assoc, Finset.sum_add_distrib]

/-- The mass of the inverse image of one outcome, including zero-weight tapes. -/
def imageMass [DecidableEq Z] (p : Y → ℝ) (f : Y → Z) (z : Z) : ℝ :=
  ∑ y, if f y = z then p y else 0

theorem image_pos [DecidableEq Z] (hp : Law p) (f : Y → Z) {y : Y} (hy : 0 < p y) :
    0 < imageMass p f (f y) := by
  unfold imageMass
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun t => if f t = f y then p t else 0)
    (fun t _ => by dsimp only; split <;> [exact hp.nn t; exact le_rfl]) (Finset.mem_univ y)
  simp only [if_true] at h
  exact hy.trans_le h

theorem avg_image [Fintype Z] [DecidableEq Z] (p : Y → ℝ) (f : Y → Z) (g : Z → ℝ) :
    avg (imageMass p f) g = avg p (fun y => g (f y)) := by
  simp only [avg, imageMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [ite_mul]

end Expectations

section Inventory
variable [Fintype Y]

def total (c : Y → ℕ) : ℕ := ∑ y, c y

def row (c : Y → ℕ) (y : Y) : ℝ := (c y : ℝ) / (total c : ℝ)

def left (c d : Y → ℕ) (y : Y) : ℕ := c y - d y

/-- An inventory may be exhausted. A further draw requires strict slack. -/
def Fits (c d : Y → ℕ) : Prop := ∀ y, d y ≤ c y

def Large (c : Y → ℕ) (K : ℕ) (e : ℝ) : Prop :=
  ∀ y, 0 < c y → (K : ℝ) ≤ e * c y

variable {c d : Y → ℕ} {K : ℕ} {e : ℝ}

theorem entry_le_total (d : Y → ℕ) (y : Y) : d y ≤ total d :=
  Finset.single_le_sum (f := d) (fun t _ => Nat.zero_le (d t)) (Finset.mem_univ y)

theorem total_left (h : Fits c d) : total (left c d) + total d = total c := by
  unfold total left
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => Nat.sub_add_cancel (h y)

theorem row_law (hc : 0 < total c) : Law (row c) := by
  constructor
  · intro y
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · unfold row total
    rw [← Finset.sum_div, ← Nat.cast_sum, div_self (Nat.cast_pos.mpr hc).ne']

theorem row_pos (hc : 0 < total c) (y : Y) : 0 < row c y ↔ 0 < c y := by
  unfold row
  rw [lt_div_iff (Nat.cast_pos.mpr hc), zero_mul, Nat.cast_pos]

theorem left_pos (fit : Fits c d) (live : total d < total c) : 0 < total (left c d) := by
  have h := total_left fit
  omega

/-- Exhausting a rare name can break domination. The lower count bound is
required only for positive counts, with no lower bound on zero entries. -/
theorem row_domination (fit : Fits c d) (live : total d < total c)
    (early : total d ≤ K) (big : Large c K e) (y : Y) :
    (1 - e) * row c y ≤ row (left c d) y := by
  have hl := left_pos fit live
  rcases Nat.eq_zero_or_pos (c y) with hz | hy
  · rw [show row c y = 0 by simp [row, hz], mul_zero]
    exact (row_law hl).nn y
  have hd : (d y : ℝ) ≤ e * c y :=
    (Nat.cast_le.mpr ((entry_le_total d y).trans early)).trans (big y hy)
  have htot : total (left c d) ≤ total c := by
    have h := total_left fit
    omega
  calc
    (1 - e) * row c y = (1 - e) * (c y : ℝ) / (total c : ℝ) :=
      (mul_div_assoc ..).symm
    _ ≤ (left c d y : ℝ) / (total c : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [left, Nat.cast_sub (fit y), sub_mul, one_mul]
      exact sub_le_sub_left hd _
    _ ≤ row (left c d) y :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hl) (Nat.cast_le.mpr htot)

/-- The residual will be evaluated only after the full read. -/
def residual (e : ℝ) (p r : Y → ℝ) (y : Y) : ℝ := (r y - (1 - e) * p y) / e

theorem residual_split {p r : Y → ℝ} (hp : Law p) (hr : Law r)
    (he : 0 < e) (h : ∀ y, (1 - e) * p y ≤ r y) :
    Law (residual e p r) ∧ (fun y => mix e (p y) (residual e p r y)) = r := by
  constructor
  · constructor
    · intro y
      exact div_nonneg (sub_nonneg.mpr (h y)) he.le
    · unfold residual
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.unit, hr.unit,
        mul_one, sub_sub_cancel, div_self he.ne']
  · funext y
    rw [mix, residual, mul_div_cancel₀ _ he.ne', add_sub_cancel]

theorem inventory_split (fit : Fits c d) (live : total d < total c)
    (early : total d ≤ K) (big : Large c K e) (he : 0 < e) :
    Law (residual e (row c) (row (left c d))) ∧
    (fun y => mix e (row c y) (residual e (row c) (row (left c d)) y)) = row (left c d) :=
  residual_split (row_law (Nat.zero_lt_of_lt live)) (row_law (left_pos fit live)) he
    (row_domination fit live early big)

end Inventory


/-! ## Histograms and saved credit

Taking a constant group map pools all repeats. Taking the identity
keeps a separate budget for each table. The group need not be inhabited.
-/

abbrev History (I Y : Type) := I → Y → ℕ

def emptyHist : History I Y := fun _ _ => 0

def advance [DecidableEq I] [DecidableEq Y] (d : History I Y) (i : I) (y : Y) :
    History I Y :=
  Function.update d i (fun z => d i z + if z = y then 1 else 0)

def Valid (c d : History I Y) : Prop := ∀ i, Fits (c i) (d i)

section History
variable [Fintype Y] [DecidableEq I] [DecidableEq Y]
  {c d : History I Y} {i : I} {y : Y}

theorem advance_here (d : History I Y) (i : I) (y : Y) :
    total (advance d i y i) = total (d i) + 1 := by
  simp [advance, total, Finset.sum_add_distrib]

theorem advance_else (d : History I Y) (i : I) (y : Y) {j : I} (h : j ≠ i) :
    advance d i y j = d j := by simp [advance, Function.update_apply, h]

theorem advance_valid (hd : Valid c d) (live : total (d i) < total (c i))
    (hy : 0 < row (left (c i) (d i)) y) : Valid c (advance d i y) := by
  have hl := (row_pos (left_pos (hd i) live) y).mp hy
  have hlt := Nat.lt_of_sub_pos hl
  intro j z
  by_cases hj : j = i
  · subst j
    by_cases hz : z = y
    · subst z
      simpa [advance] using Nat.succ_le_of_lt hlt
    · simpa [advance, hz] using hd i z
  · rw [advance_else _ _ _ hj]
    exact hd j z

theorem first_row (hc : total (d i) = 0) (b : Y → ℕ) : row (left b (d i)) = row b := by
  have h : left b (d i) = b := by
    funext z
    have hz := Nat.eq_zero_of_le_zero ((entry_le_total (d i) z).trans hc.le)
    simp [left, hz]
  rw [h]

end History

section Budget
variable [Fintype I] [Fintype Y] [DecidableEq G]

def repeats (group : I → G) (d : History I Y) (g : G) : ℕ :=
  ∑ i, if group i = g then total (d i) - 1 else 0

/-- Credit is needed only until the first revelation. -/
def credit [Fintype G] (group : I → G) (rate : G → ℝ) (d : History I Y) : ℝ :=
  ∑ g, (repeats group d g : ℝ) * rate g

variable (group : I → G) (d : History I Y) (i : I)

theorem own_repeats_le : total (d i) - 1 ≤ repeats group d (group i) := by
  have h := Finset.single_le_sum
    (f := fun j => if group j = group i then total (d j) - 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simpa only [if_true, repeats] using h

theorem early_count {K : ℕ} (h : repeats group d (group i) < K) : total (d i) ≤ K := by
  have := own_repeats_le group d i
  omega

variable [Fintype G] {rate : G → ℝ}

theorem credit_nn (hr : ∀ g, 0 ≤ rate g) : 0 ≤ credit group rate d :=
  Finset.sum_nonneg fun g _ => mul_nonneg (Nat.cast_nonneg _) (hr g)

theorem tail_covered {K : ℕ} {B : ℝ} (hr : ∀ g, 0 ≤ rate g)
    (funded : B ≤ (K : ℝ) * rate (group i)) (late : K ≤ repeats group d (group i)) :
    B ≤ credit group rate d := by
  apply (funded.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr late) (hr _))).trans
  exact Finset.single_le_sum (f := fun g => (repeats group d g : ℝ) * rate g)
    (fun g _ => mul_nonneg (Nat.cast_nonneg _) (hr g)) (Finset.mem_univ (group i))

variable [DecidableEq I] [DecidableEq Y]

theorem repeats_advance (y : Y) (g : G) :
    repeats group (advance d i y) g = repeats group d g +
      if group i = g then (if total (d i) = 0 then 0 else 1) else 0 := by
  let a := if group i = g then (if total (d i) = 0 then 0 else 1 : ℕ) else 0
  have ha : ∑ j : I, (if j = i then a else 0) = a := by simp
  change _ = _ + a
  rw [← ha, repeats, repeats, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [advance_here, if_true, a]
    split_ifs <;> omega
  · simp [advance_else d i y hj, hj]

theorem credit_advance (rate : G → ℝ) (y : Y) :
    credit group rate (advance d i y) =
      credit group rate d + if total (d i) = 0 then 0 else rate (group i) := by
  by_cases h : total (d i) = 0
  · simp [credit, repeats_advance, h]
  · simp [credit, repeats_advance, h, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      ite_mul]

theorem credit_empty (rate : G → ℝ) : credit group rate (emptyHist : History I Y) = 0 := by
  simp [credit, repeats, total, emptyHist]

end Budget


/-! ## Paid tapes at a fixed word

The menu and its coins are shared across words. The word determines
the reply and the work of a deterministic tape. Only the root saving
is used. All other addresses may be charged at their original prices.
-/

structure Menu (I T A G : Type) [Fintype T] [DecidableEq A] where
  group : I → G
  tape : I → T → ℝ
  root : I → T → A
  toll : A → ℝ
  price : I → ℝ
  full : ℝ
  saving : I → ℝ
  eps : I → ℝ
  cutoff : G → ℕ
  rate : G → ℝ
  prob : ∀ i, Law (tape i)
  toll_nn : ∀ a, 0 ≤ toll a
  price_nn : ∀ i, 0 ≤ price i
  full_nn : 0 ≤ full
  saving_pos : ∀ i, 0 < saving i
  root_floor : ∀ i a, 0 < imageMass (tape i) (root i) a →
    saving i ≤ imageMass (tape i) (root i) a * toll a
  eps_pos : ∀ i, 0 < eps i
  eps_lt : ∀ i, eps i < 1
  rate_nn : ∀ g, 0 ≤ rate g
  room : ∀ i, rate (group i) + eps i * (full + saving i) ≤ saving i
  funded : ∀ g, full ≤ (cutoff g : ℝ) * rate g

structure World [Fintype T] [DecidableEq A] (m : Menu I T A G)
    (Y : Type) [Fintype Y] [DecidableEq Y] where
  stock : History I Y
  reply : I → T → Y
  work : I → T → ℝ
  live : ∀ i, 0 < total (stock i)
  big : ∀ i, Large (stock i) (m.cutoff (m.group i)) (m.eps i)
  correct : ∀ i, imageMass (m.tape i) (reply i) = row (stock i)
  paid : ∀ i t, m.toll (m.root i t) ≤ work i t
  quote : ∀ i, avg (m.tape i) (work i) ≤ m.price i

section Cache
variable [Fintype T] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    {m : Menu I T A G} (w : World m Y)

def refund (m : Menu I T A G) (s : Finset A) (i : I) (t : T) : ℝ :=
  if m.root i t ∈ s then m.toll (m.root i t) else 0

def paidWork (w : World m Y) (s : Finset A) (i : I) (t : T) : ℝ :=
  w.work i t - refund m s i t

def Retained (m : Menu I T A G) (d : History I Y) (s : Finset A) : Prop :=
  ∀ i, total (d i) ≠ 0 → ∃ a ∈ s, 0 < imageMass (m.tape i) (m.root i) a

theorem paidWork_nn (s : Finset A) (i : I) (t : T) : 0 ≤ paidWork w s i t := by
  apply sub_nonneg.mpr
  unfold refund
  split
  · exact w.paid i t
  · exact (m.toll_nn _).trans (w.paid i t)

theorem retain_advance [DecidableEq I] {d : History I Y} {s : Finset A}
    (h : Retained m d s) (i : I) {t : T} (ht : 0 < m.tape i t) (y : Y) :
    Retained m (advance d i y) (insert (m.root i t) s) := by
  intro j hj
  by_cases he : j = i
  · subst j
    exact ⟨_, Finset.mem_insert_self _ _, image_pos (m.prob i) (m.root i) ht⟩
  · rw [advance_else d i y he] at hj
    obtain ⟨a, ha, hp⟩ := h j hj
    exact ⟨a, Finset.mem_insert_of_mem ha, hp⟩

/-- Bound the refund by counting *all* tapes with the retained address. -/
theorem refund_floor {s : Finset A} {i : I} {a : A} (ha : a ∈ s)
    (hp : 0 < imageMass (m.tape i) (m.root i) a) :
    m.saving i ≤ avg (m.tape i) (refund m s i) := by
  apply (m.root_floor i a hp).trans
  rw [imageMass, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : m.root i t = a
  · simp [ht, refund, ha]
  · rw [if_neg ht, zero_mul]
    apply mul_nonneg ((m.prob i).nn t)
    unfold refund
    split <;> [exact m.toll_nn _; exact le_rfl]

theorem cached_estimate {d : History I Y} {s : Finset A} (h : Retained m d s) (i : I) :
    avg (m.tape i) (paidWork w s i) ≤
      m.price i - (if total (d i) = 0 then 0 else m.saving i) := by
  have he : avg (m.tape i) (paidWork w s i) =
      avg (m.tape i) (w.work i) - avg (m.tape i) (refund m s i) := by
    simp only [paidWork, avg, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  apply sub_le_sub (w.quote i)
  split
  · apply avg_nn (m.prob i)
    intro t _
    unfold refund
    split <;> [exact m.toll_nn _; exact le_rfl]
  · rename_i hne
    obtain ⟨_, ha, hp⟩ := h i hne
    exact refund_floor ha hp

end Cache


/-! ## Finite output laws and expected bills -/

structure Result (Z : Type) where
  mass : Z → ℝ
  cost : ℝ

def Sound [Fintype Z] (x : Result Z) : Prop := Law x.mass ∧ 0 ≤ x.cost

def Matches (x y : Result Z) (b : ℝ) : Prop :=
  x.mass = y.mass ∧ x.cost ≤ y.cost + b

def done [DecidableEq Z] (z : Z) : Result Z :=
  ⟨fun a => if a = z then 1 else 0, 0⟩

def pay (p : ℝ) (x : Result Z) : Result Z := ⟨x.mass, p + x.cost⟩

/-- Once revealed, the whole continuation can use known inventories.
Only its law is needed. It incurs no further probes. -/
def known (B : ℝ) (x : Result Z) : Result Z := ⟨x.mass, B⟩

def coin (e : ℝ) (x y : Result Z) : Result Z :=
  ⟨fun z => mix e (x.mass z) (y.mass z), mix e x.cost y.cost⟩

def bindRow [Fintype Y] (p : Y → ℝ) (k : Y → Result Z) : Result Z :=
  ⟨fun z => avg p (fun y => (k y).mass z), avg p (fun y => (k y).cost)⟩

theorem mix_nn {e x y : ℝ} (h : 0 ≤ e) (h' : e ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix e x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr h') hx) (mul_nonneg h hy)

theorem mix_le {e x y u v b : ℝ} (h : 0 ≤ e) (h' : e ≤ 1)
    (hx : x ≤ u + b) (hy : y ≤ v + b) : mix e x y ≤ mix e u v + b := by
  unfold mix
  have ha := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h')
  have hb := mul_le_mul_of_nonneg_left hy h
  linarith

theorem matches_coin {x y u v : Result Z} {e b : ℝ} (h : 0 ≤ e) (h' : e ≤ 1)
    (hx : Matches x u b) (hy : Matches y v b) : Matches (coin e x y) (coin e u v) b := by
  refine ⟨?_, mix_le h h' hx.2 hy.2⟩
  simp only [coin, hx.1, hy.1]

theorem sound_coin [Fintype Z] {x y : Result Z} {e : ℝ} (h : 0 ≤ e) (h' : e ≤ 1)
    (hx : Sound x) (hy : Sound y) : Sound (coin e x y) := by
  refine ⟨⟨fun z => mix_nn h h' (hx.1.nn z) (hy.1.nn z), ?_⟩, mix_nn h h' hx.2 hy.2⟩
  simp only [coin, mix, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1.unit, hy.1.unit]
  rw [mul_one, mul_one, sub_add_cancel]

section Binding
variable [Fintype Y] {p q : Y → ℝ} {k : Y → Result Z}

theorem sound_bind [Fintype Z] (hp : Law p) (hk : ∀ y, 0 < p y → Sound (k y)) :
    Sound (bindRow p k) := by
  refine ⟨⟨fun z => avg_nn hp (fun y hy => (hk y hy).1.nn z), ?_⟩,
    avg_nn hp (fun y hy => (hk y hy).2)⟩
  simp only [bindRow, avg]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, p y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum]
      rcases (hp.nn y).eq_or_lt with hz | hy
      · rw [← hz, zero_mul]
      · rw [(hk y hy).1.unit, mul_one]
    _ = 1 := hp.unit

theorem bind_mix {r : Y → ℝ} {e : ℝ} (h : (fun y => mix e (p y) (q y)) = r)
    (k : Y → Result Z) : coin e (bindRow p k) (bindRow q k) = bindRow r k := by
  subst r
  simp only [coin, bindRow, avg_mix]

/-- A positive mixture component cannot send a live draw to a dead branch. -/
theorem live_components {r : Y → ℝ} {e : ℝ} (hp : Law p) (hq : Law q)
    (he : 0 < e) (he' : e < 1) (h : (fun y => mix e (p y) (q y)) = r)
    (y : Y) : (0 < p y ∨ 0 < q y) → 0 < r y := by
  subst r
  intro hy
  rcases hy with ha | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr he') ha) (mul_nonneg he.le (hq.nn y))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he'.le) (hp.nn y)) (mul_pos he hb)

/-- Tape cost and reply may be correlated. The future credit increment
is fixed at the draw, before the tape is sampled. -/
theorem fresh_bind [Fintype T] [DecidableEq Y] {w : T → ℝ} {f : T → Y}
    {x : T → Result Z} {b : ℝ} (hw : Law w) (hf : imageMass w f = p)
    (cost : T → ℝ) (h : ∀ t, 0 < w t → Matches (x t) (k (f t)) b) :
    Matches (bindRow w (fun t => pay (cost t) (x t))) (bindRow p k) (avg w cost + b) := by
  subst p
  constructor
  · funext z
    simp only [bindRow, pay, avg_image]
    exact avg_eq hw (fun t ht => congrFun (h t ht).1 z)
  · simp only [bindRow, pay, avg_image, avg_add]
    have hc : avg w (fun t => (x t).cost) ≤ avg w (fun t => (k (f t)).cost + b) :=
      avg_le hw fun t ht => (h t ht).2
    rw [avg_add, avg_const hw] at hc
    linarith

/-- The entire residual continuation is free after the one full read.
The credit already held need only be paid to the fresh branch. -/
theorem repeat_mix {x : Result Z} {e p' B b s a : ℝ}
    (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 ≤ p') (hb : 0 ≤ b)
    (ha : 0 ≤ a) (room : a + e * (B + s) ≤ s)
    (hk : 0 ≤ (bindRow q k).cost)
    (hx : x.cost ≤ (bindRow p k).cost + (p' - s) + (b + a)) :
    (coin e x (known B (bindRow q k))).cost ≤
      (pay p' (coin e (bindRow p k) (bindRow q k))).cost + b := by
  simp only [coin, known, pay, mix]
  have ht := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr he')
  have hf := mul_nonneg he (add_nonneg (add_nonneg (add_nonneg hp hb) ha) hk)
  linarith

end Binding


/-! ## One adaptive draw -/

section Step
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq A] [Fintype G] [DecidableEq G] {m : Menu I T A G}
    (w : World m Y)

def nextRow (w : World m Y) (d : History I Y) (i : I) : Y → ℝ :=
  row (left (w.stock i) (d i))

def fresh (w : World m Y) (s : Finset A) (i : I) (x : T → Result Z) : Result Z :=
  bindRow (m.tape i) (fun t => pay (paidWork w s i t) (x t))

/-- The first two tests use public history only. Inventory-dependent
sampling outside the paid tapes occurs exclusively under a full read. -/
def attempt (w : World m Y) (d : History I Y) (s : Finset A) (i : I)
    (k : Y → Result Z) (x : T → Result Z) : Result Z :=
  if total (d i) = 0 then fresh w s i x
  else if repeats m.group d (m.group i) < m.cutoff (m.group i) then
    coin (m.eps i) (fresh w s i x)
      (known m.full (bindRow (residual (m.eps i) (row (w.stock i)) (nextRow w d i)) k))
  else known m.full (bindRow (nextRow w d i) k)

theorem fresh_step {d : History I Y} {s : Finset A} {i : I}
    {k : Y → Result Z} {x : T → Result Z} (hs : Retained m d s)
    (hx : ∀ t, 0 < m.tape i t → Matches (x t) (k (w.reply i t))
      (credit m.group m.rate (advance d i (w.reply i t)))) :
    Matches (fresh w s i x) (bindRow (row (w.stock i)) k)
      ((m.price i - if total (d i) = 0 then 0 else m.saving i) +
        (credit m.group m.rate d + if total (d i) = 0 then 0 else m.rate (m.group i))) := by
  simp only [credit_advance] at hx
  have h := fresh_bind (m.prob i) (w.correct i) (paidWork w s i) hx
  exact ⟨h.1, h.2.trans (add_le_add_left (add_le_add_right (cached_estimate w hs i) _) _)⟩

theorem attempt_matches [Fintype Z] {d : History I Y} {s : Finset A} {i : I}
    {k : Y → Result Z} {x : T → Result Z} (hd : Valid w.stock d) (hs : Retained m d s)
    (live : total (d i) < total (w.stock i))
    (hk : ∀ y, 0 < nextRow w d i y → Sound (k y))
    (hx : ∀ t, 0 < m.tape i t → 0 < nextRow w d i (w.reply i t) →
      Matches (x t) (k (w.reply i t)) (credit m.group m.rate (advance d i (w.reply i t)))) :
    Matches (attempt w d s i k x) (pay (m.price i) (bindRow (nextRow w d i) k))
      (credit m.group m.rate d) := by
  have hp : Law (row (w.stock i)) := row_law (w.live i)
  have hr : Law (nextRow w d i) := row_law (left_pos (hd i) live)
  have hpos (t : T) (ht : 0 < m.tape i t) : 0 < row (w.stock i) (w.reply i t) := by
    rw [← w.correct i]
    exact image_pos (m.prob i) (w.reply i) ht
  have hb := credit_nn m.group d m.rate_nn
  unfold attempt
  by_cases first : total (d i) = 0
  · rw [if_pos first]
    have hrow : nextRow w d i = row (w.stock i) := first_row first _
    have hf := fresh_step w hs (fun t ht => hx t ht (by rw [hrow]; exact hpos t ht))
    simp only [if_pos first, sub_zero, add_zero] at hf
    rw [hrow]
    refine ⟨hf.1, ?_⟩
    simp only [pay]
    linarith [hf.2]
  rw [if_neg first]
  by_cases early : repeats m.group d (m.group i) < m.cutoff (m.group i)
  · rw [if_pos early]
    obtain ⟨hq, hmix⟩ := inventory_split (hd i) live
      (early_count m.group d i early) (w.big i) (m.eps_pos i)
    have hsup := live_components hp hq (m.eps_pos i) (m.eps_lt i) hmix
    have hf := fresh_step w hs (fun t ht => hx t ht (hsup _ (.inl (hpos t ht))))
    simp only [if_neg first] at hf
    have hqk := sound_bind hq fun y hy => hk y (hsup y (.inr hy))
    have hrows := bind_mix hmix k
    constructor
    · change _ = (bindRow (row (left (w.stock i) (d i))) k).mass
      rw [← hrows]
      simp only [coin, known, hf.1, nextRow]
    · unfold nextRow
      rw [← hrows]
      apply repeat_mix (m.eps_pos i).le (m.eps_lt i).le (m.price_nn i) hb
        (m.rate_nn _) (m.room i) hqk.2
      linarith [hf.2]
  · rw [if_neg early]
    have ht := tail_covered m.group d i m.rate_nn (m.funded _) (le_of_not_gt early)
    exact ⟨rfl, ht.trans (le_add_of_nonneg_left
      (add_nonneg (m.price_nn i) (sound_bind hr hk).2))⟩

end Step


/-! ## Adaptive readers and their two evaluations -/

inductive Reader (I Y Z : Type) where
  | stop (z : Z)
  | flip (e : ℝ) (lo : 0 ≤ e) (hi : e ≤ 1) (l r : Reader I Y Z)
  | draw (i : I) (k : Y → Reader I Y Z)

section Simulation
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
    [Fintype T] [DecidableEq A] [Fintype G] [DecidableEq G] {m : Menu I T A G}
    (w : World m Y)

/-- There must be an unopened cell on arrival at a draw. Only replies
of positive remaining mass need continuations. Both coin children are
checked, so zero-probability coin edges can always be pruned. -/
def Legal (w : World m Y) : Reader I Y Z → History I Y → Prop
  | .stop _, _ => True
  | .flip _ _ _ l r, d => Legal w l d ∧ Legal w r d
  | .draw i k, d => total (d i) < total (w.stock i) ∧
      ∀ y, 0 < nextRow w d i y → Legal w (k y) (advance d i y)

variable [DecidableEq Z]

/-- The reference reader pays the quote for each new completion.
Each future draw uses the current finite inventory. -/
def reference (w : World m Y) : Reader I Y Z → History I Y → Result Z
  | .stop z, _ => done z
  | .flip e _ _ l r, d => coin e (reference w l d) (reference w r d)
  | .draw i k, d => pay (m.price i) (bindRow (nextRow w d i)
      (fun y => reference w (k y) (advance d i y)))

/-- The unknown-word branch recurs with an enlarged root cache.
After a full read the reference continuation supplies only the law. -/
def simulate (w : World m Y) : Reader I Y Z → History I Y → Finset A → Result Z
  | .stop z, _, _ => done z
  | .flip e _ _ l r, d, s => coin e (simulate w l d s) (simulate w r d s)
  | .draw i k, d, s => attempt w d s i
      (fun y => reference w (k y) (advance d i y))
      (fun t => simulate w (k (w.reply i t)) (advance d i (w.reply i t))
        (insert (m.root i t) s))

theorem simulate_nonneg (r : Reader I Y Z) (d : History I Y) (s : Finset A) :
    0 ≤ (simulate w r d s).cost := by
  induction r generalizing d s with
  | stop => exact le_rfl
  | flip _ lo hi l r hl hr => exact mix_nn lo hi (hl d s) (hr d s)
  | draw i k ih =>
    have hf : 0 ≤ (fresh w s i (fun t => simulate w (k (w.reply i t))
        (advance d i (w.reply i t)) (insert (m.root i t) s))).cost :=
      avg_nn (m.prob i) fun t _ => add_nonneg (paidWork_nn w s i t) (ih _ _ _)
    rw [simulate, attempt]
    split
    · exact hf
    · split
      · exact mix_nn (m.eps_pos i).le (m.eps_lt i).le hf m.full_nn
      · exact m.full_nn

variable [Fintype Z]

theorem reference_sound (r : Reader I Y Z) {d : History I Y} (hd : Valid w.stock d)
    (hr : Legal w r d) : Sound (reference w r d) := by
  induction r generalizing d with
  | stop z =>
    rw [reference]
    refine ⟨⟨?_, ?_⟩, le_rfl⟩
    · intro a
      simp only [done]
      split <;> [exact zero_le_one; exact le_rfl]
    · simp [done]
  | flip _ lo hi l r hl hr' =>
    rw [Legal] at hr
    exact sound_coin lo hi (hl hd hr.1) (hr' hd hr.2)
  | draw i k ih =>
    rw [Legal] at hr
    have hp : Law (nextRow w d i) := row_law (left_pos (hd i) hr.1)
    have h := sound_bind (k := fun y => reference w (k y) (advance d i y)) hp
      (fun y hy => ih y (advance_valid hd hr.1 hy) (hr.2 y hy))
    exact ⟨h.1, add_nonneg (m.price_nn i) h.2⟩

/-- At any fixed word and retained cache, the expected *future* bill
can exceed the future quotes by at most the credit already earned. -/
theorem continuation (r : Reader I Y Z) {d : History I Y} {s : Finset A}
    (hd : Valid w.stock d) (hs : Retained m d s) (hr : Legal w r d) :
    Matches (simulate w r d s) (reference w r d) (credit m.group m.rate d) := by
  induction r generalizing d s with
  | stop z => exact ⟨rfl, le_add_of_nonneg_right (credit_nn m.group d m.rate_nn)⟩
  | flip _ lo hi l r hl hr' =>
    rw [Legal] at hr
    exact matches_coin lo hi (hl hd hs hr.1) (hr' hd hs hr.2)
  | draw i k ih =>
    rw [Legal] at hr
    rw [simulate, reference]
    apply attempt_matches w hd hs hr.1
    · exact fun y hy => reference_sound w (k y) (advance_valid hd hr.1 hy) (hr.2 y hy)
    · intro t ht hy
      exact ih _ (advance_valid hd hr.1 hy) (retain_advance hs i ht _) (hr.2 _ hy)

/-- Exact finite output law and expected cost domination from an empty
cache. No independence between stopping, answers and costs is assumed. -/
theorem simulation (r : Reader I Y Z) (hr : Legal w r emptyHist) :
    Sound (simulate w r emptyHist ∅) ∧
    (simulate w r emptyHist ∅).mass = (reference w r emptyHist).mass ∧
    (simulate w r emptyHist ∅).cost ≤ (reference w r emptyHist).cost := by
  have hd : Valid w.stock emptyHist := fun _ _ => Nat.zero_le _
  have hs : Retained m (emptyHist : History I Y) ∅ := by simp [Retained, total, emptyHist]
  obtain ⟨hm, hc⟩ := continuation w r hd hs hr
  rw [credit_empty, add_zero] at hc
  have hl := (reference_sound w r hd hr).1
  rw [← hm] at hl
  exact ⟨⟨hl, simulate_nonneg w r _ _⟩, hm, hc⟩

/-- One menu for the entire family. The bound may depend on the word,
so a conditional average can be passed through without a worst-case swap. -/
theorem simultaneous {W : Type} (world : W → World m Y) (r : Reader I Y Z)
    (target : W → Z → ℝ) (bill : W → ℝ) {S : ℝ} (hS : 0 < S)
    (legal : ∀ u, Legal (world u) r emptyHist)
    (exactLaw : ∀ u, (reference (world u) r emptyHist).mass = target u)
    (covers : ∀ u, S * (reference (world u) r emptyHist).cost ≤ bill u) :
    ∀ u, (simulate (world u) r emptyHist ∅).mass = target u ∧
      (simulate (world u) r emptyHist ∅).cost ≤ bill u / S := by
  intro u
  obtain ⟨_, hm, hc⟩ := simulation (world u) r (legal u)
  refine ⟨hm.trans (exactLaw u), (le_div_iff hS).mpr ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hc hS.le).trans (covers u)

end Simulation


/-! ## Explicit continuation after revelation -/

theorem result_eq {x y : Result Z} (hm : x.mass = y.mass) (hc : x.cost = y.cost) :
    x = y := by
  cases x
  cases y
  congr

section Revealed
variable [DecidableEq I] [Fintype Y] [DecidableEq Y] [Fintype T]
    [DecidableEq A] [DecidableEq Z] {m : Menu I T A G} (w : World m Y)

/-- With the label known, sample from the finite inventories directly.
There are no fresh tapes, probe charges or further revelations. -/
def revealed (w : World m Y) : Reader I Y Z → History I Y → Result Z
  | .stop z, _ => done z
  | .flip e _ _ l r, d => coin e (revealed w l d) (revealed w r d)
  | .draw i k, d => bindRow (nextRow w d i) (fun y => revealed w (k y) (advance d i y))

theorem revealed_exact (r : Reader I Y Z) (d : History I Y) :
    (revealed w r d).mass = (reference w r d).mass ∧ (revealed w r d).cost = 0 := by
  induction r generalizing d with
  | stop => exact ⟨rfl, rfl⟩
  | flip e _ _ l r hl hr =>
    simp [revealed, reference, coin, (hl d).1, (hl d).2, (hr d).1, (hr d).2, mix]
  | draw i k ih =>
    have hm (y : Y) := (ih y (advance d i y)).1
    have hc (y : Y) := (ih y (advance d i y)).2
    simp [revealed, reference, pay, bindRow, avg, hm, hc]

/-- Applies both to the residual and to the first draw past the cutoff.
It justifies the cost projection in both branches of 'attempt'. -/
theorem known_bind_reference (d : History I Y) (i : I) (k : Y → Reader I Y Z) (p : Y → ℝ) :
    known m.full (bindRow p (fun y => reference w (k y) (advance d i y))) =
      pay m.full (bindRow p (fun y => revealed w (k y) (advance d i y))) := by
  have hm (y : Y) := (revealed_exact w (k y) (advance d i y)).1
  have hc (y : Y) := (revealed_exact w (k y) (advance d i y)).2
  apply result_eq <;> simp [known, bindRow, pay, avg, hm, hc]

end Revealed

/-! ## The uniform cell interpretation of an inventory row -/

section Cells
variable {C : Type} [Fintype Y] [DecidableEq Y]

def histogram (name : C → Y) (s : Finset C) (y : Y) : ℕ :=
  ∑ t ∈ s, if name t = y then 1 else 0

theorem histogram_total (name : C → Y) (s : Finset C) :
    total (histogram name s) = s.card := by
  unfold total histogram
  rw [Finset.sum_comm]
  simp

variable [DecidableEq C] [Fintype C]

def uniformCell (s : Finset C) (t : C) : ℝ :=
  if t ∈ s then 1 / (s.card : ℝ) else 0

theorem uniform_law {s : Finset C} (h : 0 < s.card) : Law (uniformCell s) := by
  constructor
  · intro t
    unfold uniformCell
    split
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact le_rfl
  · unfold uniformCell
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr h).ne']

theorem uniform_image (name : C → Y) (s : Finset C) :
    imageMass (uniformCell s) name = row (histogram name s) := by
  funext y
  rw [row, histogram_total, imageMass]
  calc
    _ = ∑ t : C, if t ∈ s then (if name t = y then (1 : ℝ) else 0) / s.card else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      unfold uniformCell
      split_ifs <;> simp
    _ = _ := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div]
      simp [histogram, Nat.cast_sum]

/-- Uniform selection among remaining distinct cells gives the exact
without-replacement row, including multiplicities. -/
theorem remaining_cells (name : C → Y) {s used : Finset C} (hu : used ⊆ s)
    (hl : used.card < s.card) :
    Fits (histogram name s) (histogram name used) ∧
    Law (uniformCell (s \ used)) ∧
    imageMass (uniformCell (s \ used)) name =
      row (left (histogram name s) (histogram name used)) := by
  have ha (y : Y) : histogram name (s \ used) y + histogram name used y =
      histogram name s y := Finset.sum_sdiff hu
  have hb : histogram name (s \ used) = left (histogram name s) (histogram name used) := by
    funext y
    rw [left, ← ha, Nat.add_sub_cancel]
  refine ⟨fun y => ?_, uniform_law ?_, (uniform_image name _).trans (congrArg row hb)⟩
  · rw [← ha y]
    exact Nat.le_add_left _ _
  · rw [Finset.card_sdiff hu]
    exact Nat.sub_pos_of_lt hl

end Cells

/-! ## Adaptive sampling of distinct physical cells -/

section Physical
variable {C : Type} [Fintype C] [DecidableEq C] [DecidableEq I] [Fintype Y]
    [DecidableEq Y] [DecidableEq Z] [Fintype T] [DecidableEq A] {m : Menu I T A G}

/-- The index of the uniformly chosen cell is private. Its name is
passed to the continuation, and that index is removed from its table. -/
def drawCells (price : I → ℝ) (name : I → C → Y) : Reader I Y Z → (I → Finset C) → Result Z
  | .stop z, _ => done z
  | .flip e _ _ l r, s => coin e (drawCells price name l s) (drawCells price name r s)
  | .draw i k, s => pay (price i) (bindRow (uniformCell (s i))
      (fun t => drawCells price name (k (name i t)) (Function.update s i ((s i).erase t))))

theorem bind_image {p : C → ℝ} {q : Y → ℝ} {f : C → Y}
    {x : C → Result Z} {k : Y → Result Z} (hp : Law p) (hf : imageMass p f = q)
    (h : ∀ t, 0 < p t → x t = k (f t)) : bindRow p x = bindRow q k := by
  subst q
  apply result_eq
  · funext z
    simp only [bindRow, avg_image]
    exact avg_eq hp (fun t ht => congrArg (fun v : Result Z => v.mass z) (h t ht))
  · simp only [bindRow, avg_image]
    exact avg_eq hp (fun t ht => congrArg Result.cost (h t ht))

def Represents (name : I → C → Y) (s : I → Finset C) (c d : History I Y) : Prop :=
  ∀ i, histogram (name i) (s i) = left (c i) (d i)

theorem represents_erase {name : I → C → Y} {s : I → Finset C} {c d : History I Y}
    (h : Represents name s c d) (i : I) {t : C} (ht : t ∈ s i) :
    Represents name (Function.update s i ((s i).erase t)) c (advance d i (name i t)) := by
  intro j
  by_cases he : j = i
  · subst j
    funext y
    have hx : histogram (name i) ((s i).erase t) y + (if name i t = y then 1 else 0) =
        histogram (name i) (s i) y :=
      Finset.sum_erase_add _ (fun x => if name i x = y then 1 else 0) ht
    rw [h i] at hx
    simp only [advance, Function.update_same, left, ← Nat.sub_sub]
    unfold left at hx
    by_cases hy : name i t = y
    · simp [hy] at hx ⊢
      omega
    · simp [hy, Ne.symm hy] at hx ⊢
      omega
  · simp [Function.update_apply, he, advance_else d i (name i t) he, h j]

theorem cells_reference (w : World m Y) (name : I → C → Y) (r : Reader I Y Z)
    {s : I → Finset C} {d : History I Y} (hd : Valid w.stock d) (hr : Legal w r d)
    (hs : Represents name s w.stock d) :
    drawCells m.price name r s = reference w r d := by
  induction r generalizing d s with
  | stop => rfl
  | flip e lo hi l r hl hr' =>
    rw [Legal] at hr
    rw [drawCells, reference, hl hd hr.1 hs, hr' hd hr.2 hs]
  | draw i k ih =>
    rw [Legal] at hr
    have hcard : 0 < (s i).card := by
      rw [← histogram_total (name i), hs i]
      exact left_pos (hd i) hr.1
    have hp := uniform_law hcard
    have him : imageMass (uniformCell (s i)) (name i) = nextRow w d i := by
      rw [uniform_image, hs i, nextRow]
    rw [drawCells, reference]
    apply congrArg (pay (m.price i))
    apply bind_image hp him
    intro t ht
    have hmem : t ∈ s i := by
      by_contra hn
      simp [uniformCell, hn] at ht
    have hy : 0 < nextRow w d i (name i t) := him ▸ image_pos hp (name i) ht
    exact ih _ (advance_valid hd hr.1 hy) (hr.2 _ hy) (represents_erase hs i hmem)

theorem cells_simulation [Fintype I] [Fintype G] [DecidableEq G] [Fintype Z]
    (w : World m Y) (name : I → C → Y) (s : I → Finset C)
    (hs : ∀ i, histogram (name i) (s i) = w.stock i) (r : Reader I Y Z)
    (hr : Legal w r emptyHist) :
    (simulate w r emptyHist ∅).mass = (drawCells m.price name r s).mass ∧
    (simulate w r emptyHist ∅).cost ≤ (drawCells m.price name r s).cost := by
  have rep : Represents name s w.stock emptyHist := by
    intro i
    rw [hs i]
    funext y
    simp [left, emptyHist]
  rw [cells_reference w name r (fun _ _ => Nat.zero_le _) hr rep]
  exact (simulation w r hr).2

end Physical

/-! ## Uniform preparation, before choosing a reader or an answer set -/

section Preparation
variable [Fintype Y]

def enlarge (L : ℕ) (c : Y → ℕ) (y : Y) : ℕ := L * c y

theorem total_enlarge (L : ℕ) (c : Y → ℕ) : total (enlarge L c) = L * total c := by
  simp only [total, enlarge, Finset.mul_sum]

theorem row_enlarge {L : ℕ} (hL : 0 < L) (c : Y → ℕ) : row (enlarge L c) = row c := by
  funext y
  rw [row, total_enlarge, enlarge, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hL).ne', row]

theorem large_enlarge {K L : ℕ} {e : ℝ} (he : 0 ≤ e) (h : (K : ℝ) ≤ e * L)
    (c : Y → ℕ) : Large (enlarge L c) K e := by
  intro y hy
  have hc : 0 < c y := by
    by_contra hn
    simp [enlarge, Nat.eq_zero_of_not_pos hn] at hy
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_right L hc)) he)

/-- Translate the common minimum probability bound of the manuscript
into the count condition, for any row with possible zero entries. -/
theorem large_from_floor {c : Y → ℕ} {K : ℕ} {e β : ℝ} (hc : 0 < total c)
    (hb : 0 < β) (he : 0 ≤ e)
    (floor : ∀ y, 0 < row c y → β ≤ row c y)
    (ratio : (K : ℝ) / ((total c : ℝ) * β) ≤ e) : Large c K e := by
  intro y hy
  have hn : (0 : ℝ) < total c := Nat.cast_pos.mpr hc
  have h := (le_div_iff hn).mp (floor y ((row_pos hc y).mpr hy))
  rw [mul_comm] at h
  exact ((div_le_iff (mul_pos hn hb)).mp ratio).trans (mul_le_mul_of_nonneg_left h he)

theorem common_room {B s e : ℝ} (hB : 0 ≤ B) (hs : s ≤ 1) (he : 0 ≤ e)
    (small : e ≤ s / (2 * (B + 1))) : s / 2 + e * (B + s) ≤ s := by
  have h := (le_div_iff (by linarith : 0 < 2 * (B + 1))).mp small
  have hl := mul_le_mul_of_nonneg_left (add_le_add_left hs B) he
  linarith

/-- A single inflation factor works for all base integer histograms.
Neither a minimum probability over words nor a horizon is required. -/
theorem budget_exists {B s : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    ∃ (K L : ℕ) (e : ℝ), K + 1 < L ∧ 0 < e ∧ e < 1 ∧
      s / 2 + e * (B + s) ≤ s ∧ B ≤ (K : ℝ) * (s / 2) ∧ (K : ℝ) ≤ e * L := by
  have hd : 0 < 2 * (B + s) := by linarith
  let e := s / (2 * (B + s))
  have he : 0 < e := div_pos hs hd
  have he' : e < 1 := (div_lt_iff hd).mpr (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_ge (B / (s / 2))
  obtain ⟨N, hN⟩ := exists_nat_ge ((K : ℝ) / e)
  refine ⟨K, N + K + 2, e, by omega, he, he', ?_, (div_le_iff (by linarith : 0 < s / 2)).mp hK, ?_⟩
  · have hh : e * (2 * (B + s)) = s := div_mul_cancel₀ _ hd.ne'
    linarith
  · rw [mul_comm]
    exact (div_le_iff he).mp (hN.trans (Nat.cast_le.mpr (by omega)))

/-- The finite minimum is over address masses, allowing zero-probability
tapes and addresses that are never selected. -/
theorem root_floor_exists [Fintype I] [Fintype T] [Fintype A] [DecidableEq A]
    (tape : I → T → ℝ) (root : I → T → A) (toll : A → ℝ) (ht : ∀ a, 0 < toll a) :
    ∃ s : ℝ, 0 < s ∧ ∀ i a, 0 < imageMass (tape i) (root i) a →
      s ≤ imageMass (tape i) (root i) a * toll a := by
  classical
  let f (u : I × A) := imageMass (tape u.1) (root u.1) u.2 * toll u.2
  let support := Finset.univ.filter (fun u => 0 < f u)
  have mem (i : I) (a : A) (h : 0 < imageMass (tape i) (root i) a) :
      (i, a) ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_pos h (ht a)⟩
  by_cases hn : support.Nonempty
  · obtain ⟨u, hu, low⟩ := Finset.exists_min_image support f hn
    exact ⟨f u, (Finset.mem_filter.mp hu).2, fun i a h => low _ (mem i a h)⟩
  · exact ⟨1, zero_lt_one, fun i a h => False.elim (hn ⟨_, mem i a h⟩)⟩

end Preparation


/-- Starting data have no cache discount, cutoff, residual or comparison
inequality as inputs. The base histograms must already implement the
paid rows with word-independent table sizes. The witnesses precede the
quantification over all output types and readers. -/
theorem pooled_simulation {W : Type} [Fintype I] [DecidableEq I] [Fintype T]
    [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    (tape : I → T → ℝ) (root : I → T → A) (toll : A → ℝ) (price : I → ℝ)
    (B : ℝ) (size : I → ℕ) (base : W → History I Y)
    (reply : W → I → T → Y) (work : W → I → T → ℝ)
    (prob : ∀ i, Law (tape i)) (ht : ∀ a, 0 < toll a) (hp : ∀ i, 0 ≤ price i)
    (hB : 0 ≤ B) (hn : ∀ i, 0 < size i) (hsz : ∀ u i, total (base u i) = size i)
    (correct : ∀ u i, imageMass (tape i) (reply u i) = row (base u i))
    (paid : ∀ u i t, toll (root i t) ≤ work u i t)
    (quote : ∀ u i, avg (tape i) (work u i) ≤ price i) :
    ∃ (L : ℕ) (m : Menu I T A Unit) (world : W → World m Y),
      0 < L ∧ m.tape = tape ∧ m.root = root ∧ m.toll = toll ∧
      m.price = price ∧ m.full = B ∧
      (∀ u, (world u).reply = reply u ∧ (world u).work = work u ∧
        ∀ i, (world u).stock i = enlarge L (base u i) ∧
          total ((world u).stock i) = L * size i) ∧
      ∀ (Z : Type) [Fintype Z] [DecidableEq Z] (r : Reader I Y Z) (u : W),
        Legal (world u) r emptyHist →
        Sound (simulate (world u) r emptyHist ∅) ∧
        (simulate (world u) r emptyHist ∅).mass = (reference (world u) r emptyHist).mass ∧
        (simulate (world u) r emptyHist ∅).cost ≤ (reference (world u) r emptyHist).cost := by
  obtain ⟨s, hs, floor⟩ := root_floor_exists tape root toll ht
  obtain ⟨K, L, e, hL, he, he', room, fund, grow⟩ := budget_exists hB hs
  have hpos : 0 < L := by omega
  let m : Menu I T A Unit := {
    group := fun _ => ()
    tape := tape
    root := root
    toll := toll
    price := price
    full := B
    saving := fun _ => s
    eps := fun _ => e
    cutoff := fun _ => K
    rate := fun _ => s / 2
    prob := prob
    toll_nn := fun a => (ht a).le
    price_nn := hp
    full_nn := hB
    saving_pos := fun _ => hs
    root_floor := floor
    eps_pos := fun _ => he
    eps_lt := fun _ => he'
    rate_nn := fun _ => div_nonneg hs.le zero_le_two
    room := fun _ => room
    funded := fun _ => fund }
  let world (u : W) : World m Y := {
    stock := fun i => enlarge L (base u i)
    reply := reply u
    work := work u
    live := fun i => by rw [total_enlarge, hsz]; exact Nat.mul_pos hpos (hn i)
    big := fun i => large_enlarge he.le grow (base u i)
    correct := fun i => (correct u i).trans (row_enlarge hpos _).symm
    paid := paid u
    quote := quote u }
  refine ⟨L, m, world, hpos, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro u
    refine ⟨rfl, rfl, fun i => ⟨rfl, ?_⟩⟩
    exact (total_enlarge L (base u i)).trans (congrArg (L * ·) (hsz u i))
  · intro Z _ _ r u hr
    exact simulation (world u) r hr



/-! ## A separate proof of the tail inequality in arrival probabilities -/

section Tail
variable {Ω : Type} [Fintype Ω]

theorem arrivals (K M : ℕ) :
    ∑ j ∈ Finset.range K, (if j < M then (1 : ℝ) else 0) = (min K M : ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : K < M
    · rw [if_pos h, min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), Nat.cast_succ]
    · rw [if_neg h, min_eq_right (le_of_not_gt h),
        min_eq_right ((le_of_not_gt h).trans (Nat.le_succ K)), add_zero]

theorem expected_arrivals (p : Ω → ℝ) (M : Ω → ℕ) (K : ℕ) :
    ∑ j ∈ Finset.range K, avg p (fun u => if j < M u then 1 else 0) =
      avg p (fun u => (min K (M u) : ℕ)) := by
  unfold avg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.mul_sum, arrivals]

/-- No conditional estimate on the event of a long run enters here.
The sum indexes repeat arrivals one through K, using zero-based j. -/
theorem expected_tail {p : Ω → ℝ} (hp : Law p) (M : Ω → ℕ) {K : ℕ} {B a : ℝ}
    (ha : 0 ≤ a) (funded : B ≤ (K : ℝ) * a) :
    B * avg p (fun u => if K < M u then 1 else 0) ≤
      a * ∑ j ∈ Finset.range K, avg p (fun u => if j < M u then 1 else 0) := by
  rw [expected_arrivals]
  unfold avg
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro u _
  rw [mul_left_comm B, mul_left_comm a]
  apply mul_le_mul_of_nonneg_left _ (hp.nn u)
  dsimp only
  by_cases h : K < M u
  · rw [if_pos h, mul_one, min_eq_left h.le, mul_comm a]
    exact funded
  · rw [if_neg h, mul_zero]
    exact mul_nonneg ha (Nat.cast_nonneg _)

/-- Several groups may overcharge the same revelation. The resulting
sum of tail debits is still covered by expected arrival credits. -/
theorem grouped_tail [Fintype G] {p : Ω → ℝ} (hp : Law p) (M : G → Ω → ℕ)
    (K : G → ℕ) (a : G → ℝ) (B : ℝ) (ha : ∀ g, 0 ≤ a g)
    (funded : ∀ g, B ≤ (K g : ℝ) * a g) :
    ∑ g, (B * avg p (fun u => if K g < M g u then 1 else 0) -
      a g * ∑ j ∈ Finset.range (K g), avg p (fun u => if j < M g u then 1 else 0)) ≤ 0 :=
  Finset.sum_nonpos fun g _ => sub_nonpos.mpr (expected_tail hp (M g) (ha g) (funded g))

end Tail


/-! ## Failure modes -/

/-- Exhaustion can occur even while other names remain. No positive
fresh component can then be embedded in the required row. -/
theorem exhausted_name [Fintype Y] {c d : Y → ℕ} {y : Y} (live : total d < total c)
    (hy : 0 < c y) (gone : d y = c y) {a : ℝ} (ha : 0 < a) :
    row (left c d) y < a * row c y := by
  have hz : row (left c d) y = 0 := by simp [row, left, gone]
  rw [hz]
  exact mul_pos ha ((row_pos (Nat.zero_lt_of_lt live) y).mpr hy)

theorem two_cells {a : ℝ} (ha : 0 < a) :
    let c : Bool → ℕ := fun _ => 1
    let d : Bool → ℕ := fun b => if b then 1 else 0
    Fits c d ∧ total d < total c ∧ row (left c d) true < a * row c true := by
  intro c d
  have h : total d < total c := by simp [c, d, total, Fintype.sum_bool]
  exact ⟨fun b => by cases b <;> simp [c, d], h, exhausted_name (y := true) h Nat.one_pos rfl ha⟩

/-- A previous free branch can leave the cache empty. At a tight
quote no strictly positive uniform refund is then possible. -/
theorem no_empty_discount [Fintype T] [DecidableEq A] [Fintype Y] [DecidableEq Y]
    {m : Menu I T A G} (w : World m Y) (i : I)
    (tight : avg (m.tape i) (w.work i) = m.price i) {s : ℝ} (hs : 0 < s) :
    m.price i - s < avg (m.tape i) (paidWork w ∅ i) := by
  have h : paidWork w ∅ i = w.work i := by
    funext t
    simp [paidWork, refund]
  rw [h, tight]
  exact sub_lt_self _ hs

/-- The reader continues exactly after a three-probe reply. A bound
at arrival fails if multiplied by the indicator of later continuation. -/
theorem future_selection :
    let p : Bool → ℝ := fun _ => 1 / 2
    let cost : Bool → ℝ := fun b => if b then 3 else 1
    let go : Bool → ℝ := fun b => if b then 1 else 0
    Law p ∧ avg p cost = 2 ∧ 2 * avg p go < avg p (fun b => cost b * go b) := by
  intro p cost go
  refine ⟨⟨fun _ => by dsimp [p]; linarith, ?_⟩, ?_, ?_⟩ <;>
    simp [p, cost, go, avg, Fintype.sum_bool, -one_div] <;> linarith

end QTCompression
end

#print axioms QTCompression.known_bind_reference
#print axioms QTCompression.remaining_cells
#print axioms QTCompression.cells_simulation
#print axioms QTCompression.row_domination
#print axioms QTCompression.residual_split
#print axioms QTCompression.inventory_split
#print axioms QTCompression.cached_estimate
#print axioms QTCompression.early_count
#print axioms QTCompression.credit_advance
#print axioms QTCompression.tail_covered
#print axioms QTCompression.attempt_matches
#print axioms QTCompression.continuation
#print axioms QTCompression.simulation
#print axioms QTCompression.simultaneous
#print axioms QTCompression.large_from_floor
#print axioms QTCompression.common_room
#print axioms QTCompression.pooled_simulation
#print axioms QTCompression.expected_tail
#print axioms QTCompression.grouped_tail
#print axioms QTCompression.two_cells
#print axioms QTCompression.no_empty_discount
#print axioms QTCompression.future_selection
