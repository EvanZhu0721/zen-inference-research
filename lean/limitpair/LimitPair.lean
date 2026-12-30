import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two prices at one unanimous grandchild

Local cost accounting for §§2–4 of the recursive majority proof.
A root of height n + 3 has grandchildren of height n + 1. Their three
children have height n, and A n is the unit of charge.
-/

noncomputable section

namespace LimitPair

/-- The proposed ceilings, independent of any construction. -/
def A : ℕ → ℝ
  | 0 => 1
  | 1 => 8 / 3
  | n + 2 => 2 * A (n + 1) + (5 / 3) * A n

theorem scale_bounds (n : ℕ) :
    0 < A n ∧ (21 / 8) * A n ≤ A (n + 1) ∧ A (n + 1) ≤ (8 / 3) * A n := by
  induction n with
  | zero => norm_num [A]
  | succ n ih =>
    obtain ⟨hn, lo, hi⟩ := ih
    have recStep : A (n + 2) = 2 * A (n + 1) + (5 / 3) * A n := by rw [A]
    exact ⟨by linarith, by linarith, by linarith⟩

def ratio (n : ℕ) : ℝ := A (n + 1) / A n

theorem ratio_bounds (n : ℕ) : 21 / 8 ≤ ratio n ∧ ratio n ≤ 8 / 3 := by
  obtain ⟨hn, lo, hi⟩ := scale_bounds n
  exact ⟨(le_div_iff hn).2 lo, (div_le_iff hn).2 hi⟩

/-- Value and unnormalized charge on a fixed input. -/
structure Price where
  value : ℝ
  cost : ℝ

namespace Price

def add (a b : Price) : Price := ⟨a.value + b.value, a.cost + b.cost⟩

def scale (a : Price) (w : ℝ) : Price := ⟨w * a.value, w * a.cost⟩

/-- Product rule on disjoint blocks. -/
def mul (a b : Price) : Price :=
  ⟨a.value * b.value, a.cost * b.value + a.value * b.cost⟩

/-- The one-sided representation for a requested label, given its hit cost. -/
def ask (target actual : Bool) (c : ℝ) : Price :=
  if actual = target then ⟨1, c⟩ else ⟨0, 0⟩

end Price

def majority (i j k : Bool) : Bool := if i = j then i else k

/-- B = (20 + 2 · 21) / 3. Each pair of matches occurs once in each mask.
The opposite query in 21 pays the third child's hit cost on a split. -/
def pairGate (b i j k : Bool) (x y z : ℝ) : Price :=
  let u := Price.ask b i x
  let v := Price.ask b j y
  let w := Price.ask b k z
  let mask20 := ((u.mul v).add (u.mul w)).add (v.mul w)
  let missK := (u.mul v).mul (Price.ask (!b) k z)
  let missJ := (u.mul w).mul (Price.ask (!b) j y)
  let missI := (v.mul w).mul (Price.ask (!b) i x)
  let mask21 := (missK.add missJ).add missI
  (mask20.add (mask21.scale 2)).scale (1 / 3)

theorem pairGate_miss (b i j k : Bool) (x y z : ℝ) (h : majority i j k ≠ b) :
    pairGate b i j k x y z = ⟨0, 0⟩ := by
  cases b <;> cases i <;> cases j <;> cases k <;>
    simp [majority, pairGate, Price.ask, Price.mul, Price.add, Price.scale] at h ⊢

/-- Exact hit charge, including all three possible dissenting positions. -/
theorem pairGate_hit (i j k : Bool) (x y z : ℝ) :
    pairGate (majority i j k) i j k x y z =
      ⟨1, if i = j then
            if j = k then 2 * (x + y + z) / 3 else x + y + 2 * z / 3
          else if i = k then x + z + 2 * y / 3 else y + z + 2 * x / 3⟩ := by
  cases i <;> cases j <;> cases k <;>
    simp [majority, pairGate, Price.ask, Price.mul, Price.add, Price.scale] <;>
    constructor <;> ring

theorem pairGate_bounds (i j k : Bool) {x y z t : ℝ}
    (ht : 0 ≤ t) (hx : x ≤ t) (hy : y ≤ t) (hz : z ≤ t) :
    let a := pairGate (majority i j k) i j k x y z
    a.value = 1 ∧ a.cost ≤ (8 / 3) * t ∧ (i = j ∧ j = k → a.cost ≤ 2 * t) := by
  rw [pairGate_hit]
  refine ⟨rfl, ?_, ?_⟩
  · dsimp
    split_ifs <;> linarith
  · rintro ⟨hij, hjk⟩
    simp only [if_pos hij, if_pos hjk]
    linarith

/-- A concrete input, with leaves at height zero. -/
inductive Tree : ℕ → Type
  | bit (b : Bool) : Tree 0
  | node {n : ℕ} (x y z : Tree n) : Tree (n + 1)

namespace Tree

def label : {n : ℕ} → Tree n → Bool
  | _, .bit b => b
  | _, .node x y z => majority x.label y.label z.label

/-- A leaf counts as split for the five-state classification. -/
def unanimous : {n : ℕ} → Tree n → Prop
  | _, .bit _ => False
  | _, .node x y z => x.label = y.label ∧ y.label = z.label

end Tree

/-- Charge of the main representation on the unique correct side of each input. -/
abbrev Main := (n : ℕ) → Tree n → ℝ

/-- Each nonliteral B uses M on the three children, with no recursive B call. -/
def B (M : Main) (b : Bool) : {n : ℕ} → Tree n → Price
  | _, .bit i => Price.ask b i 1
  | _, .node x y z =>
    pairGate b x.label y.label z.label (M _ x) (M _ y) (M _ z)

/-- Only the base identities and the two induction bounds below height h. -/
structure Below (M : Main) (h : ℕ) : Prop where
  literal : ∀ i, M 0 (.bit i) = 1
  first : ∀ t : Tree 1, M 1 t = (B M t.label t).cost
  ceiling : ∀ {j}, j < h → ∀ t : Tree j, M j t ≤ A j
  saving : ∀ {j}, j + 2 < h → ∀ x y z : Tree (j + 1),
    (Tree.node x y z).unanimous →
    ¬x.unanimous → ¬y.unanimous → ¬z.unanimous →
    M (j + 2) (.node x y z) ≤ A (j + 2) - (2 / 3) * A j

variable {M : Main} {b : Bool} {n h : ℕ}

theorem B_hit (ih : Below M h) (hn : n < h)
    {t : Tree (n + 1)} (ht : t.label = b) :
    (B M b t).value = 1 ∧ (B M b t).cost ≤ (8 / 3) * A n ∧
    (t.unanimous → (B M b t).cost ≤ 2 * A n) := by
  subst b
  cases t with
  | node x y z =>
    exact pairGate_bounds x.label y.label z.label (scale_bounds n).1.le
      (ih.ceiling hn x) (ih.ceiling hn y) (ih.ceiling hn z)

/-- The explicit code 30 has exactly one placement. -/
def thirty (M : Main) (b : Bool) (x y z : Tree n) : Price :=
  ((B M b x).mul (B M b y)).mul (B M b z)

def someUnanimous (x y z : Tree n) : Prop :=
  x.unanimous ∨ y.unanimous ∨ z.unanimous

/-- At height three every child of the grandchild is a literal. -/
theorem literal_case (ih : Below M h) {x y z : Tree 0}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b) :
    ¬someUnanimous x y z ∧ M 1 (.node x y z) = 2 ∧ thirty M b x y z = ⟨1, 3⟩ := by
  cases x with | bit i =>
  cases y with | bit j =>
  cases z with | bit k =>
  change i = b at hx
  change j = b at hy
  change k = b at hz
  subst i j k
  rw [ih.first]
  simp only [someUnanimous, Tree.unanimous, Tree.label, thirty, B, pairGate_hit, ih.literal]
  norm_num [Price.ask, Price.mul]

/-- Before normalization, three copies of B give 8 times the lower scale.
One unanimous child improves this to 2 + 8/3 + 8/3. -/
theorem thirty_node (ih : Below M h) (hn : n < h) {x y z : Tree (n + 1)}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b) :
    (thirty M b x y z).value = 1 ∧ (thirty M b x y z).cost ≤ 8 * A n ∧
    (someUnanimous x y z → (thirty M b x y z).cost ≤ (22 / 3) * A n) := by
  obtain ⟨vx, cx, ux⟩ := B_hit ih hn hx
  obtain ⟨vy, cy, uy⟩ := B_hit ih hn hy
  obtain ⟨vz, cz, uz⟩ := B_hit ih hn hz
  simp only [thirty, Price.mul, vx, vy, vz, mul_one, one_mul]
  refine ⟨trivial, by linarith, ?_⟩
  rintro (u | u | u)
  · linarith [ux u]
  · linarith [uy u]
  · linarith [uz u]

/-- Normalized MM price in state 3a. The first case uses M₁ = B₁.
At larger heights (1) saves (2/3) A (n-1) before normalization. -/
theorem main_three_a (ih : Below M (n + 3)) {x y z : Tree n}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b)
    (ha : ¬someUnanimous x y z) :
    M _ (.node x y z) / A n ≤ ratio n - 1 / 4 := by
  rw [ratio, le_sub_comm, ← sub_div, le_div_iff (scale_bounds n).1]
  cases n with
  | zero =>
    rw [(literal_case ih hx hy hz).2.1]
    norm_num [A]
  | succ j =>
    have hu : (Tree.node x y z).unanimous := ⟨hx.trans hy.symm, hy.trans hz.symm⟩
    have hs := ih.saving (by omega) x y z hu
      (fun u => ha (.inl u)) (fun u => ha (.inr (.inl u))) (fun u => ha (.inr (.inr u)))
    linarith only [hs, (scale_bounds j).2.2]

/-- A single 30 price on the same input. Keep the tighter fractions before
rounding up to the two entries of the book's table. -/
theorem thirty_prices (ih : Below M (n + 3)) {x y z : Tree n}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b) :
    (thirty M b x y z).value = 1 ∧
    (thirty M b x y z).cost / A n ≤ 64 / 21 ∧
    (someUnanimous x y z → (thirty M b x y z).cost / A n ≤ 176 / 63) := by
  cases n with
  | zero =>
    obtain ⟨ha, _, h30⟩ := literal_case ih hx hy hz
    rw [h30]
    exact ⟨rfl, by norm_num [A], fun u => (ha u).elim⟩
  | succ j =>
    obtain ⟨v, c, u⟩ := thirty_node ih (by omega) hx hy hz
    have lo := (scale_bounds j).2.1
    have pos := (scale_bounds (j + 1)).1
    refine ⟨v, (div_le_iff pos).2 ?_, fun hu => (div_le_iff pos).2 ?_⟩
    · linarith only [c, lo]
    · linarith only [u hu, lo]

/-- The two columns of the price table, jointly valid for one grandchild. -/
theorem state_prices (ih : Below M (n + 3)) {x y z : Tree n}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b) :
    let m := M _ (.node x y z) / A n
    let c := (thirty M b x y z).cost / A n
    (thirty M b x y z).value = 1 ∧
    (¬someUnanimous x y z → m ≤ ratio n - 1 / 4 ∧ c ≤ 61 / 20) ∧
    (someUnanimous x y z → m ≤ ratio n ∧ c ≤ 14 / 5) := by
  obtain ⟨v, ca, cb⟩ := thirty_prices ih hx hy hz
  refine ⟨v, fun ha => ⟨main_three_a ih hx hy hz ha, ca.trans (by norm_num)⟩,
    fun hb => ⟨?_, (cb hb).trans (by norm_num)⟩⟩
  exact div_le_div_of_nonneg_right (ih.ceiling (by omega) (.node x y z)) (scale_bounds n).1.le

/-- Equation (2), with p and q the total multipliers of MM and 30. -/
def joint (r p q : ℝ) : ℝ :=
  p * r + 3 * q + max (-p / 4 + q / 20) (-q / 5)

/-- Algebraic identity for the larger of the two row prices. -/
theorem table_max (r p q : ℝ) :
    max (p * (r - 1 / 4) + q * (61 / 20)) (p * r + q * (14 / 5)) = joint r p q := by
  unfold joint
  rw [← max_add_add_left]
  congr 1 <;> ring

/-- Works for arbitrary real prices. Both coordinates must come from one row. -/
theorem weighted_table {r m c p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (rows : (m ≤ r - 1 / 4 ∧ c ≤ 61 / 20) ∨ (m ≤ r ∧ c ≤ 14 / 5)) :
    p * m + q * c ≤ joint r p q := by
  rw [← table_max]
  rcases rows with ⟨hm, hc⟩ | ⟨hm, hc⟩
  · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonneg_left hm hp)
      (mul_le_mul_of_nonneg_left hc hq))
  · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_left hm hp)
      (mul_le_mul_of_nonneg_left hc hq))

/-- The exact gain over the separate column maxima of the rounded table. -/
theorem table_gain (r p q : ℝ) :
    p * r + q * (61 / 20) - joint r p q = min p q / 4 := by
  unfold joint
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_right (by linarith)]
    ring

/-- A mixed corner from different rows violates (2) whenever both weights
are positive. This is a counterexample to using just the two column caps. -/
theorem mixed_corner {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    joint r p q < p * r + q * (61 / 20) := by
  rw [← sub_pos, table_gain]
  exact div_pos (lt_min hp hq) (by norm_num)

/-- Rounding contributes at least 1/420 per unit of 30 in either state. -/
theorem joint_with_slack (ih : Below M (n + 3)) {x y z : Tree n}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * (M _ (.node x y z) / A n) + q * ((thirty M b x y z).cost / A n) + q / 420 ≤
      joint (ratio n) p q := by
  obtain ⟨_, ha, hb⟩ := state_prices ih hx hy hz
  obtain ⟨_, ca, cb⟩ := thirty_prices ih hx hy hz
  rw [add_assoc, show q / 420 = q * (1 / 420) by ring, ← mul_add]
  apply weighted_table hp hq
  by_cases u : someUnanimous x y z
  · exact Or.inr ⟨(hb u).1, by linarith only [cb u]⟩
  · exact Or.inl ⟨(ha u).1, by linarith only [ca]⟩

/-- The local paired bound of §3 for all root heights h = n + 3. -/
theorem eq_two (ih : Below M (n + 3)) {x y z : Tree n}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * (M _ (.node x y z) / A n) + q * ((thirty M b x y z).cost / A n) ≤
      p * ratio n + 3 * q + max (-p / 4 + q / 20) (-q / 5) :=
  (le_add_of_nonneg_right (div_nonneg hq (by norm_num : (0 : ℝ) ≤ 420))).trans
    (joint_with_slack ih hx hy hz hp hq)

/-- A saving of at least min(p,q)/4 on the actual normalized charge. -/
theorem quarter_improvement (ih : Below M (n + 3)) {x y z : Tree n}
    (hx : x.label = b) (hy : y.label = b) (hz : z.label = b)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p * (M _ (.node x y z) / A n) + q * ((thirty M b x y z).cost / A n) ≤
      p * ratio n + q * (61 / 20) - min p q / 4 := by
  rw [← table_gain (ratio n), sub_sub_cancel]
  exact eq_two ih hx hy hz hp hq

#print axioms LimitPair.scale_bounds
#print axioms LimitPair.ratio_bounds
#print axioms LimitPair.pairGate_miss
#print axioms LimitPair.pairGate_hit
#print axioms LimitPair.pairGate_bounds
#print axioms LimitPair.B_hit
#print axioms LimitPair.literal_case
#print axioms LimitPair.thirty_node
#print axioms LimitPair.main_three_a
#print axioms LimitPair.thirty_prices
#print axioms LimitPair.state_prices
#print axioms LimitPair.table_max
#print axioms LimitPair.weighted_table
#print axioms LimitPair.table_gain
#print axioms LimitPair.mixed_corner
#print axioms LimitPair.joint_with_slack
#print axioms LimitPair.eq_two
#print axioms LimitPair.quarter_improvement

end LimitPair

end
