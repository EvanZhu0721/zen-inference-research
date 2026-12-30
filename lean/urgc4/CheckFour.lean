import GateTables

/-!
# Four-input gate certificate

The arithmetic is signed. Both masses are unscaled, whereas a charge and
a net amount are expressed in units of 1/288. The final two comparisons
clear the remaining denominators without dividing by either mass.
-/

namespace Unread.Table
namespace Four

abbrev Point := ℤ × ℤ

noncomputable def embed (x : Point) : V := vec x.1 x.2

def mix (x y : Point) : ℤ := x.1*y.2 + x.2*y.1

def single (x y z : Point) : ℤ :=
  x.2*y.1*z.1 + x.1*y.2*z.1 + x.1*y.1*z.2

def head0 (x y z : Point) : ℤ :=
  135 * single x.swap y.swap z.swap + 42 * single x y z

def head1 (x y z : Point) : ℤ := 295*x.1*y.1*z.1

def mass (h x y z : Point) : ℤ :=
  h.1 * head0 x y z + h.2 * head1 x y z

def overlap (x : Point) : ℤ := min x.1 x.2

def term (x y z : Point) : ℤ :=
  overlap x * mix y z - overlap y * overlap z * (x.1 + x.2)

def tails (x y z : Point) : ℤ :=
  2 * overlap x * overlap y * overlap z + term x y z + term y z x + term z x y

def cap3 (a b : ℤ) : ℤ := min (3 * max (a-b) 0) (2*b)

def slope2 (c e : ℤ) : ℤ := max (2*c - 7*e) 0

/-- The two factors of the hinge clear 2 and 3, so 288 · (5/48) / 6 = 5. -/
def charge (c e : ℤ) (x : Point) : ℤ :=
  288*(c+e)*overlap x +
    5*(slope2 c e * cap3 x.1 x.2 + slope2 e c * cap3 x.2 x.1)

def tailCharge (h x y z : Point) : ℤ :=
  charge (295*h.2*y.1*z.1 + h.1*(135*y.2*z.2 + 42*mix y z))
    (h.1*(135*mix y z + 42*y.1*z.1)) x

def net288 (h x y z : Point) : ℤ :=
  charge (head0 x y z) (head1 x y z) h +
    tailCharge h x y z + tailCharge h y z x + tailCharge h z x y -
    (6*295*(43*h.1 + 5*h.2)*x.1*y.1*z.1 + 288*177*h.1*tails x y z)

/-- In the second inequality both sides have already been doubled. -/
def compareBoth (p q u v : ℤ) : Bool :=
  let base := 288 * min p q
  decide (14*u ≤ 45*(base + 10*cap3 p q) ∧
          14*(7*u + 2*v) ≤ 9*45*base)

def check (h x y z : Point) : Bool :=
  compareBoth (mass h x y z) (mass h.swap x.swap y.swap z.swap)
    (net288 h x y z) (net288 h.swap x.swap y.swap z.swap)

def five (f : Point → Bool) : Bool :=
  f (1,0) && f (5,3) && f (1,1) && f (3,5) && f (0,1)

def slice (h : Point) : Bool :=
  five fun x => five fun y => five fun z => check h x y z

/-- Split the 625 ordered inputs by head to bound the work of each reduction. -/
theorem exhaustive : five slice = true := by
  simp only [five, Bool.and_eq_true]
  exact ⟨⟨⟨⟨by decide, by decide⟩, by decide⟩, by decide⟩, by decide⟩

/-- Selecting an input from a checked axis keeps the remaining checks. -/
theorem select {f : Point → Bool} (hf : five f = true) {x : V} (hx : rays 5 3 x) :
    ∃ a : Point, embed a = x ∧ f a = true := by
  simp only [five, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hf
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1,0), by simp [embed], h₁⟩
  · exact ⟨(5,3), by simp [embed], h₂⟩
  · exact ⟨(1,1), by simp [embed], h₃⟩
  · exact ⟨(3,5), by simp [embed], h₄⟩
  · exact ⟨(0,1), by simp [embed], h₅⟩

theorem embed_swap (x : Point) : embed x.swap = flip (embed x) := by
  funext b
  cases b <;> rfl

theorem cast_cap3 (a b : ℤ) :
    (cap3 a b : ℝ) = 3 * excess (2/3) a b := by
  simp [cap3, excess, Int.cast_min, Int.cast_max]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  ring_nf

theorem cast_slope2 (c e : ℤ) :
    (slope2 c e : ℝ) = 2 * max ((c : ℝ) - 7/2*e) 0 := by
  simp [slope2, Int.cast_max]
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

theorem cast_charge (c e : ℤ) (x : Point) :
    (charge c e x : ℝ) = 288 * price4 1 (vec c e) (embed x) := by
  simp [charge, overlap, Int.cast_min, cast_cap3, cast_slope2, price4, hinge, embed, vec]
  ring

theorem cast_head0 (x y z : Point) :
    (head0 x y z : ℝ) = yes (embed x) (embed y) (embed z) := by
  simp [head0, single, yes, p3, flip, embed, vec]

theorem cast_head1 (x y z : Point) :
    (head1 x y z : ℝ) = no (embed x) (embed y) (embed z) := by
  simp [head1, no, embed, vec]

theorem cast_mass (h x y z : Point) :
    (mass h x y z : ℝ) = p4 (embed h) (embed x) (embed y) (embed z) := by
  simp [mass, cast_head0, cast_head1, p4, embed, vec]

theorem cast_tails (x y z : Point) :
    (tails x y z : ℝ) = tail4 (embed x) (embed y) (embed z) := by
  simp [tails, term, overlap, mix, Int.cast_min, tail4, term4, near, mixed, embed, vec]

theorem cast_tailCharge (h x y z : Point) :
    (tailCharge h x y z : ℝ) = 288 * pay4 (embed h) (embed x) (embed y) (embed z) := by
  simp [tailCharge, cast_charge, mix, pay4, mixed, embed, vec]

theorem cast_net288 (h x y z : Point) :
    (net288 h x y z : ℝ) = 288 * n4 (embed h) (embed x) (embed y) (embed z) := by
  simp [net288, cast_charge, cast_head0, cast_head1, cast_tailCharge, cast_tails, n4,
    embed, vec]
  ring

/-- Exact equivalence for signed amounts, including the case of two zero masses. -/
theorem compare_iff {p q u v : ℤ} {N M : ℝ}
    (hu : (u : ℝ) = 288*N) (hv : (v : ℝ) = 288*M) :
    compareBoth p q u v = true ↔
    test (7/2) (2/3) (45/14) ((45/14)*(5/48)) p q N M := by
  simp only [compareBoth, decide_eq_true_eq, ← Int.cast_le (R := ℝ)]
  simp [Int.cast_min, cast_cap3, hu, hv, test]
  apply and_congr <;> constructor <;> intro h <;> linarith only [h]

/-- No ray or nonnegativity premise is needed to transport a test. -/
theorem check_iff (h x y z : Point) :
    check h x y z = true ↔
    test (7/2) (2/3) (45/14) ((45/14)*(5/48))
      (p4 (embed h) (embed x) (embed y) (embed z))
      (p4 (flip (embed h)) (flip (embed x)) (flip (embed y)) (flip (embed z)))
      (n4 (embed h) (embed x) (embed y) (embed z))
      (n4 (flip (embed h)) (flip (embed x)) (flip (embed y)) (flip (embed z))) := by
  unfold check
  rw [compare_iff (cast_net288 h x y z) (cast_net288 h.swap x.swap y.swap z.swap)]
  simp only [cast_mass, embed_swap]

/-- The impossible record 0000 from §4 has zero mass on both sides.
Its signed net amount cannot be represented by truncated subtraction. -/
theorem impossible_record :
    let x := vec 1 0
    let y := flip x
    p4 x x x x = 0 ∧ p4 y y y y = 0 ∧ n4 x x x x = -(12685/48) := by
  norm_num [p4, n4, pay4, price4, hinge, excess, tail4, term4, near, mixed,
    yes, no, p3, flip, vec, min_def, max_def]

end Four

/-- Both tests on every ordered quadruple of the original five real rays. -/
theorem table4_valid : table4 := by
  intro h x y z hh hx hy hz
  obtain ⟨a, rfl, ha⟩ := Four.select Four.exhaustive hh
  unfold Four.slice at ha
  obtain ⟨b, rfl, hb⟩ := Four.select ha hx
  obtain ⟨c, rfl, hc⟩ := Four.select hb hy
  obtain ⟨d, rfl, hd⟩ := Four.select hc hz
  exact (Four.check_iff a b c d).mp hd

end Unread.Table

set_option linter.hashCommand false in
#print axioms Unread.Table.table4_valid
