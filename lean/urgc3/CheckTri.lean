import GateTables
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A sharp test for the five ternary rays

The arithmetic in §5 of jointfrac is linear in `(A,B,T)` with `T = k*B`.
Treating T as an independent coefficient lets us certify a cone by six
integer generators. Six particular ordered triples prove the converse.
Only the real table in GateTables is used in the public statements.
-/

namespace Unread.Table
namespace Tri

/-! ## Signed integer arithmetic -/

abbrev Point := ℤ × ℤ

def extra (a b : ℤ) := min (max (a - b) 0) b

def mass (x y z : Point) :=
  x.2 * y.1 * z.1 + x.1 * y.2 * z.1 + x.1 * y.1 * z.2

def charge (A B : ℤ) (x y z : Point) :=
  let c := y.1 * z.2 + y.2 * z.1
  let d := y.1 * z.1
  A * (c + d) * min x.1 x.2 +
    B * (max (c - 2*d) 0 * extra x.1 x.2 + max (d - 2*c) 0 * extra x.2 x.1)

def num (A B T : ℤ) (x y z : Point) :=
  charge A B x y z + charge A B y z x + charge A B z x y -
    ((A+B)*x.1*y.1*z.1 - T * max (2*x.1 - x.2) 0 *
      max (2*y.1 - y.2) 0 * max (2*z.1 - z.2) 0)

/-- Multiply the first inequality by three. The second already has 3 A' on the right. -/
def check (A B T : ℤ) (x y z : Point) : Bool :=
  let p := mass x y z
  let q := mass x.swap y.swap z.swap
  let n := num A B T x y z
  let m := num A B T x.swap y.swap z.swap
  let l := (8*A - B + T) * min p q
  decide (3*n ≤ l + (A - 2*B + 5*T) * extra p q ∧ 2*n + m ≤ l)

def five (f : Point → Bool) : Bool :=
  f (1,0) && f (2,1) && f (1,1) && f (1,2) && f (0,1)

def grid (A B T : ℤ) : Bool :=
  five fun x => five fun y => five fun z => check A B T x y z

/-! ## Transport to the frozen definitions -/

noncomputable section

def embed (x : Point) : V := vec x.1 x.2

theorem select {f : Point → Bool} (h : five f = true) {x : V} (hx : rays 2 1 x) :
    ∃ i : Point, embed i = x ∧ f i = true := by
  simp only [five, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := h
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1,0), by simp [embed], ha⟩
  · exact ⟨(2,1), by simp [embed], hb⟩
  · exact ⟨(1,1), by simp [embed], hc⟩
  · exact ⟨(1,2), by simp [embed], hd⟩
  · exact ⟨(0,1), by simp [embed], he⟩

/-- Free the coefficient of the hinge product, including when B is zero. -/
def net (A B T : ℝ) (x y z : V) :=
  pay3 A B x y z + pay3 A B y z x + pay3 A B z x y -
    ((A+B)*x false*y false*z false - T * s3 x * s3 y * s3 z)

def Good (A B T : ℝ) : Prop :=
  ∀ x y z, rays 2 1 x → rays 2 1 y → rays 2 1 z →
    let p := p3 x y z
    let q := p3 (flip x) (flip y) (flip z)
    let n := net A B T x y z
    let m := net A B T (flip x) (flip y) (flip z)
    let l := (8*A - B + T) * min p q
    3*n ≤ l + (A - 2*B + 5*T) * excess 1 p q ∧ 2*n + m ≤ l

theorem bridge (k A B : ℝ) : table3 k A B ↔ Good A B (k*B) := by
  have scale (p q n m : ℝ) :
      test 2 1 (nextA k A B) (nextB k A B) p q n m ↔
      3*n ≤ (8*A - B + k*B) * min p q + (A - 2*B + 5*(k*B)) * excess 1 p q ∧
      2*n + m ≤ (8*A - B + k*B) * min p q := by
    unfold test nextA nextB
    constructor <;> rintro ⟨a,b⟩ <;> constructor
    · linarith only [a]
    · linarith only [b]
    · linarith only [a]
    · linarith only [b]
  simp only [table3, Good, scale, n3, net]

theorem cast_charge (A B : ℤ) (x y z : Point) :
    (charge A B x y z : ℝ) = pay3 A B (embed x) (embed y) (embed z) := by
  simp [charge, extra, pay3, price3, hinge, mixed, vec, excess, embed,
    Int.cast_min, Int.cast_max]

theorem cast_num (A B T : ℤ) (x y z : Point) :
    (num A B T x y z : ℝ) = net A B T (embed x) (embed y) (embed z) := by
  simp [num, cast_charge, net, s3, embed, vec, Int.cast_max]

theorem embed_swap (x : Point) : embed x.swap = flip (embed x) := by
  funext b
  cases b <;> rfl

theorem sound {A B T : ℤ} (h : grid A B T = true) : Good A B T := by
  intro x y z hx hy hz
  unfold grid at h
  obtain ⟨i,rfl,hi⟩ := select h hx
  obtain ⟨j,rfl,hj⟩ := select hi hy
  obtain ⟨l,rfl,hl⟩ := select hj hz
  unfold check at hl
  obtain ⟨a,b⟩ := of_decide_eq_true hl
  have a' := (Int.cast_le (R := ℝ)).mpr a
  have b' := (Int.cast_le (R := ℝ)).mpr b
  simp only [Int.cast_add, Int.cast_mul, cast_num, embed_swap] at a' b'
  simp [mass, extra, p3, embed, vec, flip, excess, Int.cast_min, Int.cast_max] at a' b' ⊢
  exact ⟨a', b'⟩

theorem base : Good 1 0 0 := by
  simpa using sound (A := 1) (B := 0) (T := 0) (by decide)

theorem v₁ : Good 2 (-2) (-1) := by
  simpa using sound (A := 2) (B := -2) (T := -1) (by decide)

theorem v₂ : Good 2 0 (-1) := by
  simpa using sound (A := 2) (B := 0) (T := -1) (by decide)

theorem v₃ : Good 3 2 (-1) := by
  simpa using sound (A := 3) (B := 2) (T := -1) (by decide)

theorem v₄ : Good 7 9 2 := by
  simpa using sound (A := 7) (B := 9) (T := 2) (by decide)

theorem v₅ : Good 4 4 1 := by
  simpa using sound (A := 4) (B := 4) (T := 1) (by decide)

/-! ## Interpolation without a ratio or a positivity assumption on A -/

theorem net_mix (A B T C D U u v : ℝ) (x y z : V) :
    net (u*A + v*C) (u*B + v*D) (u*T + v*U) x y z =
      u * net A B T x y z + v * net C D U x y z := by
  unfold net pay3 price3 hinge
  ring

theorem Good.mix {A B T C D U : ℝ} (h : Good A B T) (g : Good C D U)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Good (u*A + v*C) (u*B + v*D) (u*T + v*U) := by
  intro x y z hx hy hz
  obtain ⟨a,b⟩ := h x y z hx hy hz
  obtain ⟨c,d⟩ := g x y z hx hy hz
  dsimp only
  rw [net_mix, net_mix]
  constructor
  · convert add_le_add (mul_le_mul_of_nonneg_left a hu)
      (mul_le_mul_of_nonneg_left c hv) using 1 <;> ring
  · convert add_le_add (mul_le_mul_of_nonneg_left b hu)
      (mul_le_mul_of_nonneg_left d hv) using 1 <;> ring

/-- Each sector in the (B,T) plane uses the base ray and two adjacent generators. -/
theorem sufficient {A B T : ℝ}
    (h₁ : 2*T ≤ B) (h₂ : 0 ≤ A + 2*T) (h₃ : B ≤ 2*A + 4*T)
    (h₄ : B ≤ A + T) (h₅ : 8*T ≤ A + B) (h₆ : 4*T ≤ B) :
    Good A B T := by
  rcases le_total B 0 with hb | hb
  · have g := v₁.mix v₂ (-B/2) (B/2 - T) (by linarith) (by linarith)
    convert base.mix g (A + 2*T) 1 h₂ zero_le_one using 1 <;> ring
  rcases le_total B (-2*T) with ht | ht
  · have g := v₂.mix v₃ (-T - B/2) (B/2) (by linarith) (by linarith)
    convert base.mix g (A - B/2 + 2*T) 1 (by linarith) zero_le_one using 1 <;> ring
  rcases le_total (9*T) (2*B) with hs | hs
  · have g := v₃.mix v₄ ((2*B - 9*T)/13) ((B + 2*T)/13) (by linarith) (by linarith)
    convert base.mix g (A - B + T) 1 (by linarith) zero_le_one using 1 <;> ring
  · have g := v₄.mix v₅ (B - 4*T) (9*T - 2*B) (by linarith) (by linarith)
    convert base.mix g (A + B - 8*T) 1 (by linarith) zero_le_one using 1 <;> ring

/-- The six faces have witnesses on the original five rays.
Only the first witness uses the second inequality. -/
theorem necessary {A B T : ℝ} (h : Good A B T) :
    2*T ≤ B ∧ 0 ≤ A + 2*T ∧ B ≤ 2*A + 4*T ∧
    B ≤ A + T ∧ 8*T ≤ A + B ∧ 4*T ≤ B := by
  have a : rays 2 1 (vec 1 0) := Or.inl rfl
  have b : rays 2 1 (vec 2 1) := Or.inr (Or.inl rfl)
  have c : rays 2 1 (vec 1 1) := Or.inr (Or.inr (Or.inl rfl))
  have d : rays 2 1 (vec 1 2) := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have e : rays 2 1 (vec 0 1) := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have w₁ := (h _ _ _ b c c).2
  have w₂ := (h _ _ _ a b d).1
  have w₃ := (h _ _ _ c c d).1
  have w₄ := (h _ _ _ a b e).1
  have w₅ := (h _ _ _ a a a).1
  have w₆ := (h _ _ _ a a c).1
  norm_num [net, pay3, price3, hinge, mixed, s3, p3, excess, flip, vec, min_def, max_def]
    at w₁ w₂ w₃ w₄ w₅ w₆
  exact ⟨by linarith only [w₁], by linarith only [w₂], by linarith only [w₃],
    by linarith only [w₄], by linarith only [w₅], by linarith only [w₆]⟩

end
end Tri

/-- Exact feasibility for the finite table, without sign restrictions on any parameter. -/
theorem table3_iff_six {k A B : ℝ} :
    table3 k A B ↔
    2*(k*B) ≤ B ∧ 0 ≤ A + 2*(k*B) ∧ B ≤ 2*A + 4*(k*B) ∧
    B ≤ A + k*B ∧ 8*(k*B) ≤ A + B ∧ 4*(k*B) ≤ B := by
  rw [Tri.bridge]
  exact ⟨Tri.necessary, fun ⟨a,b,c,d,e,f⟩ => Tri.sufficient a b c d e f⟩

/-- On the price cone from (5), only two witnesses are needed. -/
theorem table3_iff_of_cone {k A B : ℝ} (hb : 0 ≤ B) (hc : 8*B ≤ A) :
    table3 k A B ↔ B - 2*A ≤ 4*(k*B) ∧ 4*(k*B) ≤ B := by
  rw [table3_iff_six]
  constructor
  · rintro ⟨_,_,h,_,_,g⟩
    exact ⟨by linarith, g⟩
  · rintro ⟨h,g⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, g⟩

/-- Sharp uniform range for the finite table alone. A negative k need not
give the curvature required by a separate extension off the rays. -/
theorem table3_uniform_iff {k : ℝ} :
    (∀ A B : ℝ, 0 ≤ A → 0 ≤ B → 8*B ≤ A → table3 k A B) ↔
    -15/4 ≤ k ∧ k ≤ 1/4 := by
  constructor
  · intro h
    have t := h 8 1 (by norm_num) zero_le_one (by norm_num)
    rw [table3_iff_of_cone zero_le_one (by norm_num)] at t
    constructor <;> linarith
  · rintro ⟨lo,hi⟩ A B _ hb hc
    rw [table3_iff_of_cone hb hc]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right lo hb, hc]
    · linarith only [mul_le_mul_of_nonneg_right hi hb]

/-- In particular, all intermediate choices between the two updates in §5 work. -/
theorem table3_valid_interval {k A B : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1/4)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 8*B ≤ A) : table3 k A B :=
  table3_uniform_iff.mpr ⟨by linarith, hk'⟩ A B ha hb hc

theorem table3_valid {k A B : ℝ} (hk : k = 0 ∨ k = 1/4) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hc : 8*B ≤ A) : table3 k A B := by
  apply table3_valid_interval _ _ ha hb hc <;> rcases hk with rfl | rfl <;> norm_num

/-! ## A limit of the finite calculation -/

/-- Hold two inputs at (1,0). Splitting the other (1,1) as (1,0) + (0,1)
leaves a concavity slack of 4 k B / 3 on the false side. -/
theorem table3_concavity_requires {k A B : ℝ} (h : ConcaveEach (D3 k A B)) :
    0 ≤ k*B := by
  let m := fun i : Fin 3 => if i = 0 then vec 1 1 else vec 1 0
  let l := fun _ : Fin 3 => vec 1 0
  let r := fun i : Fin 3 => if i = 0 then vec 0 1 else vec 1 0
  have hl : NN (vec 1 0) := by intro b; cases b <;> simp [vec]
  have hr : NN (vec 0 1) := by intro b; cases b <;> simp [vec]
  have s : Slice 0 m l r 1 1 := by
    refine ⟨zero_le_one, zero_le_one, fun _ => hl, ?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [r]
      split <;> assumption
    · funext b
      cases b <;> simp [m, l, r, vec, combination]
    · intro j hj
      simp [m, l, hj]
    · intro j hj
      simp [m, r, hj]
  have t := h 0 m l r 1 1 s false
  have h₂ : (2 : Fin 3) ≠ 0 := by decide
  norm_num [D3, Fin.prod_univ_three, m, l, r, vec, max_def, h₂] at t
  linarith only [t]

/-- The finite test can pass and the updated prices can stay in the cone
even when the separate concavity premise fails. -/
theorem table3_without_concavity :
    table3 (-1) 8 1 ∧ 0 ≤ nextB (-1) 8 1 ∧ 8 * nextB (-1) 8 1 ≤ nextA (-1) 8 1 ∧
    ¬ ConcaveEach (D3 (-1) 8 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [table3_iff_six]
    norm_num
  · norm_num [nextB]
  · norm_num [nextA, nextB]
  · intro h
    have t := table3_concavity_requires h
    norm_num at t

end Unread.Table
