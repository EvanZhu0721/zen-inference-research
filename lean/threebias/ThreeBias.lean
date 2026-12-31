import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three input laws and sixteen paid draws

A finite prefix tree keeps *tape masses*, without dividing by a reach
probability. The children see the very same mass of tapes that requested a
draw. Coin probabilities enter only in the evaluation of the tree.
-/

noncomputable section
namespace ThreeBias

/-- Mass stopping with zero is the residual `m - one - draw`. -/
structure Split (m : ℝ) where
  one : ℝ
  draw : ℝ
  one_nonneg : 0 ≤ one
  draw_nonneg : 0 ≤ draw
  budget : one + draw ≤ m

/-- The index is the number of remaining paid draws. A cut includes stops
at the boundary itself and allows arbitrary bias-dependent behavior there. -/
inductive Rule : ℕ → ℝ → Type where
  | cut {m : ℝ} (z : ℝ → ℝ) (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ Set.Icc 0 m) : Rule 0 m
  | step {n : ℕ} {m : ℝ} (s : Split m) (H T : Rule n s.draw) : Rule (n+1) m

namespace Rule

variable {n : ℕ} {m : ℝ}

/-- Total mass returning one, using the *same* t throughout a run. -/
def out : {n : ℕ} → {m : ℝ} → Rule n m → ℝ → ℝ
  | _, _, .cut z _, t => z t
  | _, _, .step s H T, t => s.one + t * H.out t + (1 - t) * T.out t

/-- Integrate a function of the paid length under the fair law.
The length is zero at a cut, even if subsequent work is unbounded. -/
def fair : {n : ℕ} → {m : ℝ} → Rule n m → (ℕ → ℝ) → ℝ
  | _, m, .cut _ _, g => m * g 0
  | _, m, .step s H T, g =>
      (m - s.draw) * g 0 + (H.fair (fun k => g (k+1)) + T.fair (fun k => g (k+1))) / 2

def cost (r : Rule n m) : ℝ := r.fair (fun k => k)

theorem fair_add (r : Rule n m) (g : ℕ → ℝ) (a : ℝ) :
    r.fair (fun k => g k + a) = r.fair g + m * a := by
  induction r generalizing g with
  | cut => simp only [fair, mul_add]
  | step s H T ihH ihT =>
    simp only [fair]
    rw [ihH (fun k => g (k+1)), ihT (fun k => g (k+1))]
    ring

theorem cost_cut (z : ℝ → ℝ) (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, z t ∈ Set.Icc 0 m) :
    (cut z hz).cost = 0 := by simp [cost, fair]

theorem cost_step (s : Split m) (H T : Rule n s.draw) :
    (step s H T).cost = s.draw + (H.cost + T.cost) / 2 := by
  simp only [cost, fair, Nat.cast_add, Nat.cast_one, mul_zero, Nat.cast_zero]
  rw [H.fair_add (fun k => k) 1, T.fair_add (fun k => k) 1]
  ring

theorem out_range (r : Rule n m) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r.out t ∈ Set.Icc 0 m := by
  induction r with
  | cut _ hz => exact hz t ht
  | step s H T ihH ihT =>
    have ht' := sub_nonneg.mpr ht.2
    rw [out]
    constructor
    · exact add_nonneg (add_nonneg s.one_nonneg (mul_nonneg ht.1 ihH.1))
        (mul_nonneg ht' ihT.1)
    · linarith only [s.budget, mul_le_mul_of_nonneg_left ihH.2 ht.1,
        mul_le_mul_of_nonneg_left ihT.2 ht']

theorem fair_const (r : Rule n m) (a : ℝ) : r.fair (fun _ => a) = m * a := by
  induction r with
  | cut => rfl
  | step s H T ihH ihT =>
    simp only [fair, ihH, ihT]
    ring

/-- Collapse every subtree beyond depth n to its total output mass. -/
def trim : (n : ℕ) → {k : ℕ} → {m : ℝ} → Rule (k+n) m → Rule n m
  | 0, _, _, r => .cut r.out r.out_range
  | n+1, _, _, .step s H T => .step s (trim n H) (trim n T)

variable {k : ℕ}

theorem out_trim (n : ℕ) (r : Rule (k+n) m) (t : ℝ) :
    (trim n r).out t = r.out t := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    cases r with
    | step s H T => simp only [trim, out, ih H, ih T]

/-- This identifies the entire fair paid-length law after truncation. -/
theorem fair_trim (n : ℕ) (r : Rule (k+n) m) (g : ℕ → ℝ) :
    (trim n r).fair g = r.fair (fun j => g (min j n)) := by
  induction n generalizing m g with
  | zero => simp only [trim, fair, Nat.min_zero, fair_const]
  | succ n ih =>
    cases r with
    | step s H T =>
      simp only [trim, fair, ih H, ih T, Nat.zero_min, ← Nat.succ_eq_add_one,
        Nat.succ_min_succ]

end Rule

/-- A generic comparison with two fixed alternatives. The coefficients
of their probabilities are propagated separately, even after averaging. -/
structure Test where
  p : ℝ
  q : ℝ
  hp : p ∈ Set.Icc (0 : ℝ) 1
  hq : q ∈ Set.Icc (0 : ℝ) 1
  gain : ℝ
  price : ℝ
  gain_nonneg : 0 ≤ gain

namespace Test

variable (d : Test) {n : ℕ} {m : ℝ}

def net (u v : ℝ) (r : Rule n m) : ℝ :=
  d.gain * r.out (1/2) - u * r.out d.p - v * r.out d.q - d.price * r.cost

/-- A bound per unit of arriving tape mass. Nonnegativity of the two
weights will be propagated from the root to every cut. -/
def Covers (n : ℕ) (u v b : ℝ) : Prop :=
  0 ≤ u → 0 ≤ v → ∀ {m : ℝ} (r : Rule n m), d.net u v r ≤ b * m

theorem cut {u v b : ℝ} (hb : d.gain ≤ b) : d.Covers 0 u v b := by
  intro hu hv m r
  cases r with
  | cut z hz =>
    have hm := le_trans (hz d.p d.hp).1 (hz d.p d.hp).2
    have hf : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    simp only [net, Rule.cost_cut, Rule.out, mul_zero, sub_zero]
    linarith only [mul_nonneg hu (hz d.p d.hp).1, mul_nonneg hv (hz d.q d.hq).1,
      mul_le_mul_of_nonneg_left (hz (1/2) hf).2 d.gain_nonneg, mul_le_mul_of_nonneg_right hb hm]

theorem net_step (s : Split m) (H T : Rule n s.draw) (u v : ℝ) :
    d.net u v (.step s H T) =
      (d.gain - u - v) * s.one - d.price * s.draw +
        (d.net (2*d.p*u) (2*d.q*v) H +
         d.net (2*(1-d.p)*u) (2*(1-d.q)*v) T) / 2 := by
  simp only [net, Rule.cost_step, Rule.out]
  ring

/-- The three local tests correspond to stopping with zero, stopping
with one, and requesting another draw. This works for every split. -/
theorem step {u v b h t : ℝ}
    (hz : 0 ≤ b) (ho : d.gain - u - v ≤ b) (hd : h + t ≤ 2 * (b + d.price))
    (hh : d.Covers n (2*d.p*u) (2*d.q*v) h)
    (ht : d.Covers n (2*(1-d.p)*u) (2*(1-d.q)*v) t) :
    d.Covers (n+1) u v b := by
  intro hu hv m r
  cases r with
  | step s H T =>
    have hH := hh (mul_nonneg (mul_nonneg zero_le_two d.hp.1) hu)
      (mul_nonneg (mul_nonneg zero_le_two d.hq.1) hv) H
    have hT := ht (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr d.hp.2)) hu)
      (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr d.hq.2)) hv) T
    rw [net_step]
    linarith only [hH, hT, mul_le_mul_of_nonneg_right ho s.one_nonneg,
      mul_le_mul_of_nonneg_right hd s.draw_nonneg, mul_le_mul_of_nonneg_left s.budget hz]

end Test

/-- Write the two inputs using one fixed square root. -/
def tilt : ℝ := Real.sqrt (3/5)
def plus : ℝ := (1 + tilt) / 2
def minus : ℝ := (1 - tilt) / 2

theorem tilt_sq : tilt ^ 2 = 3/5 := Real.sq_sqrt (by norm_num)

theorem biases : plus ∈ Set.Icc (0 : ℝ) 1 ∧ minus ∈ Set.Icc (0 : ℝ) 1 := by
  have lo : 0 ≤ tilt := Real.sqrt_nonneg _
  have hi : tilt ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  unfold plus minus
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

namespace Cert

/-- Common denominator for the likelihood coefficients and the bounds. -/
def D : ℤ := 50000000

def test : Test where
  p := plus
  q := minus
  hp := biases.1
  hq := biases.2
  gain := 50 * D
  price := 9 * D
  gain_nonneg := by norm_num [D]

/-- The two likelihoods relative to fair are (x ± tilt*y)/D.
The last field is a bound in units of 1/(3D) in the book's recursion. -/
structure Cell where
  x : ℤ
  y : ℤ
  b : ℤ

def Cell.weight (c : Cell) (s : ℝ) : ℝ := 25 * (c.x + s * c.y)

def Good (n : ℕ) (c : Cell) : Prop :=
  test.Covers n (c.weight tilt) (c.weight (-tilt)) c.b

/-- Each edge is checked in both coefficients. The final three tests
cover the three actions. H is the neighbor with one more head than T. -/
def localOK (c H T : Cell) : Bool := decide (
  5 * H.x = 5 * c.x + 3 * c.y ∧ H.y = c.y + c.x ∧
  5 * T.x = 5 * c.x - 3 * c.y ∧ T.y = c.y - c.x ∧
  0 ≤ c.b ∧ 50 * (D - c.x) ≤ c.b ∧ H.b + T.b ≤ 2 * (c.b + 9 * D))

theorem head_weight {c H : Cell}
    (hx : 5 * H.x = 5 * c.x + 3 * c.y) (hy : H.y = c.y + c.x)
    {s : ℝ} (hs : s^2 = 3/5) :
    H.weight s = (1+s) * c.weight s := by
  have hx' : 5 * (H.x : ℝ) = 5 * (c.x : ℝ) + 3 * (c.y : ℝ) := by exact_mod_cast hx
  have e : (H.x : ℝ) = c.x + s^2 * (c.y : ℝ) := by rw [hs]; linarith
  simp only [Cell.weight, e, hy, Int.cast_add]
  ring

theorem tail_weight {c T : Cell}
    (hx : 5 * T.x = 5 * c.x - 3 * c.y) (hy : T.y = c.y - c.x)
    {s : ℝ} (hs : s^2 = 3/5) :
    T.weight s = (1-s) * c.weight s := by
  have hx' : 5 * (T.x : ℝ) = 5 * (c.x : ℝ) - 3 * (c.y : ℝ) := by exact_mod_cast hx
  have e : (T.x : ℝ) = c.x - s^2 * (c.y : ℝ) := by rw [hs]; linarith
  simp only [Cell.weight, e, hy, Int.cast_sub]
  ring

theorem edge {n : ℕ} {c H T : Cell} (ok : localOK c H T = true)
    (hH : Good n H) (hT : Good n T) : Good (n+1) c := by
  unfold localOK at ok
  obtain ⟨hx, hy, tx, ty, hz, ho, hd⟩ := of_decide_eq_true ok
  have sq' : (-tilt)^2 = 3/5 := by rw [neg_sq, tilt_sq]
  unfold Good at hH hT ⊢
  apply test.step (h := H.b) (t := T.b)
  · exact_mod_cast hz
  · have h : 50 * ((D : ℝ) - c.x) ≤ (c.b : ℝ) := by exact_mod_cast ho
    change 50 * (D : ℝ) - c.weight tilt - c.weight (-tilt) ≤ (c.b : ℝ)
    unfold Cell.weight
    linarith only [h]
  · change (H.b : ℝ) + T.b ≤ 2 * ((c.b : ℝ) + 9 * (D : ℝ))
    exact_mod_cast hd
  · rw [head_weight hx hy tilt_sq, head_weight hx hy sq'] at hH
    rw [show 2*test.p = 1 + tilt by change 2 * ((1+tilt)/2) = _; ring,
        show 2*test.q = 1 + -tilt by change 2 * ((1-tilt)/2) = _; ring]
    exact hH
  · rw [tail_weight tx ty tilt_sq, tail_weight tx ty sq'] at hT
    rw [show 2*(1-test.p) = 1 - tilt by change 2*(1-(1+tilt)/2) = _; ring,
        show 2*(1-test.q) = 1 - -tilt by change 2*(1-(1-tilt)/2) = _; ring]
    exact hT

/-- Both transitions are checked, including incoming edges to shared states.
The child row is ordered by increasing number of heads. -/
def links : List Cell → List Cell → Bool
  | [], _ => true
  | c :: cs, T :: H :: rest => localOK c H T && links cs (H :: rest)
  | _, _ => false

def Row (n : ℕ) (cs : List Cell) : Prop := ∀ c ∈ cs, Good n c

theorem lift {n : ℕ} {ps cs : List Cell} (next : Row n cs)
    (ok : links ps cs = true) : Row (n+1) ps := by
  induction ps generalizing cs with
  | nil => intro c hc; cases hc
  | cons p ps ih =>
    cases cs with
    | nil => simp [links] at ok
    | cons T cs =>
      cases cs with
      | nil => simp [links] at ok
      | cons H rest =>
        simp only [links, Bool.and_eq_true] at ok
        have hnext : Row n (H :: rest) :=
          fun c hc => next c (List.mem_cons_of_mem T hc)
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · exact edge ok.1 (hnext H (by simp)) (next T (by simp))
        · exact ih hnext ok.2 c hm

theorem terminal {cs : List Cell}
    (ok : cs.all (fun c => decide (50 * D ≤ c.b)) = true) : Row 0 cs := by
  intro c hc
  have hb : 50 * D ≤ c.b := of_decide_eq_true (List.all_eq_true.mp ok c hc)
  apply test.cut
  change 50 * (D : ℝ) ≤ (c.b : ℝ)
  exact_mod_cast hb

/-! Below, symmetry only compresses the input data. Every reflected
cell is checked as well. The center of an even row is stored once. -/
def reflect (cs : List Cell) : List Cell :=
  cs.reverse.map (fun c => ⟨c.x, -c.y, c.b⟩)

def odd (cs : List Cell) : List Cell := reflect cs ++ cs

def even (x b : ℤ) (cs : List Cell) : List Cell :=
  reflect cs ++ (⟨x, 0, b⟩ :: cs)

private def r0 : List Cell := [⟨D, 0, 0⟩]

private def r1 := odd
  [⟨50000000, 50000000, 450000000⟩]

private def r2 := even 20000000 1500000000
  [⟨80000000, 100000000, 300000000⟩]

private def r3 := odd
  [⟨20000000, 20000000, 1500000000⟩,
   ⟨140000000, 180000000, 0⟩]

private def r4 := even 8000000 2100000000
  [⟨32000000, 40000000, 900000000⟩,
   ⟨248000000, 320000000, 0⟩]

private def r5 := odd
  [⟨8000000, 8000000, 2100000000⟩,
   ⟨56000000, 72000000, 600000000⟩,
   ⟨440000000, 568000000, 0⟩]

private def r6 := even 3200000 2340000000
  [⟨12800000, 16000000, 1860000000⟩,
   ⟨99200000, 128000000, 240000000⟩,
   ⟨780800000, 1008000000, 0⟩]

private def r7 := odd
  [⟨3200000, 3200000, 2340000000⟩,
   ⟨22400000, 28800000, 1380000000⟩,
   ⟨176000000, 227200000, 0⟩,
   ⟨1385600000, 1788800000, 0⟩]

private def r8 := even 1280000 2436000000
  [⟨5120000, 6400000, 2244000000⟩,
   ⟨39680000, 51200000, 874701875⟩,
   ⟨312320000, 403200000, 0⟩,
   ⟨2458880000, 3174400000, 0⟩]

private def r9 := odd
  [⟨1280000, 1280000, 2436000000⟩,
   ⟨8960000, 11520000, 2052000000⟩,
   ⟨70400000, 90880000, 597403750⟩,
   ⟨554240000, 715520000, 0⟩,
   ⟨4363520000, 5633280000, 0⟩]

private def r10 := even 512000 2474400000
  [⟨2048000, 2560000, 2397600000⟩,
   ⟨15872000, 20480000, 1706400000⟩,
   ⟨124928000, 161280000, 388407500⟩,
   ⟨983552000, 1269760000, 0⟩,
   ⟨7743488000, 9996800000, 0⟩]

private def r11 := odd
  [⟨512000, 512000, 2474400000⟩,
   ⟨3584000, 4608000, 2320800000⟩,
   ⟨28160000, 36352000, 1202025000⟩,
   ⟨221696000, 286208000, 474790000⟩,
   ⟨1745408000, 2253312000, 264045000⟩,
   ⟨13741568000, 17740288000, 250000000⟩]

private def r12 := even 204800 2489760000
  [⟨819200, 1024000, 2459040000⟩,
   ⟨6348800, 8192000, 2182560000⟩,
   ⟨49971200, 64512000, 1121490000⟩,
   ⟨393420800, 507904000, 728090000⟩,
   ⟨3097395200, 3998720000, 700000000⟩,
   ⟨24385740800, 31481856000, 700000000⟩]

private def r13 := odd
  [⟨204800, 204800, 2489760000⟩,
   ⟨1433600, 1843200, 2428320000⟩,
   ⟨11264000, 14540800, 1936800000⟩,
   ⟨88678400, 114483200, 1206180000⟩,
   ⟨698163200, 901324800, 1150000000⟩,
   ⟨5496627200, 7096115200, 1150000000⟩,
   ⟨43274854400, 55867596800, 1150000000⟩]

private def r14 := even 81920 2495904000
  [⟨327680, 409600, 2483616000⟩,
   ⟨2539520, 3276800, 2373024000⟩,
   ⟨19988480, 25804800, 1712360000⟩,
   ⟨157368320, 203161600, 1600000000⟩,
   ⟨1238958080, 1599488000, 1600000000⟩,
   ⟨9754296320, 12592742400, 1600000000⟩,
   ⟨76795412480, 99142451200, 1600000000⟩]

private def r15 := odd
  [⟨81920, 81920, 2495904000⟩,
   ⟨573440, 737280, 2471328000⟩,
   ⟨4505600, 5816320, 2274720000⟩,
   ⟨35471360, 45793280, 2050000000⟩,
   ⟨279265280, 360529920, 2050000000⟩,
   ⟨2198650880, 2838446080, 2050000000⟩,
   ⟨17309941760, 22347038720, 2050000000⟩,
   ⟨136280883200, 175937863680, 2050000000⟩]

private def r16 := even 32768 2500000000
  [⟨131072, 163840, 2500000000⟩,
   ⟨1015808, 1310720, 2500000000⟩,
   ⟨7995392, 10321920, 2500000000⟩,
   ⟨62947328, 81264640, 2500000000⟩,
   ⟨495583232, 639795200, 2500000000⟩,
   ⟨3901718528, 5037096960, 2500000000⟩,
   ⟨30718164992, 39656980480, 2500000000⟩,
   ⟨241843601408, 312218746880, 2500000000⟩]

private theorem row16 : Row 0 r16 := terminal (by decide)
private theorem row15 : Row 1 r15 := lift row16 (by decide)
private theorem row14 : Row 2 r14 := lift row15 (by decide)
private theorem row13 : Row 3 r13 := lift row14 (by decide)
private theorem row12 : Row 4 r12 := lift row13 (by decide)
private theorem row11 : Row 5 r11 := lift row12 (by decide)
private theorem row10 : Row 6 r10 := lift row11 (by decide)
private theorem row9 : Row 7 r9 := lift row10 (by decide)
private theorem row8 : Row 8 r8 := lift row9 (by decide)
private theorem row7 : Row 9 r7 := lift row8 (by decide)
private theorem row6 : Row 10 r6 := lift row7 (by decide)
private theorem row5 : Row 11 r5 := lift row6 (by decide)
private theorem row4 : Row 12 r4 := lift row5 (by decide)
private theorem row3 : Row 13 r3 := lift row4 (by decide)
private theorem row2 : Row 14 r2 := lift row3 (by decide)
private theorem row1 : Row 15 r1 := lift row2 (by decide)
private theorem row0 : Row 16 r0 := lift row1 (by decide)

theorem root : Good 16 ⟨D, 0, 0⟩ := row0 _ (by simp [r0])

end Cert

#print axioms Cert.root

/-- Fixed-sign mixture, with cost measured only under the fair law.
No correctness assumption is needed for this inequality. -/
theorem comparison {m : ℝ} (r : Rule 16 m) :
    50 * (r.out (1/2) - (r.out plus + r.out minus) / 2) ≤ 9 * r.cost := by
  have root := Cert.root
  unfold Cert.Good at root
  have h := root (by norm_num [Cert.Cell.weight, Cert.D])
    (by norm_num [Cert.Cell.weight, Cert.D]) r
  norm_num [Test.net, Cert.test, Cert.Cell.weight, Cert.D] at h
  linarith only [h]

def disagreement (t : ℝ) : ℝ := 2 * t * (1 - t)

theorem target_values :
    disagreement (1/2) = 1/2 ∧ disagreement plus = 1/5 ∧ disagreement minus = 1/5 := by
  unfold disagreement plus minus
  exact ⟨by norm_num, by linarith only [tilt_sq], by linarith only [tilt_sq]⟩

/-- The only accuracy requirements are on the displayed three inputs.
The unit root mass is the whole independent private tape. -/
theorem lower_bound (r : Rule 16 1)
    (fair : r.out (1/2) = disagreement (1/2))
    (pos : r.out plus = disagreement plus)
    (neg : r.out minus = disagreement minus) :
    5/3 ≤ r.cost := by
  have h := comparison r
  obtain ⟨h0, hp, hm⟩ := target_values
  rw [fair, pos, neg, h0, hp, hm] at h
  linarith only [h]

/-- The same result for every longer prefix, charging the minimum of its
length and sixteen. No accuracy or cost condition on continuations is added. -/
theorem capped_lower_bound {k : ℕ} (r : Rule (k+16) 1)
    (fair : r.out (1/2) = disagreement (1/2))
    (pos : r.out plus = disagreement plus)
    (neg : r.out minus = disagreement minus) :
    5/3 ≤ r.fair (fun j => ((min j 16 : ℕ) : ℝ)) := by
  have h := lower_bound (Rule.trim 16 r)
    (by rw [Rule.out_trim]; exact fair)
    (by rw [Rule.out_trim]; exact pos)
    (by rw [Rule.out_trim]; exact neg)
  rw [Rule.cost, Rule.fair_trim] at h
  exact h

#print axioms comparison
#print axioms lower_bound
#print axioms capped_lower_bound

end ThreeBias
