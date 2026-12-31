import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Counting suggestions by the light they see

The entries in a table are unconditional masses or expected counts per play.
The first index is the first word. The two rows use the same proposal law.
-/

noncomputable section
namespace LightCount

inductive Word where
  | yes | no

open Word

abbrev Table := Word → Word → ℝ

def bias (y n : ℝ) : Word → ℝ
  | yes => y
  | no => n

/-- A stage can be indexed by request number, or further split by the
history just before each draw. 'hit' is joint mass with stage membership.
Both sums are finite in value, with no fixed bound on the number of draws. -/
structure Requests (ι : Type*) (π : Table) (N : ℝ) (counts : Table) where
  ask : ι → ℝ
  hit : ι → Table
  mean : HasSum ask N
  count : ∀ x y, HasSum (fun i => hit i x y) (counts x y)
  fresh : ∀ i x y, hit i x y = π x y * ask i

theorem Requests.rate {ι : Type*} {π counts : Table} {N : ℝ}
    (s : Requests ι π N counts) (x y : Word) : counts x y = π x y * N := by
  have hit := s.count x y
  simp only [s.fresh] at hit
  exact hit.unique (s.mean.mul_left _)

/-- Split early counts by the flag at the first word, late counts by the report.
The three request means count all early, late bright and late dim requests. -/
structure Row where
  before : ℝ
  afterBright : ℝ
  afterDim : ℝ
  folded : Table
  opened : Table
  lateBright : Table
  lateDim : Table

namespace Row

def mean (r : Row) : ℝ := r.before + r.afterBright + r.afterDim

/-- Freshness summed over requests. The early identity is deliberately
unconditional on the eventual flag or the first word. -/
structure Fresh (r : Row) (π : Table) : Prop where
  early : ∀ x y, r.folded x y + r.opened x y = π x y * r.before
  bright : ∀ x y, r.lateBright x y = π x y * r.afterBright
  dim : ∀ x y, r.lateDim x y = π x y * r.afterDim

/-- The report uses fresh coins with bright probabilities a (folded) and b (open). -/
def bright (r : Row) (a b : ℝ) (x y : Word) : ℝ :=
  a * r.folded x y + b * r.opened x y + r.lateBright x y

def dim (r : Row) (a b : ℝ) (x y : Word) : ℝ :=
  (1 - a) * r.folded x y + (1 - b) * r.opened x y + r.lateDim x y

/-- First-word law p, folded first-word masses u, and the same second-word law
p after either report. Every delivered pair must have been suggested. -/
structure Covers (r : Row) (a b : ℝ) (u p : Word → ℝ) : Prop where
  bright : ∀ x y, (a * u x + b * (p x - u x)) * p y ≤ r.bright a b x y
  dim : ∀ x y, ((1 - a) * u x + (1 - b) * (p x - u x)) * p y ≤ r.dim a b x y

variable {r s : Row} {π : Table} {a b : ℝ} {u p : Word → ℝ}

/-- Membership in each of these three stages is known before the draw.
A split of the early stage by the future report would lose this property. -/
theorem Fresh.of_requests {ι : Type*}
    (early : Requests ι π r.before (fun x y => r.folded x y + r.opened x y))
    (bright : Requests ι π r.afterBright r.lateBright)
    (dim : Requests ι π r.afterDim r.lateDim) : r.Fresh π :=
  ⟨early.rate, bright.rate, dim.rate⟩

/-- Forgetting the report recovers the ordinary proposal bound for each pair. -/
theorem total (f : r.Fresh π) (c : r.Covers a b u p) (x y : Word) :
    p x * p y ≤ π x y * r.mean := by
  have e := f.early x y
  have h := add_le_add (c.bright x y) (c.dim x y)
  unfold bright dim at h
  rw [f.bright, f.dim] at h
  unfold mean
  linarith only [h, e]

def selected (r : Row) (a b : ℝ) (π : Table) (x y : Word) : ℝ :=
  r.bright a b x y / π x y + r.dim a b y x / π y x

/-- Switching from the open flag to the actual flag changes only the early,
folded part. This correction need not vanish on either row separately. -/
theorem correction (f : r.Fresh π) (hp : 0 < π x y) (hq : 0 < π y x) :
    r.selected a b π x y = r.mean +
      (a - b) * (r.folded x y / π x y - r.folded y x / π y x) := by
  unfold selected bright dim mean
  rw [f.bright, f.dim, show r.opened x y = π x y * r.before - r.folded x y
    from eq_sub_of_add_eq' (f.early x y),
    show r.opened y x = π y x * r.before - r.folded y x
    from eq_sub_of_add_eq' (f.early y x)]
  field_simp [hp.ne', hq.ne']
  ring

/-- Exchanging the two pairs cancels the corrections by equality of the
unopened history moments. Neither row conditions a fresh draw on staying folded. -/
theorem cancellation (f : r.Fresh π) (g : s.Fresh π)
    (same : ∀ i j, r.folded i j = s.folded i j)
    (hp : 0 < π x y) (hq : 0 < π y x) :
    r.selected a b π x y + s.selected a b π y x = r.mean + s.mean := by
  rw [correction f hp hq, correction g hq hp, same, same]
  ring

end Row

/-- A bright delivery on the low-probability row and a dim delivery on the
other row give one mixed-pair bill, before division by its proposal mass. -/
theorem mixed_bill {a b l h v B D : ℝ}
    (bright : (a * v + b * (l - v)) * h ≤ B)
    (dim : ((1 - a) * v + (1 - b) * (h - v)) * l ≤ D) :
    l * h + (a - b) * (h - l) * v ≤ B + D := by
  linarith only [bright, dim]

/-- Two-term Cauchy inequality. After clearing denominators the gap
is the single square (q*x - p*y)^2. -/
theorem two_term {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x y : ℝ) :
    (x + y)^2 ≤ (p + q) * (x^2 / p + y^2 / q) := by
  apply le_of_mul_le_mul_right _ (mul_pos hp hq)
  calc
    _ ≤ (x + y)^2 * (p * q) + (q * x - p * y)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = _ := by
      field_simp [hp.ne', hq.ne']
      ring

/-- Allocate a unit of proposal mass. E is the cost already forced on
the two equal pairs. A and B are the mixed-pair bills. -/
theorem allocation {A B E p q T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : 0 < p) (hq : 0 < q) (equal : E ≤ (1 - (p + q)) * T)
    (mixed : A / p + B / q ≤ 2 * T) :
    E + (Real.sqrt A + Real.sqrt B)^2 / 2 ≤ T := by
  have cs := two_term hp hq (Real.sqrt A) (Real.sqrt B)
  rw [Real.sq_sqrt hA, Real.sq_sqrt hB] at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left mixed (add_pos hp hq).le)
  linarith only [equal, h]

/-- Both rows use the same proposal law, folded first-word masses u and cap T.
These hypotheses alone do not link the counts on the folded histories. -/
structure Marginals (l h a b T : ℝ) (u : Word → ℝ) (π : Table) (L H : Row) : Prop where
  low : 0 < l
  order : l ≤ h
  sum : l + h = 1
  light : b ≤ a
  mass : ∀ x, 0 ≤ u x
  nonneg : ∀ x y, 0 ≤ π x y
  unit : π yes yes + π no no + (π yes no + π no yes) = 1
  freshL : L.Fresh π
  freshH : H.Fresh π
  deliverL : L.Covers a b u (bias l h)
  deliverH : H.Covers a b u (bias h l)
  capL : L.mean ≤ T
  capH : H.mean ≤ T

/-- The shared history supplies one additional equality of raw moments per pair. -/
structure Accounts (l h a b T : ℝ) (u : Word → ℝ) (π : Table) (L H : Row)
    extends Marginals l h a b T u π L H : Prop where
  same : ∀ x y, L.folded x y = H.folded x y

variable {l h a b T : ℝ} {u : Word → ℝ} {π : Table} {L H : Row}

namespace Marginals

/-- Positive demand forces positive proposal mass. In particular, the two
divisions in the normalized comparison are justified by the accounts. -/
theorem support (g : Marginals l h a b T u π L H) (x y : Word) :
    0 < π x y ∧ 0 < T := by
  have pos : ∀ z, 0 < bias l h z := by
    intro z
    cases z
    · exact g.low
    · exact g.low.trans_le g.order
  have prod : 0 < π x y * T :=
    (mul_pos (pos x) (pos y)).trans_le
      ((Row.total g.freshL g.deliverL x y).trans
        (mul_le_mul_of_nonneg_left g.capL (g.nonneg x y)))
  have ht := pos_of_mul_pos_right prod (g.nonneg x y)
  exact ⟨pos_of_mul_pos_left prod ht.le, ht⟩

/-- The two equal pairs reserve at least 2*h^2/T of the machine law.
Use the high-yes row for yes-yes and the low-yes row for no-no. -/
theorem equal_pairs (g : Marginals l h a b T u π L H) :
    2 * h^2 ≤ (π yes yes + π no no) * T := by
  have yy : h * h ≤ π yes yes * T :=
    (Row.total g.freshH g.deliverH yes yes).trans
      (mul_le_mul_of_nonneg_left g.capH (g.nonneg yes yes))
  have nn : h * h ≤ π no no * T :=
    (Row.total g.freshL g.deliverL no no).trans
      (mul_le_mul_of_nonneg_left g.capL (g.nonneg no no))
  linarith only [yy, nn]

end Marginals

namespace Accounts

/-- The mixed-pair inequality before optimizing over the proposal law. -/
theorem weighted (g : Accounts l h a b T u π L H) :
    (l * h + (a - b) * (h - l) * u yes) / π yes no +
    (l * h + (a - b) * (h - l) * u no) / π no yes ≤ 2 * T := by
  have hp := (g.support yes no).1
  have hq := (g.support no yes).1
  have plus := mixed_bill (l := l) (h := h)
    (g.deliverL.bright yes no) (g.deliverH.dim yes no)
  have minus := mixed_bill (l := l) (h := h)
    (g.deliverH.bright no yes) (g.deliverL.dim no yes)
  calc
    _ ≤ (L.bright a b yes no + H.dim a b yes no) / π yes no +
        (H.bright a b no yes + L.dim a b no yes) / π no yes :=
      add_le_add (div_le_div_of_nonneg_right plus hp.le)
        (div_le_div_of_nonneg_right minus hq.le)
    _ = L.selected a b π yes no + H.selected a b π no yes := by
      unfold Row.selected
      rw [add_div, add_div]
      ring
    _ = L.mean + H.mean := Row.cancellation g.freshL g.freshH g.same hp hq
    _ ≤ 2 * T := by rw [two_mul]; exact add_le_add g.capL g.capH

theorem bill_nonneg (g : Accounts l h a b T u π L H) (x : Word) :
    0 ≤ l * h + (a - b) * (h - l) * u x :=
  add_nonneg (mul_nonneg g.low.le (g.low.le.trans g.order))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr g.light) (sub_nonneg.mpr g.order)) (g.mass x))

/-- Chapter 2, (10), with c = l*h, δ = a-b and d = h-l. -/
theorem inequality10 (g : Accounts l h a b T u π L H) :
    2 * h^2 + (Real.sqrt (l * h + (a - b) * (h - l) * u yes) +
      Real.sqrt (l * h + (a - b) * (h - l) * u no))^2 / 2 ≤ T := by
  have eq := g.equal_pairs
  rw [eq_sub_of_add_eq g.unit] at eq
  exact allocation (g.bill_nonneg yes) (g.bill_nonneg no)
    (g.support yes no).1 (g.support no yes).1 eq g.weighted

/-- Remove the bias notation from the zero-folded baseline. -/
theorem baseline (sum : l + h = 1) : 2 * h^2 + 2 * (l * h) = 1 + (h - l) := by
  linarith only [sum, congrArg (fun t : ℝ => 2 * h * t) sum]

/-- A linear consequence valid even for unequal folded masses. -/
theorem slack (g : Accounts l h a b T u π L H) :
    (a - b) * (h - l) * (u yes + u no) ≤ 2 * (T - (1 + (h - l))) := by
  have hc := mul_nonneg g.low.le (g.low.le.trans g.order)
  have root (x : Word) :
      Real.sqrt (l * h) ≤ Real.sqrt (l * h + (a - b) * (h - l) * u x) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr g.light) (sub_nonneg.mpr g.order)) (g.mass x)))
  have cross := mul_le_mul (root yes) (root no) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt hc] at cross
  have bill := g.inequality10
  rw [add_sq, Real.sq_sqrt (g.bill_nonneg yes), Real.sq_sqrt (g.bill_nonneg no)] at bill
  linarith only [bill, cross, baseline g.sum]

theorem minimum (g : Accounts l h a b T u π L H) : 1 + (h - l) ≤ T := by
  have gap := mul_nonneg (sub_nonneg.mpr g.light) (sub_nonneg.mpr g.order)
  have hslack := (mul_nonneg gap (add_nonneg (g.mass yes) (g.mass no))).trans g.slack
  linarith only [hslack]

/-- At the machine minimum an informative light and distinct biases leave
zero probability of sending either first word with the card folded. -/
theorem force_open (g : Accounts l h a b T u π L H)
    (informative : b < a) (distinct : l < h) (budget : T ≤ 1 + (h - l)) :
    u yes = 0 ∧ u no = 0 := by
  have pos := mul_pos (sub_pos.mpr informative) (sub_pos.mpr distinct)
  have zero : u yes + u no ≤ 0 := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_zero]
    exact g.slack.trans (mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr budget))
  exact ⟨le_antisymm (by linarith only [zero, g.mass no]) (g.mass yes),
    le_antisymm (by linarith only [zero, g.mass yes]) (g.mass no)⟩

/-- At equal folded masses the square-root expression simplifies exactly. -/
theorem symmetric (g : Accounts l h a b T u π L H) (same : u yes = u no) :
    1 + (h - l) + 2 * (a - b) * (h - l) * u no ≤ T := by
  have bill := g.inequality10
  rw [same, ← two_mul, mul_pow, Real.sq_sqrt (g.bill_nonneg no)] at bill
  linarith only [bill, baseline g.sum]

/-- Necessary machine budget conditional on both folded masses attaining l. -/
theorem light_price (g : Accounts l h a b T u π L H) (hy : u yes = l) (hn : u no = l) :
    1 + (h - l) + 2 * (a - b) * (h - l) * l ≤ T := by
  simpa only [hn] using g.symmetric (hy.trans hn.symm)

/-- Check the last numerical bound in Chapter 2 using exact rational inputs. -/
theorem original_cards (g : Accounts (49/100) (51/100) a b T (fun _ => 49/100) π L H)
    (contrast : a - b = 1/2) : 10298/10000 ≤ T := by
  have cost := g.light_price rfl rfl
  rw [contrast] at cost
  norm_num at cost ⊢
  exact cost

end Accounts

/-! ## Testing the shared-history hypothesis

Fix (l,h) = (1/3,2/3), a perfect report, and T = 4/3. Allocate all
requests before the first word. The proposed folded counts below use
the row's own next-word law, even though the first-word masses agree.
-/
namespace Boundary

def machine : Table
  | yes, yes | no, no => 1/3
  | _, _ => 1/6

def row (v : ℝ) (p : Word → ℝ) : Row where
  before := 4/3
  afterBright := 0
  afterDim := 0
  folded := fun _ y => v * p y
  opened := fun x y => machine x y * (4/3) - v * p y
  lateBright := fun _ _ => 0
  lateDim := fun _ _ => 0

/-- Rowwise inequalities alone place no upper bound on v. We use only
v = 0 and v = 1/3, for which all displayed counts are nonnegative. -/
theorem separate (v : ℝ) (hv : 0 ≤ v) :
    Marginals (1/3) (2/3) 1 0 (4/3) (fun _ => v) machine
      (row v (bias (1/3) (2/3))) (row v (bias (2/3) (1/3))) where
  low := by norm_num
  order := by norm_num
  sum := by norm_num
  light := zero_le_one
  mass := fun _ => hv
  nonneg := by intro x y; cases x <;> cases y <;> norm_num [machine]
  unit := by norm_num [machine]
  freshL := by constructor <;> intro x y <;> simp [row]
  freshH := by constructor <;> intro x y <;> simp [row]
  deliverL := by
    constructor <;> intro x y <;> cases x <;> cases y <;>
      norm_num [Row.bright, Row.dim, row, machine, bias] <;> linarith
  deliverH := by
    constructor <;> intro x y <;> cases x <;> cases y <;>
      norm_num [Row.bright, Row.dim, row, machine, bias] <;> linarith
  capL := by simp [Row.mean, row]
  capH := by simp [Row.mean, row]

/-- The full hypotheses are consistent at the minimum with both masses zero. -/
theorem all_open :
    Accounts (1/3) (2/3) 1 0 (4/3) (fun _ => 0) machine
      (row 0 (bias (1/3) (2/3))) (row 0 (bias (2/3) (1/3))) :=
  ⟨separate 0 le_rfl, by intro x y; simp [row]⟩

/-- Equal folded first-word masses alone permit a spurious budget below
the light-price bound. Even the normalized count comparison fails. -/
theorem missing_history :
    let v : ℝ := 1/3
    let w : ℝ := 2/3
    let cap : ℝ := 4/3
    let low := row v (bias v w)
    let high := row v (bias w v)
    Marginals v w 1 0 cap (fun _ => v) machine low high ∧
    (∀ x y, 0 ≤ low.folded x y ∧ 0 ≤ high.folded x y ∧
      0 ≤ low.opened x y ∧ 0 ≤ high.opened x y) ∧
    low.folded yes no ≠ high.folded yes no ∧
    low.selected 1 0 machine yes no + high.selected 1 0 machine no yes = 4 ∧
    2 * cap < 4 ∧
    cap < 1 + (w - v) + 2 * (1 - 0) * (w - v) * v := by
  refine ⟨separate _ (by norm_num), ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> norm_num [row, machine, bias]
  · norm_num [Row.selected, Row.bright, Row.dim, row, machine, bias]

end Boundary

#print axioms Requests.rate
#print axioms Row.Fresh.of_requests
#print axioms Row.total
#print axioms Row.correction
#print axioms Row.cancellation
#print axioms Marginals.support
#print axioms Marginals.equal_pairs
#print axioms mixed_bill
#print axioms two_term
#print axioms allocation
#print axioms Accounts.weighted
#print axioms Accounts.bill_nonneg
#print axioms Accounts.inequality10
#print axioms Accounts.baseline
#print axioms Accounts.slack
#print axioms Accounts.minimum
#print axioms Accounts.force_open
#print axioms Accounts.symmetric
#print axioms Accounts.light_price
#print axioms Accounts.original_cards
#print axioms Boundary.separate
#print axioms Boundary.all_open
#print axioms Boundary.missing_history

end LightCount
