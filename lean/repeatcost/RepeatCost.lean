import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Whole proposals at a fixed prefix

Real flows are unconditional masses or expected counts, all at one prefix.
The four states remember which of D and M have appeared before a request
(or at the cut). We distinguish requests, hits and exits. In particular,
the fixed rates apply to requests in a state, never to its eventual exits.
-/

namespace RepeatCost

/-- A row indexed by the set of types seen so far. -/
structure Cells where
  neither : ℝ
  onlyD : ℝ
  onlyM : ℝ
  both : ℝ
  neither_nn : 0 ≤ neither
  onlyD_nn : 0 ≤ onlyD
  onlyM_nn : 0 ≤ onlyM
  both_nn : 0 ≤ both

def Cells.total (s : Cells) := s.neither + s.onlyD + s.onlyM + s.both
def Cells.hasD (s : Cells) := s.onlyD + s.both
def Cells.hasM (s : Cells) := s.onlyM + s.both

theorem Cells.overlap (s : Cells) : s.hasD + s.hasM ≤ s.total + s.both := by
  unfold hasD hasM total
  linarith only [s.neither_nn]

/-- For this type, the hit count in each pre-request state is the rate
times the number of requests there. -/
structure AtRate (calls hits : Cells) (p : ℝ) : Prop where
  neither : hits.neither = p * calls.neither
  onlyD : hits.onlyD = p * calls.onlyD
  onlyM : hits.onlyM = p * calls.onlyM
  both : hits.both = p * calls.both

theorem AtRate.total {calls hits : Cells} {p : ℝ} (h : AtRate calls hits p) :
    hits.total = p * calls.total := by
  unfold Cells.total
  rw [h.neither, h.onlyD, h.onlyM, h.both]
  ring

structure Early where
  calls : Cells
  hitD : Cells
  hitM : Cells
  read : Cells
  fold : Cells
  other : Cells

/-- A repeat is a hit in a state already containing that very type. -/
def Early.repeatsD (s : Early) := s.hitD.hasD
def Early.repeatsM (s : Early) := s.hitM.hasM

/-- Balance at the three nonempty states after cancelling self-loops.
The exits are R, U_i and U_(1-i). No balance at the source is needed. -/
structure Balance (s : Early) : Prop where
  onlyD : s.hitD.neither = s.hitM.onlyD + s.read.onlyD + s.fold.onlyD + s.other.onlyD
  onlyM : s.hitM.neither = s.hitD.onlyM + s.read.onlyM + s.fold.onlyM + s.other.onlyM
  both : s.hitM.onlyD + s.hitD.onlyM = s.read.both + s.fold.both + s.other.both

structure Flow (s : Early) (x y : ℝ) extends Balance s : Prop where
  lawD : AtRate s.calls s.hitD x
  lawM : AtRate s.calls s.hitM y

variable {x y r : ℝ} {s : Early}

/-- Count every early D once as a first copy at one exit or as a repeat. -/
theorem Flow.accountD (h : Flow s x y) :
    x * s.calls.total = s.read.hasD + s.fold.hasD + s.other.hasD + s.repeatsD := by
  rw [← h.lawD.total]
  unfold Early.repeatsD Cells.hasD Cells.total
  linarith only [h.onlyD, h.both]

theorem Flow.accountM (h : Flow s x y) :
    y * s.calls.total = s.read.hasM + s.fold.hasM + s.other.hasM + s.repeatsM := by
  rw [← h.lawM.total]
  unfold Early.repeatsM Cells.hasM Cells.total
  linarith only [h.onlyM, h.both]

theorem Flow.availableD (h : Flow s x y) :
    s.read.hasD ≤ x * s.calls.total - s.repeatsD - s.fold.hasD := by
  rw [h.accountD]
  unfold Cells.hasD
  linarith only [s.other.onlyD_nn, s.other.both_nn]

theorem Flow.availableM (h : Flow s x y) :
    s.read.hasM ≤ y * s.calls.total - s.repeatsM - s.fold.hasM := by
  rw [h.accountM]
  unfold Cells.hasM
  linarith only [s.other.onlyM_nn, s.other.both_nn]

/-- In a singleton state the same calls produce completions at rate q
and repeats at rate p. Extra repeats after completion only add to the bill. -/
theorem singleton_cost {p q n done again extra weight price : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hn : 0 ≤ n) (he : 0 ≤ extra)
    (hw : 0 ≤ weight) (hprice : price ≤ weight / q)
    (finish : done = q * n) (repeatHit : again = p * n) :
    done * price ≤ weight * (again + extra) / p := by
  rw [finish, repeatHit]
  calc
    q * n * price = price * q * n := by ring
    _ ≤ weight * n := mul_le_mul_of_nonneg_right ((le_div_iff hq).mp hprice) hn
    _ ≤ weight * (p * n + extra) / p := by
      rw [le_div_iff hp]
      linarith only [mul_nonneg hw he]

/-- (D), with the two possible orders of first appearance charged separately. -/
theorem Flow.repeat_bound (h : Flow s x y) (hx : 0 < x) (hy : 0 < y)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    s.fold.both * min ((1 - r) / y) (r / x) ≤
      (1 - r) * s.repeatsD / x + r * s.repeatsM / y := by
  have dFirst := singleton_cost hx hy s.calls.onlyD_nn s.hitD.both_nn
    (sub_nonneg.mpr hr1) (min_le_left _ (r / x)) h.lawM.onlyD h.lawD.onlyD
  have mFirst := singleton_cost hy hx s.calls.onlyM_nn s.hitM.both_nn
    hr (min_le_right ((1 - r) / y) _) h.lawD.onlyM h.lawM.onlyM
  have allExits : s.fold.both ≤ s.hitM.onlyD + s.hitD.onlyM := by
    rw [h.both]
    linarith only [s.read.both_nn, s.other.both_nn]
  have price := le_min (div_nonneg (sub_nonneg.mpr hr1) hy.le) (div_nonneg hr hx.le)
  refine (mul_le_mul_of_nonneg_right allExits price).trans ?_
  rw [add_mul]
  exact add_le_add dFirst mFirst

/-! ## The report and the delivered pairs -/

/-- The report parameters and the bias, independent of x, y and the
test weight r. No restriction on d is needed for the implication below. -/
structure Model where
  d : ℝ
  a : ℝ
  b : ℝ
  b_nn : 0 ≤ b
  informative : b < a
  a_le : a ≤ 1

noncomputable def Model.l (m : Model) := (1 - m.d) / 2
noncomputable def Model.h (m : Model) := (1 + m.d) / 2
noncomputable def Model.c (m : Model) := m.l * m.h
noncomputable def Model.w (m : Model) := (m.a - m.b) * m.l * m.d
noncomputable def Model.k (m : Model) := m.w / (1 - m.b)

/-- Unconditional expected later counts on the two report events. -/
structure Later where
  bright : ℝ
  dim : ℝ
  bright_nn : 0 ≤ bright
  dim_nn : 0 ≤ dim

def Later.total (n : Later) := n.bright + n.dim

/-- For one type and one branch, a delivery either has an early hit or
needs a later hit. Freshness splits early availability by the flag's
bright probability. The two counts of later requests may differ freely. -/
structure Covers (n : Later) (rate prob seen dueBright dueDim : ℝ) : Prop where
  bright : dueBright ≤ prob * seen + rate * n.bright
  dim : dueDim ≤ (1 - prob) * seen + rate * n.dim

/-- R on card i and U_i on each of the two cards, with one common cut. -/
structure Plan where
  early : Early
  read : Later
  home : Later
  away : Later

def Plan.cost (P : Plan) :=
  P.early.calls.total + P.read.total + (P.home.total + P.away.total)

/-- The required part of the minimum-disclosure table. The two R rows
use exactly the same later requests. The U_i rows share the early history. -/
structure Obligations (P : Plan) (m : Model) (x y : ℝ) : Prop where
  size : P.early.fold.total = m.l
  readD : Covers P.read x m.b P.early.read.hasD (m.b * m.d) ((1 - m.b) * m.d - m.w)
  readM : Covers P.read y m.b P.early.read.hasM 0 m.w
  homeD : Covers P.home x m.a P.early.fold.hasD
    (m.a * m.l ^ 2 + m.w) ((1 - m.a) * m.l ^ 2)
  awayM : Covers P.away y m.a P.early.fold.hasM (m.a * m.c) ((1 - m.a) * m.c)

variable {P : Plan} {m : Model}

theorem later_needed {rate due cache n : ℝ} (hp : 0 < rate)
    (h : due ≤ cache + rate * n) : (due - cache) / rate ≤ n := by
  rw [div_le_iff hp]
  linarith only [h]

/-- Mix the dim requirements with weights 1-t and t. On bright plays
only D is charged. Keeping the cache credit explicit prevents double use. -/
theorem Obligations.read_later (u : Obligations P m x y)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) (hb : r ≤ 1 - m.b) :
    ((1 - r) * m.d - m.w + r * m.k) / x + r * m.k / y -
      ((1 - r) * P.early.read.hasD / x + r * P.early.read.hasM / y) ≤ P.read.total := by
  let t := r / (1 - m.b)
  have hdim := sub_pos.mpr (lt_of_lt_of_le m.informative m.a_le)
  have ht : 0 ≤ t := div_nonneg hr hdim.le
  have ht1 : t ≤ 1 := (div_le_iff hdim).mpr (by rw [one_mul]; exact hb)
  have split : (1 - m.b) * t = r := mul_div_cancel₀ r hdim.ne'
  have paid : t * m.w = r * m.k := by
    unfold Model.k
    dsimp [t]
    ring
  have bright := later_needed hx u.readD.bright
  have dimD := mul_le_mul_of_nonneg_left (later_needed hx u.readD.dim) (sub_nonneg.mpr ht1)
  have dimM := mul_le_mul_of_nonneg_left (later_needed hy u.readM.dim) ht
  calc
    _ = (m.b * m.d - m.b * P.early.read.hasD) / x +
        ((1 - t) * (((1 - m.b) * m.d - m.w - (1 - m.b) * P.early.read.hasD) / x) +
          t * ((m.w - (1 - m.b) * P.early.read.hasM) / y)) := by
            rw [← paid, ← split]
            ring
    _ ≤ P.read.bright + ((1 - t) * P.read.dim + t * P.read.dim) :=
      add_le_add bright (add_le_add dimD dimM)
    _ = P.read.total := by unfold Later.total; ring

/-- Spending early calls on one type at weight w must cover both the
credit claimed on R and the copies unavailable there. -/
theorem early_budget {p w n available repeats folded : ℝ} (hp : 0 < p) (hw : 0 ≤ w)
    (h : available ≤ p * n - repeats - folded) :
    w * available / p + w * (folded + repeats) / p ≤ w * n := by
  rw [← add_div, div_le_iff hp]
  linarith only [mul_le_mul_of_nonneg_left h hw]

theorem Obligations.read_bound (u : Obligations P m x y) (flow : Flow P.early x y)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r) (hb : r ≤ 1 - m.b) :
    ((1 - r) * m.d - m.w + r * m.k) / x + r * m.k / y +
      (1 - r) * (P.early.fold.hasD + P.early.repeatsD) / x +
      r * (P.early.fold.hasM + P.early.repeatsM) / y ≤
    P.early.calls.total + P.read.total := by
  have hr1 : r ≤ 1 := hb.trans (sub_le_self _ m.b_nn)
  have payD := early_budget hx (sub_nonneg.mpr hr1) flow.availableD
  have payM := early_budget hy hr flow.availableM
  linarith only [u.read_later hx hy hr hb, payD, payM]

/-- On the home card a surplus over l² cannot save dim requests beyond
zero. If there is no surplus we can add the two report inequalities. -/
theorem Covers.home_bound {n : Later} {a e base w : ℝ}
    (h : Covers n x a e (a * base + w) ((1 - a) * base)) (hx : 0 < x) :
    (base + w - e + (1 - a) * max (e - base) 0) / x ≤ n.total := by
  rw [div_le_iff hx]
  unfold Later.total
  rcases le_total e base with he | he
  · rw [max_eq_right (sub_nonpos.mpr he)]
    linarith only [h.bright, h.dim]
  · rw [max_eq_left (sub_nonneg.mpr he)]
    linarith only [h.bright, mul_nonneg hx.le n.dim_nn]

/-- On the opposite card the two report demands add to c. -/
theorem Covers.away_bound {n : Later} {a f c : ℝ}
    (h : Covers n y a f (a * c) ((1 - a) * c)) (hy : 0 < y) :
    max (c - f) 0 / y ≤ n.total := by
  rw [div_le_iff hy]
  apply max_le
  · unfold Later.total
    linarith only [h.bright, h.dim]
  · exact mul_nonneg (add_nonneg n.bright_nn n.dim_nn) hy.le

theorem Obligations.folded_bound (u : Obligations P m x y) (hx : 0 < x) (hy : 0 < y) :
    (m.l ^ 2 + m.w - P.early.fold.hasD +
      (1 - m.a) * max (P.early.fold.hasD - m.l ^ 2) 0) / x +
      max (m.c - P.early.fold.hasM) 0 / y ≤ P.home.total + P.away.total :=
  add_le_add (u.homeD.home_bound hx) (u.awayM.away_bound hy)

/-! ## The surplus after subtracting (C) -/

/-- The weight restriction caps the deficit per excess D by the cost
of either order of completion. -/
theorem price_cap {a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : a ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hp : r ≤ 1 - a * y / (x + y)) :
    max (r + a - 1) 0 / x ≤ min ((1 - r) / y) (r / x) := by
  apply le_min
  · rw [div_le_div_iff hx hy]
    have hpy : a * y ≤ (1 - r) * (x + y) :=
      (div_le_iff (add_pos hx hy)).mp (by linarith only [hp])
    rcases le_total (r + a - 1) 0 with h | h
    · rw [max_eq_right h, zero_mul]
      exact mul_nonneg (sub_nonneg.mpr hr1) hx.le
    · rw [max_eq_left h]
      linarith only [hpy]
  · exact (div_le_div_right hx).mpr (max_le (by linarith only [ha]) hr)

/-- Each excess unit of e needs a missing unit of f or a double hit. -/
theorem excess_bound {e f g base c : ℝ} (hg : 0 ≤ g)
    (h : e + f ≤ base + c + g) :
    max (e - base) 0 ≤ max (c - f) 0 + g := by
  apply max_le
  · linarith only [h, le_max_left (c - f) 0]
  · exact add_nonneg (le_max_right _ _) hg

theorem home_surplus {z a : ℝ} (hx : 0 < x) (hr : 0 ≤ r) :
    -(max (r + a - 1) 0 / x) * max z 0 ≤ (-r * z + (1 - a) * max z 0) / x := by
  rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_div_right hx]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left z 0) hr,
    mul_le_mul_of_nonneg_right (le_max_left (r + a - 1) 0) (le_max_right z 0)]

theorem away_surplus {c f : ℝ} (hy : 0 < y) (hr : 0 ≤ r) :
    (1 - r) / y * max (c - f) 0 ≤ (r * (f - c) + max (c - f) 0) / y := by
  rw [div_mul_eq_mul_div, div_le_div_right hy]
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (c - f) 0) hr]

/-- Even the smaller of the two completion prices covers the residual
loss after both folded rows have been counted. -/
theorem surplus_nonneg {a e f g base c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : a ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1) (hp : r ≤ 1 - a * y / (x + y))
    (hg : 0 ≤ g) (hover : e + f ≤ base + c + g) :
    0 ≤ g * min ((1 - r) / y) (r / x) +
      (-r * (e - base) + (1 - a) * max (e - base) 0) / x +
      (r * (f - c) + max (c - f) 0) / y := by
  have cap := price_cap hx hy ha hr hr1 hp
  have slope : 0 ≤ max (r + a - 1) 0 / x := div_nonneg (le_max_right _ _) hx.le
  have loss := mul_le_mul_of_nonneg_left (excess_bound hg hover) slope
  have missing := mul_le_mul_of_nonneg_right (cap.trans (min_le_left _ _))
    (le_max_right (c - f) 0)
  have overlap := mul_le_mul_of_nonneg_left cap hg
  linarith only [loss, missing, overlap, home_surplus (a := a) (z := e - base) hx hr,
    away_surplus (c := c) (f := f) hy hr]

/-- Exact decomposition of the two branch bounds into the target,
repeat charges, and the two signed surpluses. Here base stands for l². -/
theorem decompose (a d base c w k e f ld lm x y r : ℝ) :
    (((1 - r) * d - w + r * k) / x + r * k / y +
      (1 - r) * (e + ld) / x + r * (f + lm) / y) +
      ((base + w - e + (1 - a) * max (e - base) 0) / x + max (c - f) 0 / y) =
    (((1 - r) * (base + d) + r * k) / x + r * (c + k) / y) +
      (((1 - r) * ld / x + r * lm / y) +
        (-r * (e - base) + (1 - a) * max (e - base) 0) / x +
        (r * (f - c) + max (c - f) 0) / y) := by
  ring

theorem Model.fold_mass (m : Model) : m.l ^ 2 + m.c = m.l := by
  unfold Model.c Model.l Model.h
  ring

theorem Model.square (m : Model) : m.l ^ 2 + m.d = m.h ^ 2 := by
  unfold Model.l Model.h
  ring

/-- (C) for any positive proposal rates at this prefix. The report and
flow constraints are independent of the test weight r. -/
theorem cost_bound (flow : Flow P.early x y) (u : Obligations P m x y)
    (hx : 0 < x) (hy : 0 < y) (hr : 0 ≤ r)
    (weight : r ≤ min (1 - m.b) (1 - m.a * y / (x + y))) :
    ((1 - r) * m.h ^ 2 + r * m.k) / x + r * (m.c + m.k) / y ≤ P.cost := by
  obtain ⟨hb, hp⟩ := le_min_iff.mp weight
  have hr1 := hb.trans (sub_le_self 1 m.b_nn)
  have hover : P.early.fold.hasD + P.early.fold.hasM ≤
      m.l ^ 2 + m.c + P.early.fold.both := by
    rw [m.fold_mass, ← u.size]
    exact P.early.fold.overlap
  have paid := surplus_nonneg hx hy m.a_le hr hr1 hp P.early.fold.both_nn hover
  have repeats := flow.repeat_bound hx hy hr hr1
  have branches := add_le_add (u.read_bound flow hx hy hr hb) (u.folded_bound hx hy)
  rw [decompose, m.square] at branches
  exact (le_add_of_nonneg_right
    (paid.trans (add_le_add (add_le_add repeats le_rfl) le_rfl))).trans branches

#print axioms RepeatCost.Flow.repeat_bound
#print axioms RepeatCost.Obligations.read_bound
#print axioms RepeatCost.Obligations.folded_bound
#print axioms RepeatCost.surplus_nonneg
#print axioms RepeatCost.cost_bound

/-! ## Stress tests

Keep the same cut and the same later counts. Change just the number of
calls and D repeats in the D-only state. -/

namespace Checks

noncomputable def light : Model := ⟨1/3, 1, 0, le_rfl, zero_lt_one, le_rfl⟩

noncomputable def sample (n ld : ℝ) (hn : 0 ≤ n) (hd : 0 ≤ ld) : Plan :=
  let zeroCalls : Later := ⟨0, 0, le_rfl, le_rfl⟩
  { early := {
      calls := ⟨1, n, 0, 0, zero_le_one, hn, le_rfl, le_rfl⟩
      hitD := ⟨4/9, ld, 0, 0, by norm_num, hd, le_rfl, le_rfl⟩
      hitM := ⟨2/9, 1/9, 0, 0, by norm_num, by norm_num, le_rfl, le_rfl⟩
      read := ⟨0, 2/9, 1/9, 0, le_rfl, by norm_num, by norm_num, le_rfl⟩
      fold := ⟨0, 1/9, 1/9, 1/9, le_rfl, by norm_num, by norm_num, by norm_num⟩
      other := ⟨1/3, 0, 0, 0, by norm_num, le_rfl, le_rfl, le_rfl⟩ }
    read := zeroCalls, home := zeroCalls, away := zeroCalls }

noncomputable def fixedRate := sample (1/2) (2/9) (by norm_num) (by norm_num)
noncomputable def pooled := sample (1/9) 0 (by norm_num) le_rfl

theorem sample_obligations {n ld : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ ld) :
    Obligations (sample n ld hn hd) light x y := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    norm_num [sample, light, Model.c, Model.w, Model.l, Model.h,
      Cells.hasD, Cells.hasM, Cells.total]

theorem fixed_feasible :
    Flow fixedRate.early (4/9) (2/9) ∧ Obligations fixedRate light (4/9) (2/9) := by
  refine ⟨?_, sample_obligations _ _⟩
  constructor <;> constructor <;> norm_num [fixedRate, sample]

/-- The second cap on r cannot be increased in general. At the endpoint
both (D) and (C) are tight. -/
theorem sharp (r : ℝ) :
    let x : ℝ := 4/9
    let y : ℝ := 2/9
    let t := min (1 - light.b) (1 - light.a * y / (x + y))
    let s := fixedRate.early
    let rhs := ((1 - r) * light.h ^ 2 + r * light.k) / x + r * (light.c + light.k) / y
    t = 2/3 ∧
    s.fold.both * min ((1 - t) / y) (t / x) =
      (1 - t) * s.repeatsD / x + t * s.repeatsM / y ∧
    rhs = fixedRate.cost + 3/4 * (r - t) ∧ (rhs ≤ fixedRate.cost ↔ r ≤ t) := by
  norm_num [light, Model.c, Model.k, Model.w, Model.l, Model.h, fixedRate, sample,
    Plan.cost, Early.repeatsD, Early.repeatsM, Cells.hasD, Cells.hasM, Cells.total,
    Later.total]
  constructor
  · ring
  · constructor <;> intro h <;> linarith only [h]

/-- With only pooled hit rates, even balanced exits and the same
delivery constraints allow strict violations of both (D) and (C). -/
theorem pooled_fails :
    let s := pooled.early
    let x : ℝ := 2/5
    let y : ℝ := 3/10
    let r : ℝ := 1/2
    Balance s ∧ s.hitD.total = x * s.calls.total ∧ s.hitM.total = y * s.calls.total ∧
    Obligations pooled light x y ∧ 0 ≤ r ∧ r ≤ min (1 - light.b) (1 - light.a * y / (x + y)) ∧
    (1 - r) * s.repeatsD / x + r * s.repeatsM / y < s.fold.both * min ((1 - r) / y) (r / x) ∧
    pooled.cost < ((1 - r) * light.h ^ 2 + r * light.k) / x + r * (light.c + light.k) / y := by
  refine ⟨?_, ?_, ?_, sample_obligations _ _, ?_⟩
  · constructor <;> norm_num [pooled, sample]
  · norm_num [pooled, sample, Cells.total]
  · norm_num [pooled, sample, Cells.total]
  · norm_num [pooled, sample, light, Model.c, Model.k, Model.w, Model.l, Model.h,
      Plan.cost, Early.repeatsD, Early.repeatsM, Cells.hasD, Cells.hasM, Cells.total,
      Later.total]

end Checks

#print axioms RepeatCost.Checks.fixed_feasible
#print axioms RepeatCost.Checks.sharp
#print axioms RepeatCost.Checks.pooled_fails

end RepeatCost
