import RepeatCost
import PairFloor

/-!
# From joint output laws to the price of whole suggestions

Fix the first word i. Home is card i, away is card 1-i. Every entry is
unconditional given its card. In particular no row divides by a report
probability. The disclosure calculation uses no proposal counts.
-/

noncomputable section
namespace PairBook

open PairFloor (Model)

/-- D means ii and M means i(1-i), including on the away card. -/
structure Mass where
  D : ℝ
  M : ℝ
  D_nn : 0 ≤ D
  M_nn : 0 ≤ M

def Mass.total (v : Mass) := v.D + v.M

def Mass.plus (v z : Mass) : Mass :=
  ⟨v.D + z.D, v.M + z.M, add_nonneg v.D_nn z.D_nn, add_nonneg v.M_nn z.M_nn⟩

theorem Mass.total_nn (v : Mass) : 0 ≤ v.total := add_nonneg v.D_nn v.M_nn

theorem Mass.plus_total (v z : Mass) : (v.plus z).total = v.total + z.total := by
  unfold plus total
  ring

theorem zero_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  constructor <;> linarith only [hx, hy, h]

theorem Mass.zero_parts {v : Mass} (hz : v.total = 0) : v.D = 0 ∧ v.M = 0 :=
  zero_sum v.D_nn v.M_nn hz

/-- A report row. The part never opened is shared *within this report*
and by delivered pair. Later openings can have different outcomes.
Read entries count openings by the first word with this prefix only. -/
structure Row where
  shared : Mass
  lateH : Mass
  lateA : Mass
  readH : Mass
  readA : Mass

def Row.home (r : Row) := r.shared.plus r.lateH
def Row.away (r : Row) := r.shared.plus r.lateA

/-- First word probability t, next-word probabilities t and v. The
report has probabilities α when folded and β when open. The last two
laws condition the second word on the report, without exposing the flag. -/
structure Demand (u α β t v : ℝ) (fold read : Mass) : Prop where
  split : fold.total = α * u
  double : fold.D + read.D = (α * u + β * (t - u)) * t
  mixed : fold.M + read.M = (α * u + β * (t - u)) * v

theorem Demand.read_size {u α β t v : ℝ} {fold read : Mass}
    (h : Demand u α β t v fold read) (hs : t + v = 1) :
    read.total = β * (t - u) := by
  have total : fold.total + read.total = α * u + β * (t - u) := by
    calc
      _ = (fold.D + read.D) + (fold.M + read.M) := by unfold Mass.total; ring
      _ = _ := by rw [h.double, h.mixed, ← mul_add, hs, mul_one]
  rw [h.split] at total
  exact add_left_cancel total

structure Law (m : Model) (u α β : ℝ) (r : Row) : Prop where
  home : Demand u α β m.h m.l r.home r.readH
  away : Demand u α β m.l m.h r.away r.readA

structure Prefix where
  u : ℝ
  bright : Row
  dim : Row

structure Exact (m : Model) (p : Prefix) : Prop where
  bright : Law m p.u m.a m.b p.bright
  dim : Law m p.u (1 - m.a) (1 - m.b) p.dim

def Prefix.survive (p : Prefix) := p.bright.shared.total + p.dim.shared.total

def Prefix.openHome (p : Prefix) :=
  p.bright.readH.total + p.dim.readH.total + p.bright.lateH.total + p.dim.lateH.total

def Prefix.openAway (p : Prefix) :=
  p.bright.readA.total + p.dim.readA.total + p.bright.lateA.total + p.dim.lateA.total

/-- On the card favoring the first prefix p, the second prefix q is away. -/
def opening (p q : Prefix) := p.openHome + q.openAway

variable {m : Model} {p q : Prefix}

theorem toss_sum (m : Model) : m.h + m.l = 1 := by
  unfold Model.h Model.l
  ring

theorem Exact.early (e : Exact m p) :
    p.bright.readH.total + p.dim.readH.total = m.h - p.u ∧
    p.bright.readA.total + p.dim.readA.total = m.l - p.u := by
  have h := toss_sum m
  have l := (add_comm m.l m.h).trans h
  rw [e.bright.home.read_size h, e.dim.home.read_size h,
      e.bright.away.read_size l, e.dim.away.read_size l]
  constructor <;> ring

theorem Exact.fold_le (e : Exact m p) : p.u ≤ m.l := by
  rw [← sub_nonneg, ← e.early.2]
  exact add_nonneg p.bright.readA.total_nn p.dim.readA.total_nn

theorem Exact.partition (e : Exact m p) :
    p.openHome + p.survive = m.h ∧ p.openAway + p.survive = m.l := by
  have bH := e.bright.home.split
  have dH := e.dim.home.split
  have bA := e.bright.away.split
  have dA := e.dim.away.split
  simp only [Row.home, Row.away, Mass.plus_total] at bH dH bA dA
  unfold Prefix.openHome Prefix.openAway Prefix.survive
  constructor
  · linarith only [e.early.1, bH, dH]
  · linarith only [e.early.2, bA, dA]

theorem opening_partition (e : Exact m p) (f : Exact m q) :
    opening p q = 1 - p.survive - q.survive := by
  unfold opening
  linarith only [e.partition.1, f.partition.2, toss_sum m]

/-! ## The loss of unopened mass

Bound bright D by the away demand and bright M by the home demand.
For dim use the whole folded row. Keep the remainders to read off all
equality conditions without an optimization or a strictness assumption.
-/

def slope (m : Model) := (1 - m.a) + 2 * (m.a - m.b) * m.l

theorem slope_pos (hm : m.Valid) : 0 < slope m :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr hm.bright_le)
    (mul_pos (mul_pos (by norm_num) (sub_pos.mpr hm.informative)) (Model.l_pos hm))

def Prefix.loss (m : Model) (p : Prefix) := m.l - m.w - p.survive

theorem Exact.loss_identity (e : Exact m p) :
    p.loss m = slope m * (m.l - p.u) +
      (p.bright.lateA.D + p.bright.readA.D) +
      (p.bright.lateH.M + p.bright.readH.M) + p.dim.lateH.total := by
  have bD := e.bright.away.double
  have bM := e.bright.home.mixed
  have dim := e.dim.home.split
  rw [Row.home, Mass.plus_total] at dim
  have target : m.l - m.w =
      slope m * (m.l - p.u) + (m.a * p.u + m.b * (m.l - p.u)) * m.l +
        (m.a * p.u + m.b * (m.h - p.u)) * m.l + (1 - m.a) * p.u := by
    unfold slope Model.w Model.l Model.h
    ring
  simp only [Row.away, Row.home, Mass.plus] at bD bM
  unfold Prefix.loss Prefix.survive
  rw [target, show p.bright.shared.total = p.bright.shared.D + p.bright.shared.M from rfl]
  linarith only [bD, bM, dim]

theorem Exact.loss_nonneg (hm : m.Valid) (e : Exact m p) : 0 ≤ p.loss m := by
  rw [e.loss_identity]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (slope_pos hm).le (sub_nonneg.mpr e.fold_le))
    (add_nonneg p.bright.lateA.D_nn p.bright.readA.D_nn))
    (add_nonneg p.bright.lateH.M_nn p.bright.readH.M_nn)) p.dim.lateH.total_nn

theorem opening_identity (e : Exact m p) (f : Exact m q) :
    opening p q = m.d + 2 * m.w + p.loss m + q.loss m := by
  rw [opening_partition e f]
  unfold Prefix.loss Model.l
  ring

theorem opening_floor (hm : m.Valid) (e : Exact m p) (f : Exact m q) :
    m.d + 2 * m.w ≤ opening p q := by
  rw [opening_identity e f]
  exact le_trans (le_add_of_nonneg_right (e.loss_nonneg hm))
    (le_add_of_nonneg_right (f.loss_nonneg hm))

theorem tight_losses (hm : m.Valid) (e : Exact m p) (f : Exact m q)
    (cap : opening p q ≤ m.d + 2 * m.w) : p.loss m = 0 ∧ q.loss m = 0 := by
  rw [opening_identity e f] at cap
  exact zero_sum (e.loss_nonneg hm) (f.loss_nonneg hm) (by
    linarith only [cap, e.loss_nonneg hm, f.loss_nonneg hm])

/-- Every unused part of the two report bounds vanishes at the floor. -/
structure Saturated (m : Model) (p : Prefix) : Prop where
  size : p.u = m.l
  noBrightAwayD : p.bright.lateA.D = 0
  noBrightHomeM : p.bright.lateH.M = 0
  noBrightReadM : p.bright.readH.M = 0
  dimH : p.dim.lateH.total = 0
  dimA : p.dim.lateA.total = 0

theorem Exact.saturation (hm : m.Valid) (e : Exact m p) (hz : p.loss m = 0) :
    Saturated m p := by
  rw [e.loss_identity] at hz
  have slopeTerm := mul_nonneg (slope_pos hm).le (sub_nonneg.mpr e.fold_le)
  have away := add_nonneg p.bright.lateA.D_nn p.bright.readA.D_nn
  have home := add_nonneg p.bright.lateH.M_nn p.bright.readH.M_nn
  obtain ⟨z, dimH⟩ := zero_sum (add_nonneg (add_nonneg slopeTerm away) home)
    p.dim.lateH.total_nn hz
  obtain ⟨z', zh⟩ := zero_sum (add_nonneg slopeTerm away) home z
  obtain ⟨zs, za⟩ := zero_sum slopeTerm away z'
  have size := sub_eq_zero.mp ((mul_eq_zero.mp zs).resolve_left (slope_pos hm).ne')
  obtain ⟨noM, noR⟩ := zero_sum p.bright.lateH.M_nn p.bright.readH.M_nn zh
  have noD := (zero_sum p.bright.lateA.D_nn p.bright.readA.D_nn za).1
  have same := e.dim.away.split.trans e.dim.home.split.symm
  rw [Row.home, Row.away, Mass.plus_total, Mass.plus_total, dimH] at same
  exact ⟨size.symm, noD, noM, noR, dimH, add_left_cancel same⟩

/-- Part (i) holds for an arbitrary informative binary light. -/
theorem forced_folding (hm : m.Valid) (e : Exact m p) (f : Exact m q)
    (cap : opening p q ≤ m.d + 2 * m.w) : p.u = m.l ∧ q.u = m.l := by
  obtain ⟨hp, hq⟩ := tight_losses hm e f cap
  exact ⟨(e.saturation hm hp).size, (f.saturation hm hq).size⟩

/-- Entry in the two columns for one card, in the order D, M. -/
structure Pays (v : Mass) (D M : ℝ) : Prop where
  double : v.D = D
  mixed : v.M = M

theorem Pays.of_mixed {v : Mass} {D M : ℝ} (ht : v.total = D + M) (h : v.M = M) :
    Pays v D M := by
  unfold Mass.total at ht
  rw [h] at ht
  exact ⟨add_right_cancel ht, h⟩

/-- The four rows of the table in Chapter 2, retaining the two reports
and the two away R entries even when their mass is zero. -/
structure Table (m : Model) (p : Prefix) : Prop where
  size : p.u = m.l
  brightH : Pays p.bright.home (m.a * m.l ^ 2 + m.w) (m.a * m.c - m.w)
  brightA : Pays p.bright.away (m.a * m.l ^ 2) (m.a * m.c)
  dimH : Pays p.dim.home ((1 - m.a) * m.l ^ 2) ((1 - m.a) * m.c)
  dimA : Pays p.dim.away ((1 - m.a) * m.l ^ 2) ((1 - m.a) * m.c)
  brightRH : Pays p.bright.readH (m.b * m.d) 0
  brightRA : Pays p.bright.readA 0 0
  dimRH : Pays p.dim.readH ((1 - m.b) * m.d - m.w) m.w
  dimRA : Pays p.dim.readA 0 0

theorem Law.away_entries {α β : ℝ} {r : Row} (h : Law m p.u α β r) (hu : p.u = m.l) :
    Pays r.away (α * m.l ^ 2) (α * m.c) ∧ Pays r.readA 0 0 := by
  have hr := h.away.read_size ((add_comm m.l m.h).trans (toss_sum m))
  rw [hu, sub_self, mul_zero] at hr
  obtain ⟨rd, rm⟩ := Mass.zero_parts hr
  have d := h.away.double
  have v := h.away.mixed
  rw [hu, rd, add_zero, sub_self, mul_zero, add_zero] at d
  rw [hu, rm, add_zero, sub_self, mul_zero, add_zero] at v
  refine ⟨⟨?_, ?_⟩, ⟨rd, rm⟩⟩
  · rw [d]; ring
  · rw [v]; unfold Model.c; ring

theorem Exact.table (e : Exact m p) (s : Saturated m p) : Table m p := by
  obtain ⟨bA, brA⟩ := e.bright.away_entries s.size
  obtain ⟨dA, drA⟩ := e.dim.away_entries s.size
  have bM : p.bright.home.M = m.a * m.c - m.w := by
    rw [← add_zero p.bright.home.M, ← s.noBrightReadM, e.bright.home.mixed, s.size]
    unfold Model.c Model.w Model.l Model.h
    ring
  have dH : Pays p.dim.home ((1 - m.a) * m.l ^ 2) ((1 - m.a) * m.c) := by
    obtain ⟨hd, hv⟩ := Mass.zero_parts s.dimH
    obtain ⟨ad, av⟩ := Mass.zero_parts s.dimA
    constructor
    · rw [← dA.double]; simp only [Row.home, Row.away, Mass.plus, hd, ad]
    · rw [← dA.mixed]; simp only [Row.home, Row.away, Mass.plus, hv, av]
  have drM : p.dim.readH.M = m.w := by
    have h := e.dim.home.mixed
    rw [dH.mixed, s.size] at h
    apply add_left_cancel (a := (1 - m.a) * m.c)
    rw [h]
    unfold Model.c Model.w Model.l Model.h
    ring
  have hd : m.h - m.l = m.d := by unfold Model.h Model.l; ring
  refine ⟨s.size, Pays.of_mixed ?_ bM, bA, dH, dA,
    Pays.of_mixed ?_ s.noBrightReadM, brA, Pays.of_mixed ?_ drM, drA⟩
  · rw [e.bright.home.split, s.size]
    unfold Model.c Model.l Model.h
    ring
  · rw [e.bright.home.read_size (toss_sum m), s.size, hd, add_zero]
  · rw [e.dim.home.read_size (toss_sum m), s.size, hd, sub_add_cancel]

theorem forced_tables (hm : m.Valid) (e : Exact m p) (f : Exact m q)
    (cap : opening p q ≤ m.d + 2 * m.w) : Table m p ∧ Table m q := by
  obtain ⟨hp, hq⟩ := tight_losses hm e f cap
  exact ⟨e.table (e.saturation hm hp), f.table (f.saturation hm hq)⟩

/-- The R event on the home card has mass d and contributes no tickets
to the other first word. The total opening bound is attained on both cards. -/
theorem opening_tickets (hm : m.Valid) (e : Exact m p) (f : Exact m q)
    (cap : opening p q ≤ m.d + 2 * m.w) :
    p.bright.readH.total + p.dim.readH.total = m.d ∧
    q.bright.readA.total + q.dim.readA.total = 0 ∧
    opening p q = m.d + 2 * m.w ∧ opening q p = m.d + 2 * m.w := by
  obtain ⟨hp, hq⟩ := forced_folding hm e f cap
  have hd : m.h - m.l = m.d := by unfold Model.h Model.l; ring
  have tight := le_antisymm cap (opening_floor hm e f)
  rw [e.early.1, f.early.2, hp, hq, hd, sub_self]
  refine ⟨rfl, rfl, tight, ?_⟩
  rw [← tight, opening_partition e f, opening_partition f e]
  ring

/-- On U the only openings are w bright doubles at home and w bright
mixed pairs away. No coupling of the opened outcomes is assumed. -/
theorem Saturated.late_tickets (s : Saturated m p) (t : Table m p) :
    Pays p.bright.lateH m.w 0 ∧ Pays p.bright.lateA 0 m.w ∧
    Pays p.dim.lateH 0 0 ∧ Pays p.dim.lateA 0 0 := by
  have bD := t.brightH.double
  have aD := t.brightA.double
  have bM := t.brightH.mixed
  have aM := t.brightA.mixed
  simp only [Row.home, Row.away, Mass.plus] at bD aD bM aM
  obtain ⟨hd, hv⟩ := Mass.zero_parts s.dimH
  obtain ⟨ad, av⟩ := Mass.zero_parts s.dimA
  refine ⟨⟨?_, s.noBrightHomeM⟩, ⟨s.noBrightAwayD, ?_⟩, ⟨hd, hv⟩, ⟨ad, av⟩⟩
  · linarith only [bD, aD, s.noBrightAwayD]
  · linarith only [bM, aM, s.noBrightHomeM]

#print axioms Exact.loss_identity
#print axioms opening_floor
#print axioms forced_folding
#print axioms forced_tables
#print axioms opening_tickets
#print axioms Saturated.late_tickets

/-! ## Count ledger at one prefix

The stopping-time boundary is explicit. A cached hit is a play on
which the pair is present at the cut. A fresh hit counts each matching
later suggestion, even a repeat. Both columns are split by report.
-/

open RepeatCost (Later Plan)

structure Hits where
  cached : Later
  fresh : Later

/-- All entries except the rate and the report probability are unconditional
masses or expected counts. Coverage uses the *actual* delivered masses. -/
structure Supply (s : Hits) (calls : Later) (rate α seen outB outD : ℝ) : Prop where
  cacheB : s.cached.bright = α * seen
  cacheD : s.cached.dim = (1 - α) * seen
  hitsB : s.fresh.bright = rate * calls.bright
  hitsD : s.fresh.dim = rate * calls.dim
  deliverB : outB ≤ s.cached.bright + s.fresh.bright
  deliverD : outD ≤ s.cached.dim + s.fresh.dim

theorem Supply.covers {s : Hits} {n : Later} {x a seen b d : ℝ}
    (h : Supply s n x a seen b d) : RepeatCost.Covers n x a seen b d := by
  constructor
  · rw [← h.cacheB, ← h.hitsB]
    exact h.deliverB
  · rw [← h.cacheD, ← h.hitsD]
    exact h.deliverD

/-- The same plan supplies both R counts, and the same early state
supplies U_i on the two cards. The second prefix has its own ledger. -/
structure Ledger where
  out : Prefix
  x : ℝ
  y : ℝ
  plan : Plan
  readD : Hits
  readM : Hits
  homeD : Hits
  awayM : Hits

structure Counts (m : Model) (i : Ledger) : Prop where
  flow : RepeatCost.Flow i.plan.early i.x i.y
  fold : i.plan.early.fold.total = i.out.u
  readD : Supply i.readD i.plan.read i.x m.b i.plan.early.read.hasD
    i.out.bright.readH.D i.out.dim.readH.D
  readM : Supply i.readM i.plan.read i.y m.b i.plan.early.read.hasM
    i.out.bright.readH.M i.out.dim.readH.M
  homeD : Supply i.homeD i.plan.home i.x m.a i.plan.early.fold.hasD
    i.out.bright.home.D i.out.dim.home.D
  awayM : Supply i.awayM i.plan.away i.y m.a i.plan.early.fold.hasM
    i.out.bright.away.M i.out.dim.away.M

/-- Transport the three parameters without introducing new real variables. -/
def repeatModel (hm : m.Valid) : RepeatCost.Model :=
  ⟨m.d, m.a, m.b, hm.open_nonneg, hm.informative, hm.bright_le⟩

variable {i j : Ledger}

theorem Counts.obligations (hm : m.Valid) (h : Counts m i) (t : Table m i.out) :
    RepeatCost.Obligations i.plan (repeatModel hm) i.x i.y := by
  have rd := h.readD.covers
  have rm := h.readM.covers
  have hd := h.homeD.covers
  have am := h.awayM.covers
  rw [t.brightRH.double, t.dimRH.double] at rd
  rw [t.brightRH.mixed, t.dimRH.mixed] at rm
  rw [t.brightH.double, t.dimH.double] at hd
  rw [t.brightA.mixed, t.dimA.mixed] at am
  exact ⟨h.fold.trans t.size, rd, rm, hd, am⟩

/-- Positive deliveries and finite call counts force a positive rate.
The cached plays used here need only be a subset of the early hits. -/
theorem rate_pos {n : Later} {rate α seen b d z : ℝ}
    (c : RepeatCost.Covers n rate α seen b d)
    (hz : 0 ≤ z) (cache : seen ≤ rate * z) (due : 0 < b + d) : 0 < rate := by
  have bound : b + d ≤ rate * (z + (n.bright + n.dim)) := by
    linarith only [c.bright, c.dim, cache]
  exact pos_of_mul_pos_left (lt_of_lt_of_le due bound)
    (add_nonneg hz (add_nonneg n.bright_nn n.dim_nn))

theorem hasD_nn (s : RepeatCost.Cells) : 0 ≤ s.hasD := add_nonneg s.onlyD_nn s.both_nn

theorem hasM_nn (s : RepeatCost.Cells) : 0 ≤ s.hasM := add_nonneg s.onlyM_nn s.both_nn

theorem Counts.positive (hm : m.Valid) (h : Counts m i) (t : Table m i.out) :
    0 < i.x ∧ 0 < i.y := by
  let s := i.plan.early
  have hz : 0 ≤ s.calls.total :=
    add_nonneg (add_nonneg (add_nonneg s.calls.neither_nn s.calls.onlyD_nn)
      s.calls.onlyM_nn) s.calls.both_nn
  have cacheD : s.fold.hasD ≤ i.x * s.calls.total := by
    rw [h.flow.accountD]
    linarith only [hasD_nn s.read, hasD_nn s.other, hasD_nn s.hitD,
      show s.repeatsD = s.hitD.hasD from rfl]
  have cacheM : s.fold.hasM ≤ i.y * s.calls.total := by
    rw [h.flow.accountM]
    linarith only [hasM_nn s.read, hasM_nn s.other, hasM_nn s.hitM,
      show s.repeatsM = s.hitM.hasM from rfl]
  constructor
  · apply rate_pos h.homeD.covers hz cacheD
    rw [t.brightH.double, t.dimH.double]
    have hw : 0 < m.w :=
      mul_pos (mul_pos (sub_pos.mpr hm.informative) (Model.l_pos hm)) hm.bias_pos
    linarith only [hw, sq_nonneg m.l]
  · apply rate_pos h.awayM.covers hz cacheM
    rw [t.brightA.mixed, t.dimA.mixed]
    have hc : 0 < m.c := mul_pos (Model.l_pos hm) (Model.h_pos hm)
    linarith only [hc]

/-- Produce (12) for every allowed weight using the actual delivery ledger. -/
theorem Counts.charge (hm : m.Valid) (h : Counts m i) (t : Table m i.out) :
    m.C i.x i.y i.plan.cost := by
  obtain ⟨hx, hy⟩ := h.positive hm t
  intro r hr hr'
  have bound := RepeatCost.cost_bound (m := repeatModel hm) (r := r)
    h.flow (h.obligations hm t) hx hy hr hr'
  exact bound

#print axioms Counts.obligations
#print axioms Counts.positive
#print axioms Counts.charge

/-! ## From two prefix bills to two card means -/

/-- On card i, use its own early total and R count. Later folded calls
are the home calls for i and the away calls for the other prefix j. -/
def mean (i j : Ledger) :=
  i.plan.early.calls.total + i.plan.read.total + (i.plan.home.total + j.plan.away.total)

theorem sum_bills (i j : Ledger) :
    i.plan.cost + j.plan.cost = mean i j + mean j i := by
  unfold RepeatCost.Plan.cost mean
  ring

/-- The two bills need agree with the card costs only in sum. At the floor
the proposal law, both prefix bills and both card means are forced. -/
theorem price (hm : m.Valid) (ha : m.A)
    (ei : Exact m i.out) (ej : Exact m j.out)
    (ci : Counts m i) (cj : Counts m j)
    (norm : (i.x + i.y) + (j.x + j.y) = 1)
    (cap : opening i.out j.out ≤ m.d + 2 * m.w) :
    m.T ≤ (mean i j + mean j i) / 2 ∧ m.T ≤ max (mean i j) (mean j i) ∧
    (max (mean i j) (mean j i) = m.T →
      i.x + i.y = 1 / 2 ∧ j.x + j.y = 1 / 2 ∧
      i.x = m.X ∧ i.y = m.Y ∧ j.x = m.X ∧ j.y = m.Y ∧
      i.plan.cost = m.T ∧ j.plan.cost = m.T ∧ mean i j = m.T ∧ mean j i = m.T) := by
  obtain ⟨ti, tj⟩ := forced_tables hm ei ej cap
  obtain ⟨xi, yi⟩ := ci.positive hm ti
  obtain ⟨xj, yj⟩ := cj.positive hm tj
  exact Model.all_policies hm ha xi yi xj yj norm
    (ci.charge hm ti) (cj.charge hm tj) (sum_bills i j)

/-- The symbols used just before Theorem 8 and in equation (11). -/
theorem light_formulas {d : ℝ} (hd : 0 < d) (hi : d ≤ 1 / 3) :
    let m := PairFloor.light d
    m.w = m.l * d / 2 ∧ m.k = 4 * m.w / 3 ∧
    m.T = (1 + d) / (1 - m.k / m.h ^ 2) := by
  have hv := PairFloor.light_valid hd (by linarith only [hi])
  refine ⟨?_, ?_, Model.price_formula hv (PairFloor.light_A hd hi)⟩
  · unfold Model.w PairFloor.light
    dsimp
    ring
  · unfold Model.k PairFloor.light
    dsimp
    ring

/-- Theorem 8, lower bound and uniqueness conditional on equality.
No feasibility conditions on X, Y or the test weight are inputs. -/
theorem theorem8 {d : ℝ} (hd : 0 < d) (hi : d ≤ 1 / 3)
    (ei : Exact (PairFloor.light d) i.out) (ej : Exact (PairFloor.light d) j.out)
    (ci : Counts (PairFloor.light d) i) (cj : Counts (PairFloor.light d) j)
    (norm : (i.x + i.y) + (j.x + j.y) = 1)
    (cap : opening i.out j.out ≤ d + 2 * (PairFloor.light d).w) :
    let m := PairFloor.light d
    m.T ≤ max (mean i j) (mean j i) ∧
    (max (mean i j) (mean j i) = m.T →
      i.x = m.X ∧ i.y = m.Y ∧ j.x = m.X ∧ j.y = m.Y) := by
  have hv := PairFloor.light_valid hd (by linarith only [hi])
  obtain ⟨_, lower, eq⟩ := price hv (PairFloor.light_A hd hi) ei ej ci cj norm cap
  refine ⟨lower, fun he => ?_⟩
  obtain ⟨_, _, xi, yi, xj, yj, _⟩ := eq he
  exact ⟨xi, yi, xj, yj⟩

#print axioms sum_bills
#print axioms price
#print axioms light_formulas
#print axioms theorem8

/-! ## Why the unopened law must retain the report

This is a counterexample to a relaxation of the disclosure constraints.
Use the same numbers at both prefixes, with no later openings. All U
deliveries below would therefore have to be unopened. -/

namespace Check

def tickets (d m : ℕ) : Mass :=
  ⟨d / 1000, m / 1000, by positivity, by positivity⟩

theorem pooling_fails :
    let m := PairFloor.light (1 / 5)
    let u : ℝ := 360 / 1000
    let bh := tickets 138 132
    let ba := tickets 112 158
    let dh := tickets 22 68
    let da := tickets 48 42
    let rh := tickets 60 0
    let ra := tickets 0 10
    let sh := tickets 140 40
    let sa := tickets 0 30
    m.Valid ∧ m.d ≤ 1 / 3 ∧
    Demand u m.a m.b m.h m.l bh rh ∧ Demand u m.a m.b m.l m.h ba ra ∧
    Demand u (1 - m.a) (1 - m.b) m.h m.l dh sh ∧
    Demand u (1 - m.a) (1 - m.b) m.l m.h da sa ∧
    (bh.plus dh).D = (ba.plus da).D ∧ (bh.plus dh).M = (ba.plus da).M ∧
    rh.total + sh.total + (ra.total + sa.total) = m.d + 2 * m.w ∧
    u < m.l ∧ bh.D ≠ ba.D ∧ 0 < ra.total := by
  refine ⟨PairFloor.light_valid (d := 1/5) (by norm_num) (by norm_num), ?_,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    norm_num [tickets, Mass.plus, Mass.total, PairFloor.light, Model.w, Model.h, Model.l]

#print axioms pooling_fails

end Check
end PairBook
end
