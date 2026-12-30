import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.Linarith

/-!
# The price of a fixed three-input partition law

Lemma 5, equation (9) of *A message before the question*.
Each atom is a triple of actual binary strings on a fixed shared tape.
Probabilities may have infinite support. All three mean lengths must be finite.
-/

noncomputable section

namespace LatePrice

/-- Masses of the three splits (named by the isolated input) and the discrete partition.
The missing mass belongs to the one-block partition. -/
structure Law where
  a : ℝ
  b : ℝ
  c : ℝ
  r : ℝ

namespace Law

variable (p : Law)

def D := p.a + p.b + p.c + p.r
def y := p.D + p.r
def xA := p.b + p.c + p.r
def xB := p.a + p.c + p.r
def xC := p.a + p.b + p.r

def Valid : Prop :=
  0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.r ∧ p.D ≤ 1

def freePrice := max (p.y / 3) (max p.xA (max p.xB p.xC) / 2)
def prefixPrice := (2 * p.y + p.D) / 3

/-- Coordinate version of (4). The sum identity is essential. -/
theorem coordinates (d t x₁ x₂ x₃ : ℝ) :
    (∃ q : Law, q.Valid ∧ q.D = d ∧ q.y = t ∧
        q.xA = x₁ ∧ q.xB = x₂ ∧ q.xC = x₃) ↔
    d ≤ 1 ∧ d ≤ t ∧ x₁ ≤ d ∧ x₂ ≤ d ∧ x₃ ≤ d ∧ x₁ + x₂ + x₃ = d + t := by
  constructor
  · rintro ⟨q, ⟨ha, hb, hc, hr, hd⟩, rfl, rfl, rfl, rfl, rfl⟩
    unfold y xA xB xC
    unfold D at *
    exact ⟨hd, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hd, ht, hx, hy, hz, hs⟩
    refine ⟨⟨d - x₁, d - x₂, d - x₃, t - d⟩, ?_⟩
    simp only [Valid, y, D, xA, xB, xC]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Equivalent budget constraints, used for both necessity and construction. -/
theorem budget (L : ℝ) :
    p.freePrice ≤ L ↔ p.y ≤ 3 * L ∧ p.xA ≤ 2 * L ∧ p.xB ≤ 2 * L ∧ p.xC ≤ 2 * L := by
  rw [freePrice, max_le_iff, div_le_iff (by norm_num : (0 : ℝ) < 3),
    div_le_iff (by norm_num : (0 : ℝ) < 2), max_le_iff, max_le_iff, mul_comm L 3, mul_comm L 2]

end Law

abbrev Word := List Bool

structure Code where
  u : Word
  v : Word
  w : Word
  deriving DecidableEq

/-- Repeated words denote the same block. Only distinct messages must be incomparable. -/
def Compatible (x y : Word) : Prop := x = y ∨ (¬ x <+: y) ∧ (¬ y <+: x)

def PrefixFree (t : Code) : Prop :=
  Compatible t.u t.v ∧ Compatible t.u t.w ∧ Compatible t.v t.w

def Free (_ : Code) : Prop := True

def bits (x : Word) : ℝ := x.length

def isoA (t : Code) : ℝ := if t.v = t.w ∧ t.u ≠ t.v then 1 else 0
def isoB (t : Code) : ℝ := if t.u = t.w ∧ t.u ≠ t.v then 1 else 0
def isoC (t : Code) : ℝ := if t.u = t.v ∧ t.u ≠ t.w then 1 else 0
def three (t : Code) : ℝ := if t.u ≠ t.v ∧ t.u ≠ t.w ∧ t.v ≠ t.w then 1 else 0

private theorem bits_nonneg (x : Word) : 0 ≤ bits x := Nat.cast_nonneg _

private theorem one_bit {x : Word} (hx : x ≠ []) : 1 ≤ bits x := by
  have : 1 ≤ x.length := List.length_pos.mpr hx
  unfold bits
  exact_mod_cast this

private theorem pair_bits {x y : Word} (h : x ≠ y) : 1 ≤ bits x + bits y := by
  by_cases hx : x = []
  · subst x
    linarith [one_bit (Ne.symm h), bits_nonneg []]
  · linarith [one_bit hx, bits_nonneg y]

private theorem triple_bits {x y z : Word} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 ≤ bits x + bits y + bits z := by
  by_cases hx : x = []
  · subst x
    linarith [one_bit (Ne.symm hxy), one_bit (Ne.symm hxz), bits_nonneg []]
  · linarith [one_bit hx, pair_bits hyz]

private theorem both_nonempty {x y : Word} (h : Compatible x y) (d : x ≠ y) :
    x ≠ [] ∧ y ≠ [] := by
  obtain ⟨h₁, h₂⟩ := h.resolve_left d
  constructor
  · rintro rfl
    exact h₁ (List.nil_prefix y)
  · rintro rfl
    exact h₂ (List.nil_prefix x)

/-- Two distinct prefix words with the same first bit each need another bit. -/
private theorem same_head {b : Bool} {x y : Word} (h : Compatible (b :: x) (b :: y))
    (d : b :: x ≠ b :: y) : 2 ≤ bits (b :: x) ∧ 2 ≤ bits (b :: y) := by
  obtain ⟨h₁, h₂⟩ := h.resolve_left d
  have nx : x ≠ [] := by
    rintro rfl
    exact h₁ ⟨y, rfl⟩
  have ny : y ≠ [] := by
    rintro rfl
    exact h₂ ⟨x, rfl⟩
  simp only [bits, List.length_cons, Nat.cast_add, Nat.cast_one]
  exact ⟨by linarith [show 1 ≤ (x.length : ℝ) from one_bit nx],
         by linarith [show 1 ≤ (y.length : ℝ) from one_bit ny]⟩

private theorem prefix_triple {x y z : Word} (h : PrefixFree ⟨x, y, z⟩)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    5 ≤ bits x + bits y + bits z := by
  obtain ⟨nx, ny⟩ := both_nonempty h.1 hxy
  have nz := (both_nonempty h.2.1 hxz).2
  cases x with
  | nil => contradiction
  | cons i x =>
  cases y with
  | nil => contradiction
  | cons j y =>
  cases z with
  | nil => contradiction
  | cons k z =>
  have shared : i = j ∨ i = k ∨ j = k := by cases i <;> cases j <;> cases k <;> simp
  rcases shared with rfl | rfl | rfl
  · obtain ⟨hx, hy⟩ := same_head h.1 hxy
    linarith [one_bit nz]
  · obtain ⟨hx, hz⟩ := same_head h.2.1 hxz
    linarith [one_bit ny]
  · obtain ⟨hy, hz⟩ := same_head h.2.2 hyz
    linarith [one_bit nx]

/-- Indicator of at least two blocks. -/
def multi (t : Code) : ℝ := isoA t + isoB t + isoC t + three t

def together (t : Code) : ℝ := if t.u = t.v ∧ t.u = t.w then 1 else 0
def apart (x y : Word) : ℝ := if x = y then 0 else 1

theorem separation_bound (x y : Word) : apart x y ≤ bits x + bits y := by
  unfold apart
  split
  · exact add_nonneg (bits_nonneg x) (bits_nonneg y)
  · exact pair_bits ‹_›

/-- Equation (4) and the two total length bounds on a single tape.
The subscript on each separation event names the omitted input. -/
structure CodeBounds (t : Code) : Prop where
  single : 1 - multi t = together t
  sepA : isoB t + isoC t + three t = apart t.v t.w
  sepB : isoA t + isoC t + three t = apart t.u t.w
  sepC : isoA t + isoB t + three t = apart t.u t.v
  total : multi t + three t ≤ bits t.u + bits t.v + bits t.w
  pre : PrefixFree t → 3 * multi t + 2 * three t ≤ bits t.u + bits t.v + bits t.w

theorem code_bounds (t : Code) : CodeBounds t := by
  rcases t with ⟨x, y, z⟩
  by_cases hxy : x = y
  · subst y
    by_cases hxz : x = z
    · subst z
      constructor <;> norm_num [multi, together, apart, isoA, isoB, isoC, three]
      · linarith [bits_nonneg x]
      · intro _
        linarith [bits_nonneg x]
    · constructor <;> norm_num [multi, together, apart, isoA, isoB, isoC, three, hxz]
      · linarith [bits_nonneg x, pair_bits hxz]
      · intro h
        obtain ⟨hx, hz⟩ := both_nonempty h.2.1 hxz
        linarith [one_bit hx, one_bit hz]
  by_cases hxz : x = z
  · subst z
    constructor <;> norm_num [multi, together, apart, isoA, isoB, isoC, three, hxy, Ne.symm hxy]
    · linarith [bits_nonneg x, pair_bits hxy]
    · intro h
      obtain ⟨hx, hy⟩ := both_nonempty h.1 hxy
      linarith [one_bit hx, one_bit hy]
  by_cases hyz : y = z
  · subst z
    constructor <;> norm_num [multi, together, apart, isoA, isoB, isoC, three, hxy]
    · linarith [bits_nonneg y, pair_bits hxy]
    · intro h
      obtain ⟨hx, hy⟩ := both_nonempty h.1 hxy
      linarith [one_bit hx, one_bit hy]
  constructor <;> norm_num [multi, together, apart, isoA, isoB, isoC, three, hxy, hxz, hyz]
  · exact triple_bits hxy hxz hyz
  · exact fun h => prefix_triple h hxy hxz hyz

/-! ## From tapes to expectations -/

/-- A mass function on the countable space of triples. -/
abbrev Weights := Code → ℝ

def Mean (μ : Weights) (f : Code → ℝ) (m : ℝ) : Prop :=
  HasSum (fun t => μ t * f t) m

namespace Mean

variable {μ ν : Weights} {f g : Code → ℝ} {x y : ℝ}

theorem add (h : Mean μ f x) (k : Mean μ g y) :
    Mean μ (fun t => f t + g t) (x + y) := by
  unfold Mean at *
  simpa only [mul_add] using h.add k

theorem sub (h : Mean μ f x) (k : Mean μ g y) :
    Mean μ (fun t => f t - g t) (x - y) := by
  unfold Mean at *
  simpa only [mul_sub] using h.sub k

theorem congr (h : Mean μ f x) (e : ∀ t, f t = g t) : Mean μ g x :=
  funext e ▸ h

theorem mix (h : Mean μ f x) (k : Mean ν f y) :
    Mean (fun t => μ t + ν t) f (x + y) := by
  unfold Mean at *
  simpa only [add_mul] using h.add k

theorem le (h : Mean μ f x) (k : Mean μ g y) (hn : ∀ t, 0 ≤ μ t)
    (hfg : ∀ t, μ t ≠ 0 → f t ≤ g t) : x ≤ y := by
  refine hasSum_le ?_ h k
  intro t
  by_cases ht : μ t = 0
  · simp [ht]
  exact mul_le_mul_of_nonneg_left (hfg t ht) (hn t)

theorem nonneg (h : Mean μ f x) (hn : ∀ t, 0 ≤ μ t) (hf : ∀ t, 0 ≤ f t) : 0 ≤ x :=
  hasSum_le (fun t => mul_nonneg (hn t) (hf t)) hasSum_zero h

theorem point (t : Code) (m : ℝ) (g : Code → ℝ) :
    Mean (fun s => if s = t then m else 0) g (m * g t) := by
  unfold Mean
  have e : (fun s => (if s = t then m else 0) * g s) =
      (fun s => if s = t then m * g t else 0) := by
    funext s
    by_cases h : s = t <;> simp [h]
  rw [e]
  exact hasSum_ite_eq t _

end Mean

/-- `m` is the total mass. Use 1 for probability laws and arbitrary nonnegative
masses when composing assignments. The last three entries are length integrals. -/
structure Records (μ : Weights) (P : Code → Prop) (m a b c r u v w : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ μ t
  allowed : ∀ t, μ t ≠ 0 → P t
  mass : Mean μ (fun _ => 1) m
  splitA : Mean μ isoA a
  splitB : Mean μ isoB b
  splitC : Mean μ isoC c
  discrete : Mean μ three r
  lenA : Mean μ (fun t => bits t.u) u
  lenB : Mean μ (fun t => bits t.v) v
  lenC : Mean μ (fun t => bits t.w) w

/-- The recorded law really has the one-block and pair separation probabilities
of (4), with both events defined directly by word equality. -/
theorem Records.events {μ : Weights} {P : Code → Prop} {u v w : ℝ} {p : Law}
    (h : Records μ P 1 p.a p.b p.c p.r u v w) :
    Mean μ together (1 - p.D) ∧ Mean μ (fun t => apart t.v t.w) p.xA ∧
    Mean μ (fun t => apart t.u t.w) p.xB ∧ Mean μ (fun t => apart t.u t.v) p.xC := by
  have hd := ((h.splitA.add h.splitB).add h.splitC).add h.discrete
  exact ⟨(h.mass.sub hd).congr (fun t => (code_bounds t).single),
    ((h.splitB.add h.splitC).add h.discrete).congr (fun t => (code_bounds t).sepA),
    ((h.splitA.add h.splitC).add h.discrete).congr (fun t => (code_bounds t).sepB),
    ((h.splitA.add h.splitB).add h.discrete).congr (fun t => (code_bounds t).sepC)⟩

/-- Indicator for a specified input receiving the empty word on a three-block tape. -/
def emptyAt (proj : Code → Word) (t : Code) : ℝ := if proj t = [] then three t else 0

/-- Constructions additionally certify how much three-block mass gets assigned
to each input's empty word. General competitors need no assignment constraint. -/
def Realizes (P : Code → Prop) (m a b c r u v w i j k : ℝ) : Prop :=
  ∃ μ, Records μ P m a b c r u v w ∧ Mean μ (emptyAt Code.u) i ∧
    Mean μ (emptyAt Code.v) j ∧ Mean μ (emptyAt Code.w) k

namespace Realizes

variable {P : Code → Prop} {m a b c r u v w : ℝ}

theorem single (t : Code) (hm : 0 ≤ m) (ht : P t) :
    Realizes P m (m * isoA t) (m * isoB t) (m * isoC t) (m * three t)
      (m * bits t.u) (m * bits t.v) (m * bits t.w)
      (m * emptyAt Code.u t) (m * emptyAt Code.v t) (m * emptyAt Code.w t) := by
  refine ⟨fun s => if s = t then m else 0, ⟨?_, ?_, ?_, Mean.point t m isoA, Mean.point t m isoB,
    Mean.point t m isoC, Mean.point t m three, Mean.point t m (fun s => bits s.u),
    Mean.point t m (fun s => bits s.v), Mean.point t m (fun s => bits s.w)⟩,
    Mean.point t m (emptyAt Code.u), Mean.point t m (emptyAt Code.v), Mean.point t m (emptyAt Code.w)⟩
  · intro s
    by_cases h : s = t <;> simp [h, hm]
  · intro s hs
    by_cases h : s = t
    · exact h.symm ▸ ht
    · simp [h] at hs
  · simpa only [mul_one] using Mean.point t m (fun _ => 1)

theorem add {i j l m' a' b' c' r' u' v' w' i' j' l' : ℝ}
    (h : Realizes P m a b c r u v w i j l) (k : Realizes P m' a' b' c' r' u' v' w' i' j' l') :
    Realizes P (m + m') (a + a') (b + b') (c + c') (r + r')
      (u + u') (v + v') (w + w') (i + i') (j + j') (l + l') := by
  obtain ⟨μ, ⟨hn, hp, hm, ha, hb, hc, hr, hu, hv, hw⟩, hi, hj, hl⟩ := h
  obtain ⟨ν, ⟨kn, kp, km, ka, kb, kc, kr, ku, kv, kw⟩, ki, kj, kl⟩ := k
  refine ⟨fun t => μ t + ν t, ⟨fun t => add_nonneg (hn t) (kn t), ?_, hm.mix km,
    ha.mix ka, hb.mix kb, hc.mix kc, hr.mix kr, hu.mix ku, hv.mix kv, hw.mix kw⟩,
    hi.mix ki, hj.mix kj, hl.mix kl⟩
  intro t ht
  by_cases h : μ t = 0
  · exact kp t (by simpa [h] using ht)
  · exact hp t h

end Realizes

def worst (u v w : ℝ) : ℝ := max u (max v w)

/-- Set of actual worst-input expected lengths for a fixed law. -/
def prices (P : Code → Prop) (p : Law) : Set ℝ :=
  {k | ∃ μ u v w, Records μ P 1 p.a p.b p.c p.r u v w ∧ worst u v w = k}

/-- Necessity holds for arbitrary support and arbitrary binary word lengths. -/
theorem lower {P : Code → Prop} {p : Law} {k : ℝ} (h : k ∈ prices P p) :
    p.Valid ∧ p.freePrice ≤ k ∧ ((∀ t, P t → PrefixFree t) → p.prefixPrice ≤ k) := by
  obtain ⟨μ, u, v, w, hμ, he⟩ := h
  obtain ⟨h0, hA, hB, hC⟩ := Records.events (p := p) hμ
  obtain ⟨hn, hp, -, ha, hb, hc, hr, hu, hv, hw⟩ := hμ
  have cap : u ≤ k ∧ v ≤ k ∧ w ≤ k := by
    rw [← he, worst, ← max_le_iff, ← max_le_iff]
  have hd := ((ha.add hb).add hc).add hr
  have ht := (hu.add hv).add hw
  refine ⟨⟨ha.nonneg hn ?_, hb.nonneg hn ?_, hc.nonneg hn ?_, hr.nonneg hn ?_,
    sub_nonneg.mp (h0.nonneg hn ?_)⟩, ?_, ?_⟩
  · intro t
    unfold isoA
    split <;> norm_num
  · intro t
    unfold isoB
    split <;> norm_num
  · intro t
    unfold isoC
    split <;> norm_num
  · intro t
    unfold three
    split <;> norm_num
  · intro t
    unfold together
    split <;> norm_num
  · rw [Law.budget]
    have hy : p.y ≤ u + v + w := (hd.add hr).le ht hn (fun t _ => (code_bounds t).total)
    have hxA := hA.le (hv.add hw) hn (fun t _ => separation_bound t.v t.w)
    have hxB := hB.le (hu.add hw) hn (fun t _ => separation_bound t.u t.w)
    have hxC := hC.le (hu.add hv) hn (fun t _ => separation_bound t.u t.v)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hpre
    have hl := ((((hd.add hd).add hd).add hr).add hr).le ht hn
      (fun t ht => by
        have h := (code_bounds t).pre (hpre t (hp t ht))
        unfold multi at h
        linarith only [h])
    unfold Law.prefixPrice Law.y Law.D
    linarith

/-! ## Free termination -/

/-- On a split isolating input A, the singleton gets the empty string on mass
`sA` instead of the pair. On three-block tapes the empty string goes to A on
mass `eA`. All six numbers are unconditional masses. -/
structure Plan where
  sA : ℝ
  sB : ℝ
  sC : ℝ
  eA : ℝ
  eB : ℝ
  eC : ℝ

namespace Plan

variable (q : Plan) (p : Law)

def Legal : Prop :=
  q.sA ∈ Set.Icc 0 p.a ∧ q.sB ∈ Set.Icc 0 p.b ∧ q.sC ∈ Set.Icc 0 p.c ∧
  0 ≤ q.eA ∧ 0 ≤ q.eB ∧ 0 ≤ q.eC ∧ q.eA + q.eB + q.eC = p.r

def costA := p.a - q.sA + q.sB + q.sC + p.r - q.eA
def costB := p.b - q.sB + q.sA + q.sC + p.r - q.eB
def costC := p.c - q.sC + q.sA + q.sB + p.r - q.eC

def Fits (L : ℝ) : Prop :=
  q.Legal p ∧ q.costA p ≤ L ∧ q.costB p ≤ L ∧ q.costC p ≤ L

/-- Switching who gets the empty string in a split adds one bit on that mass. -/
theorem total (h : q.Legal p) :
    q.costA p + q.costB p + q.costC p = p.y + q.sA + q.sB + q.sC := by
  unfold costA costB costC Law.y Law.D
  obtain ⟨-, -, -, -, -, -, hs⟩ := h
  linarith

/-- No assignment within the plan can switch less than the excess of a heavy
singleton. The construction below switches exactly this much. -/
theorem switch_bounds {L : ℝ} (h : q.Fits p L) :
    max (p.a - L) 0 ≤ q.sA ∧ max (p.b - L) 0 ≤ q.sB ∧ max (p.c - L) 0 ≤ q.sC := by
  obtain ⟨⟨⟨sa, -⟩, ⟨sb, -⟩, ⟨sc, -⟩, ea, eb, ec, hs⟩, ha, hb, hc⟩ := h
  unfold costA at ha
  unfold costB at hb
  unfold costC at hc
  exact ⟨max_le (by linarith) sa, max_le (by linarith) sb, max_le (by linarith) sc⟩

end Plan

def need (a r L : ℝ) := max (a + r - L) 0

/-- Expand the three maxima. The empty subset checks `0 ≤ r`, singletons give
the three lightness tests, and the larger subsets give the price constraints. -/
theorem requests_iff (p : Law) (L : ℝ) :
    need p.a p.r L + need p.b p.r L + need p.c p.r L ≤ p.r ↔
    0 ≤ p.r ∧ p.a ≤ L ∧ p.b ≤ L ∧ p.c ≤ L ∧ p.freePrice ≤ L := by
  rw [p.budget L]
  unfold Law.y Law.D Law.xA Law.xB Law.xC
  simp only [need, ← max_add_add_right, ← max_add_add_left, max_le_iff]
  constructor <;> intro h <;> repeat' first | constructor | linarith only [h]

/-- Keep every pair on the empty string. Give A the slack after meeting B and C. -/
def fill (p : Law) (L : ℝ) : Plan :=
  ⟨0, 0, 0, p.r - need p.b p.r L - need p.c p.r L, need p.b p.r L, need p.c p.r L⟩

/-- The same proof works for any distribution of slack among the requests. -/
theorem keep_pairs {p : Law} {L a b c : ℝ} (hp : p.Valid)
    (ha : need p.a p.r L ≤ a) (hb : need p.b p.r L ≤ b) (hc : need p.c p.r L ≤ c)
    (hs : a + b + c = p.r) : (Plan.mk 0 0 0 a b c).Fits p L := by
  obtain ⟨na, nb, nc, -⟩ := hp
  rw [need, max_le_iff] at ha hb hc
  refine ⟨⟨⟨le_rfl, na⟩, ⟨le_rfl, nb⟩, ⟨le_rfl, nc⟩, ha.2, hb.2, hc.2, hs⟩, ?_, ?_, ?_⟩
  all_goals simp only [Plan.costA, Plan.costB, Plan.costC]
  all_goals linarith

theorem fill_fits {p : Law} {L : ℝ} (hp : p.Valid) (hL : p.freePrice ≤ L)
    (ha : p.a ≤ L) (hb : p.b ≤ L) (hc : p.c ≤ L) : (fill p L).Fits p L := by
  have h := (requests_iff p L).mpr ⟨hp.2.2.2.1, ha, hb, hc, hL⟩
  exact keep_pairs hp (by linarith) le_rfl le_rfl (by linarith)

/-- A heavy singleton gets the entire three-block mass and just enough switches
on its own split. These formulas remain valid when the three-block mass vanishes. -/
def switchA (p : Law) (L : ℝ) : Plan := ⟨p.a - L, 0, 0, p.r, 0, 0⟩
def switchB (p : Law) (L : ℝ) : Plan := ⟨0, p.b - L, 0, 0, p.r, 0⟩
def switchC (p : Law) (L : ℝ) : Plan := ⟨0, 0, p.c - L, 0, 0, p.r⟩

theorem switchA_fits {p : Law} {L : ℝ} (hp : p.Valid) (hL : p.freePrice ≤ L)
    (ha : L < p.a) : (switchA p L).Fits p L := by
  obtain ⟨-, nb, nc, nr, -⟩ := hp
  obtain ⟨-, -, hxB, hxC⟩ := (p.budget L).mp hL
  unfold Law.xB at hxB
  unfold Law.xC at hxC
  simp only [switchA, Plan.Fits, Plan.Legal, Set.mem_Icc, Plan.costA, Plan.costB, Plan.costC]
  repeat' first | constructor | linarith

theorem switchB_fits {p : Law} {L : ℝ} (hp : p.Valid) (hL : p.freePrice ≤ L)
    (hb : L < p.b) : (switchB p L).Fits p L := by
  obtain ⟨na, -, nc, nr, -⟩ := hp
  obtain ⟨-, hxA, -, hxC⟩ := (p.budget L).mp hL
  unfold Law.xA at hxA
  unfold Law.xC at hxC
  simp only [switchB, Plan.Fits, Plan.Legal, Set.mem_Icc, Plan.costA, Plan.costB, Plan.costC]
  repeat' first | constructor | linarith

theorem switchC_fits {p : Law} {L : ℝ} (hp : p.Valid) (hL : p.freePrice ≤ L)
    (hc : L < p.c) : (switchC p L).Fits p L := by
  obtain ⟨na, nb, -, nr, -⟩ := hp
  obtain ⟨-, hxA, hxB, -⟩ := (p.budget L).mp hL
  unfold Law.xA at hxA
  unfold Law.xB at hxB
  simp only [switchC, Plan.Fits, Plan.Legal, Set.mem_Icc, Plan.costA, Plan.costB, Plan.costC]
  repeat' first | constructor | linarith

def allocate (p : Law) (L : ℝ) : Plan :=
  if L < p.a then switchA p L
  else if L < p.b then switchB p L
  else if L < p.c then switchC p L
  else fill p L

theorem allocate_fits {p : Law} {L : ℝ} (hp : p.Valid) (hL : p.freePrice ≤ L) :
    (allocate p L).Fits p L := by
  unfold allocate
  split
  · exact switchA_fits hp hL ‹_›
  split
  · exact switchB_fits hp hL ‹_›
  split
  · exact switchC_fits hp hL ‹_›
  exact fill_fits hp hL (le_of_not_gt ‹_›) (le_of_not_gt ‹_›) (le_of_not_gt ‹_›)

/-- Implement every legal plan, including zero-mass branches, with at most ten
triples. The pair uses the empty string in the first atom of each split. -/
theorem Plan.realizes {q : Plan} {p : Law} (hq : q.Legal p) (hp : p.Valid) :
    Realizes Free 1 p.a p.b p.c p.r (q.costA p) (q.costB p) (q.costC p) q.eA q.eB q.eC := by
  obtain ⟨⟨sa, ua⟩, ⟨sb, ub⟩, ⟨sc, uc⟩, ea, eb, ec, hs⟩ := hq
  have h0 := Realizes.single (P := Free) ⟨[], [], []⟩ (sub_nonneg.mpr hp.2.2.2.2) trivial
  have a₀ := Realizes.single (P := Free) ⟨[false], [], []⟩ (sub_nonneg.mpr ua) trivial
  have a₁ := Realizes.single (P := Free) ⟨[], [false], [false]⟩ sa trivial
  have b₀ := Realizes.single (P := Free) ⟨[], [false], []⟩ (sub_nonneg.mpr ub) trivial
  have b₁ := Realizes.single (P := Free) ⟨[false], [], [false]⟩ sb trivial
  have c₀ := Realizes.single (P := Free) ⟨[], [], [false]⟩ (sub_nonneg.mpr uc) trivial
  have c₁ := Realizes.single (P := Free) ⟨[false], [false], []⟩ sc trivial
  have ta := Realizes.single (P := Free) ⟨[], [false], [true]⟩ ea trivial
  have tb := Realizes.single (P := Free) ⟨[false], [], [true]⟩ eb trivial
  have tc := Realizes.single (P := Free) ⟨[false], [true], []⟩ ec trivial
  have splits := ((a₀.add a₁).add (b₀.add b₁)).add (c₀.add c₁)
  have mix := (h0.add splits).add ((ta.add tb).add tc)
  norm_num [isoA, isoB, isoC, three, bits, emptyAt, Law.D] at mix
  unfold Plan.costA Plan.costB Plan.costC
  convert mix using 1 <;> linarith only [hs]

/-- Prefix strings are checked as lists of bits. Each of the inputs is
assigned the one-bit word on a third of the three-block mass. -/
theorem rotate {p : Law} (hp : p.Valid) :
    Realizes PrefixFree 1 p.a p.b p.c p.r p.prefixPrice p.prefixPrice p.prefixPrice 0 0 0 := by
  obtain ⟨ha, hb, hc, hr, hd⟩ := hp
  have h0 := Realizes.single (P := PrefixFree) ⟨[], [], []⟩ (sub_nonneg.mpr hd)
    (by unfold PrefixFree Compatible; decide)
  have a := Realizes.single (P := PrefixFree) ⟨[false], [true], [true]⟩ ha
    (by unfold PrefixFree Compatible; decide)
  have b := Realizes.single (P := PrefixFree) ⟨[true], [false], [true]⟩ hb
    (by unfold PrefixFree Compatible; decide)
  have c := Realizes.single (P := PrefixFree) ⟨[true], [true], [false]⟩ hc
    (by unfold PrefixFree Compatible; decide)
  have third : 0 ≤ p.r / 3 := by linarith
  have ta := Realizes.single (P := PrefixFree) ⟨[false], [true, false], [true, true]⟩ third
    (by unfold PrefixFree Compatible; decide)
  have tb := Realizes.single (P := PrefixFree) ⟨[true, true], [false], [true, false]⟩ third
    (by unfold PrefixFree Compatible; decide)
  have tc := Realizes.single (P := PrefixFree) ⟨[true, false], [true, true], [false]⟩ third
    (by unfold PrefixFree Compatible; decide)
  have mix := (((h0.add a).add b).add c).add ((ta.add tb).add tc)
  norm_num [isoA, isoB, isoC, three, bits, emptyAt, Law.D] at mix
  unfold Law.prefixPrice Law.y Law.D
  convert mix using 1 <;> linarith only

/-! ## Exact prices and feasibility -/

/-- Any of the four branch certificates, instantiated at the threshold, is optimal. -/
theorem Plan.optimal {p : Law} {q : Plan} (hp : p.Valid) (h : q.Fits p p.freePrice) :
    worst (q.costA p) (q.costB p) (q.costC p) = p.freePrice := by
  obtain ⟨μ, hm, -⟩ := Plan.realizes h.1 hp
  have hk : worst (q.costA p) (q.costB p) (q.costC p) ∈ prices Free p :=
    ⟨μ, _, _, _, hm, rfl⟩
  exact le_antisymm (max_le h.2.1 (max_le h.2.2.1 h.2.2.2)) (lower hk).2.1

/-- Equation (9), free termination. -/
theorem free_minimum {p : Law} (hp : p.Valid) : IsLeast (prices Free p) p.freePrice := by
  have h := allocate_fits hp (le_refl p.freePrice)
  obtain ⟨μ, hm, -⟩ := Plan.realizes h.1 hp
  exact ⟨⟨μ, _, _, _, hm, Plan.optimal hp h⟩, fun _ hk => (lower hk).2.1⟩

/-- Equation (9), prefix codes. -/
theorem prefix_minimum {p : Law} (hp : p.Valid) :
    IsLeast (prices PrefixFree p) p.prefixPrice := by
  obtain ⟨μ, hm, -⟩ := rotate hp
  exact ⟨⟨μ, _, _, _, hm, by simp [worst]⟩, fun _ hk => (lower hk).2.2 (fun _ h => h)⟩

theorem free_feasible (p : Law) (L : ℝ) :
    (∃ k ∈ prices Free p, k ≤ L) ↔
      p.Valid ∧ p.y ≤ 3 * L ∧ p.xA ≤ 2 * L ∧ p.xB ≤ 2 * L ∧ p.xC ≤ 2 * L := by
  rw [← p.budget L]
  constructor
  · rintro ⟨k, hk, hL⟩
    exact ⟨(lower hk).1, (lower hk).2.1.trans hL⟩
  · rintro ⟨hp, hL⟩
    exact ⟨_, (free_minimum hp).1, hL⟩

theorem prefix_feasible (p : Law) (L : ℝ) :
    (∃ k ∈ prices PrefixFree p, k ≤ L) ↔ p.Valid ∧ 2 * p.y + p.D ≤ 3 * L := by
  have eq : 2 * p.y + p.D ≤ 3 * L ↔ p.prefixPrice ≤ L := by
    rw [Law.prefixPrice, div_le_iff (by norm_num : (0 : ℝ) < 3), mul_comm L 3]
  rw [eq]
  constructor
  · rintro ⟨k, hk, hL⟩
    exact ⟨(lower hk).1, ((lower hk).2.2 (fun _ h => h)).trans hL⟩
  · rintro ⟨hp, hL⟩
    exact ⟨_, (prefix_minimum hp).1, hL⟩

/-! ## A sharp check against uniform assignment -/

/-- Charge A twice. When A is empty, add the two separation bounds involving A.
Otherwise A pays at least one bit in addition to the total-length bound. -/
private theorem charge_A (t : Code) :
    isoA t + isoB t + isoC t + three t + three t + isoA t + three t ≤
      bits t.u + bits t.v + bits t.w + bits t.u + emptyAt Code.u t := by
  obtain ⟨hs, -, hxB, hxC, hy, -⟩ := code_bounds t
  by_cases h : t.u = []
  · rw [emptyAt, if_pos h]
    linarith [separation_bound t.u t.v, separation_bound t.u t.w]
  · have h0 : 0 ≤ together t := by unfold together; split <;> norm_num
    have hb : 0 ≤ isoB t := by unfold isoB; split <;> norm_num
    have hc : 0 ≤ isoC t := by unfold isoC; split <;> norm_num
    unfold multi at hs hy
    rw [emptyAt, if_neg h]
    linarith [one_bit h]

/-- A necessary lower bound on the empty-word mass given to A, even for
nonminimal codes and arbitrary choices on the two-block tapes. -/
theorem empty_bound {μ : Weights} {p : Law} {u v w e : ℝ}
    (h : Records μ Free 1 p.a p.b p.c p.r u v w) (he : Mean μ (emptyAt Code.u) e) :
    p.y + p.a + p.r ≤ 4 * worst u v w + e := by
  have hd := ((h.splitA.add h.splitB).add h.splitC).add h.discrete
  have lhs := ((hd.add h.discrete).add h.splitA).add h.discrete
  have rhs := (((h.lenA.add h.lenB).add h.lenC).add h.lenA).add he
  have hl := lhs.le rhs h.nonneg (fun t _ => charge_A t)
  have cap : u ≤ worst u v w ∧ v ≤ worst u v w ∧ w ≤ worst u v w := by
    rw [← max_le_iff, ← max_le_iff]
    exact le_rfl
  unfold Law.y Law.D
  linarith

/-- Restrict only the assignment on three-block tapes. -/
def uniformPrices (p : Law) : Set ℝ :=
  {k | ∃ u v w, Realizes Free 1 p.a p.b p.c p.r u v w (p.r / 3) (p.r / 3) (p.r / 3) ∧
    worst u v w = k}

/-- Even when no singleton is heavy, requiring equal shares raises the optimum.
The restricted upper bound already allows the best switch on the A split. -/
theorem uniform_gap {t : ℝ} (ht : 0 < t) (hd : 2 * t ≤ 1) :
    let p : Law := ⟨t, 0, 0, t⟩
    IsLeast (prices Free p) t ∧ IsLeast (uniformPrices p) (7 * t / 6) ∧ t < 7 * t / 6 := by
  intro p
  have hp : p.Valid := by
    simp only [p, Law.Valid, Law.D]
    exact ⟨ht.le, le_rfl, le_rfl, ht.le, by linarith⟩
  have hprice : p.freePrice = t := by
    simp only [p, Law.freePrice, Law.y, Law.D, Law.xA, Law.xB, Law.xC]
    apply le_antisymm
    · rw [max_le_iff, div_le_iff (by norm_num : (0 : ℝ) < 2), max_le_iff, max_le_iff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · exact le_max_of_le_left (by linarith)
  refine ⟨hprice ▸ free_minimum hp, ⟨?_, ?_⟩, by linarith⟩
  · let q : Plan := ⟨t / 2, 0, 0, t / 3, t / 3, t / 3⟩
    have hq : q.Legal p := by
      simp only [p, q, Plan.Legal, Set.mem_Icc]
      repeat' first | constructor | linarith
    refine ⟨_, _, _, Plan.realizes hq hp, ?_⟩
    have hu : q.costA p = 7 * t / 6 := by simp only [q, p, Plan.costA]; linarith
    have hv : q.costB p = 7 * t / 6 := by simp only [q, p, Plan.costB]; linarith
    have hw : q.costC p = 7 * t / 6 := by simp only [q, p, Plan.costC]; linarith
    simp only [worst, hu, hv, hw, max_self]
  · rintro _ ⟨u, v, w, ⟨μ, hm, he, -⟩, rfl⟩
    have hb := empty_bound (p := p) hm he
    simp only [p, Law.y, Law.D] at hb
    linarith

/- Dependency audit for the main results and construction steps. -/
#print axioms Law.coordinates
#print axioms Law.budget
#print axioms separation_bound
#print axioms code_bounds
#print axioms Records.events
#print axioms lower
#print axioms Plan.total
#print axioms Plan.switch_bounds
#print axioms requests_iff
#print axioms keep_pairs
#print axioms fill_fits
#print axioms switchA_fits
#print axioms switchB_fits
#print axioms switchC_fits
#print axioms allocate_fits
#print axioms Plan.realizes
#print axioms Plan.optimal
#print axioms rotate
#print axioms free_minimum
#print axioms prefix_minimum
#print axioms free_feasible
#print axioms prefix_feasible
#print axioms empty_bound
#print axioms uniform_gap

end LatePrice

end
