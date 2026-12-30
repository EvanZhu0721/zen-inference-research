import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Sign pooling in a fixed dyadic experiment

Fix the main tree and all pilot decisions. The only randomness below is the
choice of the first half at each fork and fresh private coins. A trial retains
all its outcomes, including rejections and signs emitted at earlier levels.
-/

noncomputable section
open scoped Classical
namespace DemPool

/-- A finite probability tree. A branch probability can depend on the path so far. -/
inductive Trial (α : Type) where
  | pure (a : α)
  | mix (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) (yes no : Trial α)

namespace Trial
variable {α β : Type}

def mean (f : α → ℝ) : Trial α → ℝ
  | .pure a => f a
  | .mix p _ y n => p * mean f y + (1 - p) * mean f n

def bind (k : α → Trial β) : Trial α → Trial β
  | .pure a => k a
  | .mix p h y n => .mix p h (bind k y) (bind k n)

theorem mean_bind (e : Trial α) (k : α → Trial β) (f : β → ℝ) :
    (e.bind k).mean f = e.mean (fun a => (k a).mean f) := by
  induction e <;> simp [bind, mean, *]

theorem mean_const (e : Trial α) (c : ℝ) : e.mean (fun _ => c) = c := by
  induction e with
  | pure => rfl
  | mix _ _ _ _ ih jh => rw [mean, ih, jh]; ring

theorem mean_nonneg (e : Trial α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ e.mean f := by
  induction e with
  | pure a => exact hf a
  | mix _ h _ _ ih jh =>
    exact add_nonneg (mul_nonneg h.1 ih) (mul_nonneg (sub_nonneg.mpr h.2) jh)

theorem mean_add (e : Trial α) (f g : α → ℝ) :
    e.mean (fun a => f a + g a) = e.mean f + e.mean g := by
  induction e with
  | pure => rfl
  | mix _ _ _ _ ih jh => simp only [mean, ih, jh]; ring

theorem mean_scale (e : Trial α) (f : α → ℝ) (c : ℝ) :
    e.mean (fun a => f a * c) = e.mean f * c := by
  induction e with
  | pure => rfl
  | mix _ _ _ _ ih jh => simp only [mean, ih, jh]; ring

def swap (l r : Trial α) : Trial α := .mix (1 / 2) (by norm_num) l r

theorem mean_swap (l r : Trial α) (f : α → ℝ) :
    (swap l r).mean f = (l.mean f + r.mean f) / 2 := by
  rw [swap, mean]; ring

end Trial

inductive Sign | plus | minus
  deriving DecidableEq

open Sign

abbrev Mass := Sign → ℝ
def Valid (u : Mass) : Prop := ∀ s, 0 ≤ u s
def net (u : Mass) : ℝ := u plus - u minus
def total (u : Mass) : ℝ := u plus + u minus
def parts (x : ℝ) : Mass
  | plus => max x 0
  | minus => max (-x) 0

theorem parts_valid (x : ℝ) : Valid (parts x) := by
  intro s; cases s <;> exact le_max_right _ _

@[simp] theorem parts_net (x : ℝ) : net (parts x) = x := by
  rcases le_total 0 x with h | h
  · simp [net, parts, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
  · simp [net, parts, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

@[simp] theorem parts_total (x : ℝ) : total (parts x) = |x| := by
  rcases le_total 0 x with h | h
  · simp [total, parts, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  · simp [total, parts, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]

/-- Rule (M). Real division returns zero for a zero denominator. -/
def keep (u : Mass) (s : Sign) : ℝ := parts (net u) s / u s

theorem part_le {u : Mass} (hu : Valid u) (s : Sign) : parts (net u) s ≤ u s := by
  have hp := hu plus
  have hn := hu minus
  cases s <;> simp only [net, parts, max_le_iff] <;> constructor <;> linarith

theorem keep_prob {u : Mass} (hu : Valid u) (s : Sign) :
    0 ≤ keep u s ∧ keep u s ≤ 1 := by
  refine ⟨div_nonneg (parts_valid _ _) (hu s), ?_⟩
  rcases (hu s).eq_or_lt with h | h
  · simp [keep, ← h]
  · exact (div_le_one h).mpr (part_le hu s)

theorem keep_mass {u : Mass} (hu : Valid u) (s : Sign) :
    u s * keep u s = parts (net u) s := by
  rcases (hu s).eq_or_lt with h | h
  · have hz := le_antisymm ((part_le hu s).trans h.ge) (parts_valid _ _)
    rw [← h, zero_mul, hz]
  · exact mul_div_cancel₀ _ h.ne'


inductive Status
  | live (s : Sign)
  | sent (s : Sign)
  | dead
  deriving DecidableEq

structure Path where
  x : ℝ
  tag : Status

abbrev Run := Trial Path

/-- Every event is measured on the original tree, including its stopped paths. -/
def mark (E : Set ℝ) (t : Status) (a : Path) : ℝ :=
  if a.x ∈ E ∧ a.tag = t then 1 else 0

def live (e : Run) (E : Set ℝ) : Mass := fun s => e.mean (mark E (.live s))
def sent (e : Run) (E : Set ℝ) : Mass := fun s => e.mean (mark E (.sent s))
def first (e : Run) (f : ℝ → ℝ) : ℝ := e.mean (fun a => f a.x)

theorem live_valid (e : Run) (E : Set ℝ) : Valid (live e E) := by
  intro s
  apply Trial.mean_nonneg
  intro a
  unfold mark; split <;> norm_num

theorem live_union (e : Run) {E F : Set ℝ} (h : Disjoint E F) :
    live e (E ∪ F) = live e E + live e F := by
  funext s
  change e.mean _ = e.mean _ + e.mean _
  rw [← Trial.mean_add]
  congr 1
  funext a
  by_cases he : a.x ∈ E
  · simp [mark, he, Set.disjoint_left.mp h he]
  · simp [mark, he]

@[simp] theorem live_empty (e : Run) : live e ∅ = 0 := by
  funext s
  change e.mean _ = (0 : ℝ)
  rw [← Trial.mean_const e 0]
  congr 1
  funext a
  simp [mark]

/-- Only a live path whose actual first draw lies in E tosses the retention coin. -/
def toss (E : Set ℝ) (u : Mass) (hu : Valid u) (a : Path) : Run :=
  match a.tag with
  | .live s =>
    if a.x ∈ E then
      .mix (keep u s) (keep_prob hu s) (.pure a) (.pure ⟨a.x, .dead⟩)
    else .pure a
  | _ => .pure a

def thin (e : Run) (E : Set ℝ) (u : Mass) (hu : Valid u) : Run :=
  e.bind (toss E u hu)

theorem thin_event (e : Run) (E : Set ℝ) (u : Mass) (hu : Valid u) (s : Sign) :
    live (thin e E u hu) E s = live e E s * keep u s := by
  unfold live thin
  rw [Trial.mean_bind, ← Trial.mean_scale]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  cases t with
  | live r =>
    by_cases h : x ∈ E
    · by_cases hr : r = s <;> simp [toss, h, Trial.mean, mark, hr]
    · simp [toss, h, Trial.mean, mark]
  | _ => simp [toss, Trial.mean, mark]

/-- The equality of supplies is an obligation discharged at each call site. -/
theorem rule_M (e : Run) (E : Set ℝ) (u : Mass) (hu : Valid u)
    (supply : live e E = u) :
    live (thin e E u hu) E = parts (net u) := by
  funext s
  rw [thin_event, supply, keep_mass hu]

theorem rule_M_totals (e : Run) (E : Set ℝ) :
    let u := live e E
    let v := live (thin e E u (live_valid e E)) E
    net v = net u ∧ total v = |net u| := by
  dsimp only
  rw [rule_M _ _ _ _ rfl, parts_net, parts_total]
  exact ⟨rfl, rfl⟩

theorem thin_disjoint (e : Run) {E F : Set ℝ} (u : Mass) (hu : Valid u)
    (h : Disjoint F E) : live (thin e E u hu) F = live e F := by
  funext s
  unfold live thin
  rw [Trial.mean_bind]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E
  · have hf := Set.disjoint_left.mp h.symm he
    cases t <;> simp [toss, he, Trial.mean, mark, hf]
  · cases t <;> simp [toss, he, Trial.mean]

@[simp] theorem thin_sent (e : Run) (E : Set ℝ) (u : Mass) (hu : Valid u) (F : Set ℝ) :
    sent (thin e E u hu) F = sent e F := by
  funext s
  unfold sent thin
  rw [Trial.mean_bind]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E <;> cases t <;> simp [toss, he, Trial.mean, mark]

@[simp] theorem thin_first (e : Run) (E : Set ℝ) (u : Mass) (hu : Valid u) (f : ℝ → ℝ) :
    first (thin e E u hu) f = first e f := by
  unfold first thin
  rw [Trial.mean_bind]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E <;> cases t <;> simp [toss, he, Trial.mean]
  ring

/-- Commit all remaining signs in E, leaving old emissions and the tail alone. -/
def commit (E : Set ℝ) (a : Path) : Run :=
  match a.tag with
  | .live s => if a.x ∈ E then .pure ⟨a.x, .sent s⟩ else .pure a
  | _ => .pure a

def close (e : Run) (E : Set ℝ) : Run := e.bind (commit E)

theorem close_live (e : Run) (E : Set ℝ) : live (close e E) E = 0 := by
  funext s
  change (e.bind _).mean _ = (0 : ℝ)
  rw [Trial.mean_bind, ← Trial.mean_const e 0]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E <;> cases t <;> simp [commit, he, Trial.mean, mark]

theorem close_disjoint (e : Run) {E F : Set ℝ} (h : Disjoint F E) :
    live (close e E) F = live e F := by
  funext s
  unfold live close
  rw [Trial.mean_bind]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E
  · have hf := Set.disjoint_left.mp h.symm he
    cases t <;> simp [commit, he, Trial.mean, mark, hf]
  · cases t <;> simp [commit, he, Trial.mean]

theorem close_sent (e : Run) (E F : Set ℝ) :
    sent (close e E) F = sent e F + live e (E ∩ F) := by
  funext s
  change (e.bind _).mean _ = e.mean _ + e.mean _
  rw [Trial.mean_bind, ← Trial.mean_add]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E <;> cases t <;> simp [commit, he, Trial.mean, mark]

@[simp] theorem close_first (e : Run) (E : Set ℝ) (f : ℝ → ℝ) :
    first (close e E) f = first e f := by
  unfold first close
  rw [Trial.mean_bind]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  by_cases he : x ∈ E <;> cases t <;> simp [commit, he, Trial.mean]


/-! ## The empirical quantities available to a reader -/

inductive Tree : ℕ → Type where
  | leaf (x : ℝ) (hx : |x| ≤ 1) : Tree 0
  | fork {n : ℕ} (l r : Tree n) : Tree (n+1)

variable {n : ℕ}

namespace Tree

def leaves : {h : ℕ} → Tree h → List ℝ
  | _, .leaf x _ => [x]
  | _, .fork l r => l.leaves ++ r.leaves

def avg (f : ℝ → ℝ) : {h : ℕ} → Tree h → ℝ
  | _, .leaf x _ => f x
  | _, .fork l r => (avg f l + avg f r) / 2

theorem count (t : Tree n) : t.leaves.length = 2^n := by
  induction t with
  | leaf => simp [leaves]
  | fork _ _ ih jh => simp [leaves, ih, jh, pow_succ, Nat.mul_two]

/-- In particular, repetitions are counted with their multiplicities. -/
theorem avg_sum (t : Tree n) (f : ℝ → ℝ) :
    t.avg f = (t.leaves.map f).sum / (2:ℝ)^n := by
  induction t with
  | leaf => simp [avg, leaves]
  | fork _ _ ih jh =>
    simp only [avg, leaves, List.map_append, List.sum_append, ih, jh, pow_succ,
      div_mul_eq_div_div, add_div]

theorem avg_add (t : Tree n) (f g : ℝ → ℝ) :
    t.avg (fun x => f x + g x) = t.avg f + t.avg g := by
  induction t with
  | leaf => rfl
  | fork _ _ ih jh => simp only [avg, ih, jh]; ring

theorem avg_nonneg (t : Tree n) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ t.avg f := by
  induction t with
  | leaf x => exact hf x
  | fork _ _ ih jh => exact div_nonneg (add_nonneg ih jh) (by norm_num)

@[simp] theorem avg_zero (t : Tree n) : t.avg (fun _ => 0) = 0 := by
  induction t <;> simp [avg, *]

end Tree

def low (c : ℝ) : Set ℝ := {x | |x| ≤ c}
def tail (b : ℝ) : Set ℝ := {x | b < |x|}
def band (c d : ℝ) : Set ℝ := {x | c < |x| ∧ |x| ≤ d}

@[simp] theorem band_self (b : ℝ) : band b b = ∅ := by
  ext x
  simp [band]

theorem band_sub {c d b : ℝ} (h : b ≤ c) : band c d ⊆ tail b :=
  fun _ hx => lt_of_le_of_lt h hx.1

theorem tail_sub {c b : ℝ} (h : b ≤ c) : tail c ⊆ tail b :=
  fun _ hx => lt_of_le_of_lt h hx

theorem apart_low {E : Set ℝ} {c : ℝ} (h : E ⊆ tail c) : Disjoint E (low c) :=
  Set.disjoint_left.mpr fun x he => not_le.mpr (show c < |x| from h he)

theorem apart_band {E : Set ℝ} {c d : ℝ} (h : E ⊆ tail d) : Disjoint E (band c d) :=
  Set.disjoint_left.mpr fun x he hb => not_le.mpr (show d < |x| from h he) hb.2

theorem low_band {c b : ℝ} (h : c ≤ b) : low b = low c ∪ band c b := by
  ext x
  change |x| ≤ b ↔ |x| ≤ c ∨ (c < |x| ∧ |x| ≤ b)
  exact ⟨fun hx => (le_or_lt |x| c).imp_right fun hc => ⟨hc, hx⟩,
    fun hx => hx.elim (fun hc => hc.trans h) And.right⟩

theorem band_split {c d b : ℝ} (h : c ≤ d) (k : d ≤ b) :
    band c b = band c d ∪ band d b := by
  ext x
  change c < |x| ∧ |x| ≤ b ↔ (c < |x| ∧ |x| ≤ d) ∨ (d < |x| ∧ |x| ≤ b)
  exact ⟨fun hx => (le_or_lt |x| d).imp (And.intro hx.1) (fun hd => ⟨hd, hx.2⟩),
    fun hx => hx.elim (fun p => ⟨p.1, p.2.trans k⟩)
      (fun p => ⟨lt_of_le_of_lt h p.1, p.2⟩)⟩

theorem live_split (e : Run) {c d b : ℝ} (h : c ≤ d) (k : d ≤ b) :
    live e (band c b) = live e (band c d) + live e (band d b) := by
  rw [band_split h k, live_union e (apart_band (band_sub le_rfl)).symm]

def z (t : Tree n) (E : Set ℝ) : ℝ := t.avg (fun x => if x ∈ E then x else 0)

/-- Supply from initial sign tests, before any cancellation in E. -/
def raw (t : Tree n) (E : Set ℝ) : Mass := fun s =>
  t.avg (fun x => if x ∈ E then parts x s else 0)

@[simp] theorem z_empty (t : Tree n) : z t ∅ = 0 := by simp [z]

@[simp] theorem parts_zero : parts 0 = 0 := by
  funext s; cases s <;> simp [parts]

theorem z_union (t : Tree n) {E F : Set ℝ} (h : Disjoint E F) :
    z t (E ∪ F) = z t E + z t F := by
  unfold z
  rw [← Tree.avg_add]
  congr 1
  funext x
  by_cases he : x ∈ E
  · simp [he, Set.disjoint_left.mp h he]
  · simp [he]

theorem z_split (t : Tree n) {c d b : ℝ} (h : c ≤ d) (k : d ≤ b) :
    z t (band c b) = z t (band c d) + z t (band d b) := by
  rw [band_split h k, z_union t (apart_band (band_sub le_rfl)).symm]

theorem raw_valid (t : Tree n) (E : Set ℝ) : Valid (raw t E) := by
  intro s
  apply Tree.avg_nonneg
  intro x
  split
  · exact parts_valid x s
  · exact le_rfl

theorem raw_net (t : Tree n) (E : Set ℝ) : net (raw t E) = z t E := by
  induction t with
  | leaf x =>
    by_cases h : x ∈ E
    · simpa [raw, z, Tree.avg, h, net] using parts_net x
    · simp [net, raw, z, Tree.avg, h]
  | fork l r ih jh =>
    change (raw l E plus + raw r E plus) / 2 - (raw l E minus + raw r E minus) / 2 =
      (z l E + z r E) / 2
    rw [← ih, ← jh]
    unfold net
    ring


/-! ## The invariant at one level, including paths that never arrived -/

/-- c and d are the last coarse and fine endpoints. b is the current radius.
The tail assertion tests *every* subset, so a future band can be extracted. -/
structure Table (t : Tree n) (e : Run) (c d b : ℝ) : Prop where
  c0 : 0 ≤ c
  cd : c ≤ d
  db : d ≤ b
  uniform : ∀ f, first e f = t.avg f
  old : ∀ E, E ⊆ tail c → sent e E = 0
  cleared : live e (low c) = 0
  row₁ : live e (band c d) = parts (z t (band c d))
  row₂ : live e (band d b) = parts (z t (band d b))
  untouched : ∀ E, E ⊆ tail b → live e E = raw t E

/-- The magnitude coin is the finite law of the test U < |x|. -/
def start (x : ℝ) (hx : |x| ≤ 1) : Run :=
  .mix |x| ⟨abs_nonneg _, hx⟩
    (.pure ⟨x, .live (if 0 ≤ x then plus else minus)⟩)
    (.pure ⟨x, .dead⟩)

theorem start_live (x : ℝ) (hx : |x| ≤ 1) (E : Set ℝ) :
    live (start x hx) E = parts (z (.leaf x hx) E) := by
  funext s
  by_cases he : x ∈ E
  · rcases le_or_gt 0 x with h | h
    · cases s <;> simp [live, start, Trial.mean, mark, z, Tree.avg, he, h,
        parts, abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · cases s <;> simp [live, start, Trial.mean, mark, z, Tree.avg, he, not_le.mpr h,
        parts, abs_of_neg h, max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le)]
  · simp [live, start, Trial.mean, mark, z, Tree.avg, he]

theorem start_table (x : ℝ) (hx : |x| ≤ 1) {b : ℝ} (hb : 0 ≤ b) :
    Table (.leaf x hx) (start x hx) 0 0 b where
  c0 := le_rfl
  cd := le_rfl
  db := hb
  uniform f := by simp only [first, start, Trial.mean, Tree.avg]; ring
  old E _ := by funext s; simp [sent, start, Trial.mean, mark]
  cleared := by
    rw [start_live]
    by_cases h : |x| ≤ 0
    · have hx0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      subst x; simp [z, Tree.avg]
    · have hx0 : x ≠ 0 := fun he => h (by simp [he])
      simp [z, Tree.avg, low, hx0]
  row₁ := start_live _ _ _
  row₂ := start_live _ _ _
  untouched E _ := by
    rw [start_live]
    funext s
    by_cases h : x ∈ E <;> simp [z, raw, Tree.avg, h]

/-- The two compressed child supplies. Both halves have weight 1/2
even when the probabilities of surviving their earlier tests differ. -/
def halves (l r : Tree n) (E : Set ℝ) : Mass := fun s =>
  (parts (z l E) s + parts (z r E) s) / 2

theorem halves_valid (l r : Tree n) (E : Set ℝ) : Valid (halves l r E) := by
  intro s; exact div_nonneg (add_nonneg (parts_valid _ _) (parts_valid _ _)) (by norm_num)

theorem halves_net (l r : Tree n) (E : Set ℝ) :
    net (halves l r E) = z (.fork l r) E := by
  calc
    _ = (net (parts (z l E)) + net (parts (z r E))) / 2 := by unfold net halves; ring
    _ = _ := by rw [parts_net, parts_net]; rfl

theorem net_add (u v : Mass) : net (u + v) = net u + net v := by
  simp only [net, Pi.add_apply]; ring

theorem Valid.add {u v : Mass} (hu : Valid u) (hv : Valid v) :
    Valid (u + v) := fun s => add_nonneg (hu s) (hv s)

theorem swap_live (a b : Run) (E : Set ℝ) (s : Sign) :
    live (Trial.swap a b) E s = (live a E s + live b E s) / 2 :=
  Trial.mean_swap _ _ _

theorem swap_sent (a b : Run) (E : Set ℝ) (s : Sign) :
    sent (Trial.swap a b) E s = (sent a E s + sent b E s) / 2 :=
  Trial.mean_swap _ _ _

theorem swap_row {l r : Tree n} {a b : Run} {E : Set ℝ}
    (ha : live a E = parts (z l E)) (hb : live b E = parts (z r E)) :
    live (Trial.swap a b) E = halves l r E := by
  funext s; rw [swap_live, ha, hb]; rfl

/-- Each new-band leaf enters with its own sign and weight 1 / 2^(n+1). -/
def expanded (l r : Tree n) (d b B : ℝ) : Mass :=
  halves l r (band d b) + raw (.fork l r) (band b B)

theorem expanded_valid (l r : Tree n) (d b B : ℝ) : Valid (expanded l r d b B) :=
  (halves_valid _ _ _).add (raw_valid _ _)

theorem expanded_net (l r : Tree n) {d b B : ℝ} (h : d ≤ b) (k : b ≤ B) :
    net (expanded l r d b B) = z (.fork l r) (band d B) := by
  rw [expanded, net_add, halves_net, raw_net, z_split _ h k]

section Double
variable {l r : Tree n} {a a' : Run} {c d b B : ℝ}

theorem swap_tail (L : Table l a c d b) (R : Table r a' c d b)
    {E : Set ℝ} (he : E ⊆ tail b) :
    live (Trial.swap a a') E = raw (.fork l r) E := by
  funext s; rw [swap_live, L.untouched E he, R.untouched E he]; rfl

theorem swap_expanded (L : Table l a c d b) (R : Table r a' c d b) (h : b ≤ B) :
    live (Trial.swap a a') (band d B) = expanded l r d b B := by
  rw [live_split _ L.db h, swap_row L.row₂ R.row₂, swap_tail L R (band_sub le_rfl)]
  rfl

/-- Act on the actual first child's path using the two observed halves. -/
def compressRows (l r : Tree n) (e : Run) (c d b B : ℝ) : Run :=
  let e₁ := thin e (band c d) (halves l r (band c d)) (halves_valid _ _ _)
  thin e₁ (band d B) (expanded l r d b B) (expanded_valid _ _ _ _ _)

/-- No path is redrawn. The first child is chosen before either thinning. -/
def double (l r : Tree n) (a a' : Run) (c d b B : ℝ) : Run :=
  compressRows l r (Trial.swap a a') c d b B

theorem double_table (L : Table l a c d b) (R : Table r a' c d b) (h : b ≤ B) :
    Table (.fork l r) (double l r a a' c d b B) c d B where
  c0 := L.c0
  cd := L.cd
  db := L.db.trans h
  uniform f := by
    simp only [double, compressRows, thin_first]
    change (Trial.swap a a').mean _ = (l.avg f + r.avg f) / 2
    rw [Trial.mean_swap, ← L.uniform, ← R.uniform]; rfl
  old E he := by
    simp only [double, compressRows, thin_sent]
    funext s; rw [swap_sent, L.old E he, R.old E he]; simp
  cleared := by
    unfold double compressRows
    rw [thin_disjoint _ _ _ (apart_low (band_sub L.cd)).symm,
      thin_disjoint _ _ _ (apart_low (band_sub le_rfl)).symm]
    funext s; rw [swap_live, L.cleared, R.cleared]; simp
  row₁ := by
    unfold double compressRows
    rw [thin_disjoint _ _ _ (apart_band (band_sub le_rfl)).symm,
      rule_M _ _ _ _ (swap_row L.row₁ R.row₁), halves_net]
  row₂ := by
    unfold double compressRows
    have hs := swap_expanded L R h
    rw [rule_M, expanded_net _ _ L.db h]
    rw [thin_disjoint _ _ _ (apart_band (band_sub le_rfl)), hs]
  untouched E he := by
    unfold double compressRows
    rw [thin_disjoint _ _ _ (apart_band he),
      thin_disjoint _ _ _ (apart_band (he.trans (tail_sub (L.db.trans h)))),
      swap_tail L R (he.trans (tail_sub h))]

end Double


/-! ## A second application of (M) after a fine pass -/

def combined (t : Tree n) (c d b : ℝ) : Mass :=
  parts (z t (band c d)) + parts (z t (band d b))

theorem combined_valid (t : Tree n) (c d b : ℝ) : Valid (combined t c d b) :=
  (parts_valid _).add (parts_valid _)

def merge (t : Tree n) (e : Run) (c d b : ℝ) : Run :=
  thin e (band c b) (combined t c d b) (combined_valid _ _ _ _)

section Pass
variable {t : Tree n} {e : Run} {c d b : ℝ}

theorem combined_supply (T : Table t e c d b) :
    live e (band c b) = combined t c d b := by
  rw [live_split _ T.cd T.db, T.row₁, T.row₂]; rfl

theorem merge_table (T : Table t e c d b) : Table t (merge t e c d b) c b b where
  c0 := T.c0
  cd := T.cd.trans T.db
  db := le_rfl
  uniform f := by rw [merge, thin_first, T.uniform]
  old E he := by rw [merge, thin_sent, T.old E he]
  cleared := by
    rw [merge, thin_disjoint _ _ _ (apart_low (band_sub le_rfl)).symm, T.cleared]
  row₁ := by
    rw [merge, rule_M _ _ _ _ (combined_supply T), combined, net_add,
      parts_net, parts_net, z_split _ T.cd T.db]
  row₂ := by simp
  untouched E he := by
    rw [merge, thin_disjoint _ _ _ (apart_band he), T.untouched E he]

theorem close_table (T : Table t e c b b) : Table t (close e (band c b)) b b b where
  c0 := T.c0.trans T.cd
  cd := le_rfl
  db := le_rfl
  uniform f := by rw [close_first, T.uniform]
  old E he := by
    have hd : Disjoint E (band c b) := apart_band he
    rw [close_sent, T.old E (he.trans (tail_sub T.cd)),
      Set.disjoint_iff_inter_eq_empty.mp hd.symm, live_empty, add_zero]
  cleared := by
    rw [low_band T.cd, live_union _ (apart_low (band_sub le_rfl)).symm,
      close_disjoint _ (apart_low (band_sub le_rfl)).symm, T.cleared, close_live, add_zero]
  row₁ := by simp
  row₂ := by simp
  untouched E he := by rw [close_disjoint _ (apart_band he), T.untouched E he]

/-- Absolute probability of emission in this interval, not a conditional rate. -/
theorem closure_mass (T : Table t e c d b) :
    sent (close (merge t e c d b) (band c b)) (band c b) = parts (z t (band c b)) := by
  rw [close_sent, Set.inter_self, (merge_table T).old _ (band_sub le_rfl),
    (merge_table T).row₁, zero_add]

theorem closure_increment (T : Table t e c d b) :
    sent (close (merge t e c d b) (band c b)) Set.univ =
      sent e Set.univ + parts (z t (band c b)) := by
  rw [close_sent, Set.inter_univ, (merge_table T).row₁, merge, thin_sent]

/-- A full decomposition of live mass, including the untouched tail. -/
theorem table_live (T : Table t e c d b) :
    live e Set.univ = combined t c d b + raw t (tail b) := by
  have hall : Set.univ = low b ∪ tail b := by
    ext x; simp only [Set.mem_univ, Set.mem_union, true_iff]; exact le_or_lt |x| b
  rw [hall, live_union _ (apart_low (Set.Subset.refl _)).symm,
    T.untouched _ (Set.Subset.refl _), low_band (T.cd.trans T.db),
    live_union _ (apart_low (band_sub le_rfl)).symm, T.cleared, zero_add, combined_supply T]

end Pass

/-! ## Arbitrary finite schedules
A single decision per horizon is shared by the two subtrees. It is fixed
before any main swap or coin, as when pilots and the word are held fixed. -/

inductive Decision | miss | fine | coarse
open Decision

def nextC (c b : ℝ) : Decision → ℝ
  | coarse => b
  | _ => c

def nextD (d b : ℝ) : Decision → ℝ
  | miss => d
  | _ => b

def update (t : Tree n) (e : Run) (c d b : ℝ) : Decision → Run
  | miss => e
  | fine => merge t e c d b
  | coarse => close (merge t e c d b) (band c b)

theorem update_table {t : Tree n} {e : Run} {c d b : ℝ} (T : Table t e c d b)
    (k : Decision) :
    Table t (update t e c d b k) (nextC c b k) (nextD d b k) b := by
  cases k
  · exact T
  · exact merge_table T
  · exact close_table (merge_table T)

/-- Height, last coarse endpoint, last fine endpoint, and radius. -/
inductive Plan : ℕ → ℝ → ℝ → ℝ → Type where
  | one (b : ℝ) (hb : 0 ≤ b) (k : Decision) :
      Plan 0 (nextC 0 b k) (nextD 0 b k) b
  | step {h : ℕ} {c d b : ℝ} (p : Plan h c d b) (B : ℝ) (hb : b ≤ B) (k : Decision) :
      Plan (h+1) (nextC c B k) (nextD d B k) B

namespace Plan
variable {c d b : ℝ}

def run : {h : ℕ} → {C D r : ℝ} → Plan h C D r → Tree h → Run
  | _, _, _, _, .one B _ k, .leaf x hx => update (.leaf x hx) (start x hx) 0 0 B k
  | _, _, _, _, @step _ C D r p B _ k, .fork l r' =>
    update (.fork l r') (double l r' (run p l) (run p r') C D r B) C D B k

/-- No assumed arrival distribution and no oracle supplying the three rows. -/
theorem sound (p : Plan n c d b) (t : Tree n) : Table t (p.run t) c d b := by
  induction p with
  | one B h k =>
    cases t with
    | leaf x hx => rw [run]; exact update_table (start_table x hx h) k
  | step p B h k ih =>
    cases t with
    | fork l r => rw [run]; exact update_table (double_table (ih l) (ih r) h) k

end Plan


/-- Unconditional averaging over the two possible first children. -/
def halfSum (u v : Mass) : Mass := fun s => (u s + v s) / 2

theorem double_sent (l r : Tree n) (a a' : Run) (c d b B : ℝ) (E : Set ℝ) :
    sent (double l r a a' c d b B) E = halfSum (sent a E) (sent a' E) := by
  simp only [double, compressRows, thin_sent]
  funext s; exact swap_sent _ _ _ _

/-- Prediction at a fixed node from its coarse interval and empirical mean alone. -/
def credit (t : Tree n) (c b : ℝ) : Decision → Mass
  | coarse => parts (z t (band c b))
  | _ => 0

theorem update_sent {t : Tree n} {e : Run} {c d b : ℝ} (T : Table t e c d b)
    (k : Decision) :
    sent (update t e c d b k) Set.univ = sent e Set.univ + credit t c b k := by
  cases k with
  | miss => simp [update, credit]
  | fine => simp [update, merge, credit]
  | coarse => exact closure_increment T

theorem credit_net {t : Tree n} {e : Run} {c d b : ℝ} (T : Table t e c d b)
    (k : Decision) :
    z t (low c) + net (credit t c b k) = z t (low (nextC c b k)) := by
  cases k with
  | miss | fine => simp [credit, nextC, net]
  | coarse =>
    rw [credit, parts_net, nextC, low_band (T.cd.trans T.db),
      z_union _ (apart_low (band_sub le_rfl)).symm]

namespace Plan
variable {c d b : ℝ}

/-- Sum of closure contributions along the random branch. This recursion
uses only the data and the schedule. It never evaluates the sign algorithm. -/
def payout : {h : ℕ} → {C D r : ℝ} → Plan h C D r → Tree h → Mass
  | _, _, _, _, .one B _ k, t => credit t 0 B k
  | _, _, _, _, @step _ C _ _ p B _ k, .fork l r =>
    halfSum (payout p l) (payout p r) + credit (.fork l r) C B k

theorem output (p : Plan n c d b) (t : Tree n) :
    sent (p.run t) Set.univ = p.payout t := by
  induction p with
  | one B h k =>
    cases t with
    | leaf x hx =>
      rw [run, update_sent (start_table x hx h), payout]
      have hz : sent (start x hx) Set.univ = 0 := by
        funext s; simp [sent, start, Trial.mean, mark]
      rw [hz, zero_add]
  | step p B h k ih =>
    cases t with
    | fork l r =>
      rw [run, update_sent (double_table (p.sound l) (p.sound r) h),
        double_sent, ih, ih, payout]

/-- At any intermediate horizon the signed mass already emitted accounts
exactly for the magnitudes up through the last coarse endpoint. -/
theorem signed (p : Plan n c d b) (t : Tree n) :
    net (sent (p.run t) Set.univ) = z t (low c) := by
  induction p with
  | one B h k =>
    cases t with
    | leaf x hx =>
      rw [output, payout, ← credit_net (start_table x hx h)]
      have hz : z (.leaf x hx) (low 0) = 0 := by
        by_cases he : x = 0 <;> simp [z, Tree.avg, low, he]
      rw [hz, zero_add]
  | step p B h k ih =>
    cases t with
    | fork l r =>
      rw [run, update_sent (double_table (p.sound l) (p.sound r) h),
        double_sent, net_add, ← credit_net (double_table (p.sound l) (p.sound r) h)]
      congr 1
      change net _ = (z l _ + z r _) / 2
      rw [← ih, ← ih]
      unfold net halfSum
      ring

end Plan

theorem z_full (t : Tree n) {b : ℝ} (hb : 1 ≤ b) : z t (low b) = t.avg id := by
  induction t with
  | leaf x hx => simp [z, Tree.avg, low, hx.trans hb]
  | fork l r ih jh =>
    change (z l _ + z r _) / 2 = _
    rw [ih, jh]; rfl

theorem raw_empty_tail (t : Tree n) {b : ℝ} (hb : 1 ≤ b) : raw t (tail b) = 0 := by
  induction t with
  | leaf x hx =>
    funext s; simp [raw, Tree.avg, tail, not_lt.mpr (hx.trans hb)]
  | fork l r ih jh =>
    funext s
    change (raw l _ s + raw r _ s) / 2 = (0:ℝ)
    rw [ih, jh]; simp

def rejected (e : Run) : ℝ := e.mean (mark Set.univ .dead)

theorem accounting (e : Run) :
    total (live e Set.univ) + total (sent e Set.univ) + rejected e = 1 := by
  unfold total live sent rejected
  rw [← Trial.mean_add, ← Trial.mean_add, ← Trial.mean_add, ← Trial.mean_add,
    ← Trial.mean_const e 1]
  congr 1
  funext a
  rcases a with ⟨x, t⟩
  cases t with
  | live s | sent s => cases s <;> simp [mark]
  | dead => simp [mark]

/-- Once the last closure covers the support, all three probabilities are
determined, and the expected trit is the main sample mean. -/
theorem terminal {b : ℝ} (p : Plan n b b b) (hb : 1 ≤ b) (t : Tree n) :
    live (p.run t) Set.univ = 0 ∧
    sent (p.run t) Set.univ = p.payout t ∧
    rejected (p.run t) = 1 - total (p.payout t) ∧
    net (sent (p.run t) Set.univ) = t.avg id := by
  have h : live (p.run t) Set.univ = 0 := by
    rw [table_live (p.sound t), raw_empty_tail t hb]
    simp [combined]
  refine ⟨h, p.output t, ?_, (p.signed t).trans (z_full t hb)⟩
  have ha := accounting (p.run t)
  rw [h, p.output] at ha
  have hz : total 0 = 0 := by simp [total]
  rw [hz] at ha
  linarith


/-! ## Swaps and finite random input -/

/-- Averaging is invariant even to arbitrary reordering inside one child. -/
theorem avg_perm {l r : Tree n} (h : l.leaves.Perm r.leaves) (f : ℝ → ℝ) :
    l.avg f = r.avg f := by
  rw [Tree.avg_sum, Tree.avg_sum, (h.map f).sum_eq]

/-- A reader may use the observed halves in either order, with arbitrary
internal permutations. This concerns supplies, not equality of seeded runs. -/
theorem swapped_supplies {l r l' r' : Tree n} (hl : l'.leaves.Perm r.leaves)
    (hr : r'.leaves.Perm l.leaves) (c d b B : ℝ) :
    halves l' r' (band c d) = halves l r (band c d) ∧
    expanded l' r' d b B = expanded l r d b B ∧
    combined (.fork l' r') c d B = combined (.fork l r) c d B := by
  have hh (E : Set ℝ) : halves l' r' E = halves l r E := by
    funext s; unfold halves z; rw [avg_perm hl, avg_perm hr, add_comm]
  have hz (E : Set ℝ) : z (.fork l' r') E = z (.fork l r) E := by
    rw [← halves_net, ← halves_net, hh]
  refine ⟨hh _, ?_, by rw [combined, combined, hz, hz]⟩
  rw [expanded, expanded, hh]
  congr 1
  funext s; simp only [raw, Tree.avg, avg_perm hl, avg_perm hr]; rw [add_comm]

/-- Draw both child experiments independently. -/
def Trial.pair {α β : Type} (a : Trial α) (b : Trial β) : Trial (α × β) :=
  a.bind (fun x => b.bind (fun y => .pure (x, y)))

theorem Trial.mean_pair {α β : Type} (a : Trial α) (b : Trial β) (f : α × β → ℝ) :
    (a.pair b).mean f = a.mean (fun x => b.mean (fun y => f (x, y))) := by
  simp only [pair, mean_bind, mean]

/-- Marginalizing the unused child of a fair ordering gives exactly the
experiment used in double, for every observable of the chosen path. -/
theorem swap_marginal {α : Type} (a b : Trial α) (f : α → ℝ) :
    (Trial.swap (a.pair b) (b.pair a)).mean (fun xy => f xy.1) =
    (Trial.swap a b).mean f := by
  simp only [Trial.mean_swap, Trial.mean_pair, Trial.mean_const]

/-- Average the two actual emission probabilities over any finite main law.
The schedule is fixed outside the bind, with no restriction to survivors. -/
theorem output_law {c d b : ℝ} (p : Plan n c d b) (μ : Trial (Tree n)) (s : Sign) :
    sent (μ.bind p.run) Set.univ s = μ.mean (fun t => p.payout t s) := by
  unfold sent
  rw [Trial.mean_bind]
  congr 1
  funext t
  exact congrFun (p.output t) s

theorem Trial.mean_sub {α : Type} (e : Trial α) (f g : α → ℝ) :
    e.mean (fun a => f a - g a) = e.mean f - e.mean g := by
  induction e with
  | pure => rfl
  | mix _ _ _ _ ih jh => simp only [mean, ih, jh]; ring

theorem signed_law {c d b : ℝ} (p : Plan n c d b) (μ : Trial (Tree n)) :
    net (sent (μ.bind p.run) Set.univ) = μ.mean (fun t => z t (low c)) := by
  rw [net, output_law, output_law, ← Trial.mean_sub]
  congr 1
  funext t
  change net (p.payout t) = _
  rw [← p.output, p.signed]

abbrev Draw := { x : ℝ // |x| ≤ 1 }

/-- A finite iid law on full trees built from independent copies of P. -/
def iid (P : Trial Draw) : (h : ℕ) → Trial (Tree h)
  | 0 => P.bind (fun x => .pure (.leaf x.val x.property))
  | h+1 => ((iid P h).pair (iid P h)).bind (fun lr => .pure (.fork lr.1 lr.2))

theorem iid_avg (P : Trial Draw) (h : ℕ) (f : ℝ → ℝ) :
    (iid P h).mean (fun t => t.avg f) = P.mean (fun x => f x.val) := by
  induction h with
  | zero => simp [iid, Trial.mean_bind, Trial.mean, Tree.avg]
  | succ h ih =>
    simp only [iid, Trial.mean_bind, Trial.mean_pair, Trial.mean, Tree.avg]
    simp only [div_eq_mul_inv, Trial.mean_scale, Trial.mean_add, Trial.mean_const, ih]
    ring

theorem iid_signed {b : ℝ} (p : Plan n b b b) (hb : 1 ≤ b) (P : Trial Draw) :
    net (sent ((iid P n).bind p.run) Set.univ) = P.mean Subtype.val := by
  rw [signed_law]
  simp only [fun t => z_full t hb]
  exact iid_avg P n id


/-! ## The ordered reader needs no auxiliary swaps

To exchange a child inside a larger computation, equality of its marginal
sign law is insufficient. We retain its joint law with every statistic
invariant under permutations of that child's leaves. -/

theorem Trial.mean_comm {α β : Type} (a : Trial α) (b : Trial β) (g : α → β → ℝ) :
    a.mean (fun x => b.mean (g x)) = b.mean (fun y => a.mean (fun x => g x y)) := by
  induction a with
  | pure => rfl
  | mix p _ l r ih jh =>
    have left (c : ℝ) (f : β → ℝ) : b.mean (fun y => c * f y) = c * b.mean f := by
      simp only [mul_comm c, mean_scale]
    simp only [mean, ih, jh, mean_add, left]

theorem Trial.mean_symm {α : Type} (a : Trial α) (g : α → α → ℝ) :
    a.mean (fun x => a.mean (fun y => (g x y + g y x) / 2)) =
    a.mean (fun x => a.mean (g x)) := by
  simp only [div_eq_mul_inv, mean_scale, mean_add]
  rw [← Trial.mean_comm a a g]
  ring

def level (l r : Tree n) (e : Run) (c d b B : ℝ) (k : Decision) : Run :=
  update (.fork l r) (compressRows l r e c d b B) c d B k

theorem level_mean (l r : Tree n) (e : Run) (c d b B : ℝ) (k : Decision)
    (f : Path → ℝ) :
    (level l r e c d b B k).mean f =
      e.mean (fun a => (level l r (.pure a) c d b B k).mean f) := by
  cases k <;>
    simp only [level, update, close, merge, compressRows, thin, Trial.mean_bind, Trial.mean]

theorem level_swap {l r l' r' : Tree n} (hl : l'.leaves.Perm r.leaves)
    (hr : r'.leaves.Perm l.leaves) (e : Run) (c d b B : ℝ) (k : Decision) :
    level l' r' e c d b B k = level l r e c d b B k := by
  obtain ⟨h₁, h₂, h₃⟩ := swapped_supplies hl hr c d b B
  have he : compressRows l' r' e c d b B = compressRows l r e c d b B := by
    simp only [compressRows, h₁, h₂]
  unfold level
  rw [he]
  cases k <;> simp only [update, merge, h₃]

namespace Plan
variable {c d b : ℝ}

/-- Recurse on the left half only. The right half still contributes to empirical sums. -/
def ordered : {h : ℕ} → {C D r : ℝ} → Plan h C D r → Tree h → Run
  | _, _, _, _, .one B _ k, .leaf x hx => update (.leaf x hx) (start x hx) 0 0 B k
  | _, _, _, _, @step _ C D r p B _ k, .fork l r' => level l r' (ordered p l) C D r B k

/-- The joint observable may inspect the actual first draw, status and any
symmetric statistic of the entire sample. No conditioning on arrival. -/
theorem ordered_joint (p : Plan n c d b) (P : Trial Draw) (F : Tree n → Path → ℝ)
    (sym : ∀ l r, l.leaves.Perm r.leaves → F l = F r) :
    (iid P n).mean (fun t => (p.ordered t).mean (F t)) =
    (iid P n).mean (fun t => (p.run t).mean (F t)) := by
  induction p with
  | one B h k =>
    congr 1
    funext t
    cases t with
    | leaf => rw [ordered, run]
  | @step m C D r p B h k ih =>
    let μ := iid P m
    let g (x y : Tree m) (a : Path) :=
      (level x y (.pure a) C D r B k).mean (F (.fork x y))
    have flip (x y x' y' : Tree m) (hx : x.leaves.Perm y'.leaves)
        (hy : y.leaves.Perm x'.leaves) : g x y = g x' y' := by
      funext a
      dsimp only [g]
      rw [level_swap hx hy, sym (.fork x y) (.fork x' y')
        ((hx.append hy).trans List.perm_append_comm)]
    have exchange (x y : Tree m) : g x y = g y x :=
      flip x y y x (.refl _) (.refl _)
    have fixRight (y : Tree m) :
        μ.mean (fun x => (p.ordered x).mean (g x y)) =
        μ.mean (fun x => (p.run x).mean (g x y)) := by
      apply ih
      intro x x' hx
      exact (flip x y y x' hx (.refl _)).trans (exchange y x')
    simp only [iid, Trial.mean_bind, Trial.mean_pair, Trial.mean, ordered, run]
    change μ.mean (fun x => μ.mean (fun y =>
        (level x y (p.ordered x) C D r B k).mean (F (.fork x y)))) =
      μ.mean (fun x => μ.mean (fun y =>
        (level x y (Trial.swap (p.run x) (p.run y)) C D r B k).mean (F (.fork x y))))
    simp only [level_mean _ _ (p.ordered _), level_mean _ _ (Trial.swap _ _), Trial.mean_swap]
    change μ.mean (fun x => μ.mean (fun y => (p.ordered x).mean (g x y))) =
      μ.mean (fun x => μ.mean (fun y =>
        ((p.run x).mean (g x y) + (p.run y).mean (g x y)) / 2))
    calc
      _ = μ.mean (fun y => μ.mean (fun x => (p.ordered x).mean (g x y))) :=
        Trial.mean_comm μ μ _
      _ = μ.mean (fun y => μ.mean (fun x => (p.run x).mean (g x y))) := by
        exact congrArg (fun f => μ.mean f) (funext fixRight)
      _ = μ.mean (fun x => μ.mean (fun y => (p.run x).mean (g x y))) :=
        Trial.mean_comm μ μ _
      _ = _ := by
        rw [← Trial.mean_symm μ (fun x y => (p.run x).mean (g x y))]
        congr 1
        funext x
        congr 1
        funext y
        rw [exchange y x]

theorem ordered_path (p : Plan n c d b) (P : Trial Draw) (f : Path → ℝ) :
    ((iid P n).bind p.ordered).mean f = ((iid P n).bind p.run).mean f := by
  rw [Trial.mean_bind, Trial.mean_bind]
  exact p.ordered_joint P (fun _ => f) (fun _ _ _ => rfl)

/-- In the actual ordered experiment, a closing doubling emits sign s in
(c,B] with the expectation of the signed positive part at that horizon. -/
theorem ordered_interval (p : Plan n c d b) {B : ℝ} (h : b ≤ B)
    (P : Trial Draw) (s : Sign) :
    sent ((iid P (n+1)).bind (step p B h coarse).ordered) (band c B) s =
      (iid P (n+1)).mean (fun t => parts (z t (band c B)) s) := by
  unfold sent
  rw [ordered_path, Trial.mean_bind]
  congr 1
  funext t
  cases t with
  | fork l r =>
    rw [run]
    exact congrFun (closure_mass (double_table (p.sound l) (p.sound r) h)) s

theorem ordered_output (p : Plan n c d b) (P : Trial Draw) (s : Sign) :
    sent ((iid P n).bind p.ordered) Set.univ s =
      (iid P n).mean (fun t => p.payout t s) := by
  rw [← output_law]
  exact p.ordered_path P (mark Set.univ (.sent s))

theorem ordered_terminal (p : Plan n b b b) (hb : 1 ≤ b) (P : Trial Draw) :
    let e := (iid P n).bind p.ordered
    live e Set.univ = 0 ∧ rejected e = 1 - total (sent e Set.univ) := by
  let e := (iid P n).bind p.ordered
  have h : live e Set.univ = 0 := by
    funext s
    change ((iid P n).bind p.ordered).mean _ = (0:ℝ)
    rw [ordered_path, Trial.mean_bind, ← Trial.mean_const (iid P n) 0]
    congr 1
    funext t
    exact congrFun (terminal p hb t).1 s
  refine ⟨h, ?_⟩
  have he := accounting e
  rw [h, show total 0 = 0 by simp [total]] at he
  change rejected e = 1 - total (sent e Set.univ)
  linarith

theorem ordered_signed (p : Plan n b b b) (hb : 1 ≤ b) (P : Trial Draw) :
    net (sent ((iid P n).bind p.ordered) Set.univ) = P.mean Subtype.val := by
  rw [← iid_signed p hb, net, net, ordered_output, ordered_output, output_law, output_law]

end Plan

/-! ## Why the arrival qualifier matters

Two leaves, +1 and -1/4. A fine pass at radius 1/4 precedes doubling
to radius 1. Only the left child has a tail draw. -/

namespace Example

def left : Tree 0 := .leaf 1 (by norm_num)
def right : Tree 0 :=
  .leaf (-(1/4)) (by rw [abs_of_neg (by norm_num : -(1 / 4 : ℝ) < 0)]; norm_num)
def child : Plan 0 0 (1/4) (1/4) := .one (1/4) (by norm_num) fine
def before : Run := Trial.swap (child.run left) (child.run right)
def rows : Run := double left right (child.run left) (child.run right) 0 (1/4) (1/4) 1

/-- The left child has prior weight 1/2 but weight 4/5 among arrivals. -/
theorem arrival_bias :
    total (live before Set.univ) = 5/8 ∧
    total (live before (tail (1/4))) = 1/2 ∧
    total (live before (tail (1/4))) / total (live before Set.univ) = 4/5 ∧
    total (live before (tail (1/4))) / total (live before Set.univ) ≠ 1/2 := by
  have L := child.sound left
  have R := child.sound right
  have ha : total (live before Set.univ) = 5/8 := by
    rw [before, total, swap_live, swap_live, table_live L, table_live R]
    norm_num [combined, z, raw, left, right, Tree.avg, band, tail, parts, abs_of_neg]
  have ht : total (live before (tail (1/4))) = 1/2 := by
    rw [before, swap_tail L R (Set.Subset.refl _)]
    norm_num [total, raw, left, right, Tree.avg, tail, parts, abs_of_neg]
  rw [ha, ht]
  norm_num

/-- Both rows are nonempty before the second compression. The new band
cancels part of the opposite sign, leaving positive mass 3/8. -/
theorem two_rows :
    live rows (band 0 (1/4)) = parts (-(1/8)) ∧
    live rows (band (1/4) 1) = parts (1/2) ∧
    sent (close (merge (.fork left right) rows 0 (1/4) 1) (band 0 1)) (band 0 1) =
      parts (3/8) := by
  have T : Table (.fork left right) rows 0 (1/4) 1 :=
    double_table (child.sound left) (child.sound right) (by norm_num)
  rw [T.row₁, T.row₂, closure_mass T]
  norm_num [z, left, right, Tree.avg, band, abs_of_neg]

end Example

#print axioms keep_prob
#print axioms rule_M
#print axioms rule_M_totals
#print axioms swap_marginal
#print axioms swapped_supplies
#print axioms swap_expanded
#print axioms start_table
#print axioms double_table
#print axioms merge_table
#print axioms closure_mass
#print axioms closure_increment
#print axioms Plan.sound
#print axioms Plan.output
#print axioms Plan.signed
#print axioms terminal
#print axioms output_law
#print axioms iid_signed
#print axioms Plan.ordered_joint
#print axioms Plan.ordered_interval
#print axioms Plan.ordered_output
#print axioms Plan.ordered_terminal
#print axioms Plan.ordered_signed
#print axioms Example.arrival_bias
#print axioms Example.two_rows

end DemPool
