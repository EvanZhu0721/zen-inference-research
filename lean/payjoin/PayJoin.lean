import PieceLow
import PieceExp
import PiecePay

/-!
# From a finite log table to the paid stopped histories of Chapter 6

An executable driver takes comparisons with cumulative probabilities.
Its real specification below derives those comparisons from the actual
wheel, then identifies the rectangles of draws for every stopped history.
-/

open Finset PieceLow PiecePay PiecePay.Trace PieceExp

namespace PayJoin.Driver

variable {α I J Y : Type*} {V : I → Type*} {S : J → Finset I}

/-- The next cut is one minus the mass of the remaining list. -/
def scan (d : α) (below : List α → Bool) : List α → α
  | [] => d
  | a :: as => if below as then a else scan d below as

/-- A comparison interface for one pair of draws. The second comparison
gets only the chosen label and its local view. -/
structure Ticket (S : J → Finset I) (V : I → Type*) (Y : Type*) where
  first : List J → Bool
  second : (j : J) → ((i : {i // i ∈ S j}) → V i.val) → List (Option Y) → Bool

def step (d : J) (js : List J) (os : List (Option Y)) (x : Input V)
    (c : Ticket S V Y) : J × Option Y :=
  let j := scan d c.first js
  (j, scan none (c.second j (fun i => x i.val)) os)

def resume (a : J × Option Y) (k : Unit → Option (Trace J Y)) : Option (Trace J Y) :=
  match a with
  | (j, some y) => some (stop j y)
  | (j, none) => (k ()).map (retry j)

/-- Stop at the first success. Exhaustion is distinct from an output. -/
def play (d : J) (js : List J) (os : List (Option Y)) (x : Input V) :
    List (Ticket S V Y) → Option (Trace J Y)
  | [] => none
  | c :: cs => resume (step d js os x c) (fun _ => play d js os x cs)

theorem resume_stop (a : J × Option Y) (k : Unit → Option (Trace J Y)) (j : J) (y : Y) :
    resume a k = some (stop j y) ↔ a = (j, some y) := by
  rcases a with ⟨l, _ | z⟩
  · cases h : k () <;> simp [resume, h, retry, stop]
  · simp [resume, stop]
    change ((l, z) : J × Y) = (j, y) ↔ l = j ∧ z = y
    exact Prod.mk.inj_iff

theorem resume_retry (a : J × Option Y) (k : Unit → Option (Trace J Y)) (j : J)
    (t : Trace J Y) :
    resume a k = some (retry j t) ↔ a = (j, none) ∧ k () = some t := by
  rcases a with ⟨l, _ | z⟩
  · have inj (r : Trace J Y) : retry l r = retry j t ↔ l = j ∧ r = t := by
      constructor
      · intro h
        exact ⟨congrArg (fold (fun i _ => i) (fun i _ => i)) h, congrArg dropFirst h⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    cases h : k () <;> simp [resume, h, inj]
  · simp [resume, stop, retry]

/- Control-flow check with supplied comparisons. The first attempt retries.
The second reads the bit at the only address. The final ticket is unused. -/
private def bitTicket (fail : Bool) :
    Ticket (fun _ : Unit => ({()} : Finset Unit)) (fun _ => Bool) Bool where
  first _ := true
  second _ v tail := fail || tail.isEmpty ||
    (tail.length == 1 && !(v ⟨(), mem_singleton_self ()⟩))

private def testRun (bit : Bool) : Option (ℕ × Bool) :=
  let t := play () [()] [none, some false, some true] (fun _ => bit)
    [bitTicket true, bitTicket false, bitTicket true]
  t.map fun r => (r.1 + 1, Wheel.output r)

example (b : Bool) : testRun b = some (2, b) := by cases b <;> rfl

#eval (testRun false, testRun true)

end PayJoin.Driver

open scoped Classical
noncomputable section

namespace PayJoin

namespace Driver

variable {α : Type*}

structure Interval where
  left : ℝ
  width : ℝ

def Interval.contains (b : Interval) (r : ℝ) := b.left ≤ r ∧ r < b.left + b.width

def Interval.valid (b : Interval) := 0 ≤ b.left ∧ 0 ≤ b.width ∧ b.left + b.width ≤ 1

def cut (p : α → ℝ) (as : List α) := 1 - ∑ a ∈ as.toFinset, p a

def left (p : α → ℝ) (a : α) : List α → ℝ
  | [] => 1
  | h :: t => if h = a then cut p (h :: t) else left p a t

def below (p : α → ℝ) (u : ℝ) (t : List α) : Bool := decide (u < cut p t)

theorem next_cut (p : α → ℝ) {a : α} {t : List α} (ha : a ∉ t) :
    cut p (a :: t) + p a = cut p t := by
  simp only [cut, List.toFinset_cons, sum_insert (show a ∉ t.toFinset by simpa using ha)]
  ring

theorem interval_bounds (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (a : α)
    {as : List α} (hd : as.Nodup) (ha : a ∈ as) :
    cut p as ≤ left p a as ∧ left p a as + p a ≤ 1 := by
  induction as with
  | nil => simp at ha
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp hd
    have hn := next_cut p hb
    by_cases h : b = a
    · subst b
      simp only [left, if_true, le_refl, true_and, hn]
      exact sub_le_self _ (sum_nonneg fun i _ => hp i)
    · have e := ih ht ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
      rw [left, if_neg h]
      exact ⟨le_trans (by linarith [hp b] : cut p (b :: t) ≤ cut p t) e.1, e.2⟩

theorem scan_iff (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (d a : α) (u : ℝ)
    {as : List α} (hd : as.Nodup) (hu : cut p as ≤ u) (hu' : u < 1) :
    scan d (below p u) as = a ↔ a ∈ as ∧
      (left p a as ≤ u ∧ u < left p a as + p a) := by
  induction as with
  | nil => simp [cut] at hu; exact (hu'.not_le hu).elim
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp hd
    have hn := next_cut p hb
    simp only [scan, below, decide_eq_true_eq]
    by_cases h : b = a
    · subst b
      simp only [left, if_true, List.mem_cons, true_or, hu, true_and, hn]
      split_ifs with hlt
      · exact iff_of_true rfl hlt
      · have e := ih ht (le_of_not_gt hlt)
        simp only [below, hb, false_and] at e
        exact e.trans (iff_of_false id hlt)
    · simp only [left, if_neg h, List.mem_cons, Ne.symm h, false_or]
      split_ifs with hlt
      · refine iff_of_false h fun hh => ?_
        exact hlt.not_le ((interval_bounds p hp a ht hh.1).1.trans hh.2.1)
      · exact ih ht (le_of_not_gt hlt)

variable [Fintype α]

def slot (p : α → ℝ) (a : α) : Interval := ⟨left p a univ.toList, p a⟩

theorem slot_valid (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) (a : α) :
    (slot p a).valid := by
  have e := interval_bounds p hp a (nodup_toList univ) (by simp)
  have h : cut p univ.toList = 0 := by simp [cut, ht]
  exact ⟨h ▸ e.1, hp a, e.2⟩

theorem slot_iff (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (d a : α) {u : ℝ} (hu : 0 ≤ u ∧ u < 1) :
    scan d (below p u) univ.toList = a ↔ (slot p a).contains u := by
  have h : cut p univ.toList ≤ u := by simpa [cut, ht] using hu.1
  simpa only [mem_toList, mem_univ, true_and] using
    scan_iff p hp d a u (nodup_toList univ) h hu.2

/-! ### Rectangles of real draw pairs -/

abbrev Draw := ℝ × ℝ

def legal (r : Draw) := (0 ≤ r.1 ∧ r.1 < 1) ∧ (0 ≤ r.2 ∧ r.2 < 1)

structure Rect where
  label : Interval
  result : Interval

def Rect.contains (b : Rect) (r : Draw) := b.label.contains r.1 ∧ b.result.contains r.2

def Rect.valid (b : Rect) := b.label.valid ∧ b.result.valid

def Rect.area (b : Rect) := b.label.width * b.result.width

/-- Any unused suffix of the tape is immaterial. -/
def inside : List Rect → List Draw → Prop
  | [], _ => True
  | _ :: _, [] => False
  | b :: bs, r :: rs => b.contains r ∧ inside bs rs

def volume (bs : List Rect) := (bs.map Rect.area).prod

/-- A positive-volume cylinder has a concrete shortest witness. Conversely
no legal ticket can select a zero-width branch at a shared endpoint. -/
theorem attainable (bs : List Rect) (hv : ∀ b ∈ bs, b.valid) :
    0 < volume bs ↔
    ∃ rs : List Draw, rs.length = bs.length ∧ (∀ r ∈ rs, legal r) ∧ inside bs rs := by
  induction bs with
  | nil => exact ⟨fun _ => ⟨[], rfl, by simp, trivial⟩, fun _ => by simp [volume]⟩
  | cons b bs ih =>
    obtain ⟨⟨hl, hw, hu⟩, ⟨hl', hw', hu'⟩⟩ := hv b (List.mem_cons_self _ _)
    have ht := ih (fun a h => hv a (List.mem_cons_of_mem _ h))
    have eq : volume (b :: bs) = (b.label.width * b.result.width) * volume bs := by
      simp only [volume, List.map_cons, List.prod_cons, Rect.area]
    rw [eq]
    constructor
    · intro h
      have hr := pos_of_mul_pos_right h (mul_nonneg hw hw')
      have ha := pos_of_mul_pos_left h hr.le
      have hp := pos_of_mul_pos_left ha hw'
      have hp' := pos_of_mul_pos_right ha hw
      obtain ⟨rs, hlen, hs, hin⟩ := ht.mp hr
      have e := lt_add_of_pos_right b.label.left hp
      have e' := lt_add_of_pos_right b.result.left hp'
      refine ⟨(b.label.left, b.result.left) :: rs, congrArg Nat.succ hlen, ?_,
        ⟨⟨⟨le_rfl, e⟩, ⟨le_rfl, e'⟩⟩, hin⟩⟩
      intro r hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact ⟨⟨hl, e.trans_le hu⟩, ⟨hl', e'.trans_le hu'⟩⟩
      · exact hs r hmem
    · rintro ⟨_ | ⟨r, rs⟩, hlen, hs, hin⟩
      · exact False.elim hin
      obtain ⟨⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩, htail⟩ := hin
      refine mul_pos (mul_pos (by linarith only [h₁, h₂]) (by linarith only [h₃, h₄])) ?_
      exact ht.mpr ⟨rs, Nat.succ.inj hlen, fun u h => hs u (List.mem_cons_of_mem _ h), htail⟩

variable {X I J Y : Type*} {V : I → Type*} [Fintype J] [Fintype Y]
    (W : Wheel X Y J I V)

def ticket (r : Draw) : Ticket W.S V Y where
  first := below W.choose r.1
  second j v := below (W.kernel j v) r.2

def run (x : X) (d : J) (rs : List Draw) :=
  play d univ.toList univ.toList (W.read x) (rs.map (ticket W))

def tile (x : X) (j : J) (o : Option Y) : Rect :=
  ⟨slot W.choose j, slot (W.kernel j (W.view j x)) o⟩

theorem tile_valid (x : X) (j : J) (o : Option Y) : (tile W x j o).valid :=
  ⟨slot_valid _ (W.choose_nonneg x) (W.choose_total x) j,
    slot_valid _ (W.kernel_law j (W.view j x)).1 (W.kernel_law j (W.view j x)).2 o⟩

theorem step_iff (x : X) (d : J) {r : Draw} (hr : legal r) (j : J) (o : Option Y) :
    step d univ.toList univ.toList (W.read x) (ticket W r) = (j, o) ↔
      (tile W x j o).contains r := by
  have first := slot_iff W.choose (W.choose_nonneg x) (W.choose_total x) d j hr.1
  have law := W.kernel_law j (W.view j x)
  have second := slot_iff _ law.1 law.2 none o hr.2
  unfold step ticket
  simp only [Prod.mk.injEq]
  unfold tile Rect.contains
  rw [← first, ← second]
  by_cases h : scan d (below W.choose r.1) univ.toList = j
  · subst j
    rfl
  · simp only [h, false_and]

def boxes (x : X) : Trace J Y → List Rect :=
  fold (fun j y => [tile W x j (some y)]) (fun j bs => tile W x j none :: bs)

theorem boxes_valid (x : X) (t : Trace J Y) :
    ∀ b ∈ boxes W x t, b.valid := by
  induction t using Trace.inductionOn with
  | base j y => simpa [boxes] using tile_valid W x j (some y)
  | next j t ih =>
    intro b hb
    rcases List.mem_cons.mp hb with h | h
    · subst b
      exact tile_valid W x j none
    · exact ih b h

theorem boxes_length (x : X) (t : Trace J Y) :
    (boxes W x t).length = t.1 + 1 := by
  induction t using Trace.inductionOn with
  | base => rfl
  | next j t ih => exact congrArg Nat.succ ih

theorem volume_eq (x : X) (t : Trace J Y) :
    volume (boxes W x t) = (W.trial x).weight t := by
  induction t using Trace.inductionOn with
  | base j y =>
    simp only [boxes, fold_stop, volume, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rfl
  | next j t ih =>
    simp only [boxes, fold_retry, volume, List.map_cons, List.prod_cons, Trial.weight_retry]
    exact congrArg ((tile W x j none).area * ·) ih

theorem run_iff (x : X) (d : J) (t : Trace J Y) (rs : List Draw)
    (hr : ∀ r ∈ rs, legal r) : run W x d rs = some t ↔ inside (boxes W x t) rs := by
  induction t using Trace.inductionOn generalizing rs with
  | base j y =>
    cases rs with
    | nil => simp [run, play, boxes, inside]
    | cons r rs =>
      simp only [run, List.map_cons, play, resume_stop, boxes, fold_stop, inside, and_true]
      exact step_iff W x d (hr r (List.mem_cons_self _ _)) j (some y)
  | next j t ih =>
    cases rs with
    | nil => simp [run, play, boxes, inside]
    | cons r rs =>
      simp only [run, List.map_cons, play, resume_retry, boxes, fold_retry, inside]
      exact and_congr (step_iff W x d (hr r (List.mem_cons_self _ _)) j none)
        (ih rs (fun u hu => hr u (List.mem_cons_of_mem _ hu)))

theorem extend {bs : List Rect} {rs : List Draw} (h : inside bs rs) (tail : List Draw) :
    inside bs (rs ++ tail) := by
  induction bs generalizing rs with
  | nil => trivial
  | cons b bs ih =>
    cases rs with
    | nil => exact False.elim h
    | cons r rs => exact ⟨h.1, ih h.2⟩

/-- Two stopped histories cannot claim the same draw prefix, even when
the second tape is longer. -/
theorem disjoint (x : X) (d : J) (t t' : Trace J Y) (rs tail : List Draw)
    (hr : ∀ r ∈ rs ++ tail, legal r)
    (h : inside (boxes W x t) rs) (h' : inside (boxes W x t') (rs ++ tail)) :
    t = t' := by
  have he := run_iff W x d t (rs ++ tail) hr
  exact Option.some.inj ((he.mpr (extend h tail)).symm.trans
    ((run_iff W x d t' _ hr).mpr h'))

end Driver

section Avoidance

variable {I Y J : Type*} {V : I → Type*}
  [Fintype I] [∀ i, Fintype (V i)] [Fintype Y] [Fintype J]
  (W : Wheel (Input V) Y J I V)

/-- On a fixed stopped history, equality of every queried answer preserves
the weight, including all rejection probabilities. -/
theorem same_history {x z : Input V} (t : Trace J Y)
    (same : ∀ i ∈ addresses W.S t, W.read x i = W.read z i) :
    (W.trial x).weight t = (W.trial z).weight t := by
  have step (j : J) (o : Option Y) (h : ∀ i ∈ W.S j, W.read x i = W.read z i) :
      (W.trial x).joint j o = (W.trial z).joint j o := by
    have e : W.view j x = W.view j z := funext fun i => h i.val i.property
    change W.choose j * W.kernel j (W.view j x) o =
      W.choose j * W.kernel j (W.view j z) o
    rw [e]
  induction t using Trace.inductionOn with
  | base j y => exact step j (some y) same
  | next j t ih =>
    change ∀ i ∈ W.S j ∪ addresses W.S t, _ at same
    rw [Trial.weight_retry, Trial.weight_retry,
      step j none (fun i hi => same i (mem_union_left _ hi)),
      ih (fun i hi => same i (mem_union_right _ hi))]

/-- Compare the entire no-hit sublaw with the pointwise minimum.
The competing input can differ for every terminal output. -/
theorem deficit_le_hit (raw : ∀ x i, W.read x i = x i)
    (x : Input V) (A : Finset I) : hA W.P A x ≤ W.hitProb x A := by
  choose z hz he using minMass_attained W.P A x
  have stopMin : HasSum (fun t => ∑ y, if Wheel.output t = y then
        (W.trial (z y)).weight t else 0) (∑ y, minMass W.P A x y) := by
    refine hasSum_sum (fun y _ => ?_)
    rw [he y]
    exact W.output_law (z y) y
  have saved := (W.stopped x).sub (W.positive_read_law x A)
  suffices 1 - W.hitProb x A ≤ ∑ y, minMass W.P A x y by
    unfold hA
    linarith
  refine hasSum_le (fun t => ?_) saved stopMin
  simp only [sum_ite_eq, mem_univ, if_true]
  by_cases h : 0 < reads W.S A t
  · rw [if_pos h, sub_self]
    exact (W.trial _).weight_nonneg t
  · rw [if_neg h, sub_zero]
    refine le_of_eq (same_history W t fun i hi => ?_)
    have ho : i ∉ A := fun ha => h ((read_event W.S A t).mp ⟨i, mem_inter.mpr ⟨ha, hi⟩⟩)
    rw [raw, raw, hz _ i ho]

end Avoidance

/-- The data in (11) on a full finite dependent product. On rows of
zero reference mass no range, locality or logarithm condition is used. -/
structure Table {I : Type*} (V : I → Type*) (Y E : Type*)
    [Fintype I] [Fintype Y] where
  P : Input V → Y → ℝ
  Q : Y → ℝ
  u : Singles V Y
  v : Corrections V Y E
  S : E → Finset I
  lo : E → Y → ℝ
  hi : E → Y → ℝ
  qnonneg : ∀ y, 0 ≤ Q y
  qunit : ∑ y, Q y = 1
  unit : ∀ x, ∑ y, P x y = 1
  off : ∀ x y, Q y = 0 → P x y = 0
  ratio : LogRatio P Q u v
  limits : ∀ y, 0 < Q y → ∀ e x, lo e y ≤ v e x y ∧ v e x y ≤ hi e y
  locality : ∀ y, 0 < Q y → LocalAt S v y

namespace Table

variable {I Y E : Type*} {V : I → Type*} [Fintype I] [Fintype Y]
    [Fintype E] [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    (T : Table V Y E)

def a (y : Y) := -lowerScore T.u T.lo y

def b (y : Y) := (∑ i, high (T.u i y)) + ∑ e, T.hi e y

def ρ (y : Y) := T.Q y * Real.exp (-T.a y)

def w (y : Y) : I ⊕ E → ℝ
  | .inl i => high (T.u i y) - low (T.u i y)
  | .inr e => width T.lo T.hi y e

def z (y : Y) (x : Input V) : I ⊕ E → ℝ
  | .inl i => centered T.u i y (x i)
  | .inr e => T.v e x y - T.lo e y

def scope : I ⊕ E → Finset I
  | .inl i => {i}
  | .inr e => T.S e

def U (A : Finset I) (y : Y) := ∑ i ∈ A, T.w y (.inl i)

def H (A : Finset I) (y : Y) := ∑ e, hits A (T.S e) * width T.lo T.hi y e

def M (A : Finset I) := price T.ρ (centered T.u) A

theorem rho_nonneg (y : Y) : 0 ≤ T.ρ y :=
  mul_nonneg (T.qnonneg y) (Real.exp_pos _).le

theorem ranges {y : Y} (hy : 0 < T.Q y) (x : Input V) (j : I ⊕ E) :
    0 ≤ T.z y x j ∧ T.z y x j ≤ T.w y j := by
  cases j with
  | inl i => exact ⟨sub_nonneg.mpr (low_le _ _), sub_le_sub_right (le_high _ _) _⟩
  | inr e =>
    obtain ⟨hl, hu⟩ := T.limits y hy e x
    exact ⟨sub_nonneg.mpr hl, sub_le_sub_right hu _⟩

theorem widths (y : Y) : (∑ j, T.w y j) = T.a y + T.b y := by
  simp only [Fintype.sum_sum_type, w, width, sum_sub_distrib, a, b, lowerScore, tsum_fintype]
  ring

theorem shift (x : Input V) (y : Y) :
    score T.u T.v x y = -T.a y + ∑ j, T.z y x j := by
  simp only [score, Fintype.sum_sum_type, z, centered, sum_sub_distrib, a,
    lowerScore, tsum_fintype]
  ring

theorem factor (x : Input V) (y : Y) :
    T.P x y = T.ρ y * Real.exp (∑ j, T.z y x j) := by
  rcases (T.qnonneg y).eq_or_lt with h | h
  · rw [T.off x y h.symm, ρ, ← h, zero_mul, zero_mul]
  · rw [T.ratio.factor x h, T.shift, Real.exp_add, ρ, mul_assoc]

theorem product (x : Input V) (y : Y) :
    T.P x y = T.ρ y * ∏ j, (1 + (Real.exp (T.z y x j) - 1)) := by
  rw [T.factor, Real.exp_sum]
  simp only [add_sub_cancel]

theorem lower (x : Input V) (A : Finset I) :
    T.M A - (∑ y, T.Q y * (Real.exp (-T.a y) * jointWidth T.S T.lo T.hi A y))
      ≤ hA T.P A x := by
  have B : ∀ y, 0 < T.Q y → BoundsAt T.v T.lo T.hi y :=
    fun y h => ⟨T.limits y h, (hasSum_fintype _).summable, (hasSum_fintype _).summable⟩
  have hr : T.ρ = logWeight T.Q T.u T.lo := by
    funext y
    simp only [ρ, a, neg_neg, logWeight]
  simpa only [M, hr, a, neg_neg] using
    log_pieces_lower T.unit T.qnonneg T.ratio B T.locality A x

/-! ## One finite label space, independent of the charged set -/

def designated (I E : Type*) [Fintype I] : Finset (I ⊕ E) := univ.image Sum.inl

theorem sum_designated (f : I ⊕ E → ℝ) :
    ∑ j ∈ designated I E, f j = ∑ i, f (.inl i) :=
  sum_image (fun _ _ _ _ h => Sum.inl_injective h)

def groups := (univ : Finset (I ⊕ E)).powerset.image (PieceExp.support T.scope)

abbrev Label := Option (I ⊕ ↥T.groups)

def query : T.Label → Finset I
  | none => ∅
  | some (.inl i) => {i}
  | some (.inr s) => s.val

def rest (r : I ⊕ E → ℝ) (s : Finset I) :=
  grouped univ (designated I E) (PieceExp.support T.scope) r s

def part : T.Label → Input V → Y → ℝ
  | none, _, y => T.ρ y
  | some (.inl i), x, y => T.ρ y * T.z y x (.inl i)
  | some (.inr s), x, y => T.ρ y * T.rest (T.z y x) s.val

theorem rest_bounds (s : Finset I) (x : Input V) (y : Y) :
    0 ≤ T.ρ y * T.rest (T.z y x) s ∧
    T.ρ y * T.rest (T.z y x) s ≤ T.ρ y * T.rest (T.w y) s := by
  rcases (T.qnonneg y).eq_or_lt with h | h
  · simp [ρ, ← h]
  have hr := T.rho_nonneg y
  have hb := grouped_bounds (J := univ) (designated I E) (PieceExp.support T.scope) s
    (fun j _ => (T.ranges h x j).1) (fun j _ => (T.ranges h x j).2)
  exact ⟨mul_nonneg hr hb.1, mul_le_mul_of_nonneg_left hb.2 hr⟩

theorem part_nonneg (l : T.Label) (x : Input V) (y : Y) : 0 ≤ T.part l x y := by
  rcases l with _ | (i | s)
  · exact T.rho_nonneg y
  · exact mul_nonneg (T.rho_nonneg y) (sub_nonneg.mpr (low_le _ _))
  · exact (T.rest_bounds s.val x y).1

theorem part_local (l : T.Label) (x x' : Input V)
    (h : ∀ i ∈ T.query l, x i = x' i) (y : Y) : T.part l x y = T.part l x' y := by
  rcases l with _ | (i | s)
  · rfl
  · simp only [part, z, h i (mem_singleton_self i)]
  rcases (T.qnonneg y).eq_or_lt with hy | hy
  · simp [part, ρ, ← hy]
  apply congrArg (T.ρ y * ·)
  refine grouped_local T.scope (designated I E) (T.z y) ?_ h
  intro j _ r t hv
  cases j with
  | inl i => simp only [z, hv i (mem_singleton_self i)]
  | inr e => simp only [z, T.locality y hy e r t hv]

theorem assemble (x : Input V) (y : Y) : (∑ l, T.part l x y) = T.P x y := by
  rw [T.factor, grouped_split (subset_univ (designated I E))
    (PieceExp.support T.scope), sum_designated, mul_add, mul_add, mul_one,
    mul_sum, mul_sum, Fintype.sum_option, Fintype.sum_sum_type, ← add_assoc]
  exact congrArg (_ + ·) (sum_coe_sort T.groups (fun s => T.ρ y * T.rest (T.z y x) s))

/-- Each capacity is the maximum *total* over one common input. -/
def capacity (l : T.Label) := high (fun x => ∑ y, T.part l x y)

theorem tight (l : T.Label) : ∃ x, (∑ y, T.part l x y) = T.capacity l :=
  ⟨argHigh (fun x => ∑ y, T.part l x y), rfl⟩

theorem cap (l : T.Label) (x : Input V) : (∑ y, T.part l x y) ≤ T.capacity l :=
  le_high (fun x => ∑ y, T.part l x y) x

theorem linear_capacity (i : I) :
    T.capacity (some (.inl i)) = high (total T.ρ (centered T.u) i) := by
  obtain ⟨x, hx⟩ := T.tight (some (.inl i))
  let f := total T.ρ (centered T.u) i
  refine le_antisymm (hx ▸ (show (∑ y, T.part (some (.inl i)) x y) ≤ high f from
    le_high f (x i))) ?_
  let t := argHigh f
  let r := splice {i} x (fun j => argHigh (total T.ρ (centered T.u) j))
  have hr : r i = t := splice_inside _ _ _ (mem_singleton_self i)
  change f t ≤ _
  rw [← hr]
  exact T.cap (some (.inl i)) r

def wheel : Wheel (Input V) Y T.Label I V where
  read x i := x i
  S := T.query
  F := T.part
  m := T.capacity
  P := T.P
  nonneg := T.part_nonneg
  cap := T.cap
  agree := T.part_local
  assemble := T.assemble
  unit_mass := T.unit

/-! ## The same bill for every input -/

def residual (A : Finset I) :=
  ∑ s : ↥T.groups, hits A s.val * T.capacity (some (.inr s))

def cost (A : Finset I) := T.M A + T.residual A

theorem accounting (x : Input V) (A : Finset I) :
    HasSum (fun t => (T.wheel.trial x).weight t * reads T.query A t) (T.cost A) ∧
    T.wheel.hitProb x A ≤ T.cost A := by
  have h := T.wheel.section_one rfl (fun _ => rfl) x A
  have e : (∑ i ∈ A, T.wheel.m (some (.inl i))) +
        (∑ s : ↥T.groups, ((A ∩ T.wheel.S (some (.inr s))).card : ℝ) *
          T.wheel.m (some (.inr s))) = T.cost A := by
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => T.linear_capacity i) ?_
    refine sum_congr rfl fun s _ => ?_
    change ((A ∩ s.val).card : ℝ) * _ = ((s.val ∩ A).card : ℝ) * _
    rw [inter_comm]
    rfl
  rw [e] at h
  exact h

/-- The total width incident to an address, counted once per factor. -/
def incident (i : I) (y : Y) :=
  ∑ j ∈ univ.filter (fun j => i ∈ T.scope j), T.w y j

theorem singles_price (A : Finset I) (y : Y) :
    ∑ j ∈ designated I E, hits A (T.scope j) * T.w y j = T.U A y := by
  rw [sum_designated]
  simp only [scope, hits_singleton, ite_mul, one_mul, zero_mul,
    sum_ite_mem univ A (fun i => T.w y (.inl i)), univ_inter, U]

theorem incident_sum (A : Finset I) (y : Y) :
    ∑ i ∈ A, T.incident i y = T.U A y + T.H A y := by
  unfold incident
  simp_rw [sum_filter]
  rw [sum_comm]
  have count (j : I ⊕ E) :
      (∑ i ∈ A, if i ∈ T.scope j then T.w y j else 0) =
        hits A (T.scope j) * T.w y j := by
    rw [sum_ite_mem A (T.scope j) (fun _ => T.w y j), sum_const, nsmul_eq_mul,
      inter_comm, hits]
  simp only [count]
  rw [Fintype.sum_sum_type, ← T.singles_price A y, sum_designated]
  rfl

/-- A union bound that keeps exponential savings even on overlapping scopes. -/
def unionRate (A : Finset I) (y : Y) :=
  Real.exp (T.b y) * (∑ i ∈ A, (1 - Real.exp (-T.incident i y))) -
    Real.exp (-T.a y) * T.U A y

def bookRate (A : Finset I) (y : Y) :=
  (Real.exp (T.b y) - Real.exp (-T.a y)) * T.U A y + Real.exp (T.b y) * T.H A y

theorem relax (A : Finset I) (y : Y) : T.unionRate A y ≤ T.bookRate A y := by
  have h : ∑ i ∈ A, (1 - Real.exp (-T.incident i y)) ≤ T.U A y + T.H A y := by
    rw [← T.incident_sum]
    refine sum_le_sum fun i _ => ?_
    linarith [Real.add_one_le_exp (-T.incident i y)]
  unfold unionRate bookRate
  refine (sub_le_sub_right (mul_le_mul_of_nonneg_left h (Real.exp_pos (T.b y)).le) _).trans ?_
  exact le_of_eq (by ring)

theorem envelope (A : Finset I) (y : Y) :
    ∑ s ∈ T.groups, hits A s * (T.ρ y * T.rest (T.w y) s) =
      T.Q y * T.unionRate A y := by
  have h : Real.exp (-T.a y) * Real.exp (∑ j, T.w y j) = Real.exp (T.b y) := by
    rw [← Real.exp_add, T.widths, neg_add_cancel_left]
  simp_rw [mul_left_comm (hits A _) (T.ρ y)]
  rw [← mul_sum]
  unfold groups rest
  rw [union_exact (subset_univ (designated I E)), T.singles_price]
  unfold ρ unionRate incident
  rw [← h]
  ring

theorem union_upper (A : Finset I) :
    T.cost A ≤ T.M A + ∑ y, T.Q y * T.unionRate A y := by
  unfold cost residual
  apply add_le_add_left
  calc
    _ ≤ ∑ s : ↥T.groups, hits A s.val * ∑ y, T.ρ y * T.rest (T.w y) s.val := by
      refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      obtain ⟨x, hx⟩ := T.tight (some (.inr s))
      rw [← hx]
      exact sum_le_sum fun y _ => (T.rest_bounds s.val x y).2
    _ = _ := by
      rw [sum_coe_sort T.groups (fun s => hits A s * ∑ y, T.ρ y * T.rest (T.w y) s)]
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => T.envelope A y

theorem upper (A : Finset I) :
    T.cost A ≤ T.M A + ∑ y, T.Q y * T.bookRate A y :=
  (T.union_upper A).trans (add_le_add_left
    (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (T.relax A y) (T.qnonneg y)) _)

/-! ## One sampler and both lines of (12) -/

def sample (x : Input V) := Driver.run T.wheel x none

def region (x : Input V) := Driver.boxes T.wheel x

def probability (x : Input V) (t : Trace T.Label Y) := Driver.volume (T.region x t)

theorem execution (x : Input V) (t : Trace T.Label Y) :
    (T.region x t).length = t.1 + 1 ∧
    (∀ b ∈ T.region x t, b.valid) ∧
    ∀ rs, (∀ r ∈ rs, Driver.legal r) →
      (T.sample x rs = some t ↔ Driver.inside (T.region x t) rs) :=
  ⟨Driver.boxes_length T.wheel x t, Driver.boxes_valid T.wheel x t,
    Driver.run_iff T.wheel x none t⟩

theorem probability_eq (x : Input V) : T.probability x = (T.wheel.trial x).weight :=
  funext (Driver.volume_eq T.wheel x)

theorem reachable (x : Input V) (t : Trace T.Label Y) :
    0 < T.probability x t ↔ ∃ rs : List Driver.Draw,
      rs.length = t.1 + 1 ∧ (∀ r ∈ rs, Driver.legal r) ∧ T.sample x rs = some t := by
  obtain ⟨hlen, hv, hr⟩ := T.execution x t
  rw [probability, Driver.attainable _ hv, hlen]
  exact exists_congr fun rs => and_congr_right fun _ =>
    and_congr_right fun h => (hr rs h).symm

theorem tail (x : Input V) (n : ℕ) :
    1 - ∑ k ∈ range n, layer (T.probability x) k = (1 - 1 / T.wheel.Z) ^ n := by
  rw [T.probability_eq]
  exact T.wheel.tail x n

theorem termination (x : Input V) :
    Filter.Tendsto (fun n => 1 - ∑ k ∈ range n, layer (T.probability x) k)
      Filter.atTop (nhds 0) := by
  rw [T.probability_eq]
  exact (T.wheel.trial x).survival_tends_to_zero

/-- Every sum is over the same stopped histories of the driver. The
choice of a charged set occurs only after the output law is fixed. -/
theorem theorem3 (x : Input V) :
    (∀ t, 0 ≤ T.probability x t) ∧
    HasSum (T.probability x) 1 ∧
    (∀ y, HasSum (fun t => if Wheel.output t = y then T.probability x t else 0) (T.P x y)) ∧
    HasSum (fun t => T.probability x t * ((t.1 : ℝ) + 1)) T.wheel.Z ∧
    ∀ A : Finset I,
      HasSum (fun t => if 0 < reads T.query A t then T.probability x t else 0)
        (T.wheel.hitProb x A) ∧
      HasSum (fun t => T.probability x t * reads T.query A t) (T.cost A) ∧
      T.M A - (∑ y, T.Q y * (Real.exp (-T.a y) * jointWidth T.S T.lo T.hi A y))
        ≤ hA T.P A x ∧
      hA T.P A x ≤ T.wheel.hitProb x A ∧
      T.wheel.hitProb x A ≤ T.cost A ∧
      T.cost A ≤ T.M A + ∑ y, T.Q y *
        ((Real.exp (T.b y) - Real.exp (-T.a y)) * T.U A y + Real.exp (T.b y) * T.H A y) := by
  rw [T.probability_eq]
  refine ⟨(T.wheel.trial x).weight_nonneg, T.wheel.stopped x, T.wheel.output_law x,
    T.wheel.expected_attempts x, fun A => ?_⟩
  have paid := T.accounting x A
  exact ⟨T.wheel.positive_read_law x A, paid.1, T.lower x A,
    deficit_le_hit T.wheel (fun _ _ => rfl) x A, paid.2, T.upper A⟩

/-! ## What the successful label alone costs

This calculation uses actual shifted factors, before taking any maxima.
It gives a lower bound on the reads of this particular sampler even with
an ideal cache. It is not a lower bound on other samplers. -/

def load (x : Input V) (i : I) (y : Y) :=
  ∑ j ∈ univ.filter (fun j => i ∈ T.scope j), T.z y x j

def lastReads (A : Finset I) : Trace T.Label Y → ℝ :=
  fold (fun l _ => hits A (T.query l)) (fun _ r => r)

def lastCost (x : Input V) (A : Finset I) :=
  ∑ y, T.P x y * ∑ i ∈ A, (1 - Real.exp (-T.load x i y))

theorem last_row (x : Input V) (A : Finset I) (y : Y) :
    ∑ l, T.part l x y * hits A (T.query l) =
      T.P x y * ∑ i ∈ A, (1 - Real.exp (-T.load x i y)) := by
  have hzero : T.part none x y * hits A (T.query none) = 0 := by simp [hits, query]
  have hs : ∑ i, T.part (some (.inl i)) x y * hits A (T.query (some (.inl i))) =
      T.ρ y * ∑ j ∈ designated I E, hits A (T.scope j) * T.z y x j := by
    rw [sum_designated, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [part, query, scope]
    ring
  have hg : ∑ s : ↥T.groups, T.part (some (.inr s)) x y * hits A (T.query (some (.inr s))) =
      T.ρ y * ∑ s ∈ T.groups, hits A s * T.rest (T.z y x) s := by
    rw [← sum_coe_sort T.groups (fun s => hits A s * T.rest (T.z y x) s), mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [part, query]
    ring
  rw [Fintype.sum_option, Fintype.sum_sum_type, hzero, zero_add, hs, hg, T.factor]
  unfold groups rest load
  rw [union_exact (subset_univ (designated I E))]
  ring

theorem last_law (x : Input V) (A : Finset I) :
    HasSum (fun t => T.probability x t * T.lastReads A t) (T.lastCost x A) := by
  have h := T.wheel.final_law x (fun l _ => hits A (T.query l))
    (fun _ _ => Nat.cast_nonneg _)
  rw [T.probability_eq]
  rw [sum_comm] at h
  have he : (∑ y, ∑ l, T.wheel.F l x y * hits A (T.query l)) = T.lastCost x A :=
    sum_congr rfl fun y _ => T.last_row x A y
  rw [he] at h
  exact h

theorem last_le_cached (A : Finset I) (t : Trace T.Label Y) :
    T.lastReads A t ≤ PiecePay.count A (addresses T.query t) := by
  induction t using Trace.inductionOn with
  | base l _ =>
    change hits A (T.query l) ≤ PiecePay.count A (T.query l)
    rw [hits, PiecePay.count, inter_comm]
  | next l t ih =>
    refine ih.trans ?_
    apply Nat.cast_le.mpr
    apply card_le_card
    exact inter_subset_inter (Subset.refl _) (subset_union_right)

theorem cached_bounds (x : Input V) (A : Finset I) :
    T.lastCost x A ≤ ∑ i ∈ A, T.wheel.hitProb x {i} ∧
    (∑ i ∈ A, T.wheel.hitProb x {i}) ≤ T.cost A := by
  have last := T.last_law x A
  rw [T.probability_eq] at last
  have cached := T.wheel.cache_law x A
  refine ⟨hasSum_le (fun t => mul_le_mul_of_nonneg_left (T.last_le_cached A t)
    ((T.wheel.trial x).weight_nonneg t)) last cached, ?_⟩
  exact hasSum_le (fun t => mul_le_mul_of_nonneg_left
    (union_le_bill T.query (PiecePay.count A) (count_subadd A) t)
    ((T.wheel.trial x).weight_nonneg t)) cached (T.accounting x A).1

end Table

namespace Cancellation

/-! An input-independent law can have an expensive legal representation. -/

variable {I Y : Type*} [Fintype I] [Fintype Y]
    (Q : Y → ℝ) (hq : ∀ y, 0 ≤ Q y) (ht : ∑ y, Q y = 1) (c : ℝ) (hc : 0 ≤ c)

def signal (c : ℝ) (r : Bool) := if r then c else 0

theorem minimum : low (signal c) = 0 := by
  refine le_antisymm (low_le _ false) ?_
  change 0 ≤ signal c (argLow (signal c))
  unfold signal
  split <;> first | exact hc | exact le_rfl

/-- One designated term and its exact negative per address. -/
def flat (I : Type*) [Fintype I] : Table (fun _ : I => Bool) Y I where
  P _ := Q
  Q := Q
  u _ _ := signal c
  v i x _ := -signal c (x i)
  S i := {i}
  lo _ _ := -c
  hi _ _ := 0
  qnonneg := hq
  qunit := ht
  unit _ := ht
  off _ _ h := h
  ratio := by
    intro x y h
    exact ⟨h, by simp [score, tsum_fintype, div_self h.ne', sum_neg_distrib]⟩
  limits := by
    intro _ _ i x
    simp only [signal]
    split <;> simp [hc]
  locality := by
    intro _ _ i x z h
    exact congrArg (fun bit => -signal c bit) (h i (mem_singleton_self i))

theorem flat_load (x : I → Bool) (i : I) (y : Y) :
    (flat Q hq ht c hc I).load x i y = c := by
  simp only [Table.load, sum_filter, Fintype.sum_sum_type, Table.scope,
    Table.z, centered, flat, mem_singleton, minimum c hc]
  simp

theorem unnecessary (x : I → Bool) (A : Finset I) :
    let T := flat Q hq ht c hc I
    hA T.P A x = 0 ∧
    T.lastCost x A = (A.card : ℝ) * (1 - Real.exp (-c)) ∧
    (A.card : ℝ) * (1 - Real.exp (-c)) ≤ ∑ i ∈ A, T.wheel.hitProb x {i} ∧
    (∑ i ∈ A, T.wheel.hitProb x {i}) ≤ T.cost A := by
  let T := flat Q hq ht c hc I
  have hz (y : Y) : minMass T.P A x y = Q y := by
    obtain ⟨_, _, h⟩ := minMass_attained T.P A x y
    exact h
  have hload : ∀ i y, T.load x i y = c := flat_load Q hq ht c hc x
  have hlast : T.lastCost x A = (A.card : ℝ) * (1 - Real.exp (-c)) := by
    simp only [Table.lastCost, hload, sum_const, nsmul_eq_mul, ← sum_mul,
      T.unit x, one_mul]
  have h := T.cached_bounds x A
  rw [hlast] at h
  refine ⟨?_, hlast, h⟩
  change hA T.P A x = 0
  simp only [hA, hz, ht, sub_self]

end Cancellation
end PayJoin

#print axioms PayJoin.Driver.run_iff
#print axioms PayJoin.Driver.disjoint
#print axioms PayJoin.deficit_le_hit
#print axioms PayJoin.Table.product
#print axioms PayJoin.Table.assemble
#print axioms PayJoin.Table.part_local
#print axioms PayJoin.Table.linear_capacity
#print axioms PayJoin.Table.execution
#print axioms PayJoin.Table.reachable
#print axioms PayJoin.Table.probability_eq
#print axioms PayJoin.Table.tail
#print axioms PayJoin.Table.termination
#print axioms PayJoin.Table.accounting
#print axioms PayJoin.Table.union_upper
#print axioms PayJoin.Table.upper
#print axioms PayJoin.Table.theorem3
#print axioms PayJoin.Table.last_law
#print axioms PayJoin.Table.cached_bounds
#print axioms PayJoin.Cancellation.unnecessary
