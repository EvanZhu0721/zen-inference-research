import Adaptive

/-! Section 2 of zrmore. The lower bounds range over the entire adaptive tree
model, including repeated queries. Only the *witnesses* use six tickets. -/

open Finset
open SquareFlow (Draw hit)

noncomputable section
namespace PrivateRead.BinaryGreedy

section Bounds
variable {Q A Y : Type} {P : (Q → A) → Y → ℝ} {D : Draw (Tree Q A Y)}

private theorem hit_bounds (y z : Y) : 0 ≤ hit y z ∧ hit y z ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem now_nonneg (D : Draw (Tree Q A Y)) (y : Y) : 0 ≤ now D y := by
  rw [← D.mean_const 0]
  apply D.mean_mono
  intro T
  cases T with
  | stop z => exact (hit_bounds y z).1
  | ask => exact le_rfl

theorem now_le (h : Exact P D) (x : Q → A) (y : Y) : now D y ≤ P x y := by
  rw [← h x y]
  apply D.mean_mono
  intro T
  cases T with
  | stop => exact le_rfl
  | ask => exact (hit_bounds y _).1

theorem immediate_split (D : Draw (Tree Q A Bool)) :
    immediate D = now D true + now D false := by
  unfold immediate now
  rw [← Draw.mean_add]
  apply congrArg D.mean
  funext T
  cases T with
  | stop z => cases z <;> simp [Tree.root, Tree.free, hit]
  | ask => simp [Tree.root, Tree.free]

variable [DecidableEq Q]

theorem first_tail (D : Draw (Tree Q A Y)) (x : Q → A) :
    tail D 0 x = 1 - immediate D := by
  rw [eq_sub_iff_add_eq, ← D.mean_const 1]
  unfold tail immediate
  rw [← Draw.mean_add]
  apply congrArg D.mean
  funext T
  cases T with
  | stop => simp [Tree.reads, Tree.seen, Tree.free]
  | ask q k =>
    have hp : 0 < (Tree.ask q k).reads x := card_pos.mpr ⟨q, mem_insert_self _ _⟩
    simp [hp, Tree.free]

/-- Count the first two distinct reads separately, even on paths with repeats. -/
theorem first_two (D : Draw (Tree Q A Y)) (x : Q → A) :
    1 + tail D 1 x ≤ immediate D + expected D x := by
  rw [← D.mean_const 1]
  unfold tail immediate expected
  rw [← Draw.mean_add, ← Draw.mean_add]
  apply D.mean_mono
  intro T
  cases T with
  | stop => simp [Tree.reads, Tree.seen, Tree.free]
  | ask q k =>
    let T := Tree.ask q k
    have hp : 0 < T.reads x := card_pos.mpr ⟨q, mem_insert_self _ _⟩
    change 1 + (if 1 < T.reads x then 1 else 0) ≤ (0 : ℝ) + T.reads x
    split
    · next h =>
        have h2 : (2 : ℝ) ≤ T.reads x := by exact_mod_cast (show 2 ≤ T.reads x from h)
        linarith
    · have h1 : (1 : ℝ) ≤ T.reads x := by exact_mod_cast (show 1 ≤ T.reads x from hp)
      linarith

variable [Fintype Q]

/-- At most one distinct read: the answer is shared with the completion
for the first address. A root answer is shared with *all* completions. -/
theorem tree_capacity (x : Q → A) (z : Q → Q → A) (hz : ∀ q, x q = z q q)
    (y : Y) (T : Tree Q A Y) :
    hit y (T.answer x) + (∑ _ : Q, T.root y) ≤
      T.root y + (∑ q, hit y (T.answer (z q))) + (if 1 < T.reads x then 1 else 0) := by
  cases T with
  | stop => simp [Tree.root, Tree.answer, Tree.reads, Tree.seen]
  | ask q k =>
    let T := Tree.ask q k
    change hit y (T.answer x) + (∑ _ : Q, (0 : ℝ)) ≤
      0 + (∑ i, hit y (T.answer (z i))) + (if 1 < T.reads x then 1 else 0)
    simp only [sum_const_zero, add_zero, zero_add]
    have hn : ∀ i ∈ (univ : Finset Q), 0 ≤ hit y (T.answer (z i)) :=
      fun i _ => (hit_bounds _ _).1
    split
    · exact (hit_bounds _ _).2.trans (le_add_of_nonneg_left (sum_nonneg hn))
    · next hs =>
        have hq : q ∈ T.seen x := mem_insert_self _ _
        have ha := (T.agree x (z q) (by
          intro i hi
          rw [card_le_one.mp (le_of_not_gt hs) i hi q hq]
          exact hz q)).1
        rw [ha, add_zero]
        exact single_le_sum hn (mem_univ q)

/-- The one-query capacity bound at a chosen input, for any output alphabet.
The completion for q must agree only at q. -/
theorem capacity (h : Exact P D) (x : Q → A) (z : Q → Q → A)
    (hz : ∀ q, x q = z q q) (y : Y) :
    P x y + (Fintype.card Q : ℝ) * now D y ≤
      now D y + (∑ q, P (z q) y) + tail D 1 x := by
  have hl := D.mean_mono (tree_capacity x z hz y)
  unfold Exact at h
  simp only [Draw.mean_add, ← Draw.mean_sum] at hl
  simp only [h, sum_const, card_univ, nsmul_eq_mul] at hl
  exact hl

end Bounds

/-! The three addresses are independent bits. A false input bit is a hit.
For the *output*, true means yes. -/

inductive Addr where
  | a | b | c
  deriving DecidableEq

open Addr

instance : Fintype Addr where
  elems := {a, b, c}
  complete i := by cases i <;> simp

def triple {α : Type} (u v w : α) : Addr → α
  | a => u
  | b => v
  | c => w

abbrev Input := Addr → Bool
abbrev Policy := Tree Addr Bool Bool
abbrev Algorithm := Draw Policy

theorem inputs (p : Input → Prop) (h : ∀ i j k, p (triple i j k)) (x : Input) : p x := by
  have e : triple (x a) (x b) (x c) = x := by funext q; cases q <;> rfl
  exact e ▸ h (x a) (x b) (x c)

theorem sum_addr (f : Addr → ℝ) : ∑ q, f q = f a + (f b + f c) := by
  change ∑ q ∈ ({a, b, c} : Finset Addr), f q = _
  simp

def numerator : Bool → Bool → Bool → ℕ
  | false, false, false => 5
  | false, false, true  => 3
  | false, true,  false => 3
  | false, true,  true  => 1
  | true,  false, false => 2
  | true,  false, true  => 1
  | true,  true,  false => 1
  | true,  true,  true  => 1

def P (x : Input) (y : Bool) : ℝ :=
  let yes := (numerator (x a) (x b) (x c) : ℝ) / 6
  if y then yes else 1 - yes

/-- Equation (4), before scaling by (1-q)/L = 1/6. -/
theorem formula (i j k : Bool) :
    let A := (!i).toNat
    let z := (!j).toNat + (!k).toNat
    numerator i j k = A + z + A*z + (1-A) * (if z = 0 then 1 else 0) := by
  cases i <;> cases j <;> cases k <;> decide

theorem positive (x : Input) (y : Bool) : 0 < P x y ∧ P x y < 1 := by
  unfold P
  cases x a <;> cases x b <;> cases x c <;> cases y <;> norm_num [numerator]

theorem normalized (x : Input) : P x true + P x false = 1 := by
  simp [P]

def origin : Input := triple false false false
def completion (q : Addr) : Input := fun i => decide (i ≠ q)

theorem at_origin : P origin true = 5/6 ∧ P origin false = 1/6 := by
  norm_num [P, numerator, origin, triple]

theorem at_completion (q : Addr) : P (completion q) true = 1/6 := by
  cases q <;> norm_num [P, numerator, completion]

/-- Candidate minima at an *exact* immediate mass u. -/
def F2 (u : ℝ) : ℝ := 1/3 + 2 * max 0 (u - 1/6)
def C (u : ℝ) : ℝ := 1 - u + F2 u

theorem cost_abs (u : ℝ) : C u = 7/6 + |u - 1/6| := by
  unfold C F2
  rcases le_total (u - 1/6) 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left h]
    ring
  · rw [abs_of_nonneg h, max_eq_right h]
    ring

variable {D : Algorithm}

theorem caps (h : Exact P D) : now D true ≤ 1/6 ∧ now D false ≤ 1/6 := by
  exact ⟨(now_le h (completion a) true).trans_eq (at_completion a),
    (now_le h origin false).trans_eq at_origin.2⟩

theorem feasible_range (h : Exact P D) : 0 ≤ immediate D ∧ immediate D ≤ 1/3 := by
  rw [immediate_split]
  exact ⟨add_nonneg (now_nonneg D true) (now_nonneg D false), by linarith [caps h]⟩

/-- Every unit of immediate yes costs at least two more units of second tail. -/
theorem yes_charge (h : Exact P D) : 1/3 + 2 * now D true ≤ tail D 1 origin := by
  have hc := capacity h origin completion (by intro q; cases q <;> rfl) true
  have hc3 : Fintype.card Addr = 3 := by decide
  rw [hc3, sum_addr, at_origin.1] at hc
  norm_num [at_completion] at hc
  linarith

theorem tail_lower (h : Exact P D) : F2 (immediate D) ≤ tail D 1 origin := by
  have ha : max 0 (immediate D - 1/6) ≤ now D true :=
    max_le (now_nonneg D true) (by linarith [(caps h).2, immediate_split D])
  unfold F2
  linarith [yes_charge h]

theorem cost_lower (h : Exact P D) : C (immediate D) ≤ expected D origin := by
  unfold C
  linarith [tail_lower h, first_two D origin]

theorem unrestricted_lower (h : Exact P D) : 7/6 ≤ expected D origin := by
  have hc := cost_lower h
  rw [cost_abs] at hc
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans hc

theorem greedy_lower (h : Exact P D) (hu : immediate D = 1/3) : 4/3 ≤ expected D origin := by
  have hc := cost_lower h
  rw [hu] at hc
  norm_num [C, F2, max_def] at hc
  linarith

/-! Explicit algorithms. The seed selects one of six trees before looking at x. -/

def six (u v w x y z : Policy) : Algorithm where
  Seed := Bool × Addr
  law := {
    prob := fun _ => 1/6
    nonneg := fun _ => by norm_num
    mass := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num [show Fintype.card Addr = 3 by decide] }
  decode s := if s.1 then triple u v w s.2 else triple x y z s.2

theorem mean_six (u v w x y z : Policy) (f : Policy → ℝ) :
    (six u v w x y z).mean f = (f u + f v + f w + f x + f y + f z) / 6 := by
  unfold Draw.mean six
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [sum_addr, triple]
  ring

def test (q : Addr) : Policy := .ask q fun i => .stop (!i)

/-- When a misses, this ticket checks that b and c both miss. -/
def probeB : Policy :=
  .ask a fun i =>
    if i then .ask b fun j => if j then .ask c fun k => .stop k else .stop false
    else test b

def probeC : Policy := .ask a fun i => if i then .stop false else test c

def middle : Algorithm := six (.stop false) (test a) (test b) (test c) probeB probeC
def delayed : Algorithm :=
  six (.ask a fun _ => .stop false) (test a) (test b) (test c) probeB probeC

/-- When a misses, only one residual yes is possible, precisely when b and c
both hit. On that branch three of the four non-root tickets can stop at once. -/
def greedy : Algorithm :=
  six (.stop false) (.stop true)
    (.ask a fun i => if i then .ask b fun j => if j then .stop false else test c
                      else test b)
    (.ask a fun i => if i then .stop false else test b)
    probeC probeC

/-- Joint upper bounds with no averaging over inputs. -/
structure Upper (D : Algorithm) (u : ℝ) : Prop where
  correct : Exact P D
  mass : immediate D = u
  second : ∀ x, tail D 1 x ≤ F2 u
  cost : ∀ x, expected D x ≤ C u

theorem upper_of_rows {u : ℝ} (hm : immediate D = u)
    (hr : ∀ i j k : Bool, let x := triple i j k
      D.mean (fun T => hit true (T.answer x)) = P x true ∧
      D.mean (fun T => hit false (T.answer x)) = P x false ∧
      tail D 1 x ≤ F2 u ∧ expected D x ≤ C u) :
    Upper D u := by
  have rows := inputs (fun x =>
      D.mean (fun T => hit true (T.answer x)) = P x true ∧
      D.mean (fun T => hit false (T.answer x)) = P x false ∧
      tail D 1 x ≤ F2 u ∧ expected D x ≤ C u) hr
  refine ⟨?_, hm, fun x => (rows x).2.2.1, fun x => (rows x).2.2.2⟩
  intro x y
  cases y
  · exact (rows x).2.1
  · exact (rows x).1

theorem middle_upper : Upper middle (1/6) := by
  apply upper_of_rows
  · norm_num [immediate, middle, mean_six, Tree.free, test, probeB, probeC]
  intro i j k
  cases i <;> cases j <;> cases k <;>
    norm_num [tail, expected, middle, mean_six, test, probeB, probeC,
      Tree.reads, Tree.seen, Tree.answer, hit, P, numerator, triple, C, F2, max_def]

theorem delayed_upper : Upper delayed 0 := by
  apply upper_of_rows
  · norm_num [immediate, delayed, mean_six, Tree.free, test, probeB, probeC]
  intro i j k
  cases i <;> cases j <;> cases k <;>
    norm_num [tail, expected, delayed, mean_six, test, probeB, probeC,
      Tree.reads, Tree.seen, Tree.answer, hit, P, numerator, triple, C, F2, max_def]

theorem greedy_upper : Upper greedy (1/3) := by
  apply upper_of_rows
  · norm_num [immediate, greedy, mean_six, Tree.free, test, probeC]
  intro i j k
  cases i <;> cases j <;> cases k <;>
    norm_num [tail, expected, greedy, mean_six, test, probeC,
      Tree.reads, Tree.seen, Tree.answer, hit, P, numerator, triple, C, F2, max_def]

/-! A real-valued mixture is itself a finite private draw. -/

section Mixture
variable {X : Type}

def mix (d e : Draw X) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) : Draw X where
  Seed := d.Seed ⊕ e.Seed
  law := {
    prob := Sum.elim (fun i => (1-p) * d.law.prob i) (fun i => p * e.law.prob i)
    nonneg := by
      rintro (i | i)
      · exact mul_nonneg (sub_nonneg.mpr hi) (d.law.nonneg i)
      · exact mul_nonneg lo (e.law.nonneg i)
    mass := by
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← mul_sum,
        d.law.mass, e.law.mass, mul_one, sub_add_cancel] }
  decode := Sum.elim d.decode e.decode

theorem mean_mix (d e : Draw X) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (f : X → ℝ) :
    (mix d e p lo hi).mean f = (1-p) * d.mean f + p * e.mean f := by
  unfold Draw.mean mix
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_sum]

end Mixture

/-- Interpolate on any segment where F2 is affine. -/
theorem Upper.mix_on {E : Algorithm} {u v w : ℝ} (hd : Upper D u) (he : Upper E v)
    (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1)
    (hw : (1-p)*u + p*v = w) (hf : (1-p)*F2 u + p*F2 v = F2 w) :
    Upper (mix D E p lo hi) w := by
  have hc : (1-p)*C u + p*C v = C w := by
    unfold C
    rw [← hf, ← hw]
    ring
  constructor
  · intro x y
    rw [mean_mix, hd.correct x y, he.correct x y]
    ring
  · unfold immediate
    rw [mean_mix]
    exact (congrArg₂ (fun a b : ℝ => (1-p)*a + p*b) hd.mass he.mass).trans hw
  · intro x
    unfold tail
    rw [mean_mix, ← hf]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd.second x) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (he.second x) lo)
  · intro x
    unfold expected
    rw [mean_mix, ← hc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd.cost x) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (he.cost x) lo)

theorem attainable (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1/3) :
    ∃ D : Algorithm, Upper D u := by
  rcases le_total u (1/6) with h | h
  · refine ⟨_, delayed_upper.mix_on middle_upper (6*u) (by linarith) (by linarith)
      (by ring) ?_⟩
    unfold F2
    rw [max_eq_left (show u - 1/6 ≤ 0 by linarith)]
    norm_num [max_def]
    ring
  · refine ⟨_, middle_upper.mix_on greedy_upper (6*u-1) (by linarith) (by linarith)
      (by ring) ?_⟩
    unfold F2
    rw [max_eq_right (show 0 ≤ u - 1/6 by linarith)]
    norm_num [max_def]
    ring

theorem feasible_iff (u : ℝ) :
    (∃ D : Algorithm, Exact P D ∧ immediate D = u) ↔ 0 ≤ u ∧ u ≤ 1/3 := by
  constructor
  · rintro ⟨D, h, rfl⟩
    exact feasible_range h
  · rintro ⟨lo, hi⟩
    obtain ⟨D, h⟩ := attainable u lo hi
    exact ⟨D, h.correct, h.mass⟩

/-! Attained extrema. The two minimizations below are independent. -/

theorem max_immediate :
    IsGreatest {u : ℝ | ∃ D : Algorithm, Exact P D ∧ immediate D = u} (1/3) := by
  refine ⟨⟨greedy, greedy_upper.correct, greedy_upper.mass⟩, ?_⟩
  rintro u ⟨E, h, rfl⟩
  exact (feasible_range h).2

theorem Upper.maxima {u : ℝ} (h : Upper D u) :
    IsGreatest (Set.range (tail D 1)) (F2 u) ∧
    IsGreatest (Set.range (expected D)) (C u) := by
  have ht := tail_lower h.correct
  have hc := cost_lower h.correct
  rw [h.mass] at ht hc
  constructor
  · refine ⟨⟨origin, le_antisymm (h.second origin) ht⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact h.second x
  · refine ⟨⟨origin, le_antisymm (h.cost origin) hc⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact h.cost x

/-- Values of the worst input for a specified objective, at exactly u. -/
def worstValues (u : ℝ) (f : Algorithm → Input → ℝ) : Set ℝ :=
  {m | ∃ D : Algorithm, Exact P D ∧ immediate D = u ∧ IsGreatest (Set.range (f D)) m}

theorem full_curve (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1/3) :
    IsLeast (worstValues u (fun D => tail D 1)) (F2 u) ∧
    IsLeast (worstValues u expected) (C u) := by
  obtain ⟨E, h⟩ := attainable u lo hi
  constructor
  · refine ⟨⟨E, h.correct, h.mass, h.maxima.1⟩, ?_⟩
    rintro m ⟨D, hd, rfl, hm⟩
    exact (tail_lower hd).trans (hm.2 ⟨origin, rfl⟩)
  · refine ⟨⟨E, h.correct, h.mass, h.maxima.2⟩, ?_⟩
    rintro m ⟨D, hd, rfl, hm⟩
    exact (cost_lower hd).trans (hm.2 ⟨origin, rfl⟩)

/-- In particular the same six-ticket witness meets both minima. -/
theorem middle_attained :
    ∃ D : Algorithm, Exact P D ∧ immediate D = 1/6 ∧
      IsGreatest (Set.range (tail D 1)) (1/3) ∧
      IsGreatest (Set.range (expected D)) (7/6) := by
  refine ⟨middle, middle_upper.correct, middle_upper.mass, ?_⟩
  convert middle_upper.maxima using 2 <;> norm_num [C, F2, max_def]

theorem endpoint_maxima :
    (IsGreatest (Set.range (tail delayed 1)) (1/3) ∧
     IsGreatest (Set.range (expected delayed)) (4/3)) ∧
    (IsGreatest (Set.range (tail greedy 1)) (2/3) ∧
     IsGreatest (Set.range (expected greedy)) (4/3)) := by
  constructor
  · convert delayed_upper.maxima using 2 <;> norm_num [C, F2, max_def]
  · convert greedy_upper.maxima using 2 <;> norm_num [C, F2, max_def]

theorem optimal_mass_iff (u : ℝ) :
    (∃ D : Algorithm, Exact P D ∧ immediate D = u ∧ ∀ x, expected D x ≤ 7/6) ↔ u = 1/6 := by
  constructor
  · rintro ⟨D, h, rfl, hb⟩
    have hc := (cost_lower h).trans (hb origin)
    rw [cost_abs] at hc
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
  · rintro rfl
    refine ⟨middle, middle_upper.correct, middle_upper.mass, fun x => ?_⟩
    exact (middle_upper.cost x).trans (by norm_num [C, F2, max_def])

/-! Why the separately optimized tails cannot be added. Group by the exact
set of distinct addresses, without assuming a fixed query order. -/

section SeenSets
variable {Q A Y : Type} [DecidableEq Q]

/-- Joint mass of a specified output and a specified set of addresses read. -/
def bySeen (d : Draw (Tree Q A Y)) (y : Y) (s : Finset Q) (x : Q → A) : ℝ :=
  d.mean fun T => if T.seen x = s then hit y (T.answer x) else 0

theorem bySeen_agree (d : Draw (Tree Q A Y)) (y : Y) (s : Finset Q) (x z : Q → A)
    (h : ∀ i ∈ s, x i = z i) : bySeen d y s x = bySeen d y s z := by
  apply congrArg d.mean
  funext T
  by_cases hx : T.seen x = s
  · obtain ⟨ha, hs⟩ := T.agree x z (hx.symm ▸ h)
    rw [ha, hs]
  · have hz : T.seen z ≠ s := by
      intro he
      have hs := (T.agree z x (by rw [he]; exact fun i hi => (h i hi).symm)).2
      exact hx (hs.symm.trans he)
    rw [if_neg hx, if_neg hz]

variable [Fintype Q]

theorem sum_bySeen {d : Draw (Tree Q A Y)} {p : (Q → A) → Y → ℝ}
    (h : Exact p d) (y : Y) (x : Q → A) :
    (∑ s : Finset Q, bySeen d y s x) = p x y := by
  unfold bySeen
  rw [Draw.mean_sum, ← h x y]
  apply congrArg d.mean
  funext T
  simp

theorem full_seen_bounds (d : Draw (Tree Q A Y)) (y : Y) (x : Q → A)
    {n : ℕ} (hn : n < Fintype.card Q) :
    0 ≤ bySeen d y univ x ∧ bySeen d y univ x ≤ tail d n x := by
  constructor
  · rw [← d.mean_const 0]
    apply d.mean_mono
    intro T
    split
    · exact (hit_bounds _ _).1
    · exact le_rfl
  · apply d.mean_mono
    intro T
    by_cases he : T.seen x = univ
    · have hp : n < T.reads x := by rw [Tree.reads, he, card_univ]; exact hn
      rw [if_pos he, if_pos hp]
      exact (hit_bounds _ _).2
    · rw [if_neg he]
      split <;> norm_num

end SeenSets

/-- Odd weight minus even weight, the negative of the sign convention in §2. -/
def contrast (f : Input → ℝ) : ℝ :=
  f (triple false false true) + f (triple false true false) +
  f (triple true false false) + f (triple true true true) -
  (f (triple false false false) + f (triple false true true) +
   f (triple true false true) + f (triple true true false))

theorem contrast_zero (f : Input → ℝ) (q : Addr)
    (h : ∀ x z : Input, (∀ i, i ≠ q → x i = z i) → f x = f z) : contrast f = 0 := by
  unfold contrast
  cases q with
  | a =>
    have e (j k) : f (triple false j k) = f (triple true j k) := by
      apply h
      intro i hi
      cases i <;> first | rfl | contradiction
    simp only [e]
    ring
  | b =>
    have e (i k) : f (triple i false k) = f (triple i true k) := by
      apply h
      intro j hj
      cases j <;> first | rfl | contradiction
    simp only [e]
    ring
  | c =>
    have e (i j) : f (triple i j false) = f (triple i j true) := by
      apply h
      intro k hk
      cases k <;> first | rfl | contradiction
    simp only [e]
    ring

theorem full_contrast (h : Exact P D) : contrast (bySeen D true univ) = 1/6 := by
  calc
    _ = ∑ s : Finset Addr, contrast (bySeen D true s) := by
      symm
      apply sum_eq_single_of_mem _ (mem_univ _)
      intro s _ hs
      have hm : ∃ q, q ∉ s := by
        by_contra hn
        apply hs
        apply univ_subset_iff.mp
        intro q _
        by_contra hq
        exact hn ⟨q, hq⟩
      obtain ⟨q, hq⟩ := hm
      apply contrast_zero _ q
      intro x z hx
      exact bySeen_agree _ _ _ _ _ (fun i hi => hx i (by rintro rfl; exact hq hi))
    _ = contrast (fun x => P x true) := by
      simp only [contrast, sum_sub_distrib, sum_add_distrib, sum_bySeen h]
    _ = 1/6 := by norm_num [contrast, P, numerator, triple]

/-- Some input always has positive third-query probability. -/
theorem third_tail (h : Exact P D) : ∃ x, 1/24 ≤ tail D 2 x := by
  have he := full_contrast h
  unfold contrast at he
  have hs (x : Input) := full_seen_bounds D true x (show 2 < Fintype.card Addr by decide)
  by_contra hn
  have hu (x : Input) : bySeen D true univ x < 1/24 :=
    (hs x).2.trans_lt (lt_of_not_ge (fun hv => hn ⟨x, hv⟩))
  linarith only [he, hu (triple false false true), hu (triple false true false),
    hu (triple true false false), hu (triple true true true),
    (hs (triple false false false)).1, (hs (triple false true true)).1,
    (hs (triple true false true)).1, (hs (triple true true false)).1]

/-- Even a bound on the third tail from a different exact policy costs
at least 1/24 too much when added to the first two optimal worst tails. -/
theorem separate_tails_gap {E : Algorithm} {v w : ℝ}
    (hd : Exact P D) (he : Exact P E)
    (hv : ∀ x, tail D 1 x ≤ v) (hw : ∀ x, tail E 2 x ≤ w) :
    C (immediate D) + 1/24 ≤ 1 - immediate D + v + w := by
  obtain ⟨x, hx⟩ := third_tail he
  unfold C
  linarith [(tail_lower hd).trans (hv origin), hx.trans (hw x)]

theorem tail_sum (D : Algorithm) (x : Input) :
    expected D x = tail D 0 x + tail D 1 x + tail D 2 x := by
  unfold expected tail
  rw [← Draw.mean_add, ← Draw.mean_add]
  apply congrArg D.mean
  funext T
  have hc : T.reads x ≤ 3 :=
    (card_le_univ (T.seen x)).trans_eq (show Fintype.card Addr = 3 by decide)
  have hs : T.reads x = 0 ∨ T.reads x = 1 ∨ T.reads x = 2 ∨ T.reads x = 3 := by omega
  rcases hs with h | h | h | h <;> norm_num [h]

/-- For every simultaneous optimizer, the input certifying the first two
bounds never needs the third read. By third_tail, some other input does. -/
theorem Upper.no_third_at_origin {u : ℝ} (h : Upper D u) : tail D 2 origin = 0 := by
  have ht := tail_lower h.correct
  have hc := cost_lower h.correct
  rw [h.mass] at ht hc
  have he := tail_sum D origin
  rw [first_tail, h.mass, le_antisymm (h.cost origin) hc,
    le_antisymm (h.second origin) ht] at he
  unfold C at he
  linarith

#print axioms capacity
#print axioms first_tail
#print axioms first_two
#print axioms formula
#print axioms positive
#print axioms normalized
#print axioms caps
#print axioms feasible_iff
#print axioms max_immediate
#print axioms yes_charge
#print axioms tail_lower
#print axioms cost_lower
#print axioms cost_abs
#print axioms unrestricted_lower
#print axioms greedy_lower
#print axioms middle_upper
#print axioms delayed_upper
#print axioms greedy_upper
#print axioms middle_attained
#print axioms endpoint_maxima
#print axioms attainable
#print axioms Upper.maxima
#print axioms full_curve
#print axioms optimal_mass_iff
#print axioms full_contrast
#print axioms third_tail
#print axioms separate_tails_gap
#print axioms tail_sum
#print axioms Upper.no_third_at_origin

end PrivateRead.BinaryGreedy
