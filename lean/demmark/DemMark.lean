import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The change of law at a common stop

The reader is deterministic given a tape. An observation increments the count.
Opening reveals a word, with no charge to that count. The first opening ends
the word-independent part of the path. An unopened return also ends it.
-/

noncomputable section
open scoped Classical
namespace DemMark

abbrev Draws := ℕ → ℝ
abbrev Flags := ℕ → Bool

def cons {α : Type} (a : α) (x : ℕ → α) : ℕ → α
  | 0 => a
  | i+1 => x i

def tail (x : Draws) : Draws := fun i => x (i+1)

def Agree (k : ℕ) (x y : Draws) : Prop := ∀ i < k, x i = y i

theorem Agree.shorten {k j : ℕ} {x y : Draws}
    (h : Agree k x y) (hj : j ≤ k) : Agree j x y :=
  fun i hi => h i (lt_of_lt_of_le hi hj)

inductive Trit where
  | neg | zero | pos
  deriving DecidableEq

def Trit.val : Trit → ℝ
  | .neg => -1
  | .zero => 0
  | .pos => 1

structure Record (α : Type) where
  n : ℕ
  result : α

def Record.step {α : Type} (r : Record α) : Record α := ⟨r.n + 1, r.result⟩

/-- All private randomness is fixed before evaluating a tree. The continuation
can use the entire word and can make further adaptive observations. -/
inductive Reader (W : Type) where
  | done (j : Trit)
  | draw (next : ℝ → Reader W)
  | access (next : W → Reader W)

variable {W : Type}

namespace Reader

def run : Reader W → W → Draws → Record Trit
  | .done j, _, _ => ⟨0, j⟩
  | .draw f, w, x => (run (f (x 0)) w (tail x)).step
  | .access f, w, x => run (f w) w x

/-- None records the first access. Some j records a return before access. -/
def stop : Reader W → Draws → Record (Option Trit)
  | .done j, _ => ⟨0, some j⟩
  | .draw f, x => (stop (f (x 0)) (tail x)).step
  | .access _, _ => ⟨0, none⟩

theorem stop_le (r : Reader W) (w : W) (x : Draws) :
    (r.stop x).n ≤ (r.run w x).n := by
  induction r generalizing x with
  | done => exact le_rfl
  | access => exact Nat.zero_le _
  | draw f ih => exact Nat.succ_le_succ (ih (x 0) (tail x))

theorem closed (r : Reader W) (w : W) (x : Draws) (j : Trit)
    (h : (r.stop x).result = some j) :
    (r.run w x).n = (r.stop x).n ∧ (r.run w x).result = j := by
  induction r generalizing x with
  | done => exact ⟨rfl, Option.some.inj h⟩
  | access => contradiction
  | draw f ih =>
    obtain ⟨hn, hj⟩ := ih (x 0) (tail x) h
    exact ⟨congrArg Nat.succ hn, hj⟩

theorem run_prefix (r : Reader W) (w : W) (x y : Draws)
    (h : Agree (r.run w x).n x y) : r.run w x = r.run w y := by
  induction r generalizing x y with
  | done => rfl
  | access f ih => exact ih w x y h
  | draw f ih =>
    have eq := h 0 (Nat.succ_pos _)
    have ha : Agree ((f (x 0)).run w (tail x)).n (tail x) (tail y) :=
      fun i hi => h (i+1) (Nat.succ_lt_succ hi)
    rw [run, run, ih (x 0) _ _ ha, eq]

theorem stop_prefix (r : Reader W) (x y : Draws)
    (h : Agree (r.stop x).n x y) : r.stop x = r.stop y := by
  induction r generalizing x y with
  | done => rfl
  | access => rfl
  | draw f ih =>
    have eq := h 0 (Nat.succ_pos _)
    have ha : Agree ((f (x 0)).stop (tail x)).n (tail x) (tail y) :=
      fun i hi => h (i+1) (Nat.succ_lt_succ hi)
    rw [stop, stop, ih (x 0) _ _ ha, eq]

/-- If the parent still draws at index k and the earlier draws match,
the child cannot have opened or returned at or before count k. -/
theorem still_drawing (r : Reader W) (x y : Draws) {k : ℕ}
    (h : Agree k x y) (hx : k < (r.stop x).n) : k < (r.stop y).n := by
  by_contra! hy
  have eq := r.stop_prefix y x (fun i hi => (h.shorten hy i hi).symm)
  rw [eq] at hy
  exact (not_lt_of_ge hy) hx

end Reader

/-- A maximum requires a witness. No empty prefix carries a mark. -/
def Maximum (x : Draws) (n : ℕ) (a : ℝ) : Prop :=
  (∃ i < n, |x i| = a) ∧ ∀ i < n, |x i| ≤ a

def Mark (r : Reader W) (a : ℝ) (u : ℕ) (x : Draws) : Prop :=
  (r.stop x).n ≤ u ∧ (r.stop x).result ≠ some .zero ∧ Maximum x (r.stop x).n a

def Late (r : Reader W) (u : ℕ) (x : Draws) : Prop := u < (r.stop x).n

def ind (E : Prop) : ℝ := if E then 1 else 0

theorem ind_nonneg (E : Prop) : 0 ≤ ind E := by
  unfold ind
  split <;> norm_num

theorem ind_mono {A B : Prop} (h : A → B) : ind A ≤ ind B := by
  unfold ind
  split_ifs <;> first | norm_num; done | tauto

/-- All flags, including later ones, replace the original observations. -/
def replace (a : ℝ) (x : Draws) (b : Flags) : Draws :=
  fun i => if b i then a else x i

def Hit (b : Flags) (lo len : ℕ) : Prop :=
  ∃ k, lo ≤ k ∧ k < lo + len ∧ b k = true

def First (b : Flags) (k : ℕ) : Prop := b k = true ∧ ∀ i < k, b i ≠ true

theorem first_hit {b : Flags} {n : ℕ} (h : Hit b 0 n) :
    ∃ k < n, First b k := by
  obtain ⟨i, _, hi, hb⟩ := h
  have ex : ∃ j, b j = true := ⟨i, hb⟩
  exact ⟨Nat.find ex, lt_of_le_of_lt (Nat.find_min' ex hb) (by simpa using hi),
    Nat.find_spec ex, fun _ hk => Nat.find_min ex hk⟩

theorem first_agree {b : Flags} {k : ℕ} (h : First b k) (a : ℝ) (x : Draws) :
    Agree k x (replace a x b) :=
  fun i hi => (if_neg (h.2 i hi)).symm

theorem unchanged (r : Reader W) (w : W) (x : Draws) (a : ℝ) (b : Flags)
    (h : ¬Hit b 0 (r.run w x).n) :
    r.run w x = r.run w (replace a x b) := by
  apply r.run_prefix
  intro i hi
  have hi' : b i ≠ true := fun hb => h ⟨i, Nat.zero_le _, by simpa using hi, hb⟩
  exact (if_neg hi').symm

/-- This flag occurs strictly after access, possibly on its very next draw.
Index k is zero based. The parent has already made k observations. -/
def After (r : Reader W) (w : W) (x : Draws) (b : Flags) : Prop :=
  (r.stop x).result = none ∧
    ∃ k < (r.run w x).n, First b k ∧ (r.stop x).n ≤ k

theorem after_hit {r : Reader W} {w : W} {x : Draws} {b : Flags}
    (h : After r w x b) :
    Hit b (r.stop x).n ((r.run w x).n - (r.stop x).n) := by
  obtain ⟨_, k, hk, hf, hs⟩ := h
  exact ⟨k, hs, by omega, hf.1⟩

/-- Before the first access on the parent, the flagged draw must actually be
seen at the child's common stop. Only an upper bound through u is used. -/
theorem before_mark (r : Reader W) (w : W) (x : Draws) (a : ℝ) (b : Flags)
    {u k : ℕ} (ha : 0 ≤ a) (hx : ∀ i < u, |x i| ≤ a)
    (hf : First b k) (hk : k < (r.stop x).n)
    (hu : ¬Late r u (replace a x b))
    (hj : (r.run w (replace a x b)).result ≠ .zero) :
    Mark r a u (replace a x b) := by
  have hs := r.still_drawing x _ (first_agree hf a x) hk
  have hn := le_of_not_gt (show ¬u < (r.stop (replace a x b)).n from hu)
  refine ⟨hn, fun hz => hj (r.closed w _ .zero hz).2, ⟨k, hs, ?_⟩, ?_⟩
  · simp [replace, hf.1, abs_of_nonneg ha]
  · intro i hi
    unfold replace
    split
    · exact le_of_eq (abs_of_nonneg ha)
    · exact hx i (lt_of_lt_of_le hi hn)

theorem cover (r : Reader W) (w : W) (x : Draws) (a : ℝ) (b : Flags)
    {u : ℕ} (ha : 0 ≤ a) (hx : ∀ i < u, |x i| ≤ a)
    (hh : Hit b 0 (r.run w x).n)
    (hj : (r.run w (replace a x b)).result ≠ .zero) :
    After r w x b ∨ Mark r a u (replace a x b) ∨ Late r u (replace a x b) := by
  obtain ⟨k, hk, hf⟩ := first_hit hh
  by_cases hs : k < (r.stop x).n
  · right
    by_cases hu : Late r u (replace a x b)
    · exact Or.inr hu
    · exact Or.inl (before_mark r w x a b ha hx hf hs hu hj)
  · left
    refine ⟨?_, k, hk, hf, le_of_not_gt hs⟩
    cases he : (r.stop x).result with
    | none => rfl
    | some j => exact (hs ((r.closed w x j he).1 ▸ hk)).elim

theorem ind_cover {A B C : Prop} (h : A ∨ B ∨ C) :
    (1 : ℝ) ≤ ind A + ind B + ind C := by
  have hA := ind_nonneg A
  have hB := ind_nonneg B
  have hC := ind_nonneg C
  rcases h with h | h | h
  · rw [show ind A = 1 from if_pos h]
    linarith
  · rw [show ind B = 1 from if_pos h]
    linarith
  · rw [show ind C = 1 from if_pos h]
    linarith

/-- Only a negative parent can raise the difference by disappearing. A
positive parent cannot contribute a positive difference, even after access. -/
theorem signed_path (r : Reader W) (w : W) (x : Draws) (a : ℝ) (b : Flags)
    {u : ℕ} (ha : 0 ≤ a) (hx : ∀ i < u, |x i| ≤ a) :
    (r.run w (replace a x b)).result.val - (r.run w x).result.val ≤
      ind (Mark r a u (replace a x b)) + ind (Late r u (replace a x b)) +
      (ind ((r.run w x).result = .neg) * ind (Hit b 0 (r.run w x).n) +
       ind ((r.run w x).result ≠ .pos) * ind (After r w x b)) := by
  have hm := ind_nonneg (Mark r a u (replace a x b))
  have hl := ind_nonneg (Late r u (replace a x b))
  have ho := ind_nonneg (After r w x b)
  by_cases hh : Hit b 0 (r.run w x).n
  · rw [show ind (Hit b 0 (r.run w x).n) = 1 from if_pos hh]
    have hb : (r.run w (replace a x b)).result.val ≤
        ind (After r w x b) + ind (Mark r a u (replace a x b)) +
        ind (Late r u (replace a x b)) := by
      cases he : (r.run w (replace a x b)).result with
      | neg => simp only [Trit.val]; linarith
      | zero => simp only [Trit.val]; linarith
      | pos => exact ind_cover (cover r w x a b ha hx hh (by simp [he]))
    cases (r.run w x).result with
    | neg => simp [Trit.val, ind] at hb ⊢; linarith
    | zero => simp [Trit.val, ind] at hb ⊢; linarith
    | pos =>
      have h1 : (r.run w (replace a x b)).result.val ≤ 1 := by
        cases (r.run w (replace a x b)).result <;> norm_num [Trit.val]
      simp [Trit.val, ind] at hm hl h1 ⊢
      linarith
  · have he := unchanged r w x a b hh
    rw [← he, sub_self]
    exact add_nonneg (add_nonneg hm hl) (add_nonneg
      (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (mul_nonneg (ind_nonneg _) ho))

/-! ## Finite laws with real weights

The experiment can have repeated atoms. A rate is the weight on the left
branch. Iterated independent draws will use only these two constructors.
-/

structure Rate where
  q : ℝ
  lower : 0 ≤ q
  upper : q ≤ 1

inductive Law (α : Type) where
  | atom (z : α)
  | mix (p : Rate) (left right : Law α)

namespace Law
variable {α β : Type}

def E : Law α → (α → ℝ) → ℝ
  | .atom z, f => f z
  | .mix p l r, f => p.q * l.E f + (1 - p.q) * r.E f

def bind : Law α → (α → Law β) → Law β
  | .atom z, g => g z
  | .mix p l r, g => .mix p (l.bind g) (r.bind g)

theorem E_bind (P : Law α) (g : α → Law β) (f : β → ℝ) :
    (P.bind g).E f = P.E (fun x => (g x).E f) := by
  induction P <;> simp_all only [bind, E]

theorem E_const (P : Law α) (c : ℝ) : P.E (fun _ => c) = c := by
  induction P <;> simp_all only [E]
  ring

theorem E_add (P : Law α) (f g : α → ℝ) :
    P.E (fun x => f x + g x) = P.E f + P.E g := by
  induction P <;> simp_all only [E]
  ring

theorem E_sub (P : Law α) (f g : α → ℝ) :
    P.E (fun x => f x - g x) = P.E f - P.E g := by
  induction P <;> simp_all only [E]
  ring

theorem E_mul (P : Law α) (c : ℝ) (f : α → ℝ) :
    P.E (fun x => c * f x) = c * P.E f := by
  induction P <;> simp_all only [E]
  ring

/-- Support restriction. Ignore branches with zero probability. -/
def All : Law α → (α → Prop) → Prop
  | .atom z, H => H z
  | .mix p l r, H => (0 < p.q → l.All H) ∧ (p.q < 1 → r.All H)

theorem all_bind (P : Law α) (g : α → Law β) (H : β → Prop) :
    (P.bind g).All H ↔ P.All (fun z => (g z).All H) := by
  induction P <;> simp_all only [All, bind]

theorem All.imp {P : Law α} {H K : α → Prop} (h : P.All H)
    (hk : ∀ x, H x → K x) : P.All K := by
  induction P with
  | atom z => exact hk z h
  | mix p l r il ir => exact ⟨fun hl => il (h.1 hl), fun hr => ir (h.2 hr)⟩

theorem mono_on {P : Law α} {H : α → Prop} {f g : α → ℝ}
    (h : P.All H) (le : ∀ x, H x → f x ≤ g x) : P.E f ≤ P.E g := by
  induction P with
  | atom z => exact le z h
  | mix p l r il ir =>
    rw [E, E]
    apply add_le_add
    · rcases p.lower.eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (il (h.1 hp)) hp.le
    · rcases p.upper.eq_or_lt with hz | hp
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (ir (h.2 hp)) (sub_nonneg.mpr hp.le)

theorem mono (P : Law α) {f g : α → ℝ}
    (le : ∀ x, f x ≤ g x) : P.E f ≤ P.E g := by
  induction P with
  | atom z => exact le z
  | mix p l r il ir =>
    exact add_le_add (mul_le_mul_of_nonneg_left il p.lower)
      (mul_le_mul_of_nonneg_left ir (sub_nonneg.mpr p.upper))

theorem nonneg (P : Law α) {f : α → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.E f := by
  simpa only [E_const] using P.mono (f := fun _ => 0) h

/-- Only the first d entries are sampled. The tail is the fixed pad value. -/
def iid (P : Law α) (pad : α) : ℕ → Law (ℕ → α)
  | 0 => .atom (fun _ => pad)
  | d+1 => P.bind fun z => (iid P pad d).bind fun x => .atom (cons z x)

theorem iid_step (P : Law α) (pad : α) (d : ℕ) (f : (ℕ → α) → ℝ) :
    (P.iid pad (d+1)).E f =
      P.E (fun z => (P.iid pad d).E fun x => f (cons z x)) := by
  simp only [iid, E_bind, E]

theorem iid_all {P : Law α} {H : α → Prop} (h : P.All H) (pad : α) (d : ℕ) :
    (P.iid pad d).All (fun x => ∀ i < d, H (x i)) := by
  induction d with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ d ih =>
    rw [iid, all_bind]
    apply h.imp
    intro z hz
    rw [all_bind]
    apply ih.imp
    intro x hx i hi
    cases i with
    | zero => exact hz
    | succ i => exact hx i (Nat.lt_of_succ_lt_succ hi)

end Law

def biased (P : Law ℝ) (p : Rate) (a : ℝ) : Law ℝ := .mix p (.atom a) P

def flags (p : Rate) (d : ℕ) : Law Flags :=
  (Law.mix p (.atom true) (.atom false)).iid false d

theorem flags_step (p : Rate) (d : ℕ) (f : Flags → ℝ) :
    (flags p (d+1)).E f =
      p.q * (flags p d).E (fun b => f (cons true b)) +
      (1 - p.q) * (flags p d).E (fun b => f (cons false b)) := by
  unfold flags
  rw [Law.iid_step]
  rfl

theorem flag_le (p : Rate) (d i : ℕ) :
    (flags p d).E (fun b => ind (b i = true)) ≤ p.q := by
  induction d generalizing i with
  | zero => simpa [flags, Law.iid, Law.E, ind] using p.lower
  | succ d ih =>
    rw [flags_step]
    cases i with
    | zero => simp [cons, ind, Law.E_const]
    | succ i =>
      simp only [cons]
      linarith only [ih i]

theorem hit_le (p : Rate) (d lo len : ℕ) :
    (flags p d).E (fun b => ind (Hit b lo len)) ≤ len * p.q := by
  induction len with
  | zero =>
    have h : ∀ b : Flags, ¬Hit b lo 0 := by
      rintro b ⟨i, hi, hi', _⟩
      omega
    simp [ind, h, Law.E_const]
  | succ n ih =>
    have h := (flags p d).mono (f := fun b => ind (Hit b lo (n+1)))
      (g := fun b => ind (Hit b lo n) + ind (b (lo+n) = true)) (by
        intro b
        dsimp only
        by_cases he : Hit b lo (n+1)
        · rw [show ind (Hit b lo (n+1)) = 1 from if_pos he]
          obtain ⟨i, hl, hu, hi⟩ := he
          by_cases hi' : i < lo + n
          · rw [show ind (Hit b lo n) = 1 from if_pos ⟨i, hl, hi', hi⟩]
            exact le_add_of_nonneg_right (ind_nonneg _)
          · have heq : i = lo+n := by omega
            rw [heq] at hi
            rw [show ind (b (lo+n) = true) = 1 from if_pos hi]
            exact le_add_of_nonneg_left (ind_nonneg _)
        · rw [show ind (Hit b lo (n+1)) = 0 from if_neg he]
          exact add_nonneg (ind_nonneg _) (ind_nonneg _))
    rw [Law.E_add] at h
    rw [Nat.cast_succ, add_mul, one_mul]
    exact h.trans (add_le_add ih (flag_le p d _))

theorem replace_cons (a z : ℝ) (x : Draws) (s : Bool) (b : Flags) :
    replace a (cons z x) (cons s b) = cons (if s then a else z) (replace a x b) := by
  funext i
  cases i <;> rfl

/-- Exact law of the entire modified array, even for a statistic which
looks beyond the common stop. Both arrays have a zero tail after d. -/
theorem replacement_law (P : Law ℝ) (p : Rate) (a : ℝ) (d : ℕ) (f : Draws → ℝ) :
    (P.iid 0 d).E (fun x => (flags p d).E fun b => f (replace a x b)) =
      ((biased P p a).iid 0 d).E f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [Law.iid_step, Law.iid_step]
    simp only [flags_step, replace_cons, Bool.false_eq_true, if_true, if_false,
      Law.E_add, Law.E_mul, Law.E_const]
    have step (z : ℝ) := ih (fun x => f (cons z x))
    simp only [step, biased, Law.E]

/-- Only lost negative returns can increase the signed gap. -/
def negativeCost (r : Reader W) (w : W) (x : Draws) : ℝ :=
  ind ((r.run w x).result = .neg) * ((r.run w x).n : ℝ)

/-- This interval excludes every observation up to access and vanishes
on unopened completions. -/
def postCost (r : Reader W) (w : W) (x : Draws) : ℝ :=
  ind ((r.run w x).result ≠ .pos) * (((r.run w x).n - (r.stop x).n : ℕ) : ℝ)

def loss (r : Reader W) (w : W) (x : Draws) : ℝ :=
  negativeCost r w x + postCost r w x

def bill (r : Reader W) (w : W) (x : Draws) : ℝ :=
  ((r.run w x).n : ℝ) *
    (ind ((r.run w x).result ≠ .zero) + ind ((r.stop x).result = none))

theorem loss_le_bill (r : Reader W) (w : W) (x : Draws) :
    loss r w x ≤ bill r w x := by
  unfold loss negativeCost postCost bill
  rw [mul_add, mul_comm _ (ind _), mul_comm _ (ind _)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (ind_mono (by intro h; simp [h])) (Nat.cast_nonneg _)
  · cases h : (r.stop x).result with
    | some j => simp [(r.closed w x j h).1, ind]
    | none =>
      have hi : ind ((r.run w x).result ≠ .pos) ≤ ind ((none : Option Trit) = none) :=
        ind_mono fun _ => rfl
      exact mul_le_mul hi (Nat.cast_le.mpr (Nat.sub_le _ _))
        (Nat.cast_nonneg _) (ind_nonneg _)

/-- First average over the independent replacement flags, holding the entire
parent path fixed. No estimate on the child's observation count appears. -/
theorem fixed_parent (r : Reader W) (w : W) (x : Draws) (p : Rate) (a : ℝ)
    (d u : ℕ) (ha : 0 ≤ a) (hx : ∀ i < u, |x i| ≤ a) :
    (flags p d).E (fun b => (r.run w (replace a x b)).result.val) -
        (r.run w x).result.val ≤
      (flags p d).E (fun b => ind (Mark r a u (replace a x b))) +
      (flags p d).E (fun b => ind (Late r u (replace a x b))) + p.q * loss r w x := by
  have h := (flags p d).mono (fun b => signed_path r w x a b ha hx)
  simp only [Law.E_sub, Law.E_add, Law.E_const, Law.E_mul] at h
  refine h.trans (add_le_add le_rfl ?_)
  have ho := ((flags p d).mono (fun b => ind_mono
    (after_hit (r := r) (w := w) (x := x) (b := b)))).trans (hit_le _ _ _ _)
  unfold loss negativeCost postCost
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (hit_le p d 0 (r.run w x).n) (ind_nonneg _))
    (mul_le_mul_of_nonneg_left ho (ind_nonneg _))).trans ?_
  exact le_of_eq (by ring)

theorem bound_nonneg {P : Law ℝ} {a : ℝ} (h : P.All (fun z => |z| ≤ a)) : 0 ≤ a := by
  induction P with
  | atom z => exact (abs_nonneg z).trans h
  | mix p _ _ il ir =>
    rcases p.lower.eq_or_lt with hp | hp
    · exact ir (h.2 (by rw [← hp]; exact zero_lt_one))
    · exact il (h.1 hp)

theorem local_tree (r : Reader W) (w : W) (P : Law ℝ) (p : Rate) (a : ℝ)
    (d u : ℕ) (hu : u ≤ d) (hx : P.All (fun z => |z| ≤ a)) :
    ((biased P p a).iid 0 d).E (fun y => (r.run w y).result.val) -
        (P.iid 0 d).E (fun x => (r.run w x).result.val) ≤
      ((biased P p a).iid 0 d).E (fun y => ind (Mark r a u y)) +
      ((biased P p a).iid 0 d).E (fun y => ind (Late r u y)) +
      p.q * (P.iid 0 d).E (loss r w) := by
  have h := Law.mono_on (Law.iid_all hx 0 d) (fun x h =>
    fixed_parent r w x p a d u (bound_nonneg hx) (fun i hi => h i (lt_of_lt_of_le hi hu)))
  rw [Law.E_sub, Law.E_add, Law.E_add, Law.E_mul] at h
  rw [← replacement_law, ← replacement_law P p a d (fun y => ind (Mark r a u y)),
      ← replacement_law P p a d (fun y => ind (Late r u y))]
  exact h

/-! ## Averaging along an independent tape

One tape atom can store the reader's private coins and all suppliers' words.
The distribution of the tape stays fixed as the supplier selector changes.
-/

variable {Ω : Type}

def avg (T : Law Ω) (P : Law ℝ) (d : ℕ) (f : Ω → Draws → ℝ) : ℝ :=
  T.E fun t => (P.iid 0 d).E (f t)

def score (R : Ω → Reader W) (w : Ω → W) (t : Ω) (x : Draws) : ℝ :=
  ((R t).run (w t) x).result.val

def marked (R : Ω → Reader W) (a : ℝ) (u : ℕ) (t : Ω) (x : Draws) : ℝ :=
  ind (Mark (R t) a u x)

def late (R : Ω → Reader W) (u : ℕ) (t : Ω) (x : Draws) : ℝ :=
  ind (Late (R t) u x)

def overrun (R : Ω → Reader W) (v : Ω → W) (u : ℕ) (t : Ω) (x : Draws) : ℝ :=
  ind (u < ((R t).run (v t) x).n)

theorem avg_mono {T : Law Ω} {P : Law ℝ} {d : ℕ} {f g : Ω → Draws → ℝ}
    (h : ∀ t x, f t x ≤ g t x) : avg T P d f ≤ avg T P d g :=
  T.mono fun t => (P.iid 0 d).mono (h t)

theorem avg_nonneg {T : Law Ω} {P : Law ℝ} {d : ℕ} {f : Ω → Draws → ℝ}
    (h : ∀ t x, 0 ≤ f t x) : 0 ≤ avg T P d f :=
  T.nonneg fun t => (P.iid 0 d).nonneg (h t)

/-- The local signed gap with a common supplier on both laws. -/
theorem signed_gap (T : Law Ω) (R : Ω → Reader W) (w : Ω → W)
    (P : Law ℝ) (p : Rate) (a : ℝ) (d u : ℕ)
    (hu : u ≤ d) (hx : P.All (fun z => |z| ≤ a)) :
    avg T (biased P p a) d (score R w) - avg T P d (score R w) ≤
      avg T (biased P p a) d (marked R a u) + avg T (biased P p a) d (late R u) +
      p.q * avg T P d (fun t => loss (R t) (w t)) := by
  have h := T.mono (fun t => local_tree (R t) (w t) P p a d u hu hx)
  rw [Law.E_sub, Law.E_add, Law.E_add, Law.E_mul] at h
  exact h

/-- The parent charge as written in §7, including all parent successes and
all openings. This version discards the two directional savings. -/
theorem section_seven_gap (T : Law Ω) (R : Ω → Reader W) (w : Ω → W)
    (P : Law ℝ) (p : Rate) (a : ℝ) (d u : ℕ)
    (hu : u ≤ d) (hx : P.All (fun z => |z| ≤ a)) :
    avg T (biased P p a) d (score R w) - avg T P d (score R w) ≤
      avg T (biased P p a) d (marked R a u) + avg T (biased P p a) d (late R u) +
      p.q * avg T P d (fun t => bill (R t) (w t)) :=
  (signed_gap T R w P p a d u hu hx).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (avg_mono fun t x => loss_le_bill (R t) (w t) x) p.lower))

/-! ## Transport through a prefix

We prove the exponent u for decisions made with at most u draws. Two
experiments may store different numbers of unused observations.
-/

def LocalAt (u : ℕ) (f : Draws → ℝ) : Prop :=
  ∀ x y, Agree u x y → f x = f y

theorem mark_forward (r : Reader W) (a : ℝ) (u : ℕ) (x y : Draws)
    (h : Agree u x y) (hm : Mark r a u x) : Mark r a u y := by
  have he := r.stop_prefix x y (h.shorten hm.1)
  unfold Mark
  rw [← he]
  obtain ⟨hn, hj, ⟨i, hi, hi'⟩, hb⟩ := hm
  refine ⟨hn, hj, ⟨i, hi, ?_⟩, ?_⟩
  · rw [← h.shorten hn i hi, hi']
  · intro j hj'
    rw [← h.shorten hn j hj']
    exact hb j hj'

theorem mark_local (r : Reader W) (a : ℝ) (u : ℕ) :
    LocalAt u (fun x => ind (Mark r a u x)) := by
  intro x y h
  exact congrArg ind (propext ⟨mark_forward r a u x y h,
    mark_forward r a u y x (fun i hi => (h i hi).symm)⟩)

theorem late_local (r : Reader W) (u : ℕ) :
    LocalAt u (fun x => ind (Late r u x)) := by
  intro x y h
  exact congrArg ind (propext ⟨r.still_drawing x y h,
    r.still_drawing y x (k := u) (fun i hi => (h i hi).symm)⟩)

theorem cons_local {u : ℕ} {f : Draws → ℝ} (h : LocalAt (u+1) f) (z : ℝ) :
    LocalAt u (fun x => f (cons z x)) := by
  intro x y he
  apply h
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact he i (Nat.lt_of_succ_lt_succ hi)

theorem truncate_iid (P : Law ℝ) {u d : ℕ} {f : Draws → ℝ}
    (hu : u ≤ d) (h : LocalAt u f) :
    (P.iid 0 d).E f = (P.iid 0 u).E f := by
  induction u generalizing d f with
  | zero =>
    have he : f = fun _ => f (fun _ => 0) :=
      funext fun x => h x _ (fun i hi => (Nat.not_lt_zero i hi).elim)
    conv => lhs; rw [he, Law.E_const]
    rfl
  | succ u ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Law.iid_step, Law.iid_step]
      exact congrArg P.E (funext fun z => ih (Nat.le_of_succ_le_succ hu) (cons_local h z))

/-- Single-draw comparison. The order of the arguments is target, source. -/
def Dominates (Q P : Law ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : ℝ → ℝ, (∀ z, 0 ≤ f z) → c * P.E f ≤ Q.E f

theorem Dominates.refl (P : Law ℝ) : Dominates P P 1 :=
  ⟨zero_le_one, fun _ _ => by rw [one_mul]⟩

theorem Dominates.trans {Q P S : Law ℝ} {c e : ℝ}
    (h : Dominates Q P c) (g : Dominates P S e) : Dominates Q S (c * e) := by
  refine ⟨mul_nonneg h.1 g.1, fun f hf => ?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (g.2 f hf) h.1).trans (h.2 f hf)

/-- Adding an atom retains the old law with weight 1 - q. Used for both
positive bias and the subsequent compensating negative atom. -/
theorem keep (P : Law ℝ) (p : Rate) (a : ℝ) :
    Dominates (biased P p a) P (1 - p.q) := by
  refine ⟨sub_nonneg.mpr p.upper, fun f hf => ?_⟩
  exact le_add_of_nonneg_left (mul_nonneg p.lower (hf a))

theorem Dominates.iid {Q P : Law ℝ} {c : ℝ} (h : Dominates Q P c)
    (u : ℕ) (f : Draws → ℝ) (hf : ∀ x, 0 ≤ f x) :
    c ^ u * (P.iid 0 u).E f ≤ (Q.iid 0 u).E f := by
  induction u generalizing f with
  | zero => simp [Law.iid, Law.E]
  | succ u ih =>
    rw [pow_succ', mul_assoc, Law.iid_step, Law.iid_step, ← Law.E_mul]
    refine (mul_le_mul_of_nonneg_left ?_ h.1).trans
      (h.2 (fun z => (Q.iid 0 u).E fun x => f (cons z x))
        (fun z => Law.nonneg _ fun x => hf _))
    apply P.mono
    intro z
    exact ih (fun x => f (cons z x)) (fun x => hf _)

theorem prefix_transfer (T : Law Ω) {Q P : Law ℝ} {c : ℝ}
    (h : Dominates Q P c) {u d e : ℕ} (hd : u ≤ d) (he : u ≤ e)
    (f : Ω → Draws → ℝ) (hl : ∀ t, LocalAt u (f t)) (hf : ∀ t x, 0 ≤ f t x) :
    c ^ u * avg T P d f ≤ avg T Q e f := by
  unfold avg
  rw [← Law.E_mul]
  apply T.mono
  intro t
  dsimp only
  rw [truncate_iid P hd (hl t), truncate_iid Q he (hl t)]
  exact h.iid u (f t) (hf t)

theorem transfer_mark (T : Law Ω) (R : Ω → Reader W) (a : ℝ)
    {Q P : Law ℝ} {c : ℝ} (h : Dominates Q P c)
    {u d e : ℕ} (hd : u ≤ d) (he : u ≤ e) :
    c ^ u * avg T P d (marked R a u) ≤ avg T Q e (marked R a u) :=
  prefix_transfer T h hd he _ (fun t => mark_local (R t) a u) (fun _ _ => ind_nonneg _)

/-- The comparison word v is arbitrary. Only its run under the comparison
law I is charged, even if a different word drove the biased experiment. -/
theorem transfer_late (T : Law Ω) (R : Ω → Reader W) (v : Ω → W)
    {I D : Law ℝ} {s : ℝ} (h : Dominates I D s)
    {u d e : ℕ} (hd : u ≤ d) (he : u ≤ e) :
    s ^ u * avg T D d (late R u) ≤ avg T I e (overrun R v u) := by
  refine (prefix_transfer T h hd he (late R u)
    (fun t => late_local (R t) u) (fun _ _ => ind_nonneg _)).trans ?_
  exact avg_mono fun t x => ind_mono fun hl =>
    lt_of_lt_of_le hl ((R t).stop_le (v t) x)

/-- M is the final law and I the intended comparison law for this level.
No division or positivity of either retention factor is needed. -/
theorem combine (T : Law Ω) (R : Ω → Reader W) (w v : Ω → W)
    (P I M : Law ℝ) (p : Rate) (a : ℝ) (d e g u : ℕ)
    (hd : u ≤ d) (he : u ≤ e) (hg : u ≤ g)
    (hx : P.All (fun z => |z| ≤ a))
    {c s : ℝ} (hM : Dominates M (biased P p a) c)
    (hI : Dominates I (biased P p a) s) :
    c ^ u * (s ^ u * (avg T (biased P p a) d (score R w) - avg T P d (score R w) -
      p.q * avg T P d (fun t => loss (R t) (w t))) -
      avg T I e (overrun R v u)) ≤ s ^ u * avg T M g (marked R a u) := by
  have h := signed_gap T R w P p a d u hd hx
  have hm := transfer_mark T R a hM hd hg
  have hl := transfer_late T R v hI hd he
  have hc := pow_nonneg hM.1 u
  have hs := pow_nonneg hI.1 u
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hc hs),
    mul_le_mul_of_nonneg_left hm hs, mul_le_mul_of_nonneg_left hl hc]

/-! ## Removing the array length

A payoff reads the common-stop record and the full return record. Evaluate
it by drawing from P only when the reader asks. A maximum is evaluated
separately on u genuine observations, since it is local to that prefix.
-/

abbrev Pay := Record (Option Trit) → Record Trit → ℝ

def observe (r : Reader W) (w : W) (F : Pay) (x : Draws) : ℝ :=
  F (r.stop x) (r.run w x)

def Reader.eval (P : Law ℝ) : Reader W → W → Pay → ℝ
  | .done j, _, F => F ⟨0, some j⟩ ⟨0, j⟩
  | .draw f, w, F => P.E fun z => Reader.eval P (f z) w fun s o => F s.step o.step
  | .access f, w, F => Reader.eval P (f w) w fun _ o => F ⟨0, none⟩ o

def expect (T : Law Ω) (R : Ω → Reader W) (P : Law ℝ) (w : Ω → W) (F : Pay) : ℝ :=
  T.E fun t => (R t).eval P (w t) F

theorem Law.stable {α : Type} (P : Law α) (f : α → ℕ → ℝ) (g : α → ℝ)
    (h : ∀ z, ∃ m, ∀ n ≥ m, f z n = g z) :
    ∃ m, ∀ n ≥ m, P.E (fun z => f z n) = P.E g := by
  induction P with
  | atom z => exact h z
  | mix p l r il ir =>
    obtain ⟨u, hu⟩ := il
    obtain ⟨v, hv⟩ := ir
    refine ⟨max u v, fun n hn => ?_⟩
    rw [Law.E, Law.E, hu n (le_trans (le_max_left _ _) hn),
      hv n (le_trans (le_max_right _ _) hn)]

/-- The tree may have different observation depths on every branch.
Finiteness of each law gives eventual exactness, with no numerical bound
on the running time under an unintended word. -/
theorem Reader.stable (P : Law ℝ) (r : Reader W) (w : W) (F : Pay) :
    ∃ m, ∀ n ≥ m, (P.iid 0 n).E (observe r w F) = r.eval P w F := by
  induction r generalizing F with
  | done j =>
    refine ⟨0, fun n _ => ?_⟩
    exact Law.E_const _ (F ⟨0, some j⟩ ⟨0, j⟩)
  | access _ ih =>
    exact ih w (fun _ o => F ⟨0, none⟩ o)
  | draw f ih =>
    let G : Pay := fun s o => F s.step o.step
    obtain ⟨m, hm⟩ := P.stable
      (fun z n => (P.iid 0 n).E (observe (f z) w G))
      (fun z => (f z).eval P w G) (fun z => ih z G)
    refine ⟨m+1, ?_⟩
    rintro (_ | n) hn
    · omega
    · rw [Law.iid_step, Reader.eval]
      exact hm n (Nat.le_of_succ_le_succ hn)

theorem stable (T : Law Ω) (R : Ω → Reader W) (P : Law ℝ) (w : Ω → W) (F : Pay) :
    ∃ m, ∀ n ≥ m, avg T P n (fun t => observe (R t) (w t) F) = expect T R P w F :=
  T.stable (fun t n => (P.iid 0 n).E (observe (R t) (w t) F))
    (fun t => (R t).eval P (w t) F) (fun t => Reader.stable P (R t) (w t) F)

def signedPay : Pay := fun _ o => o.result.val

def lossPay : Pay := fun s o =>
  ind (o.result = .neg) * (o.n : ℝ) +
  ind (o.result ≠ .pos) * ((o.n - s.n : ℕ) : ℝ)

def billPay : Pay := fun s o =>
  (o.n : ℝ) * (ind (o.result ≠ .zero) + ind (s.result = none))

def tailPay (u : ℕ) : Pay := fun _ o => ind (u < o.n)

theorem avg_truncate (T : Law Ω) (P : Law ℝ) {u d : ℕ} (hd : u ≤ d)
    (f : Ω → Draws → ℝ) (hl : ∀ t, LocalAt u (f t)) :
    avg T P d f = avg T P u f :=
  congrArg T.E (funext fun t => truncate_iid P hd (hl t))

/-- The four-term inequality before any transfer, for actual draw-by-draw
runs. In particular, no stopping-time bound on the child is a hypothesis. -/
theorem exact_gap (T : Law Ω) (R : Ω → Reader W) (w : Ω → W)
    (P : Law ℝ) (p : Rate) (a : ℝ) (u : ℕ) (hx : P.All (fun z => |z| ≤ a)) :
    expect T R (biased P p a) w signedPay - expect T R P w signedPay ≤
      avg T (biased P p a) u (marked R a u) + avg T (biased P p a) u (late R u) +
      p.q * expect T R P w lossPay := by
  obtain ⟨i, hi⟩ := stable T R (biased P p a) w signedPay
  obtain ⟨j, hj⟩ := stable T R P w signedPay
  obtain ⟨k, hk⟩ := stable T R P w lossPay
  let d := u + i + j + k
  have hd : u ≤ d := by dsimp [d]; omega
  rw [← hi d (by dsimp [d]; omega), ← hj d (by dsimp [d]; omega),
      ← hk d (by dsimp [d]; omega),
      ← avg_truncate T _ hd (marked R a u) (fun t => mark_local (R t) a u),
      ← avg_truncate T _ hd (late R u) (fun t => late_local (R t) u)]
  exact signed_gap T R w P p a d u hd hx

/-- Direct finite-experiment version. Only the common maximum needs a
prefix length. All other quantities use the reader's actual requests. -/
theorem exact_combine (T : Law Ω) (R : Ω → Reader W) (w v : Ω → W)
    (P I M : Law ℝ) (p : Rate) (a : ℝ) (u : ℕ) (hx : P.All (fun z => |z| ≤ a))
    {c s : ℝ} (hM : Dominates M (biased P p a) c)
    (hI : Dominates I (biased P p a) s) :
    c ^ u * (s ^ u * (expect T R (biased P p a) w signedPay -
      expect T R P w signedPay - p.q * expect T R P w lossPay) -
      expect T R I v (tailPay u)) ≤ s ^ u * avg T M u (marked R a u) := by
  obtain ⟨i, hi⟩ := stable T R (biased P p a) w signedPay
  obtain ⟨j, hj⟩ := stable T R P w signedPay
  obtain ⟨k, hk⟩ := stable T R P w lossPay
  obtain ⟨l, hl⟩ := stable T R I v (tailPay u)
  let d := u + i + j + k
  rw [← hi d (by dsimp [d]; omega), ← hj d (by dsimp [d]; omega),
      ← hk d (by dsimp [d]; omega), ← hl (u+l) (by omega)]
  exact combine T R w v P I M p a d (u+l) u u (by dsimp [d]; omega)
    (by omega) le_rfl hx hM hI

theorem lossPay_le_billPay (T : Law Ω) (R : Ω → Reader W) (w : Ω → W) (P : Law ℝ) :
    expect T R P w lossPay ≤ expect T R P w billPay := by
  obtain ⟨i, hi⟩ := stable T R P w lossPay
  obtain ⟨j, hj⟩ := stable T R P w billPay
  rw [← hi (i+j) (by omega), ← hj (i+j) (by omega)]
  exact avg_mono fun t x => loss_le_bill (R t) (w t) x

/-- Supplier and private tape are sampled independently of one another
and of the input draws. Two suppliers need not share a word distribution. -/
def supplied (T : Law Ω) (R : Ω → Reader W) (P : Law ℝ) (U : Law W) (F : Pay) : ℝ :=
  U.E fun w => expect T R P (fun _ => w) F

/-- Only the signed-mean part of the contract is used on P and D. -/
def ExactMean (T : Law Ω) (R : Ω → Reader W) (P : Law ℝ) : Prop :=
  ∀ w : W, expect T R P (fun _ => w) signedPay = P.E id

/-- The intended parent supplier U drives both coupled runs. The late-stop
tail is charged to an independent choice of supplier V on I. -/
theorem random_words (T : Law Ω) (R : Ω → Reader W) (U V : Law W)
    (P I M : Law ℝ) (p : Rate) (a : ℝ) (u : ℕ) (hx : P.All (fun z => |z| ≤ a))
    {c s : ℝ} (hM : Dominates M (biased P p a) c)
    (hI : Dominates I (biased P p a) s)
    (h0 : P.E id = 0) (hP : ExactMean T R P) (hD : ExactMean T R (biased P p a)) :
    c ^ u * (s ^ u * (p.q * a - p.q * supplied T R P U lossPay) -
      supplied T R I V (tailPay u)) ≤ s ^ u * avg T M u (marked R a u) := by
  have hm : (biased P p a).E id = p.q * a := by simp [biased, Law.E, h0]
  have fixed (w v : W) :=
    exact_combine T R (fun _ => w) (fun _ => v) P I M p a u hx hM hI
  have each (w : W) := V.mono (fixed w)
  have step (w : W) :
      c ^ u * (s ^ u * (p.q * a - p.q * expect T R P (fun _ => w) lossPay) -
        supplied T R I V (tailPay u)) ≤ s ^ u * avg T M u (marked R a u) := by
    have h := each w
    rw [Law.E_mul, Law.E_sub, Law.E_const, Law.E_const, hP w, hD w, hm, h0, sub_zero] at h
    exact h
  have h := U.mono step
  rw [Law.E_mul, Law.E_sub, Law.E_mul, Law.E_sub, Law.E_const, Law.E_mul,
      Law.E_const, Law.E_const] at h
  exact h

theorem supplied_mono (T : Law Ω) (R : Ω → Reader W) (P : Law ℝ) (U : Law W)
    {F G : Pay} (h : ∀ s o, F s o ≤ G s o) :
    supplied T R P U F ≤ supplied T R P U G := by
  apply U.mono
  intro w
  obtain ⟨i, hi⟩ := stable T R P (fun _ => w) F
  obtain ⟨j, hj⟩ := stable T R P (fun _ => w) G
  rw [← hi (i+j) (by omega), ← hj (i+j) (by omega)]
  exact avg_mono fun _ _ => h _ _

theorem supplied_nonneg (T : Law Ω) (R : Ω → Reader W) (P : Law ℝ) (U : Law W)
    {F : Pay} (h : ∀ s o, 0 ≤ F s o) : 0 ≤ supplied T R P U F := by
  apply U.nonneg
  intro w
  obtain ⟨i, hi⟩ := stable T R P (fun _ => w) F
  rw [← hi i le_rfl]
  exact avg_nonneg fun _ _ => h _ _

/-- A scalar packaging of the two directionally different transfers.
The term in parentheses may be negative. -/
theorem lower_from_transfer {C S ρ K gap lossCost tailProb A B markProb : ℝ}
    (h : C * (S * (gap - lossCost) - tailProb) ≤ S * markProb)
    (hρ : 0 ≤ ρ) (hc : ρ ≤ C) (hs : 0 ≤ S) (hk : 1 ≤ K * S)
    (ht : 0 ≤ tailProb) (hm : 0 ≤ markProb)
    (hA : lossCost ≤ A) (hB : tailProb ≤ B) :
    ρ * (gap - A - K * B) ≤ markProb := by
  have hs' : 0 < S := lt_of_le_of_ne hs (by
    intro hzero
    rw [← hzero, mul_zero] at hk
    linarith)
  have hK : 0 ≤ K := by
    by_contra! hneg
    linarith only [hk, mul_neg_of_neg_of_pos hneg hs']
  by_cases hpos : 0 ≤ gap - A - K * B
  · apply le_of_mul_le_mul_left _ hs'
    have hb := mul_le_mul_of_nonneg_left hB hK
    have ht' := mul_le_mul_of_nonneg_right hk ht
    have hinner : S * (gap - A - K * B) ≤ S * (gap - lossCost) - tailProb := by
      linarith only [mul_le_mul_of_nonneg_left hA hs, mul_le_mul_of_nonneg_left hb hs, ht']
    calc
      S * (ρ * (gap - A - K * B)) = ρ * (S * (gap - A - K * B)) := by ring
      _ ≤ C * (S * (gap - lossCost) - tailProb) :=
        mul_le_mul hc hinner (mul_nonneg hs hpos) (hρ.trans hc)
      _ ≤ S * markProb := h
  · exact (mul_nonpos_of_nonneg_of_nonpos hρ (le_of_not_ge hpos)).trans hm

/-- The local lower bound usable with estimates for the two intended runs.
Here ρ is a lower retention bound to M and K an upper price for transfer
to I. A bounds the unscaled parent bill. -/
theorem mark_lower (T : Law Ω) (R : Ω → Reader W) (U V : Law W)
    (P I M : Law ℝ) (p : Rate) (a : ℝ) (u : ℕ) (hx : P.All (fun z => |z| ≤ a))
    {c s : ℝ} (hM : Dominates M (biased P p a) c)
    (hI : Dominates I (biased P p a) s)
    (h0 : P.E id = 0) (hP : ExactMean T R P) (hD : ExactMean T R (biased P p a))
    {ρ K A B : ℝ} (hρ : 0 ≤ ρ) (hc : ρ ≤ c ^ u) (hk : 1 ≤ K * s ^ u)
    (hA : supplied T R P U billPay ≤ A) (hB : supplied T R I V (tailPay u) ≤ B) :
    ρ * (p.q * a - p.q * A - K * B) ≤ avg T M u (marked R a u) := by
  refine lower_from_transfer (random_words T R U V P I M p a u hx hM hI h0 hP hD)
    hρ hc (pow_nonneg hI.1 u) hk (supplied_nonneg _ _ _ _ fun _ _ => ind_nonneg _)
    (avg_nonneg fun _ _ => ind_nonneg _) ?_ hB
  exact mul_le_mul_of_nonneg_left
    ((U.mono fun w => lossPay_le_billPay T R (fun _ => w) P).trans hA) p.lower

/-! ## Packing the different common maxima on a single final law -/

theorem Maximum.unique {x : Draws} {n : ℕ} {a b : ℝ}
    (ha : Maximum x n a) (hb : Maximum x n b) : a = b := by
  obtain ⟨⟨i, hi, ei⟩, ua⟩ := ha
  obtain ⟨⟨j, hj, ej⟩, ub⟩ := hb
  exact le_antisymm (ei ▸ ub i hi) (ej ▸ ua j hj)

def early (R : Ω → Reader W) (u : ℕ) (t : Ω) (x : Draws) : ℝ :=
  ind (((R t).stop x).n ≤ u ∧ ((R t).stop x).result = none)

def successPay : Pay := fun _ o => ind (o.result ≠ .zero)

theorem early_local (R : Ω → Reader W) (u : ℕ) (t : Ω) : LocalAt u (early R u t) := by
  intro x y h
  apply congrArg ind
  apply propext
  constructor
  · intro he
    rw [← (R t).stop_prefix x y (h.shorten he.1)]
    exact he
  · intro he
    rw [(R t).stop_prefix y x (fun i hi => (h.shorten he.1 i hi).symm)] at he
    exact he

/-- Every non-opening mark is already a success under any final supplier. -/
theorem pack_path (R : Ω → Reader W) (A : Finset ℝ) (h : ℝ → ℕ) (u : ℕ)
    (hu : ∀ a ∈ A, h a ≤ u) (t : Ω) (x : Draws) (w : W) :
    ∑ a ∈ A, marked R a (h a) t x ≤ early R u t x + observe (R t) w successPay x := by
  have he : 0 ≤ early R u t x := ind_nonneg _
  have hs : 0 ≤ observe (R t) w successPay x := ind_nonneg _
  by_cases hex : ∃ a ∈ A, Mark (R t) a (h a) x
  · obtain ⟨a, ha, hm⟩ := hex
    rw [Finset.sum_eq_single_of_mem a ha (by
      intro b _ hne
      exact if_neg fun hb => hne (Maximum.unique
        (show Mark (R t) b (h b) x from hb).2.2 hm.2.2))]
    rw [show marked R a (h a) t x = 1 from if_pos hm]
    cases hz : ((R t).stop x).result with
    | none =>
      rw [show early R u t x = 1 from if_pos ⟨hm.1.trans (hu a ha), hz⟩]
      exact le_add_of_nonneg_right hs
    | some j =>
      have hj : ((R t).run w x).result ≠ .zero := by
        rw [((R t).closed w x j hz).2]
        exact fun eq => hm.2.1 (eq ▸ hz)
      rw [show observe (R t) w successPay x = 1 from if_pos hj]
      exact le_add_of_nonneg_left he
  · rw [Finset.sum_eq_zero (fun a ha => show marked R a (h a) t x = 0 from
      if_neg (fun hm => hex ⟨a, ha, hm⟩))]
    exact add_nonneg he hs

theorem Law.E_sum {α : Type} (P : Law α) (A : Finset ℝ) (f : ℝ → α → ℝ) :
    P.E (fun x => ∑ a ∈ A, f a x) = ∑ a ∈ A, P.E (f a) := by
  induction A using Finset.induction_on with
  | empty => simp [Law.E_const]
  | @insert a A ha ih => simp only [Finset.sum_insert ha, Law.E_add, ih]

/-- The whole family spends the final success budget only once. The
largest cutoff need not be the cutoff of the largest magnitude. -/
theorem pack (T : Law Ω) (R : Ω → Reader W) (M : Law ℝ) (U : Law W)
    (A : Finset ℝ) (h : ℝ → ℕ) (u : ℕ) (hu : ∀ a ∈ A, h a ≤ u) :
    ∑ a ∈ A, avg T M (h a) (marked R a (h a)) ≤
      avg T M u (early R u) + supplied T R M U successPay := by
  have fixed (w : W) :
      ∑ a ∈ A, avg T M (h a) (marked R a (h a)) ≤
        avg T M u (early R u) + expect T R M (fun _ => w) successPay := by
    obtain ⟨m, hm⟩ := stable T R M (fun _ => w) successPay
    let d := u + m
    have hd : u ≤ d := Nat.le_add_right _ _
    have hx := avg_mono (T := T) (P := M) (d := d)
      (fun t x => pack_path R A h u hu t x w)
    have eq : ∑ a ∈ A, avg T M (h a) (marked R a (h a)) =
        ∑ a ∈ A, avg T M d (marked R a (h a)) :=
      Finset.sum_congr rfl fun a ha =>
        (avg_truncate T M ((hu a ha).trans hd) _ (fun t => mark_local (R t) a (h a))).symm
    rw [eq, ← hm d (Nat.le_add_left _ _), ← avg_truncate T M hd _ (early_local R u)]
    simp only [avg, Law.E_sum, Law.E_add] at hx
    exact hx
  have hU := U.mono fixed
  rw [Law.E_const, Law.E_add, Law.E_const] at hU
  exact hU

/-- Markov's step works with any nonnegative nondecreasing moment function
on observation counts. The threshold for a strictly late run is u + 1. -/
theorem moment_tail (T : Law Ω) (R : Ω → Reader W) (I : Law ℝ) (V : Law W)
    (u : ℕ) (ψ : ℕ → ℝ) (h0 : 0 ≤ ψ 0) (hm : Monotone ψ) :
    ψ (u+1) * supplied T R I V (tailPay u) ≤ supplied T R I V (fun _ o => ψ o.n) := by
  let F : Pay := fun s o => ψ (u+1) * tailPay u s o
  have h : supplied T R I V F ≤ supplied T R I V (fun _ o => ψ o.n) := by
    apply supplied_mono
    intro s o
    dsimp only [F, tailPay, ind]
    split
    · rename_i ho
      rw [mul_one]
      exact hm (Nat.succ_le_of_lt ho)
    · rw [mul_zero]
      exact h0.trans (hm (Nat.zero_le _))
  refine le_trans (le_of_eq ?_) h
  unfold supplied
  rw [← Law.E_mul]
  apply congrArg V.E
  funext v
  obtain ⟨i, hi⟩ := stable T R I (fun _ => v) (tailPay u)
  obtain ⟨j, hj⟩ := stable T R I (fun _ => v) F
  rw [← hi (i+j) (by omega), ← hj (i+j) (by omega)]
  unfold avg
  rw [← Law.E_mul]
  exact congrArg T.E (funext fun t => (Law.E_mul _ _ _).symm)

/-- Finite family corollary. Each magnitude can have its own parent,
replacement rate, intended law, suppliers, horizon and error budgets.
Only the reader, tape and final law have to be common across levels. -/
theorem opening_lower (T : Law Ω) (R : Ω → Reader W) (M : Law ℝ) (Z : Law W)
    (A : Finset ℝ) (h : ℝ → ℕ) (u : ℕ) (hu : ∀ a ∈ A, h a ≤ u)
    (P I : ℝ → Law ℝ) (U V : ℝ → Law W) (p : ℝ → Rate)
    (c s B H : ℝ → ℝ) (ρ K δ ε : ℝ)
    (hx : ∀ a ∈ A, (P a).All (fun z => |z| ≤ a))
    (hM : ∀ a ∈ A, Dominates M (biased (P a) (p a) a) (c a))
    (hI : ∀ a ∈ A, Dominates (I a) (biased (P a) (p a) a) (s a))
    (h0 : ∀ a ∈ A, (P a).E id = 0) (hP : ∀ a ∈ A, ExactMean T R (P a))
    (hD : ∀ a ∈ A, ExactMean T R (biased (P a) (p a) a))
    (hρ : 0 ≤ ρ) (hc : ∀ a ∈ A, ρ ≤ c a ^ h a) (hk : ∀ a ∈ A, 1 ≤ K * s a ^ h a)
    (hB : ∀ a ∈ A, supplied T R (P a) (U a) billPay ≤ B a)
    (hH : ∀ a ∈ A, supplied T R (I a) (V a) (tailPay (h a)) ≤ H a)
    (hδ : ∀ a ∈ A, δ ≤ (p a).q * a - (p a).q * B a - K * H a)
    (hε : supplied T R M Z successPay ≤ ε) :
    (A.card : ℝ) * (ρ * δ) - ε ≤ avg T M u (early R u) := by
  have hsum : ∑ _a ∈ A, ρ * δ ≤ ∑ a ∈ A, avg T M (h a) (marked R a (h a)) := by
    apply Finset.sum_le_sum
    intro a ha
    exact (mul_le_mul_of_nonneg_left (hδ a ha) hρ).trans
      (mark_lower T R (U a) (V a) (P a) (I a) M (p a) a (h a) (hx a ha)
        (hM a ha) (hI a ha) (h0 a ha) (hP a ha) (hD a ha) hρ (hc a ha)
        (hk a ha) (hB a ha) (hH a ha))
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact sub_le_iff_le_add.mpr ((hsum.trans (pack T R M Z A h u hu)).trans
    (add_le_add le_rfl hε))

/-! ## Sharpness of the four charges

An independent tape chooses one of five actions with equal probability.
The first action balances the second at the zero parent. On the other
four branches a replacement respectively erases a negative, hits after
access, creates a mark, or makes the common stop late. The last draw is
ignored on purpose. It moves the stopping decision past the horizon.
-/

namespace Sharp

def balance : Reader Unit := .done .pos
def erase : Reader Unit := .draw fun z => if z = 0 then .done .neg else .done .zero
def earn : Reader Unit := .draw fun z => if z = 0 then .done .zero else .done .pos
def opened : Reader Unit := .access fun _ => earn
def delay : Reader Unit :=
  .draw fun z => if z = 0 then .done .zero else .draw fun _ => .done .pos

def five : Law (Reader Unit) :=
  .mix ⟨1/5, by norm_num, by norm_num⟩ (.atom balance)
    (.mix ⟨1/4, by norm_num, by norm_num⟩ (.atom erase)
      (.mix ⟨1/3, by norm_num, by norm_num⟩ (.atom opened)
        (.mix ⟨1/2, by norm_num, by norm_num⟩ (.atom earn) (.atom delay))))

def word (_ : Reader Unit) : Unit := ()
def parent : Law ℝ := .atom 0
def child (p : Rate) (a : ℝ) : Law ℝ := biased parent p a
def success (r : Reader Unit) (x : Draws) : ℝ := ind ((r.run () x).result ≠ .zero)

theorem five_avg (P : Law ℝ) (f : Reader Unit → Draws → ℝ) :
    avg five P 2 f = ((P.iid 0 2).E (f balance) + (P.iid 0 2).E (f erase) +
      (P.iid 0 2).E (f opened) + (P.iid 0 2).E (f earn) +
      (P.iid 0 2).E (f delay)) / 5 := by
  unfold avg five
  simp only [Law.E]
  ring

theorem zero_parent :
    avg five parent 2 (score id word) = 0 ∧ avg five parent 2 success = 2/5 ∧
    avg five parent 2 (fun r => negativeCost r ()) = 1/5 ∧
    avg five parent 2 (fun r => postCost r ()) = 1/5 ∧
    avg five parent 2 (fun r => bill r ()) = 2/5 := by
  norm_num [five_avg, parent, Law.iid_step, Law.iid, Law.bind, Law.E,
    balance, erase, opened, earn, delay, score, word, negativeCost, postCost, bill, success,
    Reader.run, Reader.stop, Record.step, cons, Trit.val, ind]

theorem child_score (p : Rate) {a : ℝ} (ha : 0 < a) :
    avg five (child p a) 2 (score id word) = 4 * p.q / 5 ∧
    avg five (child p a) 2 success = 2/5 + 2 * p.q / 5 := by
  norm_num [five_avg, Law.iid_step, child, biased, parent, Law.E,
    balance, erase, opened, earn, delay, score, word, success,
    Reader.run, Record.step, cons, Trit.val, ind, ne_of_gt ha]
  constructor <;> ring

theorem child_events (p : Rate) {a : ℝ} (ha : 0 < a) :
    avg five (child p a) 2 (marked id a 1) = p.q / 5 ∧
    avg five (child p a) 2 (late id 1) = p.q / 5 := by
  norm_num [five_avg, Law.iid_step, child, biased, parent, Law.E,
    balance, erase, opened, earn, delay, late, Late, marked, Mark, Maximum,
    Reader.stop, Record.step, cons, ind, Nat.lt_one_iff, Law.E_const,
    abs_of_pos ha, ne_of_gt ha, ne_of_lt ha]


/-- Thinning the tape makes the centered success budget arbitrarily small. -/
def tape (t : Rate) : Law (Reader Unit) := .mix t five (.atom (.done .zero))

/-- Two genuine draws suffice on every branch, including the delayed one. -/
theorem depth (t : Rate) :
    (tape t).All (fun r => ∀ x, (r.run () x).n ≤ 2) := by
  simp only [tape, five, Law.All, balance, erase, opened, earn, delay]
  repeat' (first | apply And.intro | intro)
  all_goals simp only [Reader.run, Record.step]
  all_goals first | omega | split_ifs <;> norm_num [Reader.run, Record.step]

theorem thin (t : Rate) (P : Law ℝ) (f : Reader Unit → Draws → ℝ)
    (hz : ∀ x, f (.done .zero) x = 0) : avg (tape t) P 2 f = t.q * avg five P 2 f := by
  have h : f (.done .zero) = fun _ => 0 := funext hz
  simp only [tape, avg, Law.E, h, Law.E_const, mul_zero, add_zero]

/-- On the pair 0 and a, the signed means are exact and the upper bounds
on success hold at budget 2t/5. For p,t positive, the signed gap is four
times the price of each individual term, including the two parent charges. -/
theorem tight (t p : Rate) (ht : 0 < t.q) :
    let a := 4 * t.q / 5
    let D := child p a
    let z := p.q * t.q / 5
    avg (tape t) parent 2 (score id word) = 0 ∧
    avg (tape t) parent 2 success = 2 * t.q / 5 ∧
    avg (tape t) D 2 (score id word) = D.E id ∧ D.E id = 4 * z ∧
    avg (tape t) D 2 success ≤ |D.E id| + 2 * t.q / 5 ∧
    p.q * avg (tape t) parent 2 (fun r => negativeCost r ()) = z ∧
    p.q * avg (tape t) parent 2 (fun r => postCost r ()) = z ∧
    p.q * avg (tape t) parent 2 (fun r => bill r ()) = 2 * z ∧
    avg (tape t) D 2 (marked id a 1) = z ∧ avg (tape t) D 2 (late id 1) = z := by
  dsimp only
  have ha : 0 < 4 * t.q / 5 := by linarith
  have hz : ∀ x, score id word (.done .zero) x = 0 := fun _ => rfl
  have hg : ∀ x, success (.done .zero) x = 0 := by simp [success, Reader.run, ind]
  obtain ⟨hs, hg', hn, ho, hb⟩ := zero_parent
  obtain ⟨hsd, hgd⟩ := child_score p ha
  obtain ⟨hm, hl⟩ := child_events p ha
  rw [thin _ _ _ hz, thin _ _ _ hg, thin _ _ _ hz, thin _ _ _ hg,
      thin _ _ (fun r => negativeCost r ()) (by simp [negativeCost, Reader.run]),
      thin _ _ (fun r => postCost r ()) (by simp [postCost, Reader.run, Reader.stop]),
      thin _ _ (fun r => bill r ()) (by simp [bill, Reader.run]),
      thin _ _ (marked id _ _) (by simp [marked, Mark, Reader.stop, ind]),
      thin _ _ (late id _) (by simp [late, Late, Reader.stop, ind]),
      hs, hg', hn, ho, hb, hsd, hgd, hm, hl]
  have he : (child p (4 * t.q / 5)).E id = p.q * (4 * t.q / 5) := by
    simp [child, biased, parent, Law.E]
  rw [he, abs_of_nonneg (mul_nonneg p.lower ha.le)]
  refine ⟨by ring, by ring, by ring, by ring, ?_, by ring, by ring, by ring, by ring, by ring⟩
  linarith only [mul_nonneg p.lower ht.le]

end Sharp

end DemMark

#print axioms DemMark.Reader.still_drawing
#print axioms DemMark.signed_path
#print axioms DemMark.replacement_law
#print axioms DemMark.signed_gap
#print axioms DemMark.section_seven_gap
#print axioms DemMark.prefix_transfer
#print axioms DemMark.combine
#print axioms DemMark.Sharp.depth
#print axioms DemMark.Sharp.tight
#print axioms DemMark.Reader.stable
#print axioms DemMark.exact_gap
#print axioms DemMark.exact_combine
#print axioms DemMark.random_words
#print axioms DemMark.mark_lower
#print axioms DemMark.moment_tail
#print axioms DemMark.pack
#print axioms DemMark.opening_lower
