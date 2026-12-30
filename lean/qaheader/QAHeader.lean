import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One hidden test tree, including searches that stop early

Fix all randomness outside a cell and all its desired block sums. Run the reader
on an auxiliary word with no mark. To mark slot m, translate one unseen symbol
of *each* of its blocks just before the first completion in m. This is an
invertible coupling of uniform legal words, even for adaptive share orders.
The auxiliary path gives a common order of first contacts and a sharp charge
for its truncated prefix. No list of probes is given to the lower bound.
-/

noncomputable section
open Finset
open scoped Classical
namespace QAHeader

def U (j : ℕ) : ℝ := ((j : ℝ) + 1) / 2 - 1 / j

def work (j : ℕ) : ℝ := (j : ℝ) * U j

@[simp] theorem U_one : U 1 = 0 := by norm_num [U]
@[simp] theorem work_zero : work 0 = 0 := by simp [work]

theorem work_step (n : ℕ) :
    work (n+1) = work n + (if n = 0 then 0 else ((n : ℝ) + 1)) := by
  by_cases hn : n = 0
  · simp [hn, work]
  rw [if_neg hn]
  unfold work U
  push_cast
  field_simp
  ring

theorem U_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : U i < U j := by
  have ha : (0 : ℝ) < i := by exact_mod_cast hi
  have hb : (i : ℝ) < j := by exact_mod_cast hij
  unfold U
  linarith [one_div_le_one_div_of_le ha hb.le]

theorem U_nonneg (j : ℕ) : 0 ≤ U j := by
  rcases j with _ | _ | j
  · norm_num [U]
  · simp
  · simpa using (U_strict (i := 1) (j := j+2) (by omega) (by omega)).le

/-- The extra search cost after charging U R to every contacted slot. -/
def shadow (R n : ℕ) : ℝ := (n : ℝ) * (U R - U n)

theorem shadow_nonneg {R n : ℕ} (hn : n ≤ R) : 0 ≤ shadow R n := by
  rcases hn.eq_or_lt with he | h
  · simp [he, shadow]
  by_cases h0 : n = 0
  · simp [h0, shadow]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (U_strict (by omega) h).le)

theorem shadow_strict {R n : ℕ} (hn : 0 < n) (hr : n < R) : 0 < shadow R n :=
  mul_pos (by positivity) (sub_pos.mpr (U_strict hn hr))

variable {I G A : Type} {w : G → ℕ}

/-- I indexes slots, G indexes blocks, w gives physical widths. -/
abbrev Addr (I : Type) (w : G → ℕ) := (_ : I) × (g : G) × Fin (w g)
abbrev Seen (I : Type) (w : G → ℕ) := Finset (Addr I w)
abbrev Tape (I : Type) (w : G → ℕ) (A : Type) := Addr I w → A

inductive Reader (I : Type) {G : Type} (w : G → ℕ) (A : Type) where
  | stop
  | ask (q : Addr I w) (next : A → Reader I w A)

variable [DecidableEq I] [DecidableEq G]

def full (x : Seen I w) (s : I) (g : G) : Prop := ∀ i, (⟨s,g,i⟩ : Addr I w) ∈ x

def cold (x : Seen I w) (s : I) : Prop := ∀ g, ¬ full x s g

def opened (h : G) (x : Seen I w) (s : I) : Prop := ∃ g, g ≠ h ∧ full x s g

def run (u : Tape I w A) : Reader I w A → Seen I w → Seen I w
  | .stop, x => x
  | .ask q next, x => run u (next (u q)) (insert q x)

/-- Stop immediately BEFORE the share completing the first block of m. -/
def front (u : Tape I w A) (m : I) : Reader I w A → Seen I w → Seen I w
  | .stop, x => x
  | .ask q next, x =>
    if cold (insert q x) m then front u m (next (u q)) (insert q x) else x

theorem full_mono {x y : Seen I w} (hxy : x ⊆ y) {s : I} {g : G}
    (hf : full x s g) : full y s g := fun i => hxy (hf i)

theorem cold_insert {x : Seen I w} {m : I} {q : Addr I w}
    (hc : cold x m) (hne : m ≠ q.1) : cold (insert q x) m := by
  intro g hf
  apply hc g
  intro i
  exact (mem_insert.mp (hf i)).resolve_left (fun he => hne (congrArg Sigma.fst he))

theorem run_extends (u : Tape I w A) (t : Reader I w A) (x : Seen I w) :
    x ⊆ run u t x := by
  induction t generalizing x with
  | stop => exact Subset.rfl
  | ask q next ih => exact (subset_insert q x).trans (ih (u q) _)

theorem front_extends (u : Tape I w A) (m : I) (t : Reader I w A) (x : Seen I w) :
    x ⊆ front u m t x := by
  induction t generalizing x with
  | stop => exact Subset.rfl
  | ask q next ih =>
    rw [front]
    split
    · exact (subset_insert q x).trans (ih (u q) _)
    · exact Subset.rfl

theorem front_cold (u : Tape I w A) (m : I) (t : Reader I w A)
    {x : Seen I w} (hc : cold x m) : cold (front u m t x) m := by
  induction t generalizing x with
  | stop => exact hc
  | ask q next ih =>
    rw [front]
    split
    · exact ih _ (by assumption)
    · exact hc

def agrees (u v : Tape I w A) (x : Seen I w) : Prop := ∀ q ∈ x, v q = u q

theorem replay {u v : Tape I w A} (m : I) (t : Reader I w A) (x : Seen I w)
    (ha : agrees u v (front u m t x)) :
    front v m t x = front u m t x ∧
    (cold (run u t x) m → run v t x = run u t x) := by
  induction t generalizing x with
  | stop => exact ⟨rfl, fun _ => rfl⟩
  | ask q next ih =>
    simp only [front, run] at ha ⊢
    by_cases hc : cold (insert q x) m
    · rw [if_pos hc] at ha
      have he := ha q (front_extends _ _ _ _ (mem_insert_self q x))
      rw [if_pos hc, if_pos hc, he]
      exact ih _ _ ha
    · rw [if_neg hc, if_neg hc]
      exact ⟨rfl, fun h => (hc fun g hg => h g (full_mono (run_extends _ _ _) hg)).elim⟩

theorem blank_cold (hw : ∀ g, 0 < w g) (m : I) : cold (∅ : Seen I w) m := by
  intro g hf
  simpa using hf ⟨0, hw g⟩

section Coupling
variable [AddCommGroup A]

def total (u : Tape I w A) (s : I) (g : G) : A := ∑ i, u ⟨s,g,i⟩

abbrev Legal (w : G → ℕ) (b : I → G → A) := {u : Tape I w A // ∀ s g, total u s g = b s g}

/-- A deterministic choice from the unread coordinates, shared by both directions. -/
def pivot (x : Seen I w) (m : I) (g : G) (hc : cold x m) : Fin (w g) :=
  Classical.choose (not_forall.mp (hc g))

theorem pivot_unseen (x : Seen I w) (m : I) (g : G) (hc : cold x m) :
    (⟨m,g,pivot x m g hc⟩ : Addr I w) ∉ x :=
  Classical.choose_spec (not_forall.mp (hc g))

variable (hw : ∀ g, 0 < w g) (t : Reader I w A) (m : I)
theorem available (u : Tape I w A) : cold (front u m t ∅) m :=
  front_cold u m t (blank_cold hw m)

def shift (hw : ∀ g, 0 < w g) (t : Reader I w A) (m : I)
    (d : G → A) (u : Tape I w A) : Tape I w A
  | ⟨s,g,i⟩ => u ⟨s,g,i⟩ +
    if s = m ∧ i = pivot (front u m t ∅) m g (available hw t m u) then d g else 0

theorem shift_agrees (d : G → A) (u : Tape I w A) :
    agrees u (shift hw t m d u) (front u m t ∅) := by
  rintro ⟨s,g,i⟩ hq
  simp only [shift]
  rw [if_neg, add_zero]
  rintro ⟨rfl, rfl⟩
  exact pivot_unseen _ _ _ _ hq

theorem unshift (d : G → A) (u : Tape I w A) :
    shift hw t m (-d) (shift hw t m d u) = u := by
  have he := (replay m t ∅ (shift_agrees hw t m d u)).1
  funext q
  rcases q with ⟨s,g,i⟩
  simp only [shift, Pi.neg_apply]
  have hp : pivot (front (shift hw t m d u) m t ∅) m g
      (available hw t m (shift hw t m d u)) =
      pivot (front u m t ∅) m g (available hw t m u) := by
    generalize_proofs
    congr 1
  rw [hp]
  split <;> simp

theorem shift_total (d : G → A) (u : Tape I w A) (s : I) (g : G) :
    total (shift hw t m d u) s g = total u s g + if s = m then d g else 0 := by
  by_cases he : s = m
  · simp [total, shift, he, sum_add_distrib]
  · simp [total, shift, he]

def mark (b : I → G → A) (m : I) (d : G → A) : I → G → A :=
  fun s g => b s g + if s = m then d g else 0

/-- Uniform conditional encodings are coupled by a bijection, with any additive
change of the marked block sums. Header and data use the same construction. -/
def couple (hw : ∀ g, 0 < w g) (t : Reader I w A) (m : I)
    (b : I → G → A) (d : G → A) : Legal w b ≃ Legal w (mark b m d) where
  toFun u := ⟨shift hw t m d u.val, fun s g => by
    rw [shift_total, u.property]; rfl⟩
  invFun v := ⟨shift hw t m (-d) v.val, fun s g => by
    rw [shift_total, v.property]
    by_cases he : s = m <;> simp [mark, he]⟩
  left_inv u := Subtype.ext (unshift hw t m d u.val)
  right_inv v := Subtype.ext (by simpa using unshift hw t m (-d) v.val)

theorem legal_nonempty (b : I → G → A) : Nonempty (Legal w b) := by
  refine ⟨⟨fun q => if q.2.2 = ⟨0, hw q.2.1⟩ then b q.1 q.2.1 else 0, ?_⟩⟩
  intro s g
  dsimp only [total]
  rw [sum_ite_eq']
  simp

end Coupling

section Charges
variable [Fintype I] [Fintype G]

/-- All units below are individual distinct physical addresses. -/
def paid (x : Seen I w) (s : I) (g : G) : ℝ :=
  if full x s g then (w g : ℝ) else 0

def pending (x : Seen I w) : ℝ :=
  ∑ s, ∑ g, if full x s g then 0 else
    ∑ i : Fin (w g), if (⟨s,g,i⟩ : Addr I w) ∈ x then (1 : ℝ) else 0

def reserve (h : G) (x : Seen I w) (m : I) : ℝ := ∑ g ∈ univ.erase h, paid x m g

def tally (x : Seen I w) : ℝ := ∑ s, ∑ g, paid x s g

def net (h : G) (x : Seen I w) (m : I) : ℝ :=
  paid x m h + ∑ s ∈ univ.erase m, ∑ g, paid x s g

theorem pending_nonneg (x : Seen I w) : 0 ≤ pending x := by
  apply sum_nonneg
  intro s _
  apply sum_nonneg
  intro g _
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ => by split <;> norm_num

theorem partition (h : G) (x : Seen I w) (m : I) :
    (x.card : ℝ) = pending x + reserve h x m + net h x m := by
  have all : (x.card : ℝ) = pending x + tally x := by
    calc
      _ = ∑ q : Addr I w, if q ∈ x then (1 : ℝ) else 0 := by simp
      _ = _ := by
        rw [← univ_sigma_univ, sum_sigma, pending, tally, ← sum_add_distrib]
        apply sum_congr rfl
        intro s _
        rw [← univ_sigma_univ, sum_sigma, ← sum_add_distrib]
        apply sum_congr rfl
        intro g _
        by_cases hf : full x s g
        · simp [hf, paid, show ∀ i, (⟨s,g,i⟩ : Addr I w) ∈ x from hf]
        · simp [hf, paid]
  rw [all, tally, ← add_sum_erase _ _ (mem_univ m),
    ← add_sum_erase _ (paid x m) (mem_univ h), reserve, net]
  ring

theorem paid_mono {x y : Seen I w} (hxy : x ⊆ y) (s : I) (g : G) :
    paid x s g ≤ paid y s g := by
  by_cases hf : full x s g
  · simp [paid, hf, full_mono hxy hf]
  · simp [paid, hf]
    split <;> norm_num

theorem tally_mono {x y : Seen I w} (hxy : x ⊆ y) : tally x ≤ tally y :=
  sum_le_sum fun s _ => sum_le_sum fun g _ => paid_mono hxy s g

theorem tally_gain {x y : Seen I w} {s : I} {g : G} (hxy : x ⊆ y) (hc : cold x s)
    (hf : full y s g) : tally x + w g ≤ tally y := by
  unfold tally
  rw [← add_sum_erase _ _ (mem_univ s), ← add_sum_erase _ (fun a => ∑ b, paid y a b)
    (mem_univ s), ← add_sum_erase _ (paid x s) (mem_univ g),
    ← add_sum_erase _ (paid y s) (mem_univ g)]
  have h1 := sum_le_sum (s := univ.erase g) (fun b _ => paid_mono hxy s b)
  have h2 := sum_le_sum (s := univ.erase s)
    (fun a _ => sum_le_sum (s := univ) (fun b _ => paid_mono hxy a b))
  rw [show paid x s g = 0 from if_neg (hc g), show paid y s g = w g from if_pos hf]
  linarith

theorem hit_bill (h : G) {x y : Seen I w} {m : I} (hc : cold x m) (hxy : x ⊆ y) :
    tally x + paid y m h ≤ net h y m := by
  rw [tally, ← add_sum_erase _ _ (mem_univ m), net,
    sum_eq_zero (fun g _ => show paid x m g = 0 from if_neg (hc g)), zero_add, add_comm]
  exact add_le_add_left (sum_le_sum fun s _ => sum_le_sum fun g _ => paid_mono hxy s g) _

theorem net_ge (h : G) {x y : Seen I w} {m : I} (hc : cold x m) (hxy : x ⊆ y) :
    tally x ≤ net h y m := by
  apply le_trans _ (hit_bill h hc hxy)
  exact le_add_of_nonneg_right (by unfold paid; split <;> positivity)

end Charges

/-- n is the number of candidates left on a miss. At n = 0 the mark can be
inferred for free. All data in the marked slot have already been reserved. -/
def excess (w : G → ℕ) (h g : G) (n : ℕ) : ℝ :=
  n * (w g : ℝ) + (if g = h then (w h : ℝ) else 0) -
    (w h : ℝ) * (if n = 0 then 0 else ((n : ℝ) + 1))

/-- With n+2 candidates, a direct datum leaves at least n header widths
in the sum over marks. The two-candidate case sets the width threshold. -/
theorem blind_floor {h g : G} (he : g ≠ h) (hw : 2 * w h ≤ w g) (n : ℕ) :
    (n : ℝ) * w h ≤ excess w h g (n+1) := by
  have hd : 2 * (w h : ℝ) ≤ w g := by exact_mod_cast hw
  rw [excess, if_neg he, if_neg (Nat.succ_ne_zero n), Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left hd
    (show 0 ≤ (n : ℝ) + 1 by positivity)]

theorem blind_threshold {h g : G} (he : g ≠ h) :
    (∀ n, 0 ≤ excess w h g n) ↔ 2 * w h ≤ w g := by
  constructor
  · intro ha
    have h1 := ha 1
    simp [excess, he] at h1
    exact_mod_cast (show 2 * (w h : ℝ) ≤ w g by linarith)
  · intro hw n
    cases n with
    | zero => simp [excess, he]
    | succ n => exact le_trans (by positivity) (blind_floor he hw n)

theorem excess_nonneg {h : G} (hd : ∀ g, g ≠ h → 2 * w h ≤ w g) (g : G) (n : ℕ) :
    0 ≤ excess w h g n := by
  by_cases he : g = h
  · subst g
    by_cases hn : n = 0 <;> simp [excess, hn]
    linarith
  exact (blind_threshold he).mpr (hd g he) n

/-- Accumulate surplus only on first completions. S is the actual set of
untested slots along the auxiliary run. -/
def surplus (h : G) (u : Tape I w A) : Reader I w A → Seen I w → Finset I → ℝ
  | .stop, _, _ => 0
  | .ask q next, x, S =>
    if q.1 ∈ S ∧ full (insert q x) q.1 q.2.1 then
      excess w h q.2.1 (S.erase q.1).card +
        surplus h u (next (u q)) (insert q x) (S.erase q.1)
    else surplus h u (next (u q)) (insert q x) S

theorem surplus_nonneg {h : G} (hd : ∀ g, g ≠ h → 2 * w h ≤ w g)
    (u : Tape I w A) (t : Reader I w A) (x : Seen I w) (S : Finset I) :
    0 ≤ surplus h u t x S := by
  induction t generalizing x S with
  | stop => exact le_rfl
  | ask q next ih =>
    rw [surplus]
    split
    · exact add_nonneg (excess_nonneg hd _ _) (ih _ _ _)
    · exact ih _ _ _

theorem still_cold {x : Seen I w} {q : Addr I w} {m : I}
    (hc : cold x m) (hf : ¬ full (insert q x) m q.2.1) : cold (insert q x) m := by
  intro g h
  by_cases he : g = q.2.1
  · exact hf (he ▸ h)
  apply hc g
  intro i
  exact (mem_insert.mp (h i)).resolve_left
    (fun eq => he (congrArg (fun a : Addr I w => a.2.1) eq))

def left (S : Finset I) (x : Seen I w) : Finset I := S.filter (cold x)

section Adaptive
variable [Fintype I] [Fintype G]

/-- One physical continuation per possible mark. Until its first completion
the replies agree with the common auxiliary word, including every miss.
There is no agreement requirement on the completing reply itself. -/
theorem adaptive (h : G) (u : Tape I w A) (v : I → Tape I w A)
    (t : Reader I w A) (x : Seen I w) (S : Finset I)
    (hc : ∀ m ∈ S, cold x m)
    (ha : ∀ m ∈ S, agrees u (v m) (front u m t x)) :
    S.card * tally x + (w h : ℝ) * (work S.card - work (left S (run u t x)).card) +
        surplus h u t x S ≤ ∑ m ∈ S, net h (run (v m) t x) m := by
  induction t generalizing x S with
  | stop =>
    have he : left S x = S := filter_true_of_mem hc
    simp only [run, surplus, he, sub_self, mul_zero, add_zero]
    calc
      _ = ∑ _m ∈ S, tally x := by simp
      _ ≤ _ := sum_le_sum fun m hm => net_ge h (hc m hm) Subset.rfl
  | ask q next ih =>
    let y := insert q x
    let tail := next (u q)
    have xy : x ⊆ y := subset_insert _ _
    have follow (m : I) (hm : m ∈ S) (hy : cold y m) :
        agrees u (v m) (front u m tail y) ∧
        run (v m) (.ask q next) x = run (v m) tail y := by
      have e := ha m hm
      rw [front, if_pos hy] at e
      have hr := e q (front_extends _ _ _ _ (mem_insert_self q x))
      rw [run, hr]
      exact ⟨e, rfl⟩
    -- Split off one real hit and keep all misses on the same continuation.
    by_cases ht : q.1 ∈ S ∧ full y q.1 q.2.1
    · let B := S.erase q.1
      have coldB (m : I) (hm : m ∈ B) : cold y m :=
        cold_insert (hc m (mem_erase.mp hm).2) (mem_erase.mp hm).1
      have cont (m : I) (hm : m ∈ B) := follow m (mem_erase.mp hm).2 (coldB m hm)
      have bound := ih (u q) y B coldB (fun m hm => (cont m hm).1)
      have eqrun : (∑ m ∈ B, net h (run (v m) (.ask q next) x) m) =
          ∑ m ∈ B, net h (run (v m) tail y) m :=
        sum_congr rfl fun m hm => by rw [(cont m hm).2]
      have rest : left S (run u (.ask q next) x) = left B (run u tail y) := by
        have hot : ¬ cold (run u tail y) q.1 :=
          fun e => e _ (full_mono (run_extends _ _ _) ht.2)
        change left S (run u tail y) = _
        ext m
        by_cases he : m = q.1 <;> simp [left, B, he, hot]
      have hit : tally x + (if q.2.1 = h then (w h : ℝ) else 0) ≤
          net h (run (v q.1) (.ask q next) x) q.1 := by
        have hy : y ⊆ run (v q.1) (.ask q next) x := run_extends _ _ _
        apply le_trans _ (hit_bill h (hc _ ht.1) (xy.trans hy))
        apply add_le_add_left
        by_cases hg : q.2.1 = h
        · have hf : full y q.1 h := hg ▸ ht.2
          simp [hg, paid, full_mono hy hf]
        · rw [if_neg hg, paid]
          split <;> positivity
      -- On each miss this whole block will be available to the search ledger.
      have gain := mul_le_mul_of_nonneg_left (tally_gain xy (hc _ ht.1) ht.2)
        (Nat.cast_nonneg (α := ℝ) B.card)
      have count : S.card = B.card + 1 := (card_erase_add_one ht.1).symm
      rw [rest, surplus, if_pos ht, ← add_sum_erase _ _ ht.1, eqrun, count, work_step,
        Nat.cast_add, Nat.cast_one, excess]
      change ((B.card : ℝ) + 1) * tally x + _ +
        (_ + surplus h u tail y B) ≤ _ + ∑ m ∈ B, net h (run (v m) tail y) m
      dsimp only [tail, B, y] at *
      linarith only [gain, hit, bound]
    · have coldS (m : I) (hm : m ∈ S) : cold y m := by
        by_cases he : m = q.1
        · subst m
          exact still_cold (hc _ hm) (fun hf => ht ⟨hm, hf⟩)
        · exact cold_insert (hc m hm) he
      have cont (m : I) (hm : m ∈ S) := follow m hm (coldS m hm)
      have bound := ih (u q) y S coldS (fun m hm => (cont m hm).1)
      have eqrun : (∑ m ∈ S, net h (run (v m) (.ask q next) x) m) =
          ∑ m ∈ S, net h (run (v m) tail y) m :=
        sum_congr rfl fun m hm => by rw [(cont m hm).2]
      rw [surplus, if_neg ht, eqrun, run]
      exact le_trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (tally_mono xy) (Nat.cast_nonneg _)) le_rfl) le_rfl) bound

end Adaptive

section Physical
variable [Fintype I] [Fintype G]

def flag (p : Prop) : ℝ := if p then 1 else 0

/-- Bill after setting aside incomplete shares, every completed marked datum,
and the nominal search charge for an opening. -/
def gap (h : G) (x : Seen I w) (m : I) : ℝ :=
  x.card - (pending x + reserve h x m + w h * U (Fintype.card I) * flag (opened h x m))

theorem gap_eq (h : G) (x : Seen I w) (m : I) :
    gap h x m = net h x m - w h * U (Fintype.card I) * flag (opened h x m) := by
  rw [gap, partition h x m]
  ring

/-- Unvisited candidates on the all-miss path. -/
def survivors (x : Seen I w) : ℕ := (left univ x).card

theorem survivors_le (x : Seen I w) : survivors x ≤ Fintype.card I :=
  card_le_univ _

def loss (h : G) (t : Reader I w A) (u : Tape I w A) (v : I → Tape I w A) : ℝ :=
  surplus h u t ∅ univ +
    w h * shadow (Fintype.card I) (survivors (run u t ∅)) +
    w h * U (Fintype.card I) *
      ∑ m, flag (¬cold (run u t ∅) m ∧ ¬opened h (run (v m) t ∅) m)

theorem loss_nonneg {h : G} (hd : ∀ g, g ≠ h → 2 * w h ≤ w g)
    (t : Reader I w A) (u : Tape I w A) (v : I → Tape I w A) : 0 ≤ loss h t u v := by
  refine add_nonneg (add_nonneg (surplus_nonneg hd _ _ _ _)
    (mul_nonneg (by positivity) (shadow_nonneg (survivors_le _))))
    (mul_nonneg (mul_nonneg (by positivity) (U_nonneg _)) ?_)
  exact sum_nonneg fun _ _ => by unfold flag; split <;> norm_num

theorem contact_count (h : G) (t : Reader I w A) (u : Tape I w A) (v : I → Tape I w A)
    (ha : ∀ m, agrees u (v m) (front u m t ∅)) :
    (∑ m, flag (¬cold (run u t ∅) m ∧ ¬opened h (run (v m) t ∅) m)) +
      (∑ m, flag (opened h (run (v m) t ∅) m)) + survivors (run u t ∅) =
      (Fintype.card I : ℝ) := by
  have hs : (survivors (run u t ∅) : ℝ) = ∑ m, flag (cold (run u t ∅) m) := by
    simp [survivors, left, flag]
  rw [hs, ← sum_add_distrib, ← sum_add_distrib]
  calc
    _ = ∑ _m : I, (1 : ℝ) := by
      apply sum_congr rfl
      intro m _
      by_cases hc : cold (run u t ∅) m
      · have hn : ¬opened h (run (v m) t ∅) m := by
          rw [(replay m t ∅ (ha m)).2 hc]
          rintro ⟨g, _, hf⟩
          exact hc g hf
        simp [flag, hn, hc]
      · by_cases ho : opened h (run (v m) t ∅) m <;> simp [flag, hc, ho]
    _ = _ := by simp

theorem path_budget (h : G) (hw : ∀ g, 0 < w g)
    (t : Reader I w A) (u : Tape I w A) (v : I → Tape I w A)
    (ha : ∀ m, agrees u (v m) (front u m t ∅)) :
    loss h t u v ≤ ∑ m, gap h (run (v m) t ∅) m := by
  have bound := adaptive h u v t ∅ univ (fun m _ => blank_cold hw m) (fun m _ => ha m)
  have zero : tally (∅ : Seen I w) = 0 :=
    sum_eq_zero fun s _ => sum_eq_zero fun g _ => if_neg (blank_cold hw s g)
  rw [zero, mul_zero, zero_add, card_univ] at bound
  have count := congrArg (fun x : ℝ => w h * U (Fintype.card I) * x) (contact_count h t u v ha)
  simp only [gap_eq, sum_sub_distrib, ← mul_sum, loss, shadow, work, survivors] at *
  linarith only [bound, count]

def mean {T : Type} [Fintype T] (f : T → ℝ) : ℝ := (∑ a, f a) / Fintype.card T

theorem mean_nonneg {T : Type} [Fintype T] {f : T → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ mean f := div_nonneg (sum_nonneg fun a _ => hf a) (by positivity)

theorem mean_mono {T : Type} [Fintype T] {f g : T → ℝ} (hf : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => hf a) (by positivity)

theorem mean_equiv {T V : Type} [Fintype T] [Fintype V] (e : T ≃ V) (f : V → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  rw [mean, mean, Equiv.sum_comp e f, Fintype.card_congr e]

variable [AddCommGroup A] [Fintype A]

/-- Average over independent uniform marks and uniform words conditional on
their prescribed sums. The mark-specific change d includes the header. -/
def residual (h : G) (t : Reader I w A) (b d : I → G → A) : ℝ :=
  mean fun m => mean fun v : Legal w (mark b m (d m)) => gap h (run v.val t ∅) m

def penalty (h : G) (hw : ∀ g, 0 < w g) (t : Reader I w A) (b d : I → G → A) : ℝ :=
  (mean fun u : Legal w b => loss h t u.val (fun m => shift hw t m (d m) u.val)) /
    Fintype.card I

theorem physical_sharp (h : G) (hw : ∀ g, 0 < w g)
    (t : Reader I w A) (b d : I → G → A) :
    penalty h hw t b d ≤ residual h t b d := by
  have bound := mean_mono (T := Legal w b) (fun u =>
    path_budget h hw t u.val (fun m => shift hw t m (d m) u.val)
      (fun m => shift_agrees hw t m (d m) u.val))
  unfold penalty residual
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans bound ?_
  rw [mean, sum_comm, sum_div]
  apply sum_le_sum
  intro m _
  exact (mean_equiv (couple hw t m b (d m))
    (fun v => gap h (run v.val t ∅) m)).le

theorem physical_budget {h : G} (hw : ∀ g, 0 < w g) (hd : ∀ g, g ≠ h → 2 * w h ≤ w g)
    (t : Reader I w A) (b d : I → G → A) :
    0 ≤ residual h t b d := by
  refine le_trans ?_ (physical_sharp h hw t b d)
  unfold penalty
  exact div_nonneg (mean_nonneg fun _ => loss_nonneg hd _ _ _) (Nat.cast_nonneg _)

/-- The reader and both sum tables may depend jointly on a finite seed, which
is drawn before the uniform mark. Nonnegative weights need no normalization. -/
theorem mixed_budget {h : G} (hw : ∀ g, 0 < w g) (hd : ∀ g, g ≠ h → 2 * w h ≤ w g)
    {Z : Type} [Fintype Z] (p : Z → ℝ) (hp : ∀ z, 0 ≤ p z)
    (t : Z → Reader I w A) (b d : Z → I → G → A) :
    0 ≤ ∑ z, p z * residual h (t z) (b z) (d z) :=
  sum_nonneg fun z _ => mul_nonneg (hp z) (physical_budget hw hd _ _ _)

end Physical

section Order

/-- A scan returns its exact set of queried ranks and the rank to open, if any.
The test function is evaluated only in the last clause. -/
structure Scan (R : ℕ) where
  viewed : Finset (Fin R)
  found : Option (Fin R)

def scan : (R : ℕ) → ℕ → (Fin R → Bool) → Scan R
  | 0, _, _ => ⟨∅, none⟩
  | _+1, 0, _ => ⟨∅, none⟩
  | 1, _+1, _ => ⟨∅, some 0⟩
  | n+2, k+1, test =>
    if test 0 then ⟨{0}, some 0⟩
    else
      let tail := scan (n+1) k (fun i => test i.succ)
      ⟨insert 0 (tail.viewed.map (Fin.succEmb _)), tail.found.map Fin.succ⟩

variable {R : ℕ}

def price (k : ℕ) (i : Fin R) : ℕ := min k (min (i.val + 1) (R - 1))

def pick (k : ℕ) (i : Fin R) : ℝ := flag (i.val < k)

theorem scan_correct (k : ℕ) (test : Fin R → Bool) (i : Fin R)
    (ht : ∀ j, test j = true ↔ j = i) :
    (scan R k test).viewed.card = price k i ∧
    (scan R k test).found = if i.val < k then some i else none := by
  induction R generalizing k with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases k with
    | zero => simp [scan, price]
    | succ k =>
      cases n with
      | zero =>
        have he : i = 0 := by omega
        simp [he, scan, price]
      | succ n =>
        cases i using Fin.cases with
        | zero =>
          have h0 := (ht 0).mpr rfl
          simp [scan, h0, price]
        | succ i =>
          have h0 : test 0 ≠ true := fun h => (Fin.succ_ne_zero i) ((ht 0).mp h).symm
          let f : Fin (n+1) → Bool := fun j => test j.succ
          have tail := ih k f i (by intro j; simp [f, ht])
          have hn : (0 : Fin (n+2)) ∉ (scan (n+1) k f).viewed.map (Fin.succEmb _) := by
            simp [Fin.succ_ne_zero]
          rw [scan, if_neg h0]
          change (insert 0 ((scan (n+1) k f).viewed.map (Fin.succEmb _))).card = _ ∧
            (scan (n+1) k f).found.map Fin.succ = _
          rw [card_insert_of_not_mem hn, card_map, tail.1, tail.2]
          constructor
          · simp only [price, Fin.val_succ]; omega
          · simp only [Fin.val_succ, Nat.succ_lt_succ_iff]
            split <;> rfl

/-- The sum over all possible marked ranks includes the runs that give up. -/
theorem cut_totals (k : ℕ) (hk : k ≤ R) :
    (∑ i : Fin R, (price k i : ℝ)) = work R - work (R-k) ∧
    (∑ i : Fin R, pick k i) = (k : ℝ) := by
  induction R generalizing k with
  | zero =>
    have he : k = 0 := by omega
    simp [he]
  | succ n ih =>
    cases k with
    | zero => simp [price, pick, flag]
    | succ k =>
      cases n with
      | zero =>
        have he : k = 0 := by omega
        simp [he, price, pick, flag, work]
      | succ n =>
        have tail := ih k (by omega)
        have head : price (k+1) (0 : Fin (n+2)) = 1 := by simp [price]
        have step (i : Fin (n+1)) :
            (price (k+1) i.succ : ℝ) = (price k i : ℝ) + 1 := by
          exact_mod_cast (show price (k+1) i.succ = price k i + 1 by
            simp only [price, Fin.val_succ]; omega)
        constructor
        · rw [Fin.sum_univ_succ, head, work_step (n+1), if_neg (Nat.succ_ne_zero n),
            Nat.succ_sub_succ_eq_sub]
          simp only [step, sum_add_distrib, tail.1, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_one]
          ring
        · rw [Fin.sum_univ_succ]
          have ps (i : Fin (n+1)) : pick (k+1) i.succ = pick k i := by
            simp [pick]
          simp only [ps, tail.2]
          simp [pick, flag, add_comm]

/-- A permutation sends a slot to its test rank. Compare two physical slots
by swapping their names before applying the random permutation. -/
theorem uniform_rank (f : Fin R → ℝ) (m : Fin R) :
    mean (fun σ : Equiv.Perm (Fin R) => f (σ m)) = (∑ i, f i) / R := by
  letI : Nonempty (Fin R) := ⟨m⟩
  have same (j : Fin R) :
      (∑ σ : Equiv.Perm (Fin R), f (σ m)) = ∑ σ : Equiv.Perm (Fin R), f (σ j) := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap j m))
    intro σ
    change f (σ m) = f ((σ * Equiv.swap j m) j)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have sumAll : (∑ _ : Fin R, ∑ σ : Equiv.Perm (Fin R), f (σ m)) =
      ∑ _ : Equiv.Perm (Fin R), ∑ i, f i := by
    calc
      _ = ∑ i : Fin R, ∑ σ : Equiv.Perm (Fin R), f (σ i) :=
        sum_congr rfl fun i _ => same i
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => Equiv.sum_comp σ f
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] at sumAll
  have h1 : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt m.isLt))
  have h2 : (Fintype.card (Equiv.Perm (Fin R)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mean, div_eq_div_iff h2 h1, mul_comm, mul_comm _ (Fintype.card (Equiv.Perm (Fin R)) : ℝ)]
  exact sumAll

variable [AddCommGroup A]

/-- The only way the search inspects a slot is by summing its actual header. -/
def query (h : G) (tag : A) (u : Tape (Fin R) w A) (σ : Equiv.Perm (Fin R))
    (i : Fin R) : Bool := decide (total u (σ.symm i) h = tag)

def uniqueMark (h : G) (tag : A) (u : Tape I w A) (m : I) : Prop :=
  ∀ s, total u s h = tag ↔ s = m

theorem marked_legal (h : G) (tag : A) (b d : I → G → A) (m : I)
    (hb : ∀ s, b s h ≠ tag) (hd : b m h + d m h = tag)
    (u : Legal w (mark b m (d m))) : uniqueMark h tag u.val m := by
  intro s
  rw [u.property]
  by_cases he : s = m <;> simp [mark, he, hd, hb]

def headerSet (w : G → ℕ) (h : G) (σ : Equiv.Perm (Fin R)) (B : Finset (Fin R)) :
    Seen (Fin R) w :=
  (B ×ˢ (univ : Finset (Fin (w h)))).image
    (fun p => (⟨σ.symm p.1,h,p.2⟩ : Addr (Fin R) w))

theorem header_count (h : G) (σ : Equiv.Perm (Fin R)) (B : Finset (Fin R)) :
    (headerSet w h σ B).card = B.card * w h := by
  unfold headerSet
  rw [card_image_of_injective, card_product, card_univ, Fintype.card_fin]
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  simpa using he

def searchBill (h : G) (tag : A) (u : Tape (Fin R) w A)
    (k : ℕ) (D : ℝ) (σ : Equiv.Perm (Fin R)) : ℝ :=
  let a := scan R k (query h tag u σ)
  (headerSet w h σ a.viewed).card + flag (a.found ≠ none) * (w h * D)

theorem word_run {h : G} {tag : A} {u : Tape (Fin R) w A} {m : Fin R}
    (hm : uniqueMark h tag u m) (k : ℕ) (D : ℝ) (σ : Equiv.Perm (Fin R)) :
    ((scan R k (query h tag u σ)).found.map σ.symm =
      if (σ m).val < k then some m else none) ∧
    searchBill h tag u k D σ = w h * ((price k (σ m) : ℝ) + pick k (σ m) * D) := by
  have ok := scan_correct k (query h tag u σ) (σ m) (by
    intro j
    simp [query, hm (σ.symm j), Equiv.symm_apply_eq])
  dsimp only [searchBill]
  rw [header_count, ok.1, ok.2]
  by_cases he : (σ m).val < k <;> simp [he, pick, flag] <;> ring

theorem cutoff_frequency {h : G} {tag : A} {u : Tape (Fin R) w A} {m : Fin R}
    (hm : uniqueMark h tag u m) {k : ℕ} (hk : k ≤ R) :
    mean (fun σ => flag ((scan R k (query h tag u σ)).found ≠ none)) =
      (k : ℝ) / R := by
  have he (σ : Equiv.Perm (Fin R)) :
      flag ((scan R k (query h tag u σ)).found ≠ none) = pick k (σ m) := by
    have ok := scan_correct k (query h tag u σ) (σ m) (by
      intro j
      simp [query, hm (σ.symm j), Equiv.symm_apply_eq])
    rw [ok.2]
    by_cases hp : (σ m).val < k <;> simp [flag, pick, hp]
  rw [funext he, uniform_rank (pick k) m, (cut_totals k hk).2]

/-- Exact wordwise mean including the boundary cost for an interrupted order.
D is the cost in units of the header width of following this word's data. -/
theorem cutoff_order {h : G} {tag : A} {u : Tape (Fin R) w A} {m : Fin R}
    (hm : uniqueMark h tag u m) {k : ℕ} (hk : k ≤ R) (D : ℝ) :
    mean (searchBill h tag u k D) =
      w h * (k * (U R + D) + shadow R (R-k)) / (R : ℝ) := by
  have e : searchBill h tag u k D = fun σ =>
      (fun i : Fin R => w h * ((price k i : ℝ) + pick k i * D)) (σ m) :=
    funext fun σ => (word_run hm k D σ).2
  rw [e, uniform_rank (fun i : Fin R => w h * ((price k i : ℝ) + pick k i * D)) m,
    ← mul_sum, sum_add_distrib, ← sum_mul, (cut_totals k hk).1,
    (cut_totals k hk).2, work, work, shadow, Nat.cast_sub hk]
  ring

theorem full_order {h : G} {tag : A} {u : Tape (Fin R) w A} {m : Fin R}
    (hm : uniqueMark h tag u m) (D : ℝ) :
    (∀ σ, (scan R R (query h tag u σ)).found.map σ.symm = some m) ∧
      mean (searchBill h tag u R D) = w h * (U R + D) := by
  constructor
  · intro σ
    rw [(word_run hm R D σ).1, if_pos (σ m).isLt]
  · rw [cutoff_order hm le_rfl, Nat.sub_self, shadow, Nat.cast_zero, zero_mul, add_zero,
      mul_left_comm, mul_div_cancel_left₀]
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt m.isLt))

/-- Uniform cell followed by uniform order. Signs may use different words. -/
theorem offer_budget {C : Type} [Fintype C] [Nonempty C] (h : G) (tag : A)
    (u : C → Tape (Fin R) w A) (m : C → Fin R) (D : C → ℝ)
    (hm : ∀ c, uniqueMark h tag (u c) (m c)) {cap P S : ℝ}
    (hc : mean D ≤ cap) (hprice : w h * (U R + cap) = S * P) :
    mean (fun c => mean (searchBill h tag (u c) R (D c))) ≤ S * P := by
  have he : (fun c => mean (searchBill h tag (u c) R (D c))) =
      fun c => w h * (U R + D c) := funext fun c => (full_order (hm c) _).2
  rw [he, ← hprice]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left hc (U R)) (Nat.cast_nonneg _))
  have hz : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_assoc, add_div, mul_div_cancel_left₀ _ hz]

end Order

section Direct
variable [AddCommGroup A]

/-- A direct read of a whole block, compiled to single-address queries.
The accumulator can be initialized with a response from an earlier share. -/

def gather (s : I) (g : G) (next : A → Reader I w A) :
    List (Fin (w g)) → A → Reader I w A
  | [], z => next z
  | i :: l, z => .ask ⟨s,g,i⟩ fun a => gather s g next l (z + a)

theorem gather_run (s : I) (g : G) (next : A → Reader I w A)
    (l : List (Fin (w g))) (u : Tape I w A) (z : A) (x : Seen I w) :
    run u (gather s g next l z) x =
      run u (next (z + (l.map fun i => u ⟨s,g,i⟩).sum))
        ((l.toFinset.image fun i => (⟨s,g,i⟩ : Addr I w)) ∪ x) := by
  induction l generalizing x z with
  | nil => simp [gather]
  | cons i l ih =>
    rw [gather, run, ih]
    simp [add_assoc]

def block (w : G → ℕ) (s : I) (g : G) : Seen I w :=
  univ.image fun i => (⟨s,g,i⟩ : Addr I w)

def direct (s : I) (g : G) (next : A → Reader I w A) : Reader I w A :=
  gather s g next univ.toList 0

theorem direct_run (s : I) (g : G) (next : A → Reader I w A)
    (u : Tape I w A) (x : Seen I w) :
    run u (direct s g next) x = run u (next (total u s g)) (block w s g ∪ x) := by
  rw [direct, gather_run, ← List.sum_toFinset _ (nodup_toList _)]
  simp [block, total]

theorem mem_block (s : I) (g : G) (q : Addr I w) :
    q ∈ block w s g ↔ q.1 = s ∧ q.2.1 = g := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact ⟨rfl, rfl⟩
  · rcases q with ⟨a,b,i⟩
    rintro ⟨rfl, rfl⟩
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩

/-- First read a datum at false. On seeing the expected marked value stop,
even though this could also be a dummy. Otherwise read the datum at true. -/
def blind (w : G → ℕ) (g : G) (tag : A) : Reader Bool w A :=
  direct false g fun z => if z = tag then .stop else direct true g fun _ => .stop

def trace (w : G → ℕ) (g : G) (stop : Prop) : Seen Bool w :=
  if stop then block w false g else block w true g ∪ block w false g

theorem blind_run (g : G) (tag : A) (u : Tape Bool w A) :
    run u (blind w g tag) ∅ = trace w g (total u false g = tag) := by
  rw [blind, direct_run, union_empty, trace]
  split <;> simp [direct_run, run]

theorem full_trace (hw : ∀ g, 0 < w g) (g a : G) (s : Bool) (p : Prop) :
    full (trace w g p) s a ↔ a = g ∧ (s = false ∨ ¬ p) := by
  cases s <;> by_cases hp : p <;> simp [full, trace, hp, mem_block, Fin.pos_iff_nonempty.mp (hw a)]

theorem trace_open (hw : ∀ g, 0 < w g) {h g : G} (hg : g ≠ h) (s : Bool) (p : Prop) :
    opened h (trace w g p) s ↔ s = false ∨ ¬ p := by
  constructor
  · rintro ⟨a, _, ha⟩
    exact ((full_trace hw g a s p).mp ha).2
  · intro hs
    exact ⟨g, hg, (full_trace hw g g s p).mpr ⟨rfl, hs⟩⟩

variable [Fintype G]

theorem blind_gap (hw : ∀ g, 0 < w g) {h g : G} (hg : g ≠ h) (p : Prop) :
    gap h (trace w g p) false = (if p then 0 else (w g : ℝ)) - w h ∧
    gap h (trace w g p) true = (w g : ℝ) - (if p then 0 else (w h : ℝ)) := by
  have hu : U 2 = 1 := by norm_num [U]
  by_cases hp : p <;>
    simp [gap_eq, trace_open hw hg, net, paid, full_trace hw, Fintype.univ_bool, hp,
      flag, hg.symm, hu]

theorem mean_const {T : Type} [Fintype T] [Nonempty T] (c : ℝ) :
    mean (fun _ : T => c) = c := by
  have hz : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, mul_div_cancel_left₀ _ hz]

variable [Fintype A]

/-- Exact two-slot residual after reserving every marked datum. No success
is credited on a false positive at a dummy. -/
theorem blind_pair (hw : ∀ g, 0 < w g) {h g : G} (hg : g ≠ h) (tag : A)
    (b d : Bool → G → A) (ht : b false g + d false g = tag) :
    residual h (blind w g tag) b d =
      ((w g : ℝ) - 2 * w h + (if b false g = tag then (w h : ℝ) else 0)) / 2 := by
  have hf (v : Legal w (mark b false (d false))) :
      gap h (run v.val (blind w g tag) ∅) false = -(w h : ℝ) := by
    rw [blind_run, v.property, (blind_gap hw hg _).1]
    simp [mark, ht]
  have ht' (v : Legal w (mark b true (d true))) :
      gap h (run v.val (blind w g tag) ∅) true =
        (w g : ℝ) - (if b false g = tag then 0 else (w h : ℝ)) := by
    rw [blind_run, v.property, (blind_gap hw hg _).2]
    simp [mark]
  letI : Nonempty (Legal w (mark b false (d false))) := legal_nonempty hw _
  letI : Nonempty (Legal w (mark b true (d true))) := legal_nonempty hw _
  rw [residual, mean, Fintype.sum_bool, Fintype.card_bool]
  simp only [hf, ht', mean_const, Nat.cast_ofNat]
  split <;> ring


/-- Average over uniform dummy sums in the first slot. All other sums are free
parameters, so this identity also survives any further independent mixing. -/
theorem uniform_dummy (hw : ∀ g, 0 < w g) {h g : G} (hg : g ≠ h) (tag : A)
    (b d : A → Bool → G → A) (hb : ∀ a, b a false g = a)
    (ht : ∀ a, b a false g + d a false g = tag) :
    mean (fun a => residual h (blind w g tag) (b a) (d a)) =
      ((w g : ℝ) - 2 * w h + w h / (Fintype.card A : ℝ)) / 2 := by
  have hz : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have eq (a : A) := blind_pair hw hg tag (b a) (d a) (ht a)
  simp only [mean, eq, hb, ← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [sum_ite_eq', if_pos (mem_univ tag)]
  field_simp
  ring

/-- Even with a uniform dummy, the one-header-width datum fails on two
slots. The decision to stop may mistake a dummy for the marked value. -/
theorem narrow_failure [Nontrivial A] (hw : ∀ g, 0 < w g) {h g : G}
    (hg : g ≠ h) (he : w g = w h) (tag : A) (b d : A → Bool → G → A)
    (hb : ∀ a, b a false g = a) (ht : ∀ a, b a false g + d a false g = tag) :
    mean (fun a => residual h (blind w g tag) (b a) (d a)) < 0 := by
  rw [uniform_dummy hw hg tag b d hb ht, he]
  have ha : (1 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.one_lt_card
  have hh : (0 : ℝ) < w h := by exact_mod_cast hw h
  have hd : (w h : ℝ) / Fintype.card A < w h := by
    rw [div_lt_iff (by linarith : (0 : ℝ) < Fintype.card A)]
    nlinarith
  linarith

theorem blind_no_pending (hw : ∀ g, 0 < w g) (g : G) (tag : A) (u : Tape Bool w A) :
    pending (run u (blind w g tag) ∅) = 0 := by
  rw [blind_run, pending]
  apply sum_eq_zero
  intro s _
  apply sum_eq_zero
  intro a _
  split
  · rfl
  · rename_i hn
    apply sum_eq_zero
    intro i _
    apply if_neg
    intro hi
    apply hn
    rw [full_trace hw]
    cases s <;> by_cases hp : total u false g = tag <;>
      simp [trace, hp, mem_block] at hi ⊢ <;> assumption

/-- Two blocks per slot. Header sum is initially zero. The only surviving
dummy datum has uniform sum z, while the marked datum has sum zero. -/
def pairBase (z : A) : Bool → Bool → A := fun _ g => if g then z else 0
def pairChange (tag z : A) : Bool → Bool → A := fun _ g => if g then -z else tag

theorem uniform_example [Nontrivial A] {e : ℕ} (he : 0 < e) {tag : A} (ht : tag ≠ 0) :
    (∀ (z : A) (m : Bool) (u : Legal (fun _ => e) (mark (pairBase z) m (pairChange tag z m))),
      uniqueMark false tag u.val m ∧ total u.val m true = 0 ∧
      pending (run u.val (blind (fun _ => e) true 0) ∅) = 0) ∧
    mean (fun z : A => residual false (blind (fun _ => e) true 0)
      (pairBase z) (pairChange tag z)) < 0 := by
  constructor
  · intro z m u
    refine ⟨marked_legal false tag (pairBase z) (pairChange tag z) m
      (fun _ => ht.symm) (by simp [pairBase, pairChange]) u, ?_,
      blind_no_pending (fun _ => he) true 0 u.val⟩
    rw [u.property]
    simp [mark, pairBase, pairChange]
  · exact narrow_failure (w := fun _ => e) (fun _ => he) (by decide : true ≠ false)
      rfl 0 pairBase (pairChange tag) (fun _ => rfl) (by simp [pairBase, pairChange])

end Direct

section Comparison

theorem work_mono : Monotone work := by
  apply monotone_nat_of_le_succ
  intro n
  rw [work_step]
  exact le_add_of_nonneg_right (by split <;> positivity)

variable [Fintype I] [Fintype G]

/-- Number of coupled worlds in which no marked datum was completed. -/
def missed (h : G) (t : Reader I w A) (v : I → Tape I w A) : ℕ :=
  (univ.filter fun m => ¬ opened h (run (v m) t ∅) m).card

theorem missed_count (h : G) (t : Reader I w A) (v : I → Tape I w A) :
    (missed h t v : ℝ) + (∑ m, flag (opened h (run (v m) t ∅) m)) = Fintype.card I := by
  have he : (missed h t v : ℝ) = ∑ m, flag (¬ opened h (run (v m) t ∅) m) := by
    calc
      _ = ∑ _m ∈ univ.filter (fun m => ¬opened h (run (v m) t ∅) m), (1 : ℝ) := by
        simp [missed]
      _ = _ := by
        rw [sum_filter]
        apply sum_congr rfl
        intro m _
        by_cases hp : opened h (run (v m) t ∅) m <;> simp [flag, hp]
  rw [he, ← sum_add_distrib]
  calc
    _ = ∑ _m : I, (1 : ℝ) := by
      apply sum_congr rfl
      intro m _
      by_cases hp : opened h (run (v m) t ∅) m <;> simp [flag, hp]
    _ = _ := by simp

/-- The penalty splits into the price of a cutoff with the same opening count
and the cost of testing more slots than that cutoff. -/
theorem loss_split (h : G) (t : Reader I w A) (u : Tape I w A) (v : I → Tape I w A)
    (ha : ∀ m, agrees u (v m) (front u m t ∅)) :
    survivors (run u t ∅) ≤ missed h t v ∧
    loss h t u v = surplus h u t ∅ univ + w h * shadow (Fintype.card I) (missed h t v) +
      w h * (work (missed h t v) - work (survivors (run u t ∅))) := by
  have he : (∑ m, flag (¬cold (run u t ∅) m ∧ ¬opened h (run (v m) t ∅) m)) =
      (missed h t v : ℝ) - survivors (run u t ∅) := by
    linarith only [contact_count h t u v ha, missed_count h t v]
  constructor
  · have hp : 0 ≤ (missed h t v : ℝ) - survivors (run u t ∅) := by
      rw [← he]
      exact sum_nonneg fun _ _ => by unfold flag; split <;> norm_num
    exact_mod_cast sub_nonneg.mp hp
  · rw [loss, he]
    unfold shadow work
    ring

theorem cutoff_bound (h : G) (hw : ∀ g, 0 < w g)
    (t : Reader I w A) (u : Tape I w A) (v : I → Tape I w A)
    (ha : ∀ m, agrees u (v m) (front u m t ∅)) :
    surplus h u t ∅ univ + w h * shadow (Fintype.card I) (missed h t v) ≤
      ∑ m, gap h (run (v m) t ∅) m := by
  obtain ⟨hn, he⟩ := loss_split h t u v ha
  refine le_trans ?_ (path_budget h hw t u v ha)
  rw [he]
  exact le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (work_mono hn)))

/-- A fixed word searched in uniform order, with the same number of openings
as the adaptive family, attains the lower envelope. Only net search is compared. -/
theorem cutoff_optimal [AddCommGroup A] {R : ℕ} {h : G} (hw : ∀ g, 0 < w g)
    (hd : ∀ g, g ≠ h → 2 * w h ≤ w g) (t : Reader (Fin R) w A)
    (u : Tape (Fin R) w A) (v : Fin R → Tape (Fin R) w A)
    (ha : ∀ m, agrees u (v m) (front u m t ∅))
    {word : Tape (Fin R) w A} {m : Fin R} {tag : A} (hm : uniqueMark h tag word m) :
    mean (searchBill h tag word (R - missed h t v) 0) ≤
      mean (fun j => net h (run (v j) t ∅) j) := by
  have hn : missed h t v ≤ R := by
    exact (card_le_univ _).trans (Fintype.card_fin R).le
  have count := congrArg (fun x : ℝ => w h * U (Fintype.card (Fin R)) * x)
    (missed_count h t v)
  have lower := cutoff_bound h hw t u v ha
  simp only [gap_eq, sum_sub_distrib, ← mul_sum, Fintype.card_fin] at count lower
  rw [cutoff_order hm (Nat.sub_le R (missed h t v)), Nat.sub_sub_self hn,
    Nat.cast_sub hn, add_zero, mean, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [count, lower, surplus_nonneg hd u t ∅ univ]

/-- One partially successful all-miss tape forces a strictly positive
physical residual because every legal tape has positive mass. -/
theorem partial_strict [AddCommGroup A] [Fintype A] {h : G} (hw : ∀ g, 0 < w g)
    (hd : ∀ g, g ≠ h → 2 * w h ≤ w g) (t : Reader I w A) (b d : I → G → A)
    (u : Legal w b)
    (hlo : 0 < missed h t (fun m => shift hw t m (d m) u.val))
    (hhi : missed h t (fun m => shift hw t m (d m) u.val) < Fintype.card I) :
    0 < residual h t b d := by
  let v := fun m => shift hw t m (d m) u.val
  have hp : 0 < loss h t u.val v := by
    obtain ⟨hn, he⟩ := loss_split h t u.val v (fun m => shift_agrees hw t m (d m) u.val)
    rw [he]
    have hh : (0 : ℝ) < w h := by exact_mod_cast hw h
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (surplus_nonneg hd _ _ _ _) (mul_pos hh (shadow_strict hlo hhi)))
      (mul_nonneg hh.le (sub_nonneg.mpr (work_mono hn)))
  have hr : (0 : ℝ) < Fintype.card I := by exact_mod_cast lt_trans hlo hhi
  letI : Nonempty (Legal w b) := ⟨u⟩
  have hl : (0 : ℝ) < Fintype.card (Legal w b) := by exact_mod_cast Fintype.card_pos
  apply lt_of_lt_of_le _ (physical_sharp h hw t b d)
  exact div_pos (div_pos (sum_pos' (fun _ _ => loss_nonneg hd _ _ _)
    ⟨u, mem_univ _, hp⟩) hl) hr

end Comparison

end QAHeader

#print axioms QAHeader.replay
#print axioms QAHeader.couple
#print axioms QAHeader.partition
#print axioms QAHeader.blind_floor
#print axioms QAHeader.blind_threshold
#print axioms QAHeader.adaptive
#print axioms QAHeader.path_budget
#print axioms QAHeader.physical_sharp
#print axioms QAHeader.physical_budget
#print axioms QAHeader.mixed_budget
#print axioms QAHeader.scan_correct
#print axioms QAHeader.cutoff_frequency
#print axioms QAHeader.cutoff_order
#print axioms QAHeader.full_order
#print axioms QAHeader.offer_budget
#print axioms QAHeader.blind_pair
#print axioms QAHeader.uniform_dummy
#print axioms QAHeader.narrow_failure
#print axioms QAHeader.uniform_example
#print axioms QAHeader.loss_split
#print axioms QAHeader.cutoff_bound
#print axioms QAHeader.cutoff_optimal
#print axioms QAHeader.partial_strict
