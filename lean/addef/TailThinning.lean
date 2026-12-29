import Adaptive
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.Lattice

/-!
Increasing blind delivery in a finite adaptive reader.

Only old *positive early stops* have to be pooled. Run a surviving nonblind
tree to its leaf. A late leaf goes straight to a full read. An early leaf
is padded to a set of size d and resampled using that set and its values.
This avoids needing a distribution over prefixes of long executions.
-/

open Finset SquareFlow
noncomputable section
namespace PrivateRead.TailThinning

variable {Q A Y I : Type} {d : ℕ}

section Tables

variable [Fintype Y]

/-- A submeasure of a prescribed (possibly zero) mass. -/
theorem takeMass (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y) (c : ℝ) (hc : 0 ≤ c)
    (hle : c ≤ ∑ y, v y) :
    ∃ w : Y → ℝ, (∀ y, 0 ≤ w y) ∧ (∀ y, w y ≤ v y) ∧ ∑ y, w y = c := by
  rcases hc.eq_or_lt with h | h
  · subst c
    exact ⟨fun _ => 0, fun _ => le_rfl, hv, by simp⟩
  · exact portion v hv c h hle

/-- Fit the positive parts into the available mass. The choice depends
only on the numerical table and cap, even if two inputs induce it. -/
def fit (p e : Y → ℝ) (c : ℝ) (hc : 0 ≤ c) : Y → ℝ :=
  Classical.choose (takeMass (fun y => max (p y - e y) 0) (fun _ => le_max_right _ _)
    (min c (∑ y, max (p y - e y) 0))
    (le_min hc (sum_nonneg fun _ _ => le_max_right _ _)) (min_le_right _ _))

theorem fit_spec (p e : Y → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    (∀ y, 0 ≤ fit p e c hc y) ∧ (∀ y, fit p e c hc y ≤ max (p y - e y) 0) ∧
    ∑ y, fit p e c hc y = min c (∑ y, max (p y - e y) 0) :=
  Classical.choose_spec (takeMass (fun y => max (p y - e y) 0) (fun _ => le_max_right _ _)
    (min c (∑ y, max (p y - e y) 0))
    (le_min hc (sum_nonneg fun _ _ => le_max_right _ _)) (min_le_right _ _))

/-- The two reductions compete for the same mass. Their losses do not add. -/
theorem fit_loss (p e : Y → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : (∑ y, p y) - (∑ y, e y) ≤ c) :
    (∑ y, p y) - (∑ y, e y) ≤ ∑ y, fit p e c hc y := by
  rw [(fit_spec p e c hc).2.2]
  refine le_min h ?_
  rw [← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_left _ _

/-- An extra per-answer scaling cap can break the local loss guarantee.
Take one visiting group of unit mass, with old masses (t, 1-t), and
increase the first blind answer by t. The second answer needs the whole
surviving mass, which cannot fit under its own scaled cap. -/
theorem coordinate_obstruction (t : ℝ) (ht : 0 < t) (ht' : t < 1) (w : Bool → ℝ)
    (cut : ∀ y, w y ≤ max ((if y then t else 1 - t) - (if y then t else 0)) 0)
    (scaled : ∀ y, w y ≤ (1 - t) * (if y then t else 1 - t)) :
    (∑ y, w y) < 1 - t := by
  have h₁ : w true ≤ 0 := by simpa using cut true
  have h₂ : w false ≤ (1 - t) * (1 - t) := scaled false
  have hlt := mul_lt_mul_of_pos_left (sub_lt_self (1 : ℝ) ht) (sub_pos.mpr ht')
  rw [Fintype.sum_bool]
  linarith only [h₁, h₂, hlt]

/-- One group pays the entire deduction if it can. Otherwise every
retained term vanishes. This allows arbitrary overlap between groups. -/
theorem retained_le [Fintype I] (p w : I → ℝ) (e t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (he : 0 ≤ e) (het : e ≤ t)
    (h : ∑ i, p i ≤ t) (hw : ∀ i, w i ≤ max (p i - e) 0) :
    (∑ i, w i) ≤ t - e := by
  classical
  by_cases hlarge : ∃ i, e ≤ p i
  · obtain ⟨i, hi⟩ := hlarge
    have hrest : ∑ j ∈ univ.erase i, w j ≤ ∑ j ∈ univ.erase i, p j :=
      sum_le_sum fun j _ => (hw j).trans (max_le (sub_le_self _ he) (hp j))
    have hsingle := (hw i).trans (max_le le_rfl (sub_nonneg.mpr hi))
    rw [← sum_erase_add _ _ (mem_univ i)] at h ⊢
    linarith only [h, hrest, hsingle]
  · refine le_trans (sum_nonpos ?_) (sub_nonneg.mpr het)
    exact fun i _ => (hw i).trans (max_le (sub_nonpos.mpr
      (le_of_not_ge (fun hi => hlarge ⟨i,hi⟩))) le_rfl)

end Tables

section Groups

variable [Fintype Q] [DecidableEq Q]

abbrev Group (Q : Type) [DecidableEq Q] (d : ℕ) := {s : Finset Q // s.card = d}

/-- The padding convention is fixed across inputs and tapes. -/
def pad (hd : d < Fintype.card Q) (s : Finset Q) (hs : s.card ≤ d) :
    {S : Group Q d // s ⊆ S.val} := by
  have h : ∃ S : Group Q d, s ⊆ S.val := by
    obtain ⟨u, hu, _, hc⟩ := exists_subsuperset_card_eq (subset_univ s) hs
      (by rw [card_univ]; exact hd.le)
    exact ⟨⟨u, hc⟩, hu⟩
  exact ⟨h.choose, h.choose_spec⟩

def bucket (hd : d < Fintype.card Q) (s : Finset Q) : Option (Group Q d) :=
  if h : s.card ≤ d then some (pad hd s h).val else none

theorem covered {hd : d < Fintype.card Q} {s : Finset Q} {S : Group Q d}
    (h : bucket hd s = some S) : s ⊆ S.val := by
  unfold bucket at h
  split at h
  next hs => cases h; exact (pad hd s hs).property
  next => contradiction

def active : Tree Q A Y → ℝ
  | .stop _ => 0
  | .ask _ _ => 1

def visit (hd : d < Fintype.card Q) (x : Q → A) (S : Group Q d) (T : Tree Q A Y) :
    ℝ := if bucket hd (T.seen x) = some S then active T else 0

variable (D : Draw (Tree Q A Y)) (hd : d < Fintype.card Q)

def m (x : Q → A) (S : Group Q d) := D.mean (visit hd x S)

def p (x : Q → A) (S : Group Q d) (y : Y) :=
  D.mean (fun T => visit hd x S T * hit y (T.answer x))

theorem mean_active : D.mean active = 1 - immediate D := by
  have h : (fun T : Tree Q A Y => active T + T.free) = fun _ => 1 := by
    funext T
    cases T <;> simp [active, Tree.free]
  rw [eq_sub_iff_add_eq, immediate, ← Draw.mean_add, h, Draw.mean_const]

theorem visit_bounds (x : Q → A) (S : Group Q d) (T : Tree Q A Y) :
    0 ≤ visit hd x S T ∧ visit hd x S T ≤ active T := by
  unfold visit
  split <;> cases T <;> simp [active]

theorem m_bounds (x : Q → A) (S : Group Q d) :
    0 ≤ m D hd x S ∧ m D hd x S ≤ 1 - immediate D := by
  constructor
  · exact (D.mean_const 0).symm.le.trans (D.mean_mono fun T => (visit_bounds hd x S T).1)
  · exact (D.mean_mono fun T => (visit_bounds hd x S T).2).trans_eq (mean_active D)

theorem p_nonneg (x : Q → A) (S : Group Q d) (y : Y) : 0 ≤ p D hd x S y := by
  apply (D.mean_const 0).symm.le.trans
  exact D.mean_mono fun T => mul_nonneg (visit_bounds hd x S T).1 (by
    unfold hit; split <;> simp)

theorem group_local (x z : Q → A) (S : Group Q d)
    (h : ∀ i ∈ S.val, x i = z i) : p D hd x S = p D hd z S := by
  funext y
  unfold p
  congr 1
  funext T
  unfold visit
  by_cases hx : bucket hd (T.seen x) = some S
  · obtain ⟨ha, hs⟩ := T.agree x z (fun i hi => h i (covered hx hi))
    rw [ha, hs]
  · have hz : bucket hd (T.seen z) ≠ some S := by
      intro hz
      have hs := (T.agree z x (fun i hi => (h i (covered hz hi)).symm)).2
      exact hx (hs ▸ hz)
    simp only [if_neg hx, if_neg hz, zero_mul]

theorem visit_total (x : Q → A) (T : Tree Q A Y) :
    (∑ S, visit hd x S T) + (if d < T.reads x then (1 : ℝ) else 0) = active T := by
  by_cases h : (T.seen x).card ≤ d
  · simp [visit, bucket, h, Tree.reads, not_lt.mpr h]
  · have ha : active T = 1 := by
      cases T with
      | stop y => simp [Tree.seen] at h
      | ask _ _ => rfl
    simp [visit, bucket, h, Tree.reads, lt_of_not_ge h, ha]

theorem m_total (x : Q → A) :
    (∑ S, m D hd x S) + tail D d x = 1 - immediate D := by
  unfold m tail
  rw [D.mean_sum (fun T S => visit hd x S T), ← Draw.mean_add, ← mean_active]
  exact congrArg D.mean (funext (visit_total hd x))

theorem p_dominated {P : (Q → A) → Y → ℝ} (hP : Exact P D) (x : Q → A) (y : Y) :
    (∑ S, p D hd x S y) ≤ P x y - now D y := by
  rw [le_sub_iff_add_le, ← hP x y]
  unfold p now
  rw [D.mean_sum (fun T S => visit hd x S T * hit y (T.answer x)), ← Draw.mean_add]
  apply Draw.mean_mono
  intro T
  rw [← sum_mul]
  have h : (∑ S, visit hd x S T) ≤ active T := by
    rw [← visit_total hd x T]
    exact le_add_of_nonneg_right (by split <;> simp)
  have hn : 0 ≤ hit y (T.answer x) := by unfold hit; split <;> simp
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right h hn) le_rfl)
  cases T <;> simp [active, Tree.root, Tree.answer]

variable [Fintype Y]

theorem sum_p (x : Q → A) (S : Group Q d) : ∑ y, p D hd x S y = m D hd x S := by
  unfold p m
  rw [D.mean_sum (fun T y => visit hd x S T * hit y (T.answer x))]
  simp only [← mul_sum, show ∀ z : Y, ∑ y, hit y z = 1 from
    fun z => delivered_sum (false, z), mul_one]

theorem sum_now : ∑ y, now D y = immediate D := by
  unfold now immediate
  rw [D.mean_sum (fun T y => Tree.root y T)]
  apply congrArg D.mean
  funext T
  cases T with
  | stop z => exact delivered_sum (false, z)
  | ask _ _ => simp [Tree.root, Tree.free]

theorem target_total {P : (Q → A) → Y → ℝ} (hP : Exact P D) (x : Q → A) :
    ∑ y, P x y = 1 := by
  simp_rw [← hP x]
  rw [D.mean_sum (fun T y => hit y (T.answer x))]
  simp only [show ∀ z : Y, ∑ y, hit y z = 1 from fun z => delivered_sum (false, z),
    Draw.mean_const]

end Groups

section Execution

variable [DecidableEq Q]

/-- Values outside s come from a public fixed input. -/
def mask (s : Finset Q) (z x : Q → A) : Q → A := fun i => if i ∈ s then x i else z i

def scan (k : (Q → A) → Tree Q A Y) : List Q → (Q → A) → Tree Q A Y
  | [], z => k z
  | q :: qs, z => .ask q (fun a => scan k qs (Function.update z q a))

theorem scan_run (k : (Q → A) → Tree Q A Y) (L : List Q) (z x : Q → A) :
    (scan k L z).answer x = (k (mask L.toFinset z x)).answer x ∧
    (scan k L z).seen x = L.toFinset ∪ (k (mask L.toFinset z x)).seen x := by
  induction L generalizing z with
  | nil => simp [scan, show mask ∅ z x = z by funext i; simp [mask]]
  | cons q qs ih =>
    have he : mask (q :: qs).toFinset z x =
        mask qs.toFinset (Function.update z q (x q)) x := by
      funext i
      by_cases h : i = q
      · subst i; simp [mask]
      · simp [mask, h]
    obtain ⟨ha, hs⟩ := ih (Function.update z q (x q))
    rw [he, scan, Tree.answer, Tree.seen, ha, hs, List.toFinset_cons, insert_union]
    exact ⟨rfl, rfl⟩

/-- Replay a tree, recording its distinct addresses and replacing its leaves. -/
def follow (k : Finset Q → Tree Q A Y) (s : Finset Q) : Tree Q A Y → Tree Q A Y
  | .stop _ => k s
  | .ask q next => .ask q (fun a => follow k (insert q s) (next a))

theorem follow_run (k : Finset Q → Tree Q A Y) (s : Finset Q) (T : Tree Q A Y)
    (x : Q → A) :
    (follow k s T).answer x = (k (s ∪ T.seen x)).answer x ∧
    s ∪ (follow k s T).seen x = (s ∪ T.seen x) ∪ (k (s ∪ T.seen x)).seen x := by
  induction T generalizing s with
  | stop _ => simp [follow, Tree.answer, Tree.seen]
  | ask q next ih =>
    obtain ⟨ha, hs⟩ := ih (x q) (insert q s)
    simp only [follow, Tree.answer, Tree.seen, union_insert, ← insert_union]
    exact ⟨ha, hs⟩

variable [Fintype Q] [Nonempty A]

def base (Q A : Type) [Nonempty A] : Q → A := fun _ => Classical.arbitrary A

def full (f : (Q → A) → Y) : Tree Q A Y :=
  scan (fun z => .stop (f z)) univ.toList (base Q A)

theorem full_run (f : (Q → A) → Y) (x : Q → A) :
    (full f).answer x = f x ∧ (full f).seen x = univ := by
  have he : mask univ (base Q A) x = x := by funext i; simp [mask]
  simpa [full, he, Tree.answer, Tree.seen] using
    (scan_run (fun z => Tree.stop (f z)) univ.toList (base Q A) x)

/-- The retained output is chosen from a table indexed by the padded
set and its observed values. A rejection triggers a full read. -/
abbrev Key (Q A : Type) [DecidableEq Q] (d : ℕ) := Group Q d × (Q → A)

def key (S : Group Q d) (x : Q → A) : Key Q A d := (S, mask S.val (base Q A) x)

def extend (hd : d < Fintype.card Q) (g : Key Q A d → Option Y) (f : (Q → A) → Y)
    (s : Finset Q) : Tree Q A Y :=
  match bucket hd s with
  | none => full f
  | some S => scan (fun z => (g (S, z)).elim (full f) Tree.stop) S.val.toList (base Q A)

def payoff (x : Q → A) (F : ℕ → Y → ℝ) (T : Tree Q A Y) := F (T.reads x) (T.answer x)

theorem replay_pay (hd : d < Fintype.card Q) (g : Key Q A d → Option Y)
    (f : (Q → A) → Y) (x : Q → A) (F : ℕ → Y → ℝ) (T : Tree Q A Y) :
    payoff x F (follow (extend hd g f) ∅ T) =
      (bucket hd (T.seen x)).elim (F (Fintype.card Q) (f x)) (fun S =>
        (g (key S x)).elim (F (Fintype.card Q) (f x)) (F d)) := by
  obtain ⟨ha, hs⟩ := follow_run (extend hd g f) ∅ T x
  simp only [empty_union] at ha hs
  rw [payoff, Tree.reads, ha, hs]
  obtain ⟨fa, fs⟩ := full_run f x
  unfold extend
  cases h : bucket hd (T.seen x) with
  | none => simp [fa, fs, union_eq_right.mpr (subset_univ _)]
  | some S =>
    obtain ⟨a, s⟩ := scan_run (fun z => (g (S, z)).elim (full f) Tree.stop)
      S.val.toList (base Q A) x
    simp only [toList_toFinset] at a s
    rw [a, s]
    simp only [key, Option.elim_some]
    cases g (S, mask S.val (base Q A) x) with
    | none => simp [fa, fs, union_eq_right.mpr (subset_univ _)]
    | some y => simp [Tree.answer, Tree.seen, union_eq_right.mpr (covered h), S.property]

/-- A blind old leaf is left intact. Only nonblind trees take the new coin. -/
def rewriteTree (hd : d < Fintype.card Q) (T : Tree Q A Y) (coin : Option Y)
    (g : Key Q A d → Option Y) (f : (Q → A) → Y) : Tree Q A Y :=
  match T with
  | .stop y => .stop y
  | .ask _ _ => coin.elim (follow (extend hd g f) ∅ T) Tree.stop

end Execution

section Compilation

variable [Fintype Y]

theorem mean_mul (D : Draw I) (v : I → ℝ) (a : ℝ) :
    D.mean (fun i => v i * a) = D.mean v * a := by
  simp only [Draw.mean, sum_mul, mul_assoc]

theorem mean_hit (D : Draw (Tree Q A Y)) (v : Y → ℝ) :
    D.mean (fun T => ∑ y, T.root y * v y) = ∑ y, now D y * v y := by
  rw [← D.mean_sum (fun T y => T.root y * v y)]
  simp only [mean_mul, now]

/-- Mean payoff measured relative to the full-read payoff B. -/
theorem optionPay (L : Law (Option Y)) (v : Y → ℝ) (c B : ℝ) :
    (Draw.sample L).mean (fun o => o.elim c v) =
      B + (∑ y, L.prob (some y) * (v y - B)) + L.prob none * (c - B) := by
  change (∑ o, L.prob o * o.elim c v) = _
  rw [Fintype.sum_option]
  have h := congrArg (fun t => t * B) (Policy.reply_mass L)
  simp only [mul_sub, sum_sub_distrib, Option.elim_none, Option.elim_some, ← sum_mul]
  simp only [add_mul, one_mul] at h
  linarith only [h]

theorem rootPay (z : Y) (v : Y → ℝ) (B : ℝ) :
    B + ∑ y, hit y z * (v y - B) = v z := by
  classical
  simp [hit]

variable [Fintype Q] [DecidableEq Q] [Nonempty A]
  (hd : d < Fintype.card Q) (L : Law (Option Y))
  (K : Key Q A d → Law (Option Y)) (R : (Q → A) → Law Y)

def lastPay (x : Q → A) (F : ℕ → Y → ℝ) : ℝ :=
  ∑ y, (R x).prob y * F (Fintype.card Q) y

def gain (x : Q → A) (F : ℕ → Y → ℝ) (S : Group Q d) : ℝ :=
  ∑ y, (K (key S x)).prob (some y) * (F d y - lastPay R x F)

variable (G : Draw (Key Q A d → Option Y)) (H : Draw ((Q → A) → Y))
  (hG : ∀ i (v : Option Y → ℝ), G.mean (fun g => v (g i)) = (Draw.sample (K i)).mean v)
  (hH : ∀ i (v : Y → ℝ), H.mean (fun f => v (f i)) = (Draw.sample (R i)).mean v)

theorem replay_mean (x : Q → A) (F : ℕ → Y → ℝ) (T : Tree Q A Y) :
    G.mean (fun g => H.mean (fun f =>
        payoff x F (follow (extend hd g f) ∅ T))) =
      lastPay R x F + (bucket hd (T.seen x)).elim 0 (gain K R x F) := by
  simp only [replay_pay]
  have hf : H.mean (fun f => F (Fintype.card Q) (f x)) = lastPay R x F :=
    hH x (F (Fintype.card Q))
  cases bucket hd (T.seen x) with
  | none => simp [hf, Draw.mean_const]
  | some S =>
    simp only [Option.elim_some]
    have inner (g : Key Q A d → Option Y) :
        H.mean (fun f => (g (key S x)).elim (F (Fintype.card Q) (f x)) (F d)) =
        (g (key S x)).elim (lastPay R x F) (F d) := by
      cases g (key S x) <;> simp [hf, Draw.mean_const]
    simp only [inner]
    rw [hG (key S x) (fun o => o.elim (lastPay R x F) (F d)), optionPay _ _ _ (lastPay R x F)]
    simp [gain]

theorem tree_mean (x : Q → A) (F : ℕ → Y → ℝ) (T : Tree Q A Y) :
    (Draw.sample L).mean (fun coin => G.mean (fun g => H.mean (fun f =>
        payoff x F (rewriteTree hd T coin g f)))) =
      lastPay R x F + (∑ y, T.root y * (F 0 y - lastPay R x F)) +
        active T * (∑ y, L.prob (some y) * (F 0 y - lastPay R x F)) +
        ∑ S, visit hd x S T * (L.prob none * gain K R x F S) := by
  cases T with
  | stop z =>
    simp only [rewriteTree, Draw.mean_const, Tree.root, active, visit, ite_self, zero_mul,
      sum_const_zero, add_zero, rootPay]
    rfl
  | ask q next =>
    let T := Tree.ask q next
    let B := lastPay R x F
    let u := (bucket hd (T.seen x)).elim 0 (gain K R x F)
    have inner (coin : Option Y) :
        G.mean (fun g => H.mean (fun f => payoff x F (rewriteTree hd T coin g f))) =
        coin.elim (B + u) (F 0) := by
      cases coin with
      | none => exact replay_mean hd K R G H hG hH x F T
      | some y =>
        simp only [T, rewriteTree, Option.elim_some, Draw.mean_const]
        rfl
    have splitSum : (∑ S, visit hd x S T * (L.prob none * gain K R x F S)) =
        L.prob none * u := by
      dsimp only [visit, u]
      cases bucket hd (T.seen x) <;> simp [T, active]
    rw [show Tree.ask q next = T from rfl]
    simp only [inner]
    rw [optionPay _ _ _ B, splitSum]
    simp [T, Tree.root, active, B]

variable [Fintype A] [Nonempty Y]

/-- Compile arbitrary legal root, local and full-read kernels into one
finite tape. F observes the *actual* answer and distinct read count. -/
theorem compile (D : Draw (Tree Q A Y)) :
    ∃ E : Draw (Tree Q A Y), ∀ x (F : ℕ → Y → ℝ),
      E.mean (payoff x F) =
        lastPay R x F +
        (∑ y, (now D y + (1 - immediate D) * L.prob (some y)) *
          (F 0 y - lastPay R x F)) +
        ∑ S, (L.prob none * m D hd x S) * gain K R x F S := by
  obtain ⟨G, hG⟩ := Draw.table (fun i => Draw.sample (K i))
  obtain ⟨H, hH⟩ := Draw.table (fun i => Draw.sample (R i))
  refine ⟨D.pair ((Draw.sample L).pair (G.pair H Prod.mk) Prod.mk)
    (fun T t => rewriteTree hd T t.1 t.2.1 t.2.2), ?_⟩
  intro x F
  simp only [Draw.mean_pair, tree_mean hd L K R G H hG hH, Draw.mean_add,
    Draw.mean_const, mean_hit, mean_mul, mean_active]
  rw [← D.mean_sum (fun T S => visit hd x S T * (L.prob none * gain K R x F S))]
  simp only [mean_mul, m, add_mul, sum_add_distrib, mul_sum, mul_assoc, add_assoc]
  congr 1
  congr 1
  congr 1
  apply sum_congr rfl
  intro S _
  ring

end Compilation

section Settlement

variable [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
  (D : Draw (Tree Q A Y)) (hd : d < Fintype.card Q)
  (L : Law (Option Y)) (K : Key Q A d → Law (Option Y))

/-- Expand the two delivery terms and collect the coefficient of the
full read. The coefficient is the unpaid mass at that particular input. -/
theorem payoff_split (R : (Q → A) → Law Y) (a : Y → ℝ)
    (w : (Q → A) → Group Q d → Y → ℝ)
    (ha : ∀ y, now D y + (1 - immediate D) * L.prob (some y) = a y)
    (hw : ∀ x S y, (L.prob none * m D hd x S) * (K (key S x)).prob (some y) = w x S y) :
    ∃ E : Draw (Tree Q A Y), ∀ x (F : ℕ → Y → ℝ),
      E.mean (payoff x F) =
        (∑ y, a y * F 0 y) + (∑ y, (∑ S, w x S y) * F d y) +
        (1 - (∑ y, a y) - ∑ y, ∑ S, w x S y) * lastPay R x F := by
  obtain ⟨E, H⟩ := compile hd L K R D
  refine ⟨E, ?_⟩
  intro x F
  rw [H]
  simp only [ha, gain, mul_sum, ← mul_assoc, hw]
  rw [sum_comm (s := (univ : Finset (Group Q d)))]
  simp only [← sum_mul, mul_sub, sum_sub_distrib]
  ring

theorem root_test (x : Q → A) (y : Y) (T : Tree Q A Y) :
    payoff x (fun n z => if n = 0 then hit y z else 0) T = Tree.root y T := by
  cases T with
  | stop _ => simp [payoff, Tree.reads, Tree.seen, Tree.root, Tree.answer]
  | ask _ _ => simp [payoff, Tree.reads, Tree.seen, Tree.root]

/-- Given feasible early payments, settle the remaining bill on full
reads. No division by a positive residual is assumed. -/
theorem settle (hd0 : 0 < d) (P : (Q → A) → Y → ℝ) (a : Y → ℝ)
    (w : (Q → A) → Group Q d → Y → ℝ)
    (hP : ∀ x, ∑ y, P x y = 1)
    (ha : ∀ y, now D y + (1 - immediate D) * L.prob (some y) = a y)
    (hw : ∀ x S y, (L.prob none * m D hd x S) * (K (key S x)).prob (some y) = w x S y)
    (hcap : ∀ x y, (∑ S, w x S y) ≤ P x y - a y) :
    ∃ E : Draw (Tree Q A Y), Exact P E ∧ now E = a ∧
      ∀ x, tail E d x = 1 - (∑ y, a y) - ∑ y, ∑ S, w x S y := by
  let r := fun x y => P x y - a y - ∑ S, w x S y
  let debt := fun x => 1 - (∑ y, a y) - ∑ y, ∑ S, w x S y
  have hr (x : Q → A) (y : Y) : 0 ≤ r x y := sub_nonneg.mpr (hcap x y)
  have ht (x : Q → A) : ∑ y, r x y = debt x := by
    simp only [r, sum_sub_distrib, hP, debt]
  let R := fun x => Law.condition (r x) (hr x) (debt x) (ht x)
    (Law.point (Classical.arbitrary Y))
  obtain ⟨E, hE⟩ := payoff_split D hd L K R a w ha hw
  refine ⟨E, ?_, ?_, ?_⟩
  · intro x y
    change E.mean (payoff x (fun _ z => hit y z)) = P x y
    rw [hE, lastPay, sum_hit, sum_hit, sum_hit]
    have h : debt x * (R x).prob y = r x y := Law.condition_apply ..
    change a y + (∑ S, w x S y) + debt x * (R x).prob y = _
    rw [h]
    dsimp only [r]
    ring
  · funext y
    have h := hE (base Q A) (fun n z => if n = 0 then hit y z else 0)
    have he : payoff (base Q A) (fun n z => if n = 0 then hit y z else 0) = Tree.root y :=
      funext (root_test _ y)
    rw [he] at h
    simpa [now, lastPay, hd0.ne', (hd0.trans hd).ne', sum_hit] using h
  · intro x
    have h := hE x (fun n _ => if d < n then 1 else 0)
    simpa [tail, payoff, lastPay, hd, Law.mass] using h

end Settlement

section Thinning

variable [Fintype Y]

def resample (e : Y → ℝ) (α : ℝ) (hα : 0 ≤ α) (v : Y → ℝ) (hv : ∀ y, 0 ≤ v y) :
    Law (Option Y) :=
  let c := α * ∑ y, v y
  let hc := mul_nonneg hα (sum_nonneg (s := univ) (fun y _ => hv y))
  Law.step c (fit v e c hc) (fit_spec v e c hc).1
    ((fit_spec v e c hc).2.2.le.trans (min_le_left _ _))

theorem resample_spec (e : Y → ℝ) (α : ℝ) (hα : 0 ≤ α) (v : Y → ℝ)
    (hv : ∀ y, 0 ≤ v y) (t : ℝ) (ht : ∑ y, v y = t)
    (hs : t - (∑ y, e y) ≤ α * t) :
    (∀ y, α * t * (resample e α hα v hv).prob (some y) ≤ max (v y - e y) 0) ∧
    t - (∑ y, e y) ≤ ∑ y, α * t * (resample e α hα v hv).prob (some y) := by
  subst t
  have hc := mul_nonneg hα (sum_nonneg (s := univ) (fun y _ => hv y))
  simp only [resample, Law.step_stop]
  exact ⟨(fit_spec v e _ hc).2.1, fit_loss v e _ hc hs⟩

variable [Fintype Q] [DecidableEq Q] [Nonempty A]
  (D : Draw (Tree Q A Y)) (hd : d < Fintype.card Q)

def localKernel (e : Y → ℝ) (L : Law (Option Y)) (i : Key Q A d) : Law (Option Y) :=
  resample e (L.prob none) (L.nonneg none) (p D hd i.2 i.1) (p_nonneg D hd i.2 i.1)

theorem localKernel_apply (e : Y → ℝ) (L : Law (Option Y)) (x : Q → A) (S : Group Q d) :
    localKernel D hd e L (key S x) =
      resample e (L.prob none) (L.nonneg none) (p D hd x S) (p_nonneg D hd x S) := by
  have h := group_local D hd (mask S.val (base Q A) x) x S
    (fun i hi => by simp [mask, hi])
  simp only [localKernel, key, h]

def kept (e : Y → ℝ) (L : Law (Option Y)) (x : Q → A) (S : Group Q d) (y : Y) :=
  L.prob none * m D hd x S * (localKernel D hd e L (key S x)).prob (some y)

theorem kept_spec (e : Y → ℝ) (L : Law (Option Y))
    (hL : (1 - immediate D) * L.prob none = 1 - immediate D - ∑ y, e y)
    (x : Q → A) (S : Group Q d) :
    (∀ y, kept D hd e L x S y ≤ max (p D hd x S y - e y) 0) ∧
    m D hd x S - (∑ y, e y) ≤ ∑ y, kept D hd e L x S y := by
  have hn : 0 ≤ 1 - L.prob none := sub_nonneg.mpr
    ((le_add_of_nonneg_right (sum_nonneg (s := univ) fun y _ => L.nonneg (some y))).trans_eq
      (Policy.reply_mass L))
  have h := mul_le_mul_of_nonneg_right (m_bounds D hd x S).2 hn
  have hs : m D hd x S - (∑ y, e y) ≤ L.prob none * m D hd x S := by
    linarith only [h, hL]
  simp only [kept, localKernel_apply]
  exact resample_spec e _ (L.nonneg none) _ (p_nonneg D hd x S) _ (sum_p D hd x S) hs

theorem kept_total (e : Y → ℝ) (L : Law (Option Y))
    (hL : (1 - immediate D) * L.prob none = 1 - immediate D - ∑ y, e y)
    (x : Q → A) :
    1 - immediate D - tail D d x - ((Fintype.card Q).choose d : ℝ) * (∑ y, e y) ≤
      ∑ y, ∑ S, kept D hd e L x S y := by
  have h := sum_le_sum (s := univ) fun S _ => (kept_spec D hd e L hL x S).2
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset_len,
    eq_sub_of_add_eq (m_total D hd x), sum_comm (s := (univ : Finset (Group Q d)))] at h
  exact h

variable [Fintype A] [Nonempty Y] {P : (Q → A) → Y → ℝ}

/-- Pointwise transformation for any exact tape and any feasible vector
increment. In particular, it needs no optimizer and no strict slack. -/
theorem increase (hd0 : 0 < d) (hP : Exact P D) (e : Y → ℝ) (he : ∀ y, 0 ≤ e y)
    (hcap : ∀ x y, now D y + e y ≤ P x y) :
    ∃ E : Draw (Tree Q A Y), Exact P E ∧ (∀ y, now E y = now D y + e y) ∧
      immediate E = immediate D + (∑ y, e y) ∧
      ∀ x, tail E d x ≤ tail D d x +
        (((Fintype.card Q).choose d : ℝ) - 1) * (∑ y, e y) := by
  have hδ : (∑ y, e y) ≤ 1 - immediate D := by
    have h := sum_le_sum (s := univ) fun y _ => hcap (base Q A) y
    rw [sum_add_distrib, sum_now, target_total D hP] at h
    exact le_sub_iff_add_le'.mpr h
  let L := Law.step (1 - immediate D) e he hδ
  have hL : (1 - immediate D) * L.prob none = 1 - immediate D - ∑ y, e y :=
    Law.step_continue ..
  let a := fun y => now D y + e y
  have ha (y : Y) : now D y + (1 - immediate D) * L.prob (some y) = a y := by
    rw [show (1 - immediate D) * L.prob (some y) = e y from Law.step_stop ..]
  have ht : (∑ y, a y) = immediate D + (∑ y, e y) := by
    simp only [a, sum_add_distrib, sum_now]
  have hw (x : Q → A) (y : Y) : (∑ S, kept D hd e L x S y) ≤ P x y - a y := by
    dsimp only [a]
    rw [← sub_sub]
    exact retained_le (fun S => p D hd x S y) _ _ _ (fun S => p_nonneg D hd x S y)
      (he y) (le_sub_iff_add_le'.mpr (hcap x y)) (p_dominated D hd hP x y)
      (fun S => (kept_spec D hd e L hL x S).1 y)
  obtain ⟨E, hE, hnow, htail⟩ := settle D hd L (localKernel D hd e L) hd0 P a
    (kept D hd e L) (target_total D hP) ha (fun _ _ _ => rfl) hw
  refine ⟨E, hE, congrFun hnow, ?_, ?_⟩
  · rw [← sum_now, hnow, ht]
  · intro x
    rw [htail, ht]
    linarith only [kept_total D hd e L hL x]

end Thinning

section Witness

variable [Fintype Q] [DecidableEq Q]
  (D : Draw (Tree Q A Y)) (hd : d < Fintype.card Q)
  {P : (Q → A) → Y → ℝ} (hP : Exact P D) (o : Q → A)

/-- Each padded group may use a different completion for each answer. -/
theorem completion_cap (y : Y) (S : Group Q d) (z : Q → A)
    (hz : ∀ i ∈ S.val, o i = z i) : p D hd o S y ≤ P z y - now D y := by
  rw [group_local D hd o z S hz]
  exact (single_le_sum (f := fun U => p D hd z U y) (fun U _ => p_nonneg D hd z U y)
    (mem_univ S)).trans (p_dominated D hd hP z y)

theorem answer_budget (y : Y) :
    P o y ≤ now D y + (∑ S, p D hd o S y) + tail D d o := by
  rw [← hP o y]
  unfold now p tail
  rw [D.mean_sum (fun T S => visit hd o S T * hit y (T.answer o)),
    ← Draw.mean_add, ← Draw.mean_add]
  apply Draw.mean_mono
  intro T
  rw [← sum_mul]
  have h : hit y (T.answer o) = T.root y + active T * hit y (T.answer o) := by
    cases T <;> simp [Tree.root, Tree.answer, active]
  conv_lhs => rw [h, ← visit_total hd o T, add_mul]
  rw [← add_assoc]
  apply add_le_add le_rfl
  apply mul_le_of_le_one_right (by split <;> simp)
  unfold hit
  split <;> simp

/-- The single-answer version of the completion witness. -/
theorem one_witness (y : Y) (z : Group Q d → (Q → A))
    (hz : ∀ S, ∀ i ∈ S.val, o i = z S i) :
    P o y - (∑ S, P (z S) y) + (((Fintype.card Q).choose d : ℝ) - 1) * now D y ≤
      tail D d o := by
  have h := sum_le_sum (s := univ) fun S _ => completion_cap D hd hP o y S (z S) (hz S)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset_len] at h
  linarith only [h, answer_budget D hd hP o y]

/-- Equation (6). Charge the late event once across all answers. -/
theorem witness [Fintype Y] (z : Group Q d → Y → (Q → A))
    (hz : ∀ S y, ∀ i ∈ S.val, o i = z S y i) :
    1 - (∑ S, ∑ y, P (z S y) y) + (((Fintype.card Q).choose d : ℝ) - 1) * immediate D ≤
      tail D d o := by
  have per (S : Group Q d) : m D hd o S ≤ (∑ y, P (z S y) y) - immediate D := by
    rw [← sum_p, ← sum_now, ← sum_sub_distrib]
    exact sum_le_sum fun y _ => completion_cap D hd hP o y S (z S y) (hz S y)
  have h := sum_le_sum (s := univ) fun S _ => per S
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset_len] at h
  linarith only [h, m_total D hd o]

end Witness

section Frontier

variable [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]

def floorMass (P : (Q → A) → Y → ℝ) (y : Y) := least (fun x => P x y)
def commonMass (P : (Q → A) → Y → ℝ) := ∑ y, floorMass P y

/-- Every element is a uniform bound over all inputs of a *single*
exact tape with exactly b probability of zero queries. -/
def prices (P : (Q → A) → Y → ℝ) (d : ℕ) (b : ℝ) : Set ℝ :=
  {t | ∃ D : Draw (Tree Q A Y), Exact P D ∧ immediate D = b ∧ ∀ x, tail D d x ≤ t}

def frontier (P : (Q → A) → Y → ℝ) (d : ℕ) (b : ℝ) := sInf (prices P d b)

variable {P : (Q → A) → Y → ℝ} {b c : ℝ}

theorem now_le_floor {D : Draw (Tree Q A Y)} (hP : Exact P D) (y : Y) :
    now D y ≤ floorMass P y := by
  obtain ⟨x, hx⟩ := least_attained (fun x => P x y)
  rw [floorMass, hx, ← hP x y]
  apply Draw.mean_mono
  intro T
  cases T with
  | stop _ => exact le_rfl
  | ask _ _ => simp only [Tree.root]; unfold hit; split <;> simp

/-- The scalar version chooses an increment from the unused common law. -/
theorem increase_to (hd0 : 0 < d) (hd : d < Fintype.card Q)
    {D : Draw (Tree Q A Y)} (hP : Exact P D)
    (hlo : immediate D ≤ c) (hhi : c ≤ commonMass P) :
    ∃ E : Draw (Tree Q A Y), Exact P E ∧ immediate E = c ∧
      ∀ x, tail E d x ≤ tail D d x +
        (((Fintype.card Q).choose d : ℝ) - 1) * (c - immediate D) := by
  have hcap : c - immediate D ≤ ∑ y, (floorMass P y - now D y) := by
    rw [sum_sub_distrib, sum_now]
    exact sub_le_sub hhi le_rfl
  obtain ⟨e, he, hle, ht⟩ := takeMass _ (fun y => sub_nonneg.mpr (now_le_floor hP y))
    _ (sub_nonneg.mpr hlo) hcap
  have h (x : Q → A) (y : Y) : now D y + e y ≤ P x y :=
    (le_sub_iff_add_le'.mp (hle y)).trans (least_le (fun z => P z y) x)
  obtain ⟨E, hE, _, hb, ht'⟩ := increase D hd hd0 hP e he h
  rw [ht, add_sub_cancel] at hb
  rw [ht] at ht'
  exact ⟨E, hE, hb, ht'⟩

theorem prices_nonneg {t : ℝ} (ht : t ∈ prices P d b) : 0 ≤ t := by
  obtain ⟨D, _, _, hD⟩ := ht
  refine le_trans ?_ (hD (base Q A))
  exact (D.mean_const 0).symm.le.trans (D.mean_mono fun _ => by split <;> simp)

theorem frontier_le {t : ℝ} (ht : t ∈ prices P d b) : frontier P d b ≤ t :=
  csInf_le ⟨0, fun _ h => prices_nonneg h⟩ ht

def mapDraw (D : Draw I) (f : I → Y) : Draw Y :=
  ⟨D.Seed, D.law, f ∘ D.decode⟩

theorem map_mean (D : Draw I) (f : I → Y) (v : Y → ℝ) :
    (mapDraw D f).mean v = D.mean (fun i => v (f i)) := rfl

/-- A full-read baseline exists for every table of finite laws. -/
theorem baseline (hQ : 0 < Fintype.card Q) (hp : ∀ x y, 0 ≤ P x y)
    (hm : ∀ x, ∑ y, P x y = 1) :
    ∃ D : Draw (Tree Q A Y), Exact P D ∧ immediate D = 0 := by
  let R := fun x => (⟨P x, hp x, hm x⟩ : Law Y)
  obtain ⟨H, hH⟩ := Draw.table (fun x => Draw.sample (R x))
  let D := mapDraw H full
  refine ⟨D, ?_, ?_⟩
  · intro x y
    have h : ∀ f : (Q → A) → Y, (full f).answer x = f x := fun f => (full_run f x).1
    simp only [D, map_mean, h]
    rw [hH x (hit y)]
    exact sum_hit (P x) y
  · have free (f : (Q → A) → Y) : Tree.free (full f) = 0 := by
      have h := (full_run f (base Q A)).2
      generalize full f = T at h ⊢
      cases T with
      | ask _ _ => rfl
      | stop _ =>
        have hn := congrArg Finset.card h
        simp [Tree.seen, hQ.ne] at hn
    simp only [D, immediate, map_mean, free, Draw.mean_const]

variable (hd0 : 0 < d) (hd : d < Fintype.card Q)
  (hp : ∀ x y, 0 ≤ P x y) (hm : ∀ x, ∑ y, P x y = 1)

/-- The cap 1-b itself is feasible. This also handles b=1. -/
theorem price_cap (hb : 0 ≤ b) (hbh : b ≤ commonMass P) : 1 - b ∈ prices P d b := by
  obtain ⟨D, hP, hD⟩ := baseline (hd0.trans hd) hp hm
  obtain ⟨E, hE, he, _⟩ := increase_to hd0 hd hP (hD.le.trans hb) hbh
  refine ⟨E, hE, he, ?_⟩
  intro x
  rw [← he, ← m_total E hd x]
  exact le_add_of_nonneg_left (sum_nonneg fun S _ => (m_bounds E hd x S).1)

theorem frontier_bounds (hb : 0 ≤ b) (hbh : b ≤ commonMass P) :
    0 ≤ frontier P d b ∧ frontier P d b ≤ 1 - b := by
  have h := price_cap hd0 hd hp hm hb hbh
  exact ⟨le_csInf ⟨_, h⟩ (fun _ h' => prices_nonneg h'), frontier_le h⟩

/-- Section 3, without assuming the infimum is attained. -/
theorem tail_upper (hb : 0 ≤ b) (hbc : b ≤ c) (hch : c ≤ commonMass P) :
    frontier P d c ≤ frontier P d b +
      (((Fintype.card Q).choose d : ℝ) - 1) * (c - b) := by
  rw [← sub_le_iff_le_add]
  apply le_csInf ⟨_, price_cap hd0 hd hp hm hb (hbc.trans hch)⟩
  rintro t ⟨D, hP, he, ht⟩
  obtain ⟨E, hE, hE', h⟩ := increase_to hd0 hd hP (he.le.trans hbc) hch
  rw [he] at h
  rw [sub_le_iff_le_add]
  exact frontier_le ⟨E, hE, hE', fun x => (h x).trans (add_le_add (ht x) le_rfl)⟩

end Frontier

section Curves

/-- A single private toss between two finite tapes. -/
def coin (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : Law Bool where
  prob b := if b then a else 1 - a
  nonneg b := by cases b; exact sub_nonneg.mpr ha'; exact ha
  mass := by simp [Fintype.sum_bool, add_comm]

def mix (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (D E : Draw I) : Draw I :=
  (Draw.sample (coin a ha ha')).pair (D.pair E Prod.mk) (fun b v => if b then v.2 else v.1)

theorem mix_mean (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (D E : Draw I) (f : I → ℝ) :
    (mix a ha ha' D E).mean f = (1 - a) * D.mean f + a * E.mean f := by
  rw [mix, Draw.mean_pair]
  change (∑ b : Bool, (coin a ha ha').prob b *
    (D.pair E Prod.mk).mean (fun v => f (if b then v.2 else v.1))) = _
  simp [Fintype.sum_bool, coin, Draw.mean_pair, Draw.mean_const, add_comm]

variable [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A] [Fintype Y] [Nonempty Y]
  {P : (Q → A) → Y → ℝ} {b c t u : ℝ}

theorem mix_prices (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : t ∈ prices P d b) (hu : u ∈ prices P d c) :
    (1 - a) * t + a * u ∈ prices P d ((1 - a) * b + a * c) := by
  obtain ⟨D, hD, hb, h⟩ := ht
  obtain ⟨E, hE, hc, h'⟩ := hu
  refine ⟨mix a ha ha' D E, ?_, ?_, ?_⟩
  · intro x y
    rw [mix_mean, hD, hE]
    ring
  · rw [immediate, mix_mean, ← hb, ← hc]
    rfl
  · intro x
    rw [tail, mix_mean]
    exact add_le_add (mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr ha'))
      (mul_le_mul_of_nonneg_left (h' x) ha)

/-- Only blind leaves pay the redundant first query. -/
def delay (q : Q) : Tree Q A Y → Tree Q A Y
  | .stop y => .ask q (fun _ => .stop y)
  | .ask i next => .ask i next

theorem delay_prices (q : Q) (hd0 : 0 < d) (ht : t ∈ prices P d b) : t ∈ prices P d 0 := by
  obtain ⟨D, hD, _, h⟩ := ht
  refine ⟨mapDraw D (delay q), ?_, ?_, ?_⟩
  · intro x y
    have he : ∀ T : Tree Q A Y, (delay q T).answer x = T.answer x := by
      intro T
      cases T <;> rfl
    simp only [map_mean, he]
    exact hD x y
  · have he : ∀ T : Tree Q A Y, (delay q T).free = 0 := by
      intro T
      cases T <;> rfl
    simp only [immediate, map_mean, he, Draw.mean_const]
  · intro x
    refine le_trans ?_ (h x)
    rw [tail, map_mean]
    apply Draw.mean_mono
    intro T
    cases T with
    | ask _ _ => exact le_rfl
    | stop _ => simp [delay, Tree.seen, Tree.reads, hd0.ne']

/-- Passing an affine upper bound to an infimum also works at zero slope. -/
theorem affine_inf {s : Set ℝ} (hs : s.Nonempty) {a v z : ℝ} (ha : 0 ≤ a)
    (h : ∀ t ∈ s, z ≤ a * t + v) : z ≤ a * sInf s + v := by
  rcases ha.eq_or_lt with he | he
  · obtain ⟨t, ht⟩ := hs
    simpa [← he] using h t ht
  · rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff he]
    apply le_csInf hs
    intro t ht
    rw [div_le_iff he, mul_comm, sub_le_iff_le_add]
    exact h t ht

theorem frontier_mix (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : (prices P d b).Nonempty) (hc : (prices P d c).Nonempty) :
    frontier P d ((1 - a) * b + a * c) ≤ (1 - a) * frontier P d b + a * frontier P d c := by
  apply affine_inf hb (sub_nonneg.mpr ha')
  intro t ht
  rw [add_comm ((1 - a) * t)]
  apply affine_inf hc ha
  intro u hu
  rw [add_comm (a * u)]
  exact frontier_le (mix_prices a ha ha' ht hu)

variable (hd0 : 0 < d) (hd : d < Fintype.card Q)
  (hp : ∀ x y, 0 ≤ P x y) (hm : ∀ x, ∑ y, P x y = 1)

theorem frontier_mono (hb : 0 ≤ b) (hbc : b ≤ c) (hch : c ≤ commonMass P) :
    frontier P d b ≤ frontier P d c := by
  rcases hbc.eq_or_lt with h | h
  · rw [h]
  have hc := hb.trans_lt h
  obtain ⟨q⟩ := Fintype.card_pos_iff.mp (hd0.trans hd)
  apply le_csInf ⟨_, price_cap hd0 hd hp hm hc.le hch⟩
  intro t ht
  have ha : b / c ≤ 1 := (div_le_one hc).mpr hbc
  have h' := mix_prices (b / c) (div_nonneg hb hc.le) ha (delay_prices q hd0 ht) ht
  rw [mul_zero, zero_add, div_mul_cancel₀ _ hc.ne',
    show (1 - b / c) * t + b / c * t = t by ring] at h'
  exact frontier_le h'

theorem common_bounds : 0 ≤ commonMass P ∧ commonMass P ≤ 1 := by
  constructor
  · apply sum_nonneg
    intro y _
    obtain ⟨x, hx⟩ := least_attained (fun x => P x y)
    rw [floorMass, hx]
    exact hp x y
  · rw [← hm (base Q A)]
    exact sum_le_sum fun y _ => least_le (fun x => P x y) (base Q A)

/-- Necessary inequalities in (1) for this table and this tail. -/
theorem endpoints :
    0 ≤ commonMass P ∧ commonMass P ≤ 1 ∧ 0 ≤ frontier P d 0 ∧
    frontier P d 0 ≤ frontier P d (commonMass P) ∧
    frontier P d (commonMass P) ≤ min (1 - commonMass P)
      (frontier P d 0 + (((Fintype.card Q).choose d : ℝ) - 1) * commonMass P) := by
  obtain ⟨h, h'⟩ := common_bounds hp hm
  refine ⟨h, h', (frontier_bounds hd0 hd hp hm le_rfl h).1,
    frontier_mono hd0 hd hp hm le_rfl h le_rfl,
    le_min (frontier_bounds hd0 hd hp hm h le_rfl).2 ?_⟩
  simpa only [sub_zero] using tail_upper hd0 hd hp hm le_rfl h le_rfl

/-- Both bounds in (3), allowing either endpoint for b. -/
theorem curve (hh : 0 < commonMass P) (hb : 0 ≤ b) (hbh : b ≤ commonMass P) :
    max (frontier P d 0) (frontier P d (commonMass P) -
        (((Fintype.card Q).choose d : ℝ) - 1) * (commonMass P - b)) ≤ frontier P d b ∧
    frontier P d b ≤ frontier P d 0 +
      (frontier P d (commonMass P) - frontier P d 0) * b / commonMass P := by
  constructor
  · exact max_le (frontier_mono hd0 hd hp hm le_rfl hb hbh)
      (sub_le_iff_le_add.mpr (tail_upper hd0 hd hp hm hb hbh le_rfl))
  · have h := frontier_mix (b / commonMass P) (div_nonneg hb hh.le) ((div_le_one hh).mpr hbh)
      ⟨_, price_cap hd0 hd hp hm le_rfl hh.le⟩ ⟨_, price_cap hd0 hd hp hm hh.le le_rfl⟩
    rw [mul_zero, zero_add, div_mul_cancel₀ _ hh.ne'] at h
    apply h.trans_eq
    ring

end Curves

section Attainment

variable {X : Type} [Fintype I]

/-- Collect the weights of seeds with the same behavior. -/
def tally (D : Draw X) (index : X → I) : Law I where
  prob i := D.mean (fun T => hit i (index T))
  nonneg i := (D.mean_const 0).symm.le.trans (D.mean_mono fun T => by
    unfold hit; split <;> simp)
  mass := by
    rw [D.mean_sum (fun T i => hit i (index T))]
    simp only [show ∀ i : I, ∑ j, hit j i = 1 from fun i => delivered_sum (false, i),
      Draw.mean_const]

theorem tally_mean (D : Draw X) (index : X → I) (rep : I → X) (v : X → ℝ)
    (h : ∀ T, v (rep (index T)) = v T) :
    ∑ i, (tally D index).prob i * v (rep i) = D.mean v := by
  simp only [tally, ← mean_mul]
  rw [D.mean_sum (fun T i => hit i (index T) * v (rep i))]
  classical
  simp [hit, h]

theorem closed_all {J : Type} {f : (I → ℝ) → J → Prop}
    (h : ∀ j, IsClosed {w | f w j}) : IsClosed {w | ∀ j, f w j} := by
  rw [show {w | ∀ j, f w j} = ⋂ j, {w | f w j} by ext; simp]
  exact isClosed_iInter h

variable [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
  {P : (Q → A) → Y → ℝ} {b : ℝ}

/-- A finite menu representing every deterministic behavior suffices
to turn the infimum over arbitrary draws into a minimum. -/
theorem menu_min (rep : I → Tree Q A Y) (index : Tree Q A Y → I)
    (ha : ∀ T x, (rep (index T)).answer x = T.answer x)
    (hs : ∀ T x, (rep (index T)).seen x = T.seen x)
    (hf : ∀ T, (rep (index T)).free = T.free)
    (hne : (prices P d b).Nonempty) : frontier P d b ∈ prices P d b := by
  let avg := fun (v : Tree Q A Y → ℝ) (w : I → ℝ) => ∑ i, w i * v (rep i)
  let out := fun x y (T : Tree Q A Y) => hit y (T.answer x)
  let late := fun x (T : Tree Q A Y) => if d < T.reads x then (1 : ℝ) else 0
  let C : Set (I → ℝ) := Set.Icc 0 1 ∩
    {w | (∑ i, w i) = 1 ∧ avg Tree.free w = b ∧ ∀ x y, avg (out x y) w = P x y}
  let cost := fun w => univ.sup' univ_nonempty (fun x => avg (late x) w)
  have cont (v) : Continuous (avg v) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have compact : IsCompact C := by
    apply isCompact_Icc.inter_right
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (IsClosed.inter (isClosed_eq (cont _) continuous_const) ?_)
    · exact continuous_finset_sum _ fun i _ => continuous_apply i
    · exact closed_all fun x => closed_all fun y => isClosed_eq (cont (out x y)) continuous_const
  have hc : Continuous cost :=
    Continuous.finset_sup'_apply (f := fun x => avg (late x)) univ_nonempty
      (fun x _ => cont _)
  have push (t : ℝ) (ht : t ∈ prices P d b) : ∃ w ∈ C, cost w ≤ t := by
    obtain ⟨D, hD, hb, htail⟩ := ht
    let W := tally D index
    refine ⟨W.prob, ⟨⟨W.nonneg, ?_⟩, W.mass, ?_, ?_⟩, ?_⟩
    · intro i
      exact (single_le_sum (f := W.prob) (fun j _ => W.nonneg j) (mem_univ i)).trans_eq W.mass
    · exact (tally_mean D index rep Tree.free hf).trans hb
    · intro x y
      exact (tally_mean D index rep (out x y) (fun T => by simp [out, ha])).trans (hD x y)
    · apply Finset.sup'_le
      intro x _
      exact (tally_mean D index rep (late x)
        (fun T => by simp [late, Tree.reads, hs])).le.trans (htail x)
  obtain ⟨t, ht⟩ := hne
  obtain ⟨w, hw, _⟩ := push t ht
  obtain ⟨u, hu, hmin⟩ := compact.exists_isMinOn ⟨w, hw⟩ hc.continuousOn
  let E : Draw (Tree Q A Y) := ⟨I, ⟨u, hu.1.1, hu.2.1⟩, rep⟩
  have hcost : cost u ∈ prices P d b :=
    ⟨E, hu.2.2.2, hu.2.2.1, fun x => le_sup' (fun z => avg (late z) u) (mem_univ x)⟩
  have hleast : IsLeast (prices P d b) (cost u) := by
    refine ⟨hcost, ?_⟩
    intro r hr
    obtain ⟨v, hv, hvr⟩ := push r hr
    exact (show cost u ≤ cost v from hmin hv).trans hvr
  rw [frontier, hleast.csInf_eq]
  exact hcost

/-- Take representatives of the realized answer/seen tables. No bound
on tree depth or repeated queries is needed for finiteness. -/
theorem attained [Fintype Y] (hne : (prices P d b).Nonempty) :
    frontier P d b ∈ prices P d b := by
  classical
  let record := fun (T : Tree Q A Y) (x : Q → A) => (T.answer x, T.seen x)
  let J := Set.range record
  letI : Fintype J := Fintype.ofFinite _
  let rep : J → Tree Q A Y := fun j => j.property.choose
  let index : Tree Q A Y → J := fun T => ⟨record T, T, rfl⟩
  have h (T : Tree Q A Y) (x : Q → A) : record (rep (index T)) x = record T x :=
    congrFun (index T).property.choose_spec x
  have hs (T : Tree Q A Y) (x : Q → A) : (rep (index T)).seen x = T.seen x :=
    congrArg Prod.snd (h T x)
  refine menu_min rep index (fun T x => congrArg Prod.fst (h T x)) hs ?_ hne
  intro T
  have he := hs T (base Q A)
  generalize rep (index T) = U at he ⊢
  cases T <;> cases U <;> simp [Tree.seen, Tree.free] at he ⊢
  exact Finset.insert_ne_empty _ _ he.symm

theorem frontier_attained [Fintype Y] [Nonempty Y] (hd0 : 0 < d) (hd : d < Fintype.card Q)
    (hp : ∀ x y, 0 ≤ P x y) (hm : ∀ x, ∑ y, P x y = 1)
    (hb : 0 ≤ b) (hbh : b ≤ commonMass P) :
    ∃ D : Draw (Tree Q A Y), Exact P D ∧ immediate D = b ∧
      ∀ x, tail D d x ≤ frontier P d b :=
  attained ⟨_, price_cap hd0 hd hp hm hb hbh⟩

/-- The frontier equals the minimum of the actual worst-input tails,
including both the existence of a minimizer and the universal lower bound. -/
theorem frontier_minmax [Fintype Y] [Nonempty Y] (hd0 : 0 < d) (hd : d < Fintype.card Q)
    (hp : ∀ x y, 0 ≤ P x y) (hm : ∀ x, ∑ y, P x y = 1)
    (hb : 0 ≤ b) (hbh : b ≤ commonMass P) :
    IsLeast {t : ℝ | ∃ D : Draw (Tree Q A Y), Exact P D ∧ immediate D = b ∧
      univ.sup' univ_nonempty (tail D d) = t} (frontier P d b) := by
  have hl (D : Draw (Tree Q A Y)) (hD : Exact P D) (hb' : immediate D = b) :
      frontier P d b ≤ univ.sup' univ_nonempty (tail D d) :=
    frontier_le ⟨D, hD, hb', fun x => le_sup' (tail D d) (mem_univ x)⟩
  constructor
  · obtain ⟨D, hD, hb', ht⟩ := frontier_attained hd0 hd hp hm hb hbh
    exact ⟨D, hD, hb', le_antisymm (Finset.sup'_le _ _ (fun x _ => ht x)) (hl D hD hb')⟩
  · rintro _ ⟨D, hD, hb', rfl⟩
    exact hl D hD hb'

end Attainment

#print axioms compile
#print axioms coordinate_obstruction
#print axioms increase
#print axioms increase_to
#print axioms tail_upper
#print axioms endpoints
#print axioms curve
#print axioms frontier_attained
#print axioms frontier_minmax
#print axioms witness
#print axioms one_witness

end PrivateRead.TailThinning
