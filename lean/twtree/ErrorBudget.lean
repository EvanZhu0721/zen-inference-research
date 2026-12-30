import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.NormNum

/-!
# Error budgets for interleaved Boolean query trees

Finite, independent input spaces.  All masses are real and unnormalized.
The local and outer optima below range over actual binary decision trees.
-/

open Finset Function
noncomputable section
namespace ErrorBudget

/-! ## Trees, path caps, and attained minima -/

inductive Tree (Q : Type) where
  | stop (out : Bool)
  | ask (q : Q) (next : Bool → Tree Q)

section Basic
variable {Q X : Type}

def run (read : Q → X → Bool) : Tree Q → X → Bool
  | .stop b, _ => b
  | .ask q k, x => run read (k (read q x)) x

def cap (price : Q → ℕ) : Tree Q → ℕ
  | .stop _ => 0
  | .ask q k => price q + max (cap price (k true)) (cap price (k false))

def cost (read : Q → X → Bool) (price : Q → ℕ) : Tree Q → X → ℕ
  | .stop _, _ => 0
  | .ask q k, x => price q + cost read price (k (read q x)) x

/-- Cut off an unaffordable query on an unreachable branch. -/
def trim (price : Q → ℕ) : Tree Q → ℕ → Tree Q
  | .stop b, _ => .stop b
  | .ask q k, d =>
    if price q ≤ d then .ask q (fun a => trim price (k a) (d - price q)) else .stop false

theorem cap_trim (price : Q → ℕ) (T : Tree Q) (d : ℕ) :
    cap price (trim price T d) ≤ d := by
  induction T generalizing d with
  | stop => exact Nat.zero_le _
  | ask q k ih =>
    rw [trim]
    split
    · rw [cap]
      have h := max_le (ih true (d - price q)) (ih false (d - price q))
      omega
    · exact Nat.zero_le _

theorem run_trim (read : Q → X → Bool) (price : Q → ℕ) (T : Tree Q) (d : ℕ) (x : X)
    (h : cost read price T x ≤ d) : run read (trim price T d) x = run read T x := by
  induction T generalizing d with
  | stop => rfl
  | ask q k ih =>
    rw [cost] at h
    rw [trim, if_pos (show price q ≤ d by omega), run, run]
    exact ih _ _ (by omega)

theorem cost_le_cap (read : Q → X → Bool) (price : Q → ℕ) (T : Tree Q) (x : X) :
    cost read price T x ≤ cap price T := by
  induction T with
  | stop => exact le_rfl
  | ask q k ih =>
    rw [cost, cap]
    apply Nat.add_le_add_left
    apply (ih (read q x)).trans
    cases read q x
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- The same Boolean functions are feasible whether we cap the syntax or all
realized paths, even with tests whose answers are not independent. -/
theorem cap_iff_paths (read : Q → X → Bool) (price : Q → ℕ) (d : ℕ) (g : X → Bool) :
    (∃ T, cap price T ≤ d ∧ run read T = g) ↔
    ∃ U, (∀ x, cost read price U x ≤ d) ∧ run read U = g := by
  constructor
  · rintro ⟨T, hc, he⟩
    exact ⟨T, fun x => (cost_le_cap read price T x).trans hc, he⟩
  · rintro ⟨U, hc, rfl⟩
    exact ⟨trim price U d, cap_trim _ _ _, funext fun x => run_trim _ _ _ _ _ (hc x)⟩

def miss (b c : Bool) : ℝ := if b ≠ c then 1 else 0

theorem miss_nonneg (b c : Bool) : 0 ≤ miss b c := by
  unfold miss
  split <;> simp

variable [Fintype X]

def err (p : X → ℝ) (f g : X → Bool) : ℝ :=
  ∑ x, p x * miss (f x) (g x)

theorem err_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f g : X → Bool) :
    0 ≤ err p f g :=
  sum_nonneg fun x _ => mul_nonneg (hp x) (miss_nonneg _ _)

variable (read : Q → X → Bool) (price : Q → ℕ) (d : ℕ) (p : X → ℝ) (f : X → Bool)

/-- Only the realized functions need to be finite. The set of queries can be infinite. -/
theorem exists_optimal :
    ∃ T : Tree Q, cap price T ≤ d ∧ ∀ U, cap price U ≤ d →
      err p f (run read T) ≤ err p f (run read U) := by
  classical
  let s := univ.filter (fun g : X → Bool => ∃ T, cap price T ≤ d ∧ run read T = g)
  have mem (T) (h : cap price T ≤ d) : run read T ∈ s :=
    mem_filter.mpr ⟨mem_univ _, T, h, rfl⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image s (err p f)
    ⟨_, mem (.stop false) (Nat.zero_le _)⟩
  obtain ⟨T, hT, rfl⟩ := (mem_filter.mp hg).2
  exact ⟨T, hT, fun U hU => hmin _ (mem U hU)⟩

def optimal := Classical.choose (exists_optimal read price d p f)

def best := err p f (run read (optimal read price d p f))

theorem cap_optimal : cap price (optimal read price d p f) ≤ d :=
  (Classical.choose_spec (exists_optimal read price d p f)).1

theorem best_le (T) (h : cap price T ≤ d) : best read price d p f ≤ err p f (run read T) :=
  (Classical.choose_spec (exists_optimal read price d p f)).2 T h

theorem best_le_paths (T) (h : ∀ x, cost read price T x ≤ d) :
    best read price d p f ≤ err p f (run read T) := by
  have he : run read (trim price T d) = run read T := funext fun x => run_trim _ _ _ _ _ (h x)
  exact (best_le read price d p f _ (cap_trim price T d)).trans_eq (by rw [he])

def restrictMass (p : X → ℝ) (a : X → Bool) (b : Bool) (x : X) : ℝ :=
  if a x = b then p x else 0

def labelMass (p : X → ℝ) (f : X → Bool) (b : Bool) : ℝ := ∑ x, restrictMass p f b x

theorem split_err (a : X → Bool) (k : Bool → X → Bool) :
    err p f (fun x => k (a x) x) = ∑ b, err (restrictMass p a b) f (k b) := by
  unfold err
  rw [sum_comm (s := (univ : Finset Bool))]
  apply sum_congr rfl
  intro x _
  simp [restrictMass, ite_mul]

/-- Graft optimal continuations below any affordable query. -/
theorem best_ask (q : Q) (h : price q ≤ d) :
    best read price d p f ≤
      ∑ b, best read price (d - price q) (restrictMass p (read q) b) f := by
  let k := fun b => optimal read price (d - price q) (restrictMass p (read q) b) f
  have hk (b) : cap price (k b) ≤ d - price q := cap_optimal _ _ _ _ _
  refine (best_le read price d p f (.ask q k) ?_).trans_eq ?_
  · rw [cap]
    have := max_le (hk true) (hk false)
    omega
  · exact split_err p f (read q) (fun b => run read (k b))

def unitPrice (_ : Q) : ℕ := 1

/-- The complementary constant output errs exactly on label b. -/
theorem err_stop (b : Bool) : err p f (run read (.stop (!b))) = labelMass p f b := by
  apply sum_congr rfl
  intro x _
  cases b <;> cases hx : f x <;> simp [miss, run, restrictMass, hx]

theorem best_le_label (b : Bool) : best read price d p f ≤ labelMass p f b :=
  (best_le read price d p f (.stop (!b)) (Nat.zero_le _)).trans_eq (err_stop read p f b)

/-- At the last live node only stopping is affordable. -/
theorem best_zero : best read unitPrice 0 p f = min (labelMass p f false) (labelMass p f true) := by
  refine le_antisymm (le_min (best_le_label _ _ _ _ _ _) (best_le_label _ _ _ _ _ _)) ?_
  have h := cap_optimal read unitPrice 0 p f
  unfold best
  generalize optimal read unitPrice 0 p f = T at h ⊢
  cases T with
  | ask q k => rw [cap, unitPrice] at h; omega
  | stop b =>
    cases b
    · exact (min_le_right _ _).trans_eq (err_stop read p f true).symm
    · exact (min_le_left _ _).trans_eq (err_stop read p f false).symm

end Basic

/-! ## Product measures and exact partitions -/

variable {I : Type} [Fintype I] [DecidableEq I] {X Q : I → Type}

def law (p : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∏ i, p i (x i)

def labels (f : ∀ i, X i → Bool) (x : ∀ i, X i) (i : I) := f i (x i)

def point {Y : Type} [DecidableEq Y] (a y : Y) : ℝ := if a = y then 1 else 0

section Product
variable (p : ∀ i, X i → ℝ) (i : I)

theorem law_update (v : X i → ℝ) (x : ∀ j, X j) :
    law (update p i v) x = v (x i) * ∏ j ∈ univ.erase i, p j (x j) := by
  unfold law
  rw [← mul_prod_erase _ _ (mem_univ i), update_same]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_noteq (mem_erase.mp hj).1]

theorem restrict_law (a : X i → Bool) (b : Bool) :
    restrictMass (law p) (fun x => a (x i)) b =
      law (update p i (restrictMass (p i) a b)) := by
  funext x
  rw [law_update, restrictMass, law, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [restrictMass, ite_mul, zero_mul]

variable [∀ i, Fintype (X i)]

/-- Independent coordinates remain independent after taking their labels. -/
theorem label_law (f : ∀ i, X i → Bool) (z : I → Bool) :
    law (fun j => labelMass (p j) (f j)) z =
      ∑ x, if labels f x = z then law p x else 0 := by
  unfold law labelMass
  rw [Fintype.prod_sum (fun j x => restrictMass (p j) (f j) (z j) x)]
  apply sum_congr rfl
  intro x _
  split
  · rename_i he
    exact prod_congr rfl fun j _ => if_pos (congrFun he j)
  · rename_i he
    obtain ⟨j, hj⟩ := not_forall.mp (fun h => he (funext h))
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem err_labels (f : ∀ i, X i → Bool) (F g : (I → Bool) → Bool) :
    err (law p) (F ∘ labels f) (g ∘ labels f) =
      err (law (fun j => labelMass (p j) (f j))) F g := by
  unfold err
  simp only [label_law, sum_mul]
  rw [sum_comm (s := (univ : Finset (I → Bool)))]
  exact sum_congr rfl fun x _ => by simp [ite_mul]

/-- Condition on the entire input at i, including information beyond the answer bit.
The coefficient of the selected point mass appears exactly once. -/
theorem err_condition [DecidableEq (X i)] (G : (∀ j, X j) → Bool)
    (k : X i → (∀ j, X j) → Bool) :
    err (law p) G (fun x => k (x i) x) =
      ∑ a, p i a * err (law (update p i (point a))) G (k a) := by
  unfold err
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (X i)))]
  apply sum_congr rfl
  intro x _
  simp only [law_update, point, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq']
  rw [law, ← mul_prod_erase _ _ (mem_univ i), mul_assoc]

end Product

/-- Regroup a sum over local inputs by their Boolean labels. -/
theorem group_labels {Y : Type} [Fintype Y] (p : Y → ℝ) (f : Y → Bool) (v : Bool → ℝ) :
    (∑ a, p a * v (f a)) = ∑ b, labelMass p f b * v b := by
  simp only [labelMass, sum_mul]
  rw [sum_comm (s := (univ : Finset Bool))]
  exact sum_congr rfl fun a _ => by simp [restrictMass, ite_mul]

/-! ## Outer mistakes on a subcube -/

def outerRead (i : I) (z : I → Bool) := z i

/-- A mask is one on both labels of an unfinished block and a point mass on a paid one. -/
def outer (w : I → ℕ) (F : (I → Bool) → Bool) (B : ℕ) (m : I → Bool → ℝ) :=
  best outerRead w B (law m) F

section Outer
variable (w : I → ℕ) (F : (I → Bool) → Bool) (B : ℕ) (m : I → Bool → ℝ)

theorem outer_nonneg (hm : ∀ i b, 0 ≤ m i b) : 0 ≤ outer w F B m :=
  err_nonneg (fun z => prod_nonneg fun j _ => hm j (z j)) _ _

theorem outer_ask (i : I) (hi : ∀ b, m i b = 1) (hw : w i ≤ B) :
    outer w F B m ≤ ∑ b, outer w F (B - w i) (update m i (point b)) := by
  refine (best_ask outerRead w B (law m) F i hw).trans_eq ?_
  apply sum_congr rfl
  intro b _
  have hr : restrictMass (m i) id b = point b := by
    funext c
    simp [restrictMass, point, hi, eq_comm]
  change best _ _ _ (restrictMass (law m) (fun z => id (z i)) b) _ = _
  rw [restrict_law, hr]
  rfl

end Outer

/-! ## Node state and potential -/

/-- A live block carries its query count and current unnormalized input masses.
A fixed block remembers its entire selected input. -/
inductive Block (Y : Type) where
  | live (t : ℕ) (p : Y → ℝ)
  | fixed (a : Y)

namespace Block
variable {Y R : Type}

def valid (w : ℕ) : Block Y → Prop
  | .live t p => t < w ∧ ∀ a, 0 ≤ p a
  | .fixed _ => True

def pending : Block Y → ℕ
  | .live t _ => t
  | .fixed _ => 0

def mass [DecidableEq Y] : Block Y → Y → ℝ
  | .live _ p => p
  | .fixed a => point a

def mask (f : Y → Bool) : Block Y → Bool → ℝ
  | .live _ _ => fun _ => 1
  | .fixed a => point (f a)

def credit [Fintype Y] (read : R → Y → Bool) (f : Y → Bool) (w : ℕ) : Block Y → ℝ
  | .live t p => best read unitPrice (w - 1 - t) p f
  | .fixed _ => 1

theorem mask_nonneg (f : Y → Bool) (s : Block Y) (b : Bool) : 0 ≤ mask f s b := by
  cases s with
  | live => exact zero_le_one
  | fixed a => change 0 ≤ point (f a) b; unfold point; split <;> simp

variable [Fintype Y] (read : R → Y → Bool) (f : Y → Bool) (w : ℕ)

theorem credit_nonneg (s : Block Y) (hs : valid w s) : 0 ≤ credit read f w s := by
  cases s with
  | live t p => exact err_nonneg hs.2 _ _
  | fixed => exact zero_le_one

/-- Each offered label has enough mass to pay its share at a leaf. -/
theorem credit_mask_le [DecidableEq Y] (s : Block Y) (b : Bool) :
    credit read f w s * mask f s b ≤ labelMass s.mass f b := by
  cases s with
  | live t p =>
    rw [mask, mul_one]
    exact best_le_label _ _ _ _ _ _
  | fixed a =>
    have h : labelMass (point a) f b = point (f a) b := by
      unfold labelMass
      rw [sum_eq_single a]
      · simp [restrictMass, point]
      · intro c _ hne
        simp [restrictMass, point, Ne.symm hne]
      · simp
    rw [credit, one_mul, mask, mass, h]

theorem credit_ask (t : ℕ) (p : Y → ℝ) (q : R) (h : t + 1 < w) :
    credit read f w (.live t p) ≤
      ∑ b, credit read f w (.live (t + 1) (restrictMass p (read q) b)) := by
  simp only [credit]
  have hp : unitPrice q ≤ w - 1 - t := by unfold unitPrice; omega
  rw [show w - 1 - (t + 1) = w - 1 - t - unitPrice q by unfold unitPrice; omega]
  exact best_ask read unitPrice _ p f q hp

end Block

open Block

abbrev State (X : I → Type) := ∀ i, Block (X i)

def debts (s : State X) : ℕ := ∑ i, (s i).pending

def masks (f : ∀ i, X i → Bool) (s : State X) (i : I) := (s i).mask (f i)

def masses [∀ i, DecidableEq (X i)] (s : State X) (i : I) := (s i).mass

def good (w : I → ℕ) (s : State X) : Prop := ∀ i, valid (w i) (s i)

/-! ## Why the masked optimum really is the restricted gate's mistake count -/

section Subcube
variable (f : ∀ i, X i → Bool) (s : State X) (w : I → ℕ)

def compatible (z : I → Bool) : Prop := ∀ i a, s i = fixed a → f i a = z i

def liveOnly (s : State X) : Tree I → Prop
  | .stop _ => True
  | .ask i k => (∀ a, s i ≠ fixed a) ∧ ∀ b, liveOnly s (k b)

/-- Compile out all queries to coordinates whose labels are already known. -/
def specialize : Tree I → Tree I
  | .stop b => .stop b
  | .ask i k =>
    match s i with
    | live _ _ => .ask i (fun b => specialize (k b))
    | fixed a => specialize (k (f i a))

theorem specialize_spec (T : Tree I) :
    liveOnly s (specialize f s T) ∧ cap w (specialize f s T) ≤ cap w T ∧
      ∀ z, compatible f s z → run outerRead (specialize f s T) z = run outerRead T z := by
  induction T with
  | stop => exact ⟨trivial, le_rfl, fun _ _ => rfl⟩
  | ask i k ih =>
    cases hi : s i with
    | live t p =>
      simp only [specialize, hi, liveOnly, cap, run]
      exact ⟨⟨fun a => by simp [hi], fun b => (ih b).1⟩,
        Nat.add_le_add_left (max_le_max (ih true).2.1 (ih false).2.1) _,
        fun z hz => (ih _).2.2 z hz⟩
    | fixed a =>
      simp only [specialize, hi, cap, run]
      refine ⟨(ih _).1, (ih _).2.1.trans ?_, ?_⟩
      · cases f i a <;> omega
      · intro z hz
        rw [outerRead, ← hz i a hi]
        exact (ih _).2.2 _ hz

open scoped Classical in
theorem law_masks (z : I → Bool) :
    law (masks f s) z = if compatible f s z then 1 else 0 := by
  split
  · rename_i hz
    apply prod_eq_one
    intro i _
    cases hi : s i with
    | live => simp [masks, hi, mask]
    | fixed a => simp [masks, hi, mask, point, hz i a hi]
  · rename_i hz
    obtain ⟨i, hi⟩ := not_forall.mp hz
    obtain ⟨a, ha⟩ := not_forall.mp hi
    obtain ⟨he, hn⟩ := _root_.not_imp.mp ha
    exact prod_eq_zero (mem_univ i) (by simp [masks, he, mask, point, hn])

open scoped Classical
variable (F : (I → Bool) → Bool)

def subcubeCount (T : Tree I) : ℕ :=
  (univ.filter (fun z => compatible f s z ∧ F z ≠ run outerRead T z)).card

theorem masked_err (T U : Tree I)
    (h : ∀ z, compatible f s z → run outerRead T z = run outerRead U z) :
    err (law (masks f s)) F (run outerRead T) = (subcubeCount f s F U : ℝ) := by
  unfold err subcubeCount
  rw [← sum_boole]
  apply sum_congr rfl
  intro z _
  rw [law_masks]
  by_cases hz : compatible f s z
  · simp [hz, h z hz, miss]
  · simp [hz]

/-- The optimum is attained without querying any fixed coordinate and compares
even with competitors whose path cap holds only on compatible label vectors. -/
theorem restricted_optimum (B : ℕ) :
    (∃ T, liveOnly s T ∧ cap w T ≤ B ∧
      outer w F B (masks f s) = (subcubeCount f s F T : ℝ)) ∧
    ∀ U, (∀ z, compatible f s z → cost outerRead w U z ≤ B) →
      outer w F B (masks f s) ≤ (subcubeCount f s F U : ℝ) := by
  let T := optimal outerRead w B (law (masks f s)) F
  obtain ⟨hl, hc, he⟩ := specialize_spec f s w T
  constructor
  · exact ⟨specialize f s T, hl, hc.trans (cap_optimal _ _ _ _ _),
      masked_err f s F T _ (fun z hz => (he z hz).symm)⟩
  · intro U hu
    exact (best_le outerRead w B _ F _ (cap_trim w U B)).trans_eq
      (masked_err f s F _ U (fun z hz => run_trim _ _ _ _ _ (hu z hz)))

end Subcube

theorem good_update {w : I → ℕ} {s : State X} (hs : good w s) (i : I) (v : Block (X i))
    (hv : valid (w i) v) : good w (update s i v) := by
  intro j
  by_cases e : j = i
  · subst j; rwa [update_same]
  · rw [update_noteq e]; exact hs j

theorem debts_update (s : State X) (i : I) (v : Block (X i)) :
    debts (update s i v) + (s i).pending = debts s + v.pending := by
  unfold debts
  rw [← add_sum_erase _ _ (mem_univ i), update_same,
    ← add_sum_erase univ (fun j => (s j).pending) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, (update s i v j).pending) =
      ∑ j ∈ univ.erase i, (s j).pending :=
    sum_congr rfl fun j hj => by rw [update_noteq (mem_erase.mp hj).1]
  rw [e]
  omega

theorem masks_update (f : ∀ i, X i → Bool) (s : State X) (i : I) (v : Block (X i)) :
    masks f (update s i v) = update (masks f s) i (v.mask (f i)) := by
  funext j
  by_cases e : j = i
  · subst j; simp [masks]
  · simp only [masks, update_noteq e]

theorem masses_update [∀ i, DecidableEq (X i)] (s : State X) (i : I) (v : Block (X i)) :
    masses (update s i v) = update (masses s) i v.mass := by
  funext j
  by_cases e : j = i
  · subst j; simp [masses]
  · simp only [masses, update_noteq e]

variable [∀ i, Fintype (X i)] (read : ∀ i, Q i → X i → Bool) (f : ∀ i, X i → Bool)
  (w : I → ℕ) (F : (I → Bool) → Bool)

def credits (s : State X) : ℝ := ∏ i, credit (read i) (f i) (w i) (s i)

def others (s : State X) (i : I) : ℝ :=
  ∏ j ∈ univ.erase i, credit (read j) (f j) (w j) (s j)

def potential (B : ℕ) (s : State X) : ℝ :=
  outer w F B (masks f s) * credits read f w s

section Potential
variable (B : ℕ) (s : State X) (i : I)

theorem others_nonneg (hs : good w s) : 0 ≤ others read f w s i :=
  prod_nonneg fun j _ => credit_nonneg _ _ _ _ (hs j)

theorem credits_at :
    credits read f w s = credit (read i) (f i) (w i) (s i) * others read f w s i :=
  (mul_prod_erase _ _ (mem_univ i)).symm

theorem credits_update (v : Block (X i)) :
    credits read f w (update s i v) = credit (read i) (f i) (w i) v * others read f w s i := by
  rw [credits_at read f w _ i, update_same]
  congr 1
  exact prod_congr rfl fun j hj => by rw [update_noteq (mem_erase.mp hj).1]

theorem mask_outer_nonneg : 0 ≤ outer w F B (masks f s) :=
  outer_nonneg _ _ _ _ fun _ _ => mask_nonneg _ _ _

/-- Terminal comparison on every remaining label vector, including impossible ones. -/
theorem stop_bound [∀ i, DecidableEq (X i)] (hs : good w s) (out : Bool) :
    potential read f w F B s ≤ err (law (masses s)) (F ∘ labels f) (fun _ => out) := by
  have hc (j) := credit_nonneg (read j) (f j) (w j) (s j) (hs j)
  have hm (j b) : 0 ≤ masks f s j b := mask_nonneg _ _ _
  have h0 : 0 ≤ credits read f w s := prod_nonneg fun j _ => hc j
  rw [potential, mul_comm]
  refine (mul_le_mul_of_nonneg_left
    (best_le outerRead w B (law (masks f s)) F (.stop out) (Nat.zero_le _)) h0).trans ?_
  change _ ≤ err _ _ ((fun _ : I → Bool => out) ∘ labels f)
  rw [err_labels, err, mul_sum]
  apply sum_le_sum
  intro z _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (miss_nonneg _ _)
  unfold credits law
  rw [← prod_mul_distrib]
  exact prod_le_prod (fun j _ => mul_nonneg (hc j) (hm j (z j)))
    (fun j _ => credit_mask_le _ _ _ _ _)

/-- Before the threshold only the local optimum changes. -/
theorem below_bound (hs : good w s) {t : ℕ} {p : X i → ℝ}
    (hi : s i = live t p) (q : Q i) (ht : t + 1 < w i) :
    potential read f w F B s ≤
      ∑ b, potential read f w F B (update s i (live (t + 1) (restrictMass p (read i q) b))) := by
  have hm : update (masks f s) i (fun _ => 1) = masks f s := by
    have he : masks f s i = fun _ => 1 := by rw [masks, hi, mask]
    exact he ▸ update_eq_self i (masks f s)
  rw [potential, credits_at read f w s i, hi]
  simp only [potential, masks_update, mask, hm, credits_update, ← mul_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (credit_ask _ _ _ _ _ _ ht) (others_nonneg _ _ _ _ _ hs))
    (mask_outer_nonneg _ _ _ _ _)

/-- At the threshold a whole-input partition finances an outer query.
The two outer continuations are optimized separately. -/
theorem charge_bound (hs : good w s) {t : ℕ} {p : X i → ℝ}
    (hi : s i = live t p) (hw : w i ≤ B) :
    potential read f w F B s ≤
      ∑ a, p a * potential read f w F (B - w i) (update s i (fixed a)) := by
  let C := others read f w s i
  let v := fun b => outer w F (B - w i) (update (masks f s) i (point b))
  have hv (b) : 0 ≤ v b := by
    apply outer_nonneg
    intro j c
    by_cases e : j = i
    · subst j
      rw [update_same, point]
      split <;> simp
    · rw [update_noteq e]
      exact mask_nonneg _ _ _
  have hm : ∀ b, masks f s i b = 1 := by intro b; rw [masks, hi, mask]
  have ho : outer w F B (masks f s) ≤ ∑ b, v b := outer_ask _ _ _ _ _ hm hw
  have hc : 0 ≤ C := others_nonneg _ _ _ _ _ hs
  have hp := hs i
  rw [hi] at hp
  let h := credit (read i) (f i) (w i) (live t p)
  have hh : 0 ≤ h := credit_nonneg _ _ _ _ hp
  have he (b) : h ≤ labelMass p (f i) b := best_le_label _ _ _ _ _ _
  rw [potential, credits_at read f w s i, hi]
  simp only [potential, masks_update, mask, credits_update, credit, one_mul]
  change outer w F B (masks f s) * (h * C) ≤ ∑ a, p a * (v (f i a) * C)
  rw [group_labels p (f i) (fun b => v b * C)]
  refine (mul_le_mul_of_nonneg_right ho (mul_nonneg hh hc)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro b _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (he b) (mul_nonneg (hv b) hc)

end Potential

/-! ## Physical error and interleaving -/

/-- Each physical query selects a block, then one of its allowed tests. -/
def probe (q : Σ i, Q i) (x : ∀ i, X i) := read q.1 q.2 (x q.1)

variable [∀ i, DecidableEq (X i)]

def actual (s : State X) (T : Tree (Σ i, Q i)) : ℝ :=
  err (law (masses s)) (F ∘ labels f) (run (probe read) T)

section Partition
variable (s : State X) (i : I) (q : Q i) (k : Bool → Tree (Σ j, Q j))

theorem split_live {t : ℕ} {p : X i → ℝ} (hi : s i = live t p) :
    actual read f F s (.ask ⟨i,q⟩ k) =
      ∑ b, actual read f F (update s i (live (t + 1) (restrictMass p (read i q) b))) (k b) := by
  have he := split_err (law (masses s)) (F ∘ labels f) (fun x => read i q (x i))
    (fun b => run (probe read) (k b))
  have hm : masses s i = p := by rw [masses, hi, mass]
  refine he.trans ?_
  apply sum_congr rfl
  intro b _
  rw [restrict_law, hm, actual, masses_update, mass]

theorem split_whole :
    actual read f F s (.ask ⟨i,q⟩ k) =
      ∑ a, masses s i a * actual read f F (update s i (fixed a)) (k (read i q a)) := by
  have he := err_condition (masses s) i (F ∘ labels f)
    (fun a => run (probe read) (k (read i q a)))
  refine he.trans ?_
  exact sum_congr rfl fun a _ => by rw [actual, masses_update, mass]

theorem query_fixed {a : X i} (hi : s i = fixed a) :
    actual read f F s (.ask ⟨i,q⟩ k) = actual read f F s (k (read i q a)) := by
  have hm : masses s i = point a := by rw [masses, hi, mass]
  rw [split_whole, hm]
  simp only [point, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  rw [← hi, update_eq_self]

end Partition

/-- Node inequality (4). Debts are probes already made in live blocks.
The residual outer cap B has not yet been reduced by those probes. -/
theorem tree_bound (T : Tree (Σ i, Q i)) (B : ℕ) (s : State X)
    (hs : good w s) (hcap : debts s + cap unitPrice T ≤ B) :
    potential read f w F B s ≤ actual read f F s T := by
  induction T generalizing B s with
  | stop out => exact stop_bound read f w F B s hs out
  | ask j k ih =>
    obtain ⟨i,q⟩ := j
    have path (b) : debts s + 1 + cap unitPrice (k b) ≤ B := by
      rw [cap, unitPrice] at hcap
      cases b <;> omega
    cases hi : s i with
    | fixed a =>
      rw [query_fixed read f F s i q k hi]
      exact ih _ B s hs (by have := path (read i q a); omega)
    | live t p =>
      have hp := hs i
      rw [hi, valid] at hp
      by_cases below : t + 1 < w i
      · rw [split_live read f F s i q k hi]
        refine (below_bound read f w F B s i hs hi q below).trans (sum_le_sum ?_)
        intro b _
        apply ih b
        · apply good_update hs
          refine ⟨below, fun a => ?_⟩
          unfold restrictMass
          split
          · exact hp.2 a
          · exact le_rfl
        · have hdebt := debts_update s i (live (t + 1) (restrictMass p (read i q) b))
          simp only [hi, pending] at hdebt
          have := path b
          omega
      · have hit : t + 1 = w i := by omega
        have paid (a : X i) : debts (update s i (fixed a)) + w i = debts s + 1 := by
          have hdebt := debts_update s i (fixed a)
          simp only [hi, pending] at hdebt
          rw [← hit, ← Nat.add_assoc, hdebt, Nat.add_zero]
        have hw : w i ≤ B := by
          have hle : t ≤ debts s := by
            have ht : (s i).pending ≤ debts s := single_le_sum (f := fun j => (s j).pending)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
            simp only [hi, pending] at ht
            exact ht
          have := path true
          omega
        have hm : masses s i = p := by rw [masses, hi, mass]
        rw [split_whole, hm]
        refine (charge_bound read f w F B s i hs hi hw).trans (sum_le_sum ?_)
        intro a _
        apply mul_le_mul_of_nonneg_left _ (hp.2 a)
        apply ih (read i q a)
        · exact good_update hs _ _ trivial
        · have hpath := path (read i q a)
          have hpaid := paid a
          omega

/-! ## Root inequality -/

/-- Minimum *count* of outer errors, realized as a real number. -/
def M (w : I → ℕ) (F : (I → Bool) → Bool) (d : ℕ) : ℝ :=
  outer w F d (fun _ _ => 1)

/-- Minimum local error with one fewer probe than the price. -/
def localError (p : ∀ i, X i → ℝ) (i : I) :=
  best (read i) unitPrice (w i - 1) (p i) (f i)

theorem M_count (d : ℕ) :
    ∃ T : Tree I, cap w T ≤ d ∧
      M w F d = ((univ.filter fun z => F z ≠ run outerRead T z).card : ℝ) ∧
      ∀ U : Tree I, (∀ z, cost outerRead w U z ≤ d) →
        M w F d ≤ ((univ.filter fun z => F z ≠ run outerRead U z).card : ℝ) := by
  let p := law (fun (_ : I) (_ : Bool) => (1 : ℝ))
  have he (U : Tree I) : err p F (run outerRead U) =
      ((univ.filter fun z => F z ≠ run outerRead U z).card : ℝ) := by
    simp only [err, p, law, miss, prod_const_one, one_mul, sum_boole]
  refine ⟨optimal outerRead w d p F, cap_optimal _ _ _ _ _, he _, ?_⟩
  exact fun U h => (best_le_paths outerRead w d p F U h).trans_eq (he U)

theorem local_error_optimal (p : ∀ i, X i → ℝ) (i : I) :
    ∃ T : Tree (Q i), cap unitPrice T ≤ w i - 1 ∧
      localError read f w p i = err (p i) (f i) (run (read i) T) ∧
      ∀ U, (∀ a, cost (read i) unitPrice U a ≤ w i - 1) →
        localError read f w p i ≤ err (p i) (f i) (run (read i) U) :=
  ⟨optimal (read i) unitPrice (w i - 1) (p i) (f i), cap_optimal _ _ _ _ _, rfl,
    best_le_paths _ _ _ _ _⟩

/-- Distributional inequality (2). The cap need only hold on actual input paths. -/
theorem product_bound (p : ∀ i, X i → ℝ) (hw : ∀ i, 0 < w i)
    (hp : ∀ i a, 0 ≤ p i a) (T : Tree (Σ i, Q i)) (d : ℕ)
    (hd : ∀ x, cost (probe read) unitPrice T x ≤ d) :
    M w F d * (∏ i, localError read f w p i) ≤
      err (law p) (F ∘ labels f) (run (probe read) T) := by
  let s : State X := fun i => live 0 (p i)
  have hs : good w s := fun i => ⟨hw i, hp i⟩
  have hc : debts s + cap unitPrice (trim unitPrice T d) ≤ d := by
    simpa [debts, s, pending] using cap_trim unitPrice T d
  have he : run (probe read) (trim unitPrice T d) = run (probe read) T :=
    funext fun x => run_trim _ _ _ _ _ (hd x)
  have h := tree_bound read f w F _ d s hs hc
  rw [actual, he] at h
  exact h

theorem M_ge_one (d : ℕ)
    (hard : ∀ T : Tree I, cap w T ≤ d → ∃ z, F z ≠ run outerRead T z) :
    1 ≤ M w F d := by
  obtain ⟨T, hT, he, _⟩ := M_count w F d
  obtain ⟨z, hz⟩ := hard T hT
  have h : 0 < (univ.filter fun y => F y ≠ run outerRead T y).card :=
    card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  rw [he]
  exact_mod_cast Nat.succ_le_of_lt h

/-! ## Private randomization and the strict endpoint -/

section Randomized
variable {Ω : Type} [Fintype Ω] (p : ∀ i, X i → ℝ) (d : ℕ)
  (ρ : Ω → ℝ) (A : Ω → Tree (Σ i, Q i))

/-- Averaging over independent private coins preserves the same lower bound.
Only positive-weight outcomes need to be affordable. -/
theorem mixture_bound (hw : ∀ i, 0 < w i) (hp : ∀ i a, 0 ≤ p i a)
    (hr : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1)
    (hd : ∀ r, 0 < ρ r → ∀ x, cost (probe read) unitPrice (A r) x ≤ d) :
    M w F d * (∏ i, localError read f w p i) ≤
      ∑ r, ρ r * err (law p) (F ∘ labels f) (run (probe read) (A r)) := by
  let L := M w F d * (∏ i, localError read f w p i)
  have he : L = ∑ r, ρ r * L := by rw [← sum_mul, h1, one_mul]
  refine he.trans_le (sum_le_sum ?_)
  intro r _
  rcases (hr r).eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (product_bound read f w F p hw hp _ d (hd r h)) (hr r)

/-- Compare a pointwise guarantee with the distributional lower bound. -/
theorem worst_error_bound (hw : ∀ i, 0 < w i) (hp : ∀ i a, 0 ≤ p i a)
    (hn : ∀ i, ∑ a, p i a = 1) (hr : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1)
    (hd : ∀ r, 0 < ρ r → ∀ x, cost (probe read) unitPrice (A r) x ≤ d)
    (δ : ℝ) (hδ : ∀ x, (∑ r, ρ r * miss (F (labels f x)) (run (probe read) (A r) x)) ≤ δ) :
    M w F d * (∏ i, localError read f w p i) ≤ δ := by
  refine (mixture_bound read f w F p d ρ A hw hp hr h1 hd).trans ?_
  have hn' : ∑ x, law p x = 1 := by
    unfold law
    rw [← Fintype.prod_sum]
    simp [hn]
  have he : (∑ x, law p x * δ) = δ := by rw [← sum_mul, hn', one_mul]
  simp only [err, mul_sum, comp_apply]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) he.le
  intro x _
  have h0 : 0 ≤ law p x := prod_nonneg fun j _ => hp _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hδ x) h0)
  rw [mul_sum]
  exact sum_le_sum fun _ _ => (mul_left_comm _ _ _).le

/-- Strict product comparison, including a zero target error in any block. -/
theorem strict_product [Nonempty I] {ε e : I → ℝ}
    (hn : ∀ i, 0 ≤ ε i) (h : ∀ i, ε i < e i) : (∏ i, ε i) < ∏ i, e i := by
  by_cases hp : ∀ i, 0 < ε i
  · exact prod_lt_prod_of_nonempty (fun i _ => hp i) (fun i _ => h i) univ_nonempty
  · obtain ⟨i, hi⟩ := not_forall.mp hp
    rw [prod_eq_zero (mem_univ i) (le_antisymm (le_of_not_gt hi) (hn i))]
    exact prod_pos fun j _ => (hn j).trans_lt (h j)

/-- Conditional form of (3). The strict local hard-law gaps are explicit inputs.
Below the exact outer cap, even equality at the product threshold is impossible. -/
theorem strict_endpoint [Nonempty I] (hw : ∀ i, 0 < w i) (hp : ∀ i a, 0 ≤ p i a)
    (hn : ∀ i, ∑ a, p i a = 1) (hr : ∀ r, 0 ≤ ρ r) (h1 : ∑ r, ρ r = 1)
    (hd : ∀ r, 0 < ρ r → ∀ x, cost (probe read) unitPrice (A r) x ≤ d)
    (hard : ∀ T : Tree I, cap w T ≤ d → ∃ z, F z ≠ run outerRead T z)
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (gap : ∀ i T, cap unitPrice T ≤ w i - 1 → ε i < err (p i) (f i) (run (read i) T)) :
    ∃ x, (∏ i, ε i) < ∑ r, ρ r * miss (F (labels f x)) (run (probe read) (A r) x) := by
  have hg (i) : ε i < localError read f w p i := gap i _ (cap_optimal _ _ _ _ _)
  have hlt := strict_product hε hg
  have h0 : 0 ≤ ∏ i, localError read f w p i :=
    prod_nonneg fun i _ => (hε i).trans (hg i).le
  have hL := hlt.trans_le (le_mul_of_one_le_left h0 (M_ge_one w F d hard))
  by_contra h
  apply (not_le.mpr hL)
  apply worst_error_bound read f w F p d ρ A hw hp hn hr h1 hd
  exact fun x => le_of_not_gt (fun hx => h ⟨x, hx⟩)

end Randomized

/-! ## A boundary case: fair marginals do not imply a product law -/

namespace Dependence

def tests (_ : Bool) (_ : Unit) (x : Bool) := x
def bit (_ : Bool) (x : Bool) := x
def parity (x : Bool → Bool) := xor (x false) (x true)
def fair (_ _ : Bool) : ℝ := 1 / 2
def diagonal (x : Bool → Bool) : ℝ := if x false = x true then 1 / 2 else 0

private def pairBits : (Bool × Bool) ≃ (Bool → Bool) where
  toFun a i := if i then a.2 else a.1
  invFun x := (x false, x true)
  left_inv _ := rfl
  right_inv x := by funext i; cases i <;> rfl

private theorem four (g : (Bool → Bool) → ℝ) :
    (∑ x, g x) = (g (pairBits (true, true)) + g (pairBits (true, false))) +
      (g (pairBits (false, true)) + g (pairBits (false, false))) := by
  rw [← Equiv.sum_comp pairBits, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

/-- Two identical fair bits. The same marginals used as independent factors
predict a lower bound of one half, while the zero-query tree makes no errors. -/
theorem dependent_failure :
    (∀ x, 0 ≤ diagonal x) ∧ (∑ x, diagonal x) = 1 ∧
    (∀ i b, labelMass diagonal (fun x => x i) b = fair i b) ∧
    cap unitPrice (.stop false : Tree (Σ _ : Bool, Unit)) = 0 ∧
    err diagonal (parity ∘ labels bit) (run (probe tests) (.stop false)) = 0 ∧
    M unitPrice parity 0 * (∏ i, localError tests bit unitPrice fair i) = 1 / 2 := by
  have he (i) : localError tests bit unitPrice fair i = 1 / 2 := by
    change best (tests i) unitPrice 0 (fair i) (bit i) = _
    rw [best_zero]
    norm_num [labelMass, restrictMass, Fintype.sum_bool, bit, fair]
  have hm : M unitPrice parity 0 = 2 := by
    unfold M outer
    rw [best_zero]
    simp only [labelMass, four]
    norm_num [restrictMass, law, parity, pairBits]
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro x
    unfold diagonal
    split <;> norm_num
  · rw [four]
    norm_num [diagonal, pairBits]
  · intro i b
    cases i <;> cases b <;> norm_num [labelMass, restrictMass, four, diagonal, pairBits, fair]
  · norm_num [err, four, diagonal, pairBits, parity, labels, bit, run, miss]
  · rw [hm, Fintype.prod_bool, he, he]
    norm_num

end Dependence

#print axioms cap_iff_paths
#print axioms best_ask
#print axioms best_zero
#print axioms restricted_optimum
#print axioms stop_bound
#print axioms below_bound
#print axioms charge_bound
#print axioms tree_bound
#print axioms product_bound
#print axioms M_count
#print axioms local_error_optimal
#print axioms mixture_bound
#print axioms worst_error_bound
#print axioms strict_endpoint
#print axioms Dependence.dependent_failure

end ErrorBudget
