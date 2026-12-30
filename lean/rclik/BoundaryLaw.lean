import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Retaining every signed reply

A path records a free branch label followed by a fresh answer, or a dummy bit
for a free step. The policy may depend on the complete recorded history.
We derive endpoint sufficiency from the single-reply law, and prove convergence
of the stopped-path sums from local probability budgets.
-/

noncomputable section
namespace BoundaryLaw

open Finset

variable {I J : Type}

abbrev Row (I : Type) := I → Bool
abbrev Counts (I : Type) := I → ℤ
abbrev Path (J : Type) := List (J × Bool)

def plus (I : Type) : Row I := fun _ => true

def sign : Bool → ℤ
  | true => 1
  | false => -1

def edge (h : I → ℕ) (u : Row I) : Counts I :=
  fun i => sign (u i) * (h i : ℤ)

/-- Site-dependent response biases. -/
structure Noise (I : Type) where
  bias : I → ℝ
  pos : ∀ i, 0 < bias i
  lt : ∀ i, bias i < 1

variable (d : Noise I)

def odds (i : I) : ℝ := (1 - d.bias i) / (1 + d.bias i)

theorem odds_pos (i : I) : 0 < odds d i :=
  div_pos (sub_pos.mpr (d.lt i)) (by linarith [d.pos i])

theorem odds_lt_one (i : I) : odds d i < 1 := by
  apply (div_lt_one (by linarith [d.pos i] : 0 < 1 + d.bias i)).mpr
  linarith [d.pos i]

theorem attenuation (i : I) (n : ℕ) :
    odds d i ^ n = Real.exp (-(Real.log ((1 + d.bias i) / (1 - d.bias i))) * n) := by
  rw [← Real.log_inv, inv_div, mul_comm, Real.exp_nat_mul]
  change _ = Real.exp (Real.log (odds d i)) ^ n
  rw [Real.exp_log (odds_pos d i)]

def reply (i : I) (x y : Bool) : ℝ :=
  if x = y then (1 + d.bias i) / 2 else (1 - d.bias i) / 2

theorem reply_mean (i : I) (x : Bool) :
    reply d i x true - reply d i x false = d.bias i * (sign x : ℝ) := by
  cases x <;> simp [sign, reply] <;> ring

/-- A branch with no request emits only the dummy bit false. -/
def response (a : Row I) : Option I → Bool → ℝ
  | none, y => if y then 0 else 1
  | some i, y => reply d i (a i) y

theorem response_nonneg (a : Row I) (q : Option I) (y : Bool) :
    0 ≤ response d a q y := by
  cases q with
  | none => cases y <;> simp [response]
  | some i =>
    simp only [response, reply]
    split <;> linarith [d.pos i, d.lt i]

theorem response_total (a : Row I) (q : Option I) :
    ∑ y, response d a q y = 1 := by
  rw [Fintype.sum_bool]
  cases q with
  | none => simp [response]
  | some i => cases e : a i <;> simp [response, reply, e] <;> ring

/-- Unit increments include every paid answer, also after a reservation fails. -/
def advance [DecidableEq I] (s : Counts I) : Option I → Bool → Counts I
  | none, _ => s
  | some i, y => fun k => s k + if k = i then sign y else 0

def base (a : Row I) (i : I) : ℝ := if a i then 1 else odds d i

theorem base_pos (a : Row I) (i : I) : 0 < base d a i := by
  unfold base
  split
  · exact one_pos
  · exact odds_pos d i

theorem reply_change (a : Row I) (i : I) (y : Bool) :
    reply d i (a i) y = reply d i true y * base d a i ^ sign y := by
  have hp : 1 + d.bias i ≠ 0 := by linarith [d.pos i]
  have hm : 1 - d.bias i ≠ 0 := by linarith [d.lt i]
  cases e : a i <;> cases y <;> simp [base, e, sign, odds, reply] <;>
    field_simp <;> ring

section Likelihood
variable [Fintype I]

def tilt (a : Row I) (s : Counts I) : ℝ := ∏ i, base d a i ^ s i

theorem tilt_pos (a : Row I) (s : Counts I) : 0 < tilt d a s :=
  prod_pos fun i _ => zpow_pos_of_pos (base_pos d a i) _

theorem step_change [DecidableEq I] (a : Row I) (s : Counts I) (q : Option I) (y : Bool) :
    tilt d a s * response d a q y =
      tilt d a (advance s q y) * response d (plus I) q y := by
  cases q with
  | none => rfl
  | some i =>
    have h : tilt d a (advance s (some i) y) = tilt d a s * base d a i ^ sign y := by
      simp only [tilt, advance, zpow_add₀ (base_pos d a _).ne', prod_mul_distrib]
      congr 1
      rw [prod_eq_single i]
      · simp
      · intro k _ hki
        simp [hki]
      · simp
    simp only [h, response, plus, reply_change d a i y]
    ring

def site (r : ℝ) (x u : Bool) : ℝ := (if x = u then 1 else r) / (1 + r)

/-- The explicit product proposed as the exit channel in §2. -/
def H (h : I → ℕ) (a u : Row I) : ℝ :=
  ∏ i, site (odds d i ^ h i) (a i) (u i)

theorem H_pos (h : I → ℕ) (a u : Row I) : 0 < H d h a u := by
  apply prod_pos
  intro i _
  have hr := pow_pos (odds_pos d i) (h i)
  unfold site
  apply div_pos _ (by linarith)
  split
  · exact one_pos
  · exact hr

theorem H_change (h : I → ℕ) (a u : Row I) :
    H d h a u = H d h (plus I) u * tilt d a (edge h u) := by
  unfold H tilt
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have hr := (pow_pos (odds_pos d i) (h i)).ne'
  have hd : 1 + odds d i ^ h i ≠ 0 := by linarith [pow_pos (odds_pos d i) (h i)]
  cases e : a i <;> cases f : u i <;>
    simp [plus, site, base, edge, e, f, sign, zpow_neg] <;>
    field_simp [hr, hd]

end Likelihood

/-- Histories are newest first. Future paths are chronological.
Local budgets allow killing mass as well as honest stopping. -/
structure Policy (I J : Type) where
  stop : Path J → ℝ
  pick : Path J → J → ℝ
  query : Path J → J → Option I
  stop_nonneg : ∀ t, 0 ≤ stop t
  pick_nonneg : ∀ t j, 0 ≤ pick t j
  budget : ∀ t (B : Finset J), stop t + ∑ j ∈ B, pick t j ≤ 1

variable (P : Policy I J)

def mass (a : Row I) (t : Path J) : Path J → ℝ
  | [] => P.stop t
  | (j,y) :: p =>
    P.pick t j * response d a (P.query t j) y * mass a ((j,y) :: t) p

theorem mass_nonneg (a : Row I) (t p : Path J) : 0 ≤ mass d P a t p := by
  induction p generalizing t with
  | nil => exact P.stop_nonneg t
  | cons z p ih =>
    rcases z with ⟨j,y⟩
    exact mul_nonneg (mul_nonneg (P.pick_nonneg t j) (response_nonneg d a _ y)) (ih _)

section Paths
variable [DecidableEq I]

def finish (t : Path J) (s : Counts I) : Path J → Counts I
  | [] => s
  | (j,y) :: p =>
    finish ((j,y) :: t) (advance s (P.query t j) y) p

variable [Fintype I]

/-- Telescoping on an arbitrary finite transcript, including its stopping choice. -/
theorem path_change (a : Row I) (t : Path J) (s : Counts I) (p : Path J) :
    tilt d a s * mass d P a t p =
      tilt d a (finish P t s p) * mass d P (plus I) t p := by
  induction p generalizing t s with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨j,y⟩
    simp only [mass, finish]
    let q := P.query t j
    let t' := (j,y) :: t
    calc
      _ = P.pick t j * (tilt d a s * response d a q y) * mass d P a t' p := by ring
      _ = P.pick t j * response d (plus I) q y *
          (tilt d a (advance s q y) * mass d P a t' p) := by rw [step_change]; ring
      _ = _ := by rw [ih]; ring

/-- Compare two rows without dividing by zero-probability path masses. -/
theorem path_ratio (a b : Row I) (t : Path J) (s : Counts I) (p : Path J) :
    tilt d a s * mass d P a t p * tilt d b (finish P t s p) =
      tilt d b s * mass d P b t p * tilt d a (finish P t s p) := by
  rw [path_change, path_change d P b]
  ring

/-- Starting sign U, exit sign V, and the two thresholds may all be arbitrary. -/
theorem boundary_path (h k : I → ℕ) (u v a b : Row I) (p : Path J)
    (he : finish P [] (edge h u) p = edge k v) :
    H d h a u * mass d P a [] p / H d k a v =
      H d h b u * mass d P b [] p / H d k b v := by
  apply (div_eq_div_iff (H_pos d k a v).ne' (H_pos d k b v).ne').mpr
  have hp := path_ratio d P a b [] (edge h u) p
  rw [he] at hp
  rw [H_change d h a, H_change d h b, H_change d k a, H_change d k b]
  calc
    _ = H d h (plus I) u * H d k (plus I) v *
        (tilt d a (edge h u) * mass d P a [] p * tilt d b (edge k v)) := by ring
    _ = _ := by rw [hp]; ring

end Paths

section Necessity
variable [DecidableEq I] [Fintype I]

/-- Flipping a single coordinate of the reference row isolates its signed count. -/
theorem tilt_separates {s z : Counts I} (h : ∀ a, tilt d a s = tilt d a z) : s = z := by
  funext i
  let a : Row I := fun j => if j = i then false else true
  have one : ∀ w : Counts I, tilt d a w = odds d i ^ w i := by
    intro w
    unfold tilt
    rw [prod_eq_single i]
    · simp [base, a]
    · intro j _ hji
      simp [base, a, hji]
    · simp
  apply (zpow_strictAnti (odds_pos d i) (odds_lt_one d i)).injective
  change odds d i ^ s i = odds d i ^ z i
  rw [← one s, ← one z, h]

/-- A sharp obstruction to resetting a counter. For positive reference mass,
even the *unfiltered individual path* law forces the true endpoint. -/
theorem boundary_path_iff (h k : I → ℕ) (u v : Row I) (p : Path J)
    (hp : 0 < mass d P (plus I) [] p) :
    (∀ a b, H d h a u * mass d P a [] p / H d k a v =
      H d h b u * mass d P b [] p / H d k b v) ↔
      finish P [] (edge h u) p = edge k v := by
  refine ⟨?_, fun he a b => boundary_path d P h k u v a b p he⟩
  intro all
  apply tilt_separates d
  intro a
  have ce := (div_eq_div_iff (H_pos d k a v).ne' (H_pos d k (plus I) v).ne').mp
    (all a (plus I))
  rw [H_change d h a, H_change d k a] at ce
  apply mul_right_cancel₀ hp.ne'
  rw [← path_change]
  apply mul_left_cancel₀ (mul_pos (H_pos d h (plus I) u) (H_pos d k (plus I) v)).ne'
  calc
    _ = H d h (plus I) u * tilt d a (edge h u) * mass d P a [] p *
        H d k (plus I) v := by ring
    _ = _ := by rw [ce]; ring

end Necessity

section Convergence

/-- A finite trie fits in a rectangle of first labels, reply bits and tails.
All the added terms are nonnegative. Each tail starts at its own new history. -/
private theorem mass_bound_depth (a : Row I) (n : ℕ) (t : Path J) (F : Finset (Path J))
    (depth : ∀ p ∈ F, p.length ≤ n) : ∑ p ∈ F, mass d P a t p ≤ 1 := by
  classical
  induction n generalizing t F with
  | zero =>
    have sub : F ⊆ {[]} := by
      intro p hp
      exact mem_singleton.mpr (List.length_eq_zero.mp (Nat.eq_zero_of_le_zero (depth p hp)))
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mass_nonneg d P a t p))
    simpa [mass] using P.budget t ∅
  | succ n ih =>
    let B : Finset J := F.biUnion fun p => (p.map Prod.fst).toFinset
    let T : Finset (Path J) := F.image List.tail
    let join : (J × Bool) × Path J → Path J := fun z => z.1 :: z.2
    let R := (B ×ˢ (univ : Finset Bool)) ×ˢ T
    have sub : F ⊆ insert [] (R.image join) := by
      intro p hp
      cases p with
      | nil => exact mem_insert_self _ _
      | cons z p =>
        refine mem_insert_of_mem (mem_image.mpr ⟨(z,p), ?_, rfl⟩)
        have hb : z.1 ∈ B := mem_biUnion.mpr ⟨z :: p, hp, by simp⟩
        have ht : p ∈ T := mem_image.mpr ⟨z :: p, hp, rfl⟩
        exact mem_product.mpr ⟨mem_product.mpr ⟨hb, mem_univ _⟩, ht⟩
    have ht : ∀ p ∈ T, p.length ≤ n := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      rw [List.length_tail]
      exact Nat.sub_le_iff_le_add.mpr (depth q hq)
    have inj : ∀ x ∈ R, ∀ y ∈ R, join x = join y → x = y :=
      fun _ _ _ _ he => Prod.ext (List.cons.inj he).1 (List.cons.inj he).2
    have hnil : [] ∉ R.image join := by simp [join]
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => mass_nonneg d P a t p))
    rw [sum_insert hnil, sum_image inj, sum_product, sum_product, mass]
    refine le_trans (add_le_add_left (sum_le_sum ?_) _) (P.budget t B)
    intro j _
    calc
      _ ≤ ∑ y, P.pick t j * response d a (P.query t j) y := by
        apply sum_le_sum
        intro y _
        simp only [join, mass, ← mul_sum]
        exact mul_le_of_le_one_right
          (mul_nonneg (P.pick_nonneg t j) (response_nonneg d a _ _)) (ih _ T ht)
      _ = _ := by rw [← mul_sum, response_total, mul_one]

theorem mass_bound (a : Row I) (t : Path J) (F : Finset (Path J)) :
    ∑ p ∈ F, mass d P a t p ≤ 1 :=
  mass_bound_depth d P a (F.sup List.length) t F (fun _ hp => le_sup hp)

theorem mass_summable (a : Row I) (t : Path J) : Summable (mass d P a t) :=
  summable_of_sum_le (mass_nonneg d P a t) (mass_bound d P a t)

theorem mass_total_le (a : Row I) (t : Path J) : ∑' p, mass d P a t p ≤ 1 :=
  tsum_le_of_sum_le (mass_summable d P a t) (mass_bound d P a t)

end Convergence

section Events
variable [DecidableEq I]

open Classical in
/-- A stopped atom restricted both by its true count vector and by a visible event. -/
def piece (s z : Counts I) (E : Path J → Prop) (a : Row I) (p : Path J) : ℝ :=
  if finish P [] s p = z ∧ E p then mass d P a [] p else 0

def reach (s z : Counts I) (E : Path J → Prop) (a : Row I) : ℝ :=
  ∑' p, piece d P s z E a p

theorem piece_bounds (s z : Counts I) (E : Path J → Prop) (a : Row I) (p : Path J) :
    0 ≤ piece d P s z E a p ∧ piece d P s z E a p ≤ mass d P a [] p := by
  unfold piece
  split <;> simp [mass_nonneg d P a [] p]

theorem piece_summable (s z : Counts I) (E : Path J → Prop) (a : Row I) :
    Summable (piece d P s z E a) :=
  Summable.of_nonneg_of_le (fun p => (piece_bounds d P s z E a p).1)
    (fun p => (piece_bounds d P s z E a p).2) (mass_summable d P a [])

theorem reach_nonneg (s z : Counts I) (E : Path J → Prop) (a : Row I) :
    0 ≤ reach d P s z E a :=
  tsum_nonneg (fun p => (piece_bounds d P s z E a p).1)

theorem reach_le_one (s z : Counts I) (E : Path J → Prop) (a : Row I) :
    reach d P s z E a ≤ 1 :=
  le_trans (tsum_le_tsum (fun p => (piece_bounds d P s z E a p).2)
    (piece_summable d P s z E a) (mass_summable d P a [])) (mass_total_le d P a [])

theorem reach_mono (s z : Counts I) (E F : Path J → Prop) (a : Row I)
    (sub : ∀ p, E p → F p) : reach d P s z E a ≤ reach d P s z F a := by
  refine tsum_le_tsum ?_ (piece_summable d P s z E a) (piece_summable d P s z F a)
  intro p
  by_cases h : finish P [] s p = z ∧ E p
  · simp [piece, h.1, h.2, sub p h.2]
  · rw [show piece d P s z E a p = 0 from if_neg h]
    exact (piece_bounds d P s z F a p).1

/-- While a site is unfinished its oriented count must stay positive.
Hitting the goal removes the site permanently, even if padding later visits zero. -/
def survives (b : Row I) (goal : I → ℕ) (live : I → Prop)
    (t : Path J) (s : Counts I) : Path J → Prop
  | [] => True
  | (j,y) :: p =>
    let s' := advance s (P.query t j) y
    (∀ i, live i → 0 < sign (b i) * s' i) ∧
      survives b goal (fun i => live i ∧ sign (b i) * s' i < (goal i : ℤ)) ((j,y) :: t) s' p

def noCancel (h goal : I → ℕ) (b u : Row I) (p : Path J) : Prop :=
  (∀ i, h i < goal i → u i = b i) ∧
  survives P b goal (fun i => h i < goal i) [] (edge h u) p

variable [Fintype I]

/-- The filter may inspect every branch and every answer. -/
theorem boundary_event (h k : I → ℕ) (u v a b : Row I) (E : Path J → Prop) :
    H d h a u * reach d P (edge h u) (edge k v) E a / H d k a v =
      H d h b u * reach d P (edge h u) (edge k v) E b / H d k b v := by
  simp only [reach, ← tsum_mul_left, ← tsum_div_const]
  apply tsum_congr
  intro p
  unfold piece
  split
  · next he => exact boundary_path d P h k u v a b p he.1
  · simp

/-- Refine the uncancelled paths further by an arbitrary event. -/
theorem surviving_event (h k goal : I → ℕ) (target u v a b : Row I) (E : Path J → Prop) :
    let kept := fun p => noCancel P h goal target u p ∧ E p
    H d h a u * reach d P (edge h u) (edge k v) kept a / H d k a v =
      H d h b u * reach d P (edge h u) (edge k v) kept b / H d k b v :=
  boundary_event d P h k u v a b _

/-- A different conditioning convention. Fix both signs and condition on a
positive visible event K as well. A further refinement F has the same law on
both rows. This needs no assumption on termination off the conditioning event. -/
theorem conditioned_event (h k : I → ℕ) (u v a b : Row I) (K F : Path J → Prop)
    (hb : 0 < reach d P (edge h u) (edge k v) K b) :
    0 < reach d P (edge h u) (edge k v) K a ∧
    reach d P (edge h u) (edge k v) (fun p => K p ∧ F p) a /
        reach d P (edge h u) (edge k v) K a =
      reach d P (edge h u) (edge k v) (fun p => K p ∧ F p) b /
        reach d P (edge h u) (edge k v) K b := by
  let c := fun x => H d h x u / H d k x v
  have hc (x) : 0 < c x := div_pos (H_pos d h x u) (H_pos d k x v)
  have factor (E) :
      c a * reach d P (edge h u) (edge k v) E a =
      c b * reach d P (edge h u) (edge k v) E b := by
    simpa only [c, div_mul_eq_mul_div] using boundary_event d P h k u v a b E
  have ha : 0 < reach d P (edge h u) (edge k v) K a := by
    apply pos_of_mul_pos_right _ (hc a).le
    rw [factor]
    exact mul_pos (hc b) hb
  refine ⟨ha, ?_⟩
  let L := fun p => K p ∧ F p
  have cancel (x) :
      c x * reach d P (edge h u) (edge k v) L x / (c x * reach d P (edge h u) (edge k v) K x) =
        reach d P (edge h u) (edge k v) L x / reach d P (edge h u) (edge k v) K x :=
    mul_div_mul_left _ _ (hc x).ne'
  exact (cancel a).symm.trans (by rw [factor L, factor K, cancel])

end Events

abbrev Stage (I J : Type) := Row I → Policy I J
abbrev Event (I J : Type) := Row I → Path J → Prop

def allPaths (I J : Type) : Event I J := fun _ _ => True

section Transport
variable [DecidableEq I] [Fintype I] (D : Stage I J) (h k : I → ℕ)

/-- The conditional coefficient of a single incoming sign and path event,
evaluated using one fixed row. -/
def entry (E : Event I J) (u v : Row I) : ℝ :=
  H d h (plus I) u * reach d (D u) (edge h u) (edge k v) (E u) (plus I) /
    H d k (plus I) v

theorem entry_nonneg (E : Event I J) (u v : Row I) : 0 ≤ entry d D h k E u v :=
  div_nonneg (mul_nonneg (H_pos d h _ _).le (reach_nonneg d (D u) _ _ _ _)) (H_pos d k _ _).le

/-- A linear operator on real coefficients. It also accepts demands above capacity. -/
def transport (E : Event I J) : (Row I → ℝ) →ₗ[ℝ] (Row I → ℝ) where
  toFun A v := ∑ u, A u * entry d D h k E u v
  map_add' A B := by
    ext v
    simp [add_mul, sum_add_distrib]
  map_smul' c A := by
    ext v
    simp [mul_sum, mul_assoc]

theorem transport_nonneg (E : Event I J) (A : Row I → ℝ) (ha : 0 ≤ A) :
    0 ≤ transport d D h k E A := by
  intro v
  exact sum_nonneg fun u _ => mul_nonneg (ha u) (entry_nonneg d D h k E u v)

theorem transport_mono (E F : Event I J) (A B : Row I → ℝ)
    (sub : ∀ u p, E u p → F u p) (ha : 0 ≤ A) (hab : A ≤ B) :
    transport d D h k E A ≤ transport d D h k F B := by
  intro v
  apply sum_le_sum
  intro u _
  apply mul_le_mul (hab u) _ (entry_nonneg d D h k E u v) ((ha u).trans (hab u))
  apply div_le_div_of_nonneg_right _ (H_pos d k _ _).le
  exact mul_le_mul_of_nonneg_left (reach_mono d (D u) _ _ _ _ _ (sub u)) (H_pos d h _ _).le

/-- Actual outgoing mass, calculated on input a. -/
def flow (E : Event I J) (A : Row I → ℝ) (a v : Row I) : ℝ :=
  ∑ u, H d h a u * A u * reach d (D u) (edge h u) (edge k v) (E u) a

theorem flow_eq (E : Event I J) (A : Row I → ℝ) (a v : Row I) :
    flow d D h k E A a v = H d k a v * transport d D h k E A v := by
  change _ = H d k a v * ∑ u, A u * entry d D h k E u v
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  unfold entry
  rw [← boundary_event d (D u) h k u v a (plus I)]
  field_simp [(H_pos d k a v).ne']
  ring

theorem coefficient_eq (E : Event I J) (A : Row I → ℝ) (a v : Row I) :
    flow d D h k E A a v / H d k a v = transport d D h k E A v := by
  rw [flow_eq, mul_div_cancel_left₀ _ (H_pos d k a v).ne']

/-- Condition on a selected subpopulation at v, mixing over the starting signs.
For A ≥ 0 this applies, for example, to conditioning on survival itself. -/
theorem conditioned_flow (K F : Event I J) (A : Row I → ℝ) (v a b : Row I)
    (hb : 0 < flow d D h k K A b v) :
    0 < flow d D h k K A a v ∧
      flow d D h k (fun u p => K u p ∧ F u p) A a v / flow d D h k K A a v =
        transport d D h k (fun u p => K u p ∧ F u p) A v / transport d D h k K A v := by
  rw [flow_eq] at hb
  simp only [flow_eq]
  exact ⟨mul_pos (H_pos d k a v) (pos_of_mul_pos_right hb (H_pos d k b v).le),
    mul_div_mul_left _ _ (H_pos d k a v).ne'⟩

end Transport

section Inversion

private theorem site_total (r : ℝ) (hr : 0 < r) (x : Bool) :
    ∑ u, site r x u = 1 := by
  have h : 1 + r ≠ 0 := by linarith
  cases x <;> simp [site, Fintype.sum_bool] <;> field_simp
  ring

def inverseSite (r : ℝ) (u x : Bool) : ℝ := (if u = x then 1 else -r) / (1 - r)

private theorem inverse_site (r : ℝ) (hp : 0 < r) (hl : r < 1) (u v : Bool) :
    ∑ x, inverseSite r u x * site r x v = if u = v then 1 else 0 := by
  have hh : 1 + r ≠ 0 := by linarith
  have hm : 1 - r ≠ 0 := by linarith
  cases u <;> cases v <;> simp [Fintype.sum_bool, inverseSite, site] <;> field_simp <;> ring

variable [DecidableEq I] [Fintype I] (k : I → ℕ)

theorem H_total (a : Row I) : ∑ v, H d k a v = 1 := by
  unfold H
  rw [← Fintype.prod_sum (fun i x => site (odds d i ^ k i) (a i) x)]
  exact prod_eq_one fun i _ => site_total _ (pow_pos (odds_pos d i) (k i)) (a i)

def inverseH (u a : Row I) : ℝ :=
  ∏ i, inverseSite (odds d i ^ k i) (u i) (a i)

theorem inverse_H (hk : ∀ i, 0 < k i) (u v : Row I) :
    ∑ a, inverseH d k u a * H d k a v = if u = v then 1 else 0 := by
  simp only [inverseH, H, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => inverseSite (odds d i ^ k i) (u i) x *
    site (odds d i ^ k i) x (v i))]
  have hi := fun i => inverse_site _ (pow_pos (odds_pos d i) (k i))
    (pow_lt_one (odds_pos d i).le (odds_lt_one d i) (hk i).ne') (u i) (v i)
  simp_rw [hi]
  split
  · next he => simp [he]
  · next he =>
    have ex : ∃ i, u i ≠ v i := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i,hne⟩ := ex
    exact prod_eq_zero (mem_univ i) (if_neg hne)

theorem H_injective (hk : ∀ i, 0 < k i) (A B : Row I → ℝ)
    (eq : ∀ a, ∑ v, H d k a v * A v = ∑ v, H d k a v * B v) : A = B := by
  funext u
  have recover (f : Row I → ℝ) :
      ∑ a, inverseH d k u a * (∑ v, H d k a v * f v) = f u := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, inverse_H d k hk, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  rw [← recover A, ← recover B]
  simp_rw [eq]

end Inversion

section Completion
variable [DecidableEq I] [Fintype I]

theorem edge_injective (k : I → ℕ) (hk : ∀ i, 0 < k i) : Function.Injective (edge k) := by
  intro u v he
  funext i
  have heq := congrFun he i
  have hi : 0 < (k i : ℤ) := by exact_mod_cast hk i
  cases a : u i <;> cases b : v i <;> simp [edge, a, b, sign] at heq ⊢ <;> omega

theorem reference_pos (s : Counts I) (a : Row I) (p : Path J)
    (hp : 0 < mass d P a [] p) : 0 < mass d P (plus I) [] p := by
  apply pos_of_mul_pos_right _ (tilt_pos d a (finish P [] s p)).le
  rw [← path_change]
  exact mul_pos (tilt_pos d a s) hp

/-- All mass stops on finite paths, and each supported path lands on the grid.
There is no prescribed probability for any particular exit sign. -/
def Complete (s : Counts I) (k : I → ℕ) : Prop :=
  (∀ a, ∑' p, mass d P a [] p = 1) ∧
  (∀ p, 0 < mass d P (plus I) [] p → ∃ v, finish P [] s p = edge k v)

theorem partition_exits (s : Counts I) (k : I → ℕ) (hk : ∀ i, 0 < k i)
    (done : Complete d P s k) (a : Row I) :
    ∑ v, reach d P s (edge k v) (fun _ => True) a = 1 := by
  let f := fun v => piece d P s (edge k v) (fun _ => True) a
  have hs : ∀ v ∈ (univ : Finset (Row I)), Summable (f v) :=
    fun v _ => piece_summable d P s (edge k v) _ a
  change ∑ v, ∑' p, f v p = 1
  rw [← tsum_sum hs, ← done.1 a]
  apply tsum_congr
  intro p
  obtain hp | hp := (mass_nonneg d P a [] p).eq_or_lt
  · simp [f, piece, ← hp]
  obtain ⟨w, hw⟩ := done.2 p (reference_pos d P s a p hp)
  simp [f, piece, hw, (edge_injective k hk).eq_iff]

variable (D : Stage I J) (h k : I → ℕ)

/-- The experiment includes padding regardless of later filtering. -/
def Extended : Prop :=
  ∀ u, Complete d (D u) (edge h u) k

theorem full_total (hk : ∀ i, 0 < k i) (done : Extended d D h k) (a : Row I) :
    ∑ v, flow d D h k (allPaths I J) 1 a v = 1 := by
  unfold flow allPaths
  rw [sum_comm]
  simp only [← mul_sum, Pi.one_apply, mul_one]
  have hh := fun u => partition_exits d (D u) (edge h u) k hk (done u) a
  simp_rw [hh, mul_one]
  exact H_total d h a

/-- Row normalization plus invertibility forces every final coefficient to be one. -/
theorem transport_one (hk : ∀ i, 0 < k i) (done : Extended d D h k) :
    transport d D h k (allPaths I J) 1 = 1 := by
  apply H_injective d k hk
  intro a
  simp only [← flow_eq, Pi.one_apply, mul_one, full_total d D h k hk done, H_total]

/-- Derived marginal of the entire extended experiment. No first-hit hypothesis. -/
theorem extended_law (hk : ∀ i, 0 < k i) (done : Extended d D h k) (a v : Row I) :
    flow d D h k (allPaths I J) 1 a v = H d k a v := by
  rw [flow_eq, transport_one d D h k hk done, Pi.one_apply, mul_one]

/-- In particular this identifies the exit law from zero, without assuming
independence of the order in which the sites are queried. -/
theorem from_zero (hk : ∀ i, 0 < k i) (done : Complete d P 0 k) (a v : Row I) :
    reach d P 0 (edge k v) (fun _ => True) a = H d k a v := by
  have e0 : ∀ u : Row I, edge 0 u = 0 := by
    intro u
    funext i
    simp [edge]
  have ex : Extended d (fun _ => P) 0 k := by
    intro u
    rw [e0]
    exact done
  rw [← extended_law d (fun _ => P) 0 k hk ex a v]
  unfold flow allPaths
  simp only [e0, Pi.one_apply, mul_one, ← sum_mul, H_total, one_mul]

theorem transport_le_one (hk : ∀ i, 0 < k i) (done : Extended d D h k)
    (E : Event I J) (A : Row I → ℝ) (ha : 0 ≤ A) (hb : A ≤ 1) :
    transport d D h k E A ≤ 1 := by
  exact (transport_mono d D h k E (allPaths I J) A 1 (fun _ _ _ => trivial) ha hb).trans_eq
    (transport_one d D h k hk done)

/-- Conditional probability of starting at u and taking a path in E u, given
exit v. The denominator is the actual positive marginal of the extended stage. -/
theorem conditional_refinement (hk : ∀ i, 0 < k i) (done : Extended d D h k)
    (E : Event I J) (u v a : Row I) :
    H d h a u * reach d (D u) (edge h u) (edge k v) (E u) a /
      flow d D h k (allPaths I J) 1 a v = entry d D h k E u v := by
  rw [extended_law d D h k hk done]
  exact boundary_event d (D u) h k u v a (plus I) (E u)

/-- Restrict the numerator to a surviving reservation and any further observable
event. The denominator retains cancellations as well as virtual padding. -/
theorem conditional_survivors (hk : ∀ i, 0 < k i) (done : Extended d D h k)
    (goal : I → ℕ) (b : Row I) (F : Event I J) (u v a : Row I) :
    let E := fun u p => noCancel (D u) h goal b u p ∧ F u p
    H d h a u * reach d (D u) (edge h u) (edge k v) (E u) a /
      flow d D h k (allPaths I J) 1 a v = entry d D h k E u v :=
  conditional_refinement d D h k hk done (fun w p => noCancel (D w) h goal b w p ∧ F w p) u v a

end Completion

#print axioms attenuation
#print axioms reply_mean
#print axioms path_ratio
#print axioms boundary_path
#print axioms boundary_path_iff
#print axioms mass_total_le
#print axioms piece_summable
#print axioms boundary_event
#print axioms surviving_event
#print axioms conditioned_event
#print axioms transport_nonneg
#print axioms transport_mono
#print axioms flow_eq
#print axioms coefficient_eq
#print axioms conditioned_flow
#print axioms H_injective
#print axioms partition_exits
#print axioms transport_one
#print axioms extended_law
#print axioms from_zero
#print axioms transport_le_one
#print axioms conditional_refinement
#print axioms conditional_survivors

end BoundaryLaw
