import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# When the private read reveals the face alone

The output index is always the raw answer. Corrected strings serve only to
compute the probability at that index. The table can therefore change without
changing the event whose probability is compared.
-/

noncomputable section

namespace ReadEndpoint
open Finset

/-! ## The finite output space

A split records joint probabilities of answering and having (or not having)
read. The common sublaw may depend on the table, but has no face argument.
-/

section Split
variable {A Y : Type*} [Fintype Y]

def commonMass (P : A → Bool → Y → ℝ) (a : A) : ℝ :=
  ∑ y, min (P a true y) (P a false y)

structure Split (P : A → Bool → Y → ℝ) where
  closed : A → Y → ℝ
  read : A → Bool → Y → ℝ
  closed_nn : ∀ a y, 0 ≤ closed a y
  read_nn : ∀ a h y, 0 ≤ read a h y
  exactLaw : ∀ a h y, closed a y + read a h y = P a h y
  normalized : ∀ a h, ∑ y, P a h y = 1

namespace Split
variable {P : A → Bool → Y → ℝ} (D : Split P)

def cost (a : A) (h : Bool) : ℝ := ∑ y, D.read a h y

theorem total (a : A) (h : Bool) : (∑ y, D.closed a y) + D.cost a h = 1 := by
  unfold cost
  rw [← sum_add_distrib]
  simp_rw [D.exactLaw]
  exact D.normalized a h

theorem le_meet (a : A) (y : Y) :
    D.closed a y ≤ min (P a true y) (P a false y) := by
  apply le_min
  · rw [← D.exactLaw]
    exact le_add_of_nonneg_right (D.read_nn _ _ _)
  · rw [← D.exactLaw]
    exact le_add_of_nonneg_right (D.read_nn _ _ _)

/-- A single atom's deficit is charged in full above the baseline cost. -/
theorem deficit_le_excess (a : A) (h : Bool) (y : Y) :
    min (P a true y) (P a false y) - D.closed a y ≤
      D.cost a h - (1 - commonMass P a) := by
  have hi := single_le_sum (s := univ)
    (f := fun z => min (P a true z) (P a false z) - D.closed a z)
    (fun z _ => sub_nonneg.mpr (D.le_meet a z)) (mem_univ y)
  rw [sum_sub_distrib] at hi
  dsimp only at hi
  unfold commonMass
  linarith only [hi, D.total a h]

theorem lower_bound (a : A) (h : Bool) : 1 - commonMass P a ≤ D.cost a h := by
  have hi := sum_le_sum (s := univ) (fun y _ => D.le_meet a y)
  unfold commonMass
  linarith only [hi, D.total a h]

theorem saturation {a : A} {h : Bool} (hc : D.cost a h ≤ 1 - commonMass P a) (y : Y) :
    D.closed a y = min (P a true y) (P a false y) := by
  linarith only [D.le_meet a y, hc, D.deficit_le_excess a h y]

/-- At a crossing, any surviving read-and-answer mass forces a strict excess.
The two tables need not have the same overlap. -/
theorem crossing {a a' : A} {y : Y}
    (up : P a false y < P a true y) (down : P a' true y ≤ P a' false y)
    (preserve : 0 < D.read a true y → 0 < D.read a' true y) (h : Bool) :
    0 < D.read a' true y ∧ D.read a' true y ≤ D.cost a' h - (1 - commonMass P a') := by
  constructor
  · apply preserve
    linarith only [up, D.exactLaw a false y, D.exactLaw a true y, D.read_nn a false y]
  · have hi := D.deficit_le_excess a' h y
    rw [min_eq_left down] at hi
    linarith only [hi, D.exactLaw a' true y]

theorem strict_of_crossing {a a' : A} {y : Y} {p : ℝ} {h : Bool}
    (up : P a false y < P a true y) (down : P a' true y ≤ P a' false y)
    (preserve : 0 < D.read a true y → 0 < D.read a' true y)
    (cap : D.cost a' h ≤ p) : 1 - commonMass P a' < p := by
  obtain ⟨hp, hle⟩ := D.crossing up down preserve h
  linarith only [hp, hle, cap]

end Split
end Split


/-! ## The product model of equation (1)

`true` denotes +1. A matching raw word and table entry correct to +1.
The same binary channel also describes individual direction requests.
-/

def sign (z : Bool) : ℝ := if z then 1 else -1

def channel (b : ℝ) (t z : Bool) : ℝ :=
  if z = t then (1 + b) / 2 else (1 - b) / 2

theorem channel_sum (b : ℝ) (t : Bool) : ∑ z, channel b t z = 1 := by
  rw [Fintype.sum_bool]
  cases t <;> simp [channel] <;> ring

theorem channel_nn {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (t z : Bool) :
    0 ≤ channel b t z := by
  unfold channel
  split <;> linarith

theorem channel_pos {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (t z : Bool) :
    0 < channel b t z := by
  unfold channel
  split <;> linarith

theorem channel_mean (b : ℝ) (t : Bool) : ∑ z, sign z * channel b t z = b * sign t := by
  rw [Fintype.sum_bool]
  cases t <;> simp [sign, channel] <;> ring

section Product
variable {ι : Type*}

def correct (a y : ι → Bool) (i : ι) : Bool := decide (y i = a i)

theorem correct_sign (a y : ι → Bool) (i : ι) :
    sign (correct a y i) = sign (a i) * sign (y i) := by
  unfold correct
  cases a i <;> cases y i <;> norm_num [sign]

theorem correct_twice (a y : ι → Bool) : correct a (correct a y) = y := by
  funext i
  unfold correct
  cases a i <;> cases y i <;> rfl

def correction (a : ι → Bool) : (ι → Bool) ≃ (ι → Bool) :=
  ⟨correct a, correct a, correct_twice a, correct_twice a⟩

variable [Fintype ι]

def productLaw (b : ℝ) (h : Bool) (x : ι → Bool) : ℝ :=
  ∏ i, channel b h (x i)

def target (b : ℝ) (a : ι → Bool) (h : Bool) (y : ι → Bool) : ℝ :=
  productLaw b h (correct a y)

/-- The displayed law in the book, evaluated in corrected coordinates. -/
theorem equation_one (b : ℝ) (h : Bool) (x : ι → Bool) :
    productLaw b h x = (2 ^ Fintype.card ι : ℝ)⁻¹ *
      ∏ i, (1 + b * sign h * sign (x i)) := by
  have fact (z : Bool) : channel b h z = (1 + b * sign h * sign z) / 2 := by
    cases h <;> cases z <;> simp [sign, channel] <;> ring
  unfold productLaw
  simp_rw [fact]
  rw [prod_div_distrib, prod_const, card_univ, div_eq_inv_mul]

variable [DecidableEq ι]

theorem product_sum (b : ℝ) (h : Bool) :
    ∑ x : ι → Bool, productLaw b h x = 1 := by
  have aux := Fintype.prod_sum (κ := fun _ : ι => Bool) (fun _ z => channel b h z)
  unfold productLaw
  rw [← aux]
  simp_rw [channel_sum]
  simp

theorem target_sum (b : ℝ) (a : ι → Bool) (h : Bool) :
    ∑ y, target b a h y = 1 :=
  ((correction a).sum_comp (productLaw b h)).trans (product_sum b h)

/-- The retained mass q_* in corrected coordinates. -/
def overlap (ι : Type*) [Fintype ι] [DecidableEq ι] (b : ℝ) : ℝ :=
  ∑ x : ι → Bool, min (productLaw b true x) (productLaw b false x)

theorem commonMass_target (b : ℝ) (a : ι → Bool) :
    commonMass (target b) a = overlap ι b :=
  (correction a).sum_comp (fun x => min (productLaw b true x) (productLaw b false x))

/-- The channel factors can be grouped by sign, including empty groups. -/
def plusSet (x : ι → Bool) : Finset ι := univ.filter (fun i => x i = true)

theorem by_counts (b : ℝ) (h : Bool) (x : ι → Bool) :
    productLaw b h x = channel b h true ^ (plusSet x).card *
      channel b h false ^ (Fintype.card ι - (plusSet x).card) := by
  have comp : univ.filter (fun i => ¬ x i = true) = (plusSet x)ᶜ := by
    ext i
    simp [plusSet]
  calc
    _ = ∏ i, if x i = true then channel b h true else channel b h false := by
      apply prod_congr rfl
      intro i _
      cases x i <;> rfl
    _ = _ := by
      rw [prod_ite (fun _ => channel b h true) (fun _ => channel b h false),
        comp, prod_const, prod_const, card_compl]
      rfl

private theorem powers_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) {k m : ℕ} (hm : m < k) :
    u ^ k * v ^ m < v ^ k * u ^ m := by
  have diff : m + (k - m) = k := Nat.add_sub_of_le hm.le
  have hpow := pow_lt_pow_left huv hu.le (Nat.sub_ne_zero_of_lt hm)
  have hpos := mul_pos (pow_pos hu m) (pow_pos (hu.trans huv) m)
  calc
    _ = (u ^ m * v ^ m) * u ^ (k - m) := by
      rw [mul_right_comm, ← pow_add, diff]
    _ < (u ^ m * v ^ m) * v ^ (k - m) := mul_lt_mul_of_pos_left hpow hpos
    _ = _ := by
      rw [mul_comm (u ^ m), mul_right_comm, ← pow_add, diff]

/-- A positive residual for the positive face is exactly a strict majority.
In particular, a tie carries zero residual. -/
theorem majority_iff {b : ℝ} (hb : 0 < b) (hb' : b < 1) (x : ι → Bool) :
    productLaw b false x < productLaw b true x ↔
      Fintype.card ι / 2 < (plusSet x).card := by
  let k := (plusSet x).card
  let m := Fintype.card ι - k
  let u := (1 - b) / 2
  let v := (1 + b) / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have huv : u < v := by dsimp [u, v]; linarith
  rw [by_counts, by_counts]
  change u ^ k * v ^ m < v ^ k * u ^ m ↔ Fintype.card ι / 2 < k
  have count : Fintype.card ι / 2 < k ↔ m < k := by dsimp only [m]; omega
  rw [count]
  constructor
  · intro h
    rcases lt_trichotomy k m with hkm | he | hmk
    · have rev := powers_lt hu huv hkm
      rw [mul_comm (u ^ m), mul_comm (v ^ m)] at rev
      exact False.elim (lt_asymm h rev)
    · rw [he, mul_comm (u ^ m)] at h
      exact False.elim (lt_irrefl _ h)
    · exact hmk
  · exact powers_lt hu huv

def flip (a : ι → Bool) (j : ι) (i : ι) : Bool :=
  if i = j then !(a i) else a i

theorem flip_twice (a : ι → Bool) (j : ι) : flip (flip a j) j = a := by
  funext i
  by_cases h : i = j <;> simp [flip, h]

/-- The same raw string has exactly one more match than half (rounded down)
before the flip, and exactly half (rounded down) afterwards. -/
theorem pivotal_answer (a : ι → Bool) (j : ι) :
    ∃ y, (plusSet (correct a y)).card = Fintype.card ι / 2 + 1 ∧
      (plusSet (correct (flip a j) y)).card = Fintype.card ι / 2 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  have enough : Fintype.card ι / 2 ≤ (univ.erase j).card := by
    rw [card_erase_of_mem (mem_univ j), card_univ]
    omega
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq enough
  have hj : j ∉ s := fun h => (mem_erase.mp (hs h)).1 rfl
  let y (i : ι) := if i ∈ insert j s then a i else !(a i)
  have before : plusSet (correct a y) = insert j s := by
    ext i
    by_cases hi : i ∈ insert j s <;> simp [plusSet, correct, y, hi, -mem_insert]
  have after : plusSet (correct (flip a j) y) = s := by
    ext i
    by_cases e : i = j
    · subst i
      simp [plusSet, correct, flip, y, hj]
    · by_cases hi : i ∈ s <;> simp [plusSet, correct, flip, y, e, hi]
  exact ⟨y, by rw [before, card_insert_of_not_mem hj, hcard], by rw [after, hcard]⟩

theorem pivotal_crossing {b : ℝ} (hb : 0 < b) (hb' : b < 1) (a : ι → Bool) (j : ι) :
    ∃ y, target b a false y < target b a true y ∧
      target b (flip a j) true y ≤ target b (flip a j) false y := by
  obtain ⟨y, before, after⟩ := pivotal_answer a j
  refine ⟨y, (majority_iff hb hb' _).2 ?_, le_of_not_gt ?_⟩
  · rw [before]
    exact Nat.lt_succ_self _
  · rw [gt_iff_lt, target, target, majority_iff hb hb', after]
    exact lt_irrefl _

/-- The obstruction holds separately at every table and either face. -/
theorem strict_cost {b : ℝ} (hb : 0 < b) (hb' : b < 1)
    (D : Split (target (ι := ι) b)) (j : ι)
    (preserve : ∀ a y, 0 < D.read a true y → 0 < D.read (flip a j) true y)
    (a : ι → Bool) (h : Bool) : 1 - overlap ι b < D.cost a h := by
  obtain ⟨y, up, down⟩ := pivotal_crossing hb hb' (flip a j) j
  have hp := preserve (flip a j) y
  rw [flip_twice] at down hp
  rw [← commonMass_target b a]
  exact D.strict_of_crossing up down hp le_rfl

end Product


/-! ## Countable stopping records

A state can encode the entire history. At each node the outgoing edges carry
nonnegative weights. A valid terminal payoff fits in the remaining mass.
There is no depth bound and no lower bound on a positive edge weight.
-/

structure Tree (S E : Type*) where
  next : S → E → S
  weight : S → E → ℝ
  nn : ∀ s e, 0 ≤ weight s e

namespace Tree
variable {S E : Type*} (T : Tree S E)

/-- Product of the transitions of a specified finite record, followed by
the probability of the terminal event at its last node. -/
def path (f : S → ℝ) (s : S) : List E → ℝ
  | [] => f s
  | e :: l => T.weight s e * path f (T.next s e) l

def mass (f : S → ℝ) (s : S) : ℝ := ∑' l, T.path f s l

variable [Fintype E]

structure Valid (f : S → ℝ) : Prop where
  nn : ∀ s, 0 ≤ f s
  budget : ∀ s, f s + ∑ e, T.weight s e ≤ 1

variable {T} {f g : S → ℝ}

theorem Valid.mono (hf : T.Valid f) (hg : ∀ s, 0 ≤ g s) (hle : ∀ s, g s ≤ f s) :
    T.Valid g :=
  ⟨hg, fun s => (add_le_add (hle s) le_rfl).trans (hf.budget s)⟩

theorem Valid.path_nn (hf : T.Valid f) (s : S) (l : List E) : 0 ≤ T.path f s l := by
  induction l generalizing s with
  | nil => exact hf.nn s
  | cons e l ih => exact mul_nonneg (T.nn s e) (ih _)

private def prepend (p : E × List E) := p.1 :: p.2

private theorem prepend_injective : Function.Injective (prepend (E := E)) := by
  rintro ⟨e, l⟩ ⟨e', l'⟩ h
  simpa [prepend] using h

section Levels
variable [DecidableEq E]

/-- All records with fewer than n transitions. -/
private def levels (E : Type*) [Fintype E] [DecidableEq E] : ℕ → Finset (List E)
  | 0 => ∅
  | n + 1 => insert [] ((univ ×ˢ levels E n).image prepend)

private theorem mem_levels (l : List E) (n : ℕ) : l ∈ levels E n ↔ l.length < n := by
  induction n generalizing l with
  | zero => simp [levels]
  | succ n ih =>
    cases l <;> simp [levels, mem_image, prepend, ih]

private theorem levels_bound (hf : T.Valid f) (s : S) (n : ℕ) :
    ∑ l ∈ levels E n, T.path f s l ≤ 1 := by
  induction n generalizing s with
  | zero => simp [levels]
  | succ n ih =>
    rw [levels, sum_insert (by simp [mem_image, prepend]),
      sum_image prepend_injective.injOn, sum_product, path]
    refine le_trans (add_le_add le_rfl (sum_le_sum ?_)) (hf.budget s)
    intro e _
    simp only [prepend, path, ← mul_sum]
    exact mul_le_of_le_one_right (T.nn s e) (ih _)

end Levels

/-- Every finite selection of terminal records is contained in a finite
truncation. This prevents divergent real series from being assigned zero. -/
theorem Valid.partial_le_one (hf : T.Valid f) (s : S) (u : Finset (List E)) :
    ∑ l ∈ u, T.path f s l ≤ 1 := by
  classical
  have sub : u ⊆ levels E (u.sup List.length + 1) := by
    intro l hl
    exact (mem_levels _ _).mpr (Nat.lt_succ_of_le (le_sup (f := List.length) hl))
  exact (sum_le_sum_of_subset_of_nonneg sub (fun l _ _ => hf.path_nn s l)).trans
    (levels_bound hf s _)

theorem Valid.summable (hf : T.Valid f) (s : S) : Summable (T.path f s) :=
  summable_of_sum_le (hf.path_nn s) (hf.partial_le_one s)

theorem Valid.mass_le_one (hf : T.Valid f) (s : S) : T.mass f s ≤ 1 :=
  tsum_le_of_sum_le (hf.summable s) (hf.partial_le_one s)

theorem Valid.mass_nn (hf : T.Valid f) (s : S) : 0 ≤ T.mass f s :=
  tsum_nonneg (hf.path_nn s)

/-- Any positive terminal event has a finite witness, even if the time of
termination is unbounded. -/
theorem Valid.mass_pos_iff (hf : T.Valid f) (s : S) :
    0 < T.mass f s ↔ ∃ l, 0 < T.path f s l := by
  constructor
  · intro h
    by_contra no
    have hz : T.path f s = fun _ => 0 := by
      funext l
      exact le_antisymm (le_of_not_gt (fun hp => no ⟨l, hp⟩)) (hf.path_nn s l)
    simp [mass, hz] at h
  · rintro ⟨l, hl⟩
    exact hl.trans_le (le_tsum (hf.summable s) l (fun k _ => hf.path_nn s k))

/-- Local containment of supports implies containment for each identical
finite trace. Zeros shared by both trees cause no problem. -/
theorem Valid.path_transfer {U : Tree S E} (hf : T.Valid f)
    (step : T.next = U.next)
    (edges : ∀ s e, 0 < T.weight s e → 0 < U.weight s e)
    (pay : ∀ s, 0 < f s → 0 < g s) (s : S) (l : List E) :
    0 < T.path f s l → 0 < U.path g s l := by
  induction l generalizing s with
  | nil => exact pay s
  | cons e l ih =>
    rw [path, path]
    intro h
    have hw := pos_of_mul_pos_left h (hf.path_nn _ _)
    have ht := pos_of_mul_pos_right h (T.nn s e)
    rw [← step]
    exact mul_pos (edges _ _ hw) (ih _ ht)

/-- No uniform bound on likelihood ratios is required. -/
theorem Valid.transfer {U : Tree S E} (hf : T.Valid f) (hg : U.Valid g)
    (step : T.next = U.next)
    (edges : ∀ s e, 0 < T.weight s e → 0 < U.weight s e)
    (pay : ∀ s, 0 < f s → 0 < g s) (s : S) :
    0 < T.mass f s → 0 < U.mass g s := by
  intro hp
  obtain ⟨l, hl⟩ := (hf.mass_pos_iff s).mp hp
  exact (hg.mass_pos_iff s).mpr ⟨l, hf.path_transfer step edges pay s l hl⟩

/-- Add terminal events over a finite set of answers, and charge the sum
to a dominating event. No assumption of almost sure stopping is needed. -/
theorem Valid.sum_le {Y : Type*} [Fintype Y] (hf : T.Valid f) (q : Y → S → ℝ)
    (nn : ∀ y s, 0 ≤ q y s) (le : ∀ s, ∑ y, q y s ≤ f s) (s : S) :
    ∑ y, T.mass (q y) s ≤ T.mass f s := by
  have valid (y : Y) : T.Valid (q y) :=
    hf.mono (nn y) (fun t =>
      (single_le_sum (f := fun z => q z t) (fun z _ => nn z t) (mem_univ y)).trans (le t))
  refine hasSum_le ?_ (hasSum_sum (f := fun y => T.path (q y) s)
    (fun y _ => ((valid y).summable s).hasSum)) (hf.summable s).hasSum
  intro l
  induction l generalizing s with
  | nil => exact le s
  | cons e l ih =>
    simp only [path, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _) (T.nn s e)

end Tree


/-! ## Stochastic policies with noisy direction requests

A stage can stop with an outcome in Y or ask any label i. The next state is
a function of the current state, the chosen label, and the observed reply.
The stage has no access to the table except through the channel. -/

structure Noise (ι : Type*) where
  strength : ι → ℝ
  lo : ∀ i, 0 ≤ strength i
  hi : ∀ i, strength i ≤ 1

structure Stage (ι S Y : Type*) [Fintype ι] [Fintype Y] where
  ask : S → ι → ℝ
  stop : S → Y → ℝ
  next : S → ι → Bool → S
  ask_nn : ∀ s i, 0 ≤ ask s i
  stop_nn : ∀ s y, 0 ≤ stop s y
  budget : ∀ s, (∑ y, stop s y) + ∑ i, ask s i = 1

namespace Stage
variable {ι S Y : Type*} [Fintype ι] [Fintype Y]
  (K : Stage ι S Y) (η : Noise ι) (a : ι → Bool)

def tree : Tree S (ι × Bool) where
  next s e := K.next s e.1 e.2
  weight s e := K.ask s e.1 * channel (η.strength e.1) (a e.1) e.2
  nn s e := mul_nonneg (K.ask_nn s e.1) (channel_nn (η.lo e.1) (η.hi e.1) _ _)

theorem valid_stop : (K.tree η a).Valid (fun s => ∑ y, K.stop s y) := by
  refine ⟨fun s => sum_nonneg (fun y _ => K.stop_nn s y), fun s => le_of_eq ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [tree, ← mul_sum, channel_sum, mul_one]
  exact K.budget s

theorem valid (y : Y) : (K.tree η a).Valid (fun s => K.stop s y) :=
  (K.valid_stop η a).mono (fun s => K.stop_nn s y)
    (fun s => single_le_sum (f := K.stop s) (fun z _ => K.stop_nn s z) (mem_univ y))

def prob (s : S) (y : Y) : ℝ := (K.tree η a).mass (fun t => K.stop t y) s

theorem prob_nn (s : S) (y : Y) : 0 ≤ K.prob η a s y :=
  (K.valid η a y).mass_nn s

theorem sum_prob_le (s : S) : ∑ y, K.prob η a s y ≤ 1 :=
  ((K.valid_stop η a).sum_le (fun y t => K.stop t y) (fun y t => K.stop_nn t y)
    (fun _ => le_rfl) s).trans ((K.valid_stop η a).mass_le_one s)

theorem prob_le (s : S) (y : Y) : K.prob η a s y ≤ 1 :=
  (K.valid η a y).mass_le_one s

variable [DecidableEq ι]

/-- Only the changed coordinate needs strictly positive probabilities
for both replies. At every other coordinate the two weights coincide. -/
theorem edge_transfer {j : ι} (hj : η.strength j < 1) (s : S) (e : ι × Bool) :
    0 < (K.tree η a).weight s e → 0 < (K.tree η (flip a j)).weight s e := by
  obtain ⟨i, z⟩ := e
  simp only [tree]
  by_cases he : i = j
  · subst i
    intro hp
    have hq := pos_of_mul_pos_left hp (channel_nn (η.lo j) (η.hi j) _ _)
    exact mul_pos hq (channel_pos (η.lo j) hj _ _)
  · simp [flip, he]

theorem prob_transfer {j : ι} (hj : η.strength j < 1) (s : S) (y : Y) :
    0 < K.prob η a s y → 0 < K.prob η (flip a j) s y :=
  (K.valid η a y).transfer (K.valid η (flip a j) y) rfl
    (K.edge_transfer η a hj) (fun _ => id) s

end Stage


/-! ## Opening reveals H alone

In stage one, `some y` returns immediately and `none` opens the card.
At an opening the continuation can depend on the entire previous state
and on the face. In particular, the table is not an argument of `reveal`.
The two stages may have different state spaces.
-/

structure Protocol (ι S U Y : Type*) [Fintype ι] [Fintype Y] where
  start : S
  before : Stage ι S (Option Y)
  reveal : S → Bool → U
  after : Stage ι U Y

namespace Protocol
variable {ι S U Y : Type*} [Fintype ι] [Fintype Y]
  (M : Protocol ι S U Y) (η : Noise ι) (a : ι → Bool)

/-- Unconditional probabilities. An opening is counted immediately, even
when its continuation never returns. -/
def opened : ℝ := M.before.prob η a M.start none

def closed (y : Y) : ℝ := M.before.prob η a M.start (some y)

def continuation (h : Bool) (y : Y) (s : S) : ℝ :=
  M.before.stop s none * M.after.prob η a (M.reveal s h) y

def read (h : Bool) (y : Y) : ℝ :=
  (M.before.tree η a).mass (M.continuation η a h y) M.start

theorem continuation_nn (h : Bool) (y : Y) (s : S) :
    0 ≤ M.continuation η a h y s :=
  mul_nonneg (M.before.stop_nn s none) (M.after.prob_nn η a _ y)

theorem valid (h : Bool) (y : Y) :
    (M.before.tree η a).Valid (M.continuation η a h y) :=
  (M.before.valid η a none).mono (M.continuation_nn η a h y)
    (fun s => mul_le_of_le_one_right (M.before.stop_nn s none) (M.after.prob_le η a _ y))

theorem read_le_opened (h : Bool) : ∑ y, M.read η a h y ≤ M.opened η a := by
  refine (M.before.valid η a none).sum_le (M.continuation η a h)
    (M.continuation_nn η a h) ?_ M.start
  intro s
  simp only [continuation, ← mul_sum]
  exact mul_le_of_le_one_right (M.before.stop_nn s none) (M.after.sum_prob_le η a _)

theorem opened_add_closed : M.opened η a + ∑ y, M.closed η a y ≤ 1 := by
  have h := M.before.sum_prob_le η a M.start
  rw [Fintype.sum_option] at h
  exact h

variable {a} {P : (ι → Bool) → Bool → Y → ℝ}

def Exact (P : (ι → Bool) → Bool → Y → ℝ) : Prop :=
  ∀ a h y, M.closed η a y + M.read η a h y = P a h y

def splitLaw (norm : ∀ a h, ∑ y, P a h y = 1) (exactP : M.Exact η P) : Split P where
  closed := M.closed η
  read := M.read η
  closed_nn a y := M.before.prob_nn η a M.start (some y)
  read_nn a h y := (M.valid η a h y).mass_nn M.start
  exactLaw := exactP
  normalized := norm

/-- A normalized exact output law leaves no missing mass on either stage. -/
theorem cost_eq_opened (norm : ∀ a h, ∑ y, P a h y = 1) (exactP : M.Exact η P)
    (a : ι → Bool) (h : Bool) :
    (M.splitLaw η norm exactP).cost a h = M.opened η a := by
  refine le_antisymm (M.read_le_opened η a h) ?_
  have ht := (M.splitLaw η norm exactP).total a h
  change (∑ y, M.closed η a y) + (M.splitLaw η norm exactP).cost a h = 1 at ht
  linarith only [ht, M.opened_add_closed η a]

variable [DecidableEq ι]

theorem read_transfer {j : ι} (hj : η.strength j < 1) (a : ι → Bool) (h : Bool) (y : Y) :
    0 < M.read η a h y → 0 < M.read η (flip a j) h y := by
  refine (M.valid η a h y).transfer (M.valid η (flip a j) h y) rfl
    (M.before.edge_transfer η a hj) ?_ M.start
  intro s hp
  unfold continuation at hp ⊢
  have ho := pos_of_mul_pos_left hp (M.after.prob_nn η a _ _)
  have hr := pos_of_mul_pos_right hp (M.before.stop_nn s none)
  exact mul_pos ho (M.after.prob_transfer η a hj _ y hr)

theorem read_support_iff {j : ι} (hj : η.strength j < 1)
    (a : ι → Bool) (h : Bool) (y : Y) :
    0 < M.read η a h y ↔ 0 < M.read η (flip a j) h y := by
  have back := M.read_transfer η hj (flip a j) h y
  rw [flip_twice] at back
  exact ⟨M.read_transfer η hj a h y, back⟩

end Protocol


section Endpoint
variable {ι S U : Type*} [Fintype ι] [DecidableEq ι] {η : Noise ι}
  {b p : ℝ} (M : Protocol ι S U (ι → Bool))

/-- At every table, a single imperfect label suffices. Exactness concerns the
raw output at every fixed input. The conclusion concerns the first opening. -/
theorem strict_opened (hb : 0 < b) (hb' : b < 1) {j : ι} (hj : η.strength j < 1)
    (exactP : M.Exact η (target b)) (a : ι → Bool) :
    1 - overlap ι b < M.opened η a := by
  rw [← M.cost_eq_opened η (target_sum b) exactP a true]
  exact strict_cost hb hb' (M.splitLaw η (target_sum b) exactP) j
    (fun t y => M.read_transfer η hj t true y) a true

/-- The per-input read cap cannot equal the endpoint. -/
theorem strict_cap (hb : 0 < b) (hb' : b < 1) (noisy : ∃ j, η.strength j < 1)
    (exactP : M.Exact η (target b)) (cap : ∀ a, M.opened η a ≤ p) :
    1 - overlap ι b < p := by
  obtain ⟨j, hj⟩ := noisy
  exact (strict_opened M hb hb' hj exactP (fun _ => true)).trans_le (cap _)

end Endpoint

/-! ## Two checks on the scope of the obstruction

Here we construct joint laws only. Their existence makes no assertion about
implementation by a noisy protocol. We can attain the endpoint if we drop
support transfer, or approach it while preserving every read-answer event.
-/

section Boundary
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {b r : ℝ}

theorem target_pos (hb : 0 < b) (hb' : b < 1) (a : ι → Bool) (h : Bool) (y : ι → Bool) :
    0 < target b a h y :=
  prod_pos (fun _ _ => channel_pos hb.le hb' _ _)

/-- Reserve a fraction r of the meet at each answer. -/
def reserve (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hb : 0 < b) (hb' : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Split (target (ι := ι) b) where
  closed a y := r * min (target b a true y) (target b a false y)
  read a h y := target b a h y - r * min (target b a true y) (target b a false y)
  closed_nn a y := mul_nonneg hr
    (le_min (target_pos hb hb' a true y).le (target_pos hb hb' a false y).le)
  read_nn a h y := by
    apply sub_nonneg.mpr
    refine (mul_le_of_le_one_left
      (le_min (target_pos hb hb' a true y).le (target_pos hb hb' a false y).le) hr').trans ?_
    cases h
    · exact min_le_right _ _
    · exact min_le_left _ _
  exactLaw _ _ _ := add_sub_cancel _ _
  normalized := target_sum b

theorem reserve_cost (hb : 0 < b) (hb' : b < 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (a : ι → Bool) (h : Bool) :
    (reserve ι hb hb' hr hr').cost a h = 1 - r * overlap ι b := by
  have eq := (reserve ι hb hb' hr hr').total a h
  have hc : (∑ y, (reserve ι hb hb' hr hr').closed a y) = r * overlap ι b := by
    rw [← commonMass_target b a, commonMass, mul_sum]
    rfl
  rw [hc] at eq
  linarith only [eq]

/-- Exactness and a common no-read law alone allow equality. The raw
read-answer event at the pivotal word explicitly loses support. -/
theorem endpoint_without_transfer (hb : 0 < b) (hb' : b < 1) (j : ι) :
    ∃ D : Split (target (ι := ι) b),
      (∀ a h, D.cost a h = 1 - overlap ι b) ∧
      ∀ a, ∃ y, 0 < D.read a true y ∧ D.read (flip a j) true y = 0 := by
  refine ⟨reserve ι hb hb' zero_le_one le_rfl, ?_, ?_⟩
  · intro a h
    rw [reserve_cost, one_mul]
  · intro a
    obtain ⟨y, up, down⟩ := pivotal_crossing hb hb' a j
    refine ⟨y, ?_, ?_⟩
    · simp only [reserve, one_mul, min_eq_right up.le, sub_pos, up]
    · simp only [reserve, one_mul, min_eq_left down, sub_self]

/-- Support alone cannot give a uniform positive gap. Every read atom
can be strictly positive with excess cost below any given tolerance. -/
theorem no_uniform_margin (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hb : 0 < b) (hb' : b < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : Split (target (ι := ι) b), (∀ a h y, 0 < D.read a h y) ∧
      ∀ a h, D.cost a h < 1 - overlap ι b + δ := by
  let ε := min 1 (δ / 2)
  have ep : 0 < ε := lt_min zero_lt_one (half_pos hδ)
  have es : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have lo : 0 ≤ 1 - ε := sub_nonneg.mpr (min_le_left _ _)
  have hi : 1 - ε < 1 := sub_lt_self _ ep
  refine ⟨reserve ι hb hb' lo hi.le, ?_, ?_⟩
  · intro a h y
    apply sub_pos.mpr
    refine (mul_lt_of_lt_one_left
      (lt_min (target_pos hb hb' a true y) (target_pos hb hb' a false y)) hi).trans_le ?_
    cases h
    · exact min_le_right _ _
    · exact min_le_left _ _
  · intro a h
    have bound : overlap ι b ≤ 1 := by
      rw [← commonMass_target b a, commonMass, ← target_sum b a true]
      exact sum_le_sum (fun _ _ => min_le_left _ _)
    rw [reserve_cost]
    linarith only [es, mul_le_of_le_one_right ep.le bound]

end Boundary

#print axioms Split.saturation
#print axioms Split.crossing
#print axioms Split.strict_of_crossing
#print axioms channel_mean
#print axioms correct_sign
#print axioms equation_one
#print axioms target_sum
#print axioms commonMass_target
#print axioms majority_iff
#print axioms pivotal_answer
#print axioms strict_cost
#print axioms Tree.Valid.summable
#print axioms Tree.Valid.mass_pos_iff
#print axioms Tree.Valid.transfer
#print axioms Protocol.cost_eq_opened
#print axioms Protocol.read_support_iff
#print axioms strict_opened
#print axioms strict_cap
#print axioms endpoint_without_transfer
#print axioms no_uniform_margin

end ReadEndpoint
