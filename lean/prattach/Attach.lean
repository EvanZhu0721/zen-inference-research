import Bellman
import Composition

/-!
# From integer query certificates to iterated prior-dependent composition

The two imports have different decision trees, leaves, input laws and cost
functionals. The equalities below use the actual trees and laws of both.
-/

noncomputable section
open Finset PrSim
open PRBell.Table (Reflected interpolation)
namespace PRAttach

variable {I K : Type}

/-! ## All partial trees, including unreachable branches -/

def toBell : PrSim.Tree I → PRBell.Tree I
  | .stop => .stop
  | .ask i k => .ask i (toBell (k false)) (toBell (k true))

def toSim : PRBell.Tree I → PrSim.Tree I
  | .stop => .stop
  | .ask i l r => .ask i (fun b => if b then toSim r else toSim l)

theorem toBell_toSim (D : PRBell.Tree I) : toBell (toSim D) = D := by
  induction D with
  | stop => rfl
  | ask i l r hl hr => simp [toBell, toSim, hl, hr]

/-- A structural leaf is addressed by the *entire* sequence of answers. -/
def path : (d : PrSim.Tree I) → d.Leaf → List Bool
  | .stop, _ => []
  | .ask _ k, ⟨b, l⟩ => b :: path (k b) l

theorem path_run (d : PrSim.Tree I) (x : Bits I) :
    path d (d.run x) = PRBell.trace (toBell d) x := by
  induction d with
  | stop => rfl
  | ask i k ih =>
    cases h : x i <;> simp [PrSim.Tree.run, path, toBell, PRBell.trace, h, ih]

theorem path_injective (d : PrSim.Tree I) : Function.Injective (path d) := by
  induction d with
  | stop => exact fun _ _ _ => Subsingleton.elim (α := Unit) _ _
  | ask i k ih =>
    rintro ⟨b, u⟩ ⟨c, v⟩ h
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    rw [ih b h']

theorem path_range (d : PrSim.Tree I) (s : List Bool) :
    s ∈ PRBell.leaves (toBell d) ↔ ∃ l : d.Leaf, path d l = s := by
  induction d generalizing s with
  | stop =>
    simp only [toBell, PRBell.leaves, mem_singleton]
    exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | ask i k ih =>
    simp only [toBell, PRBell.leaves, mem_union, mem_image, ih]
    constructor
    · rintro (⟨_, ⟨l, rfl⟩, rfl⟩ | ⟨_, ⟨l, rfl⟩, rfl⟩)
      · exact ⟨⟨false, l⟩, rfl⟩
      · exact ⟨⟨true, l⟩, rfl⟩
    · rintro ⟨⟨b, l⟩, rfl⟩
      cases b
      · exact Or.inl ⟨_, ⟨l, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨l, rfl⟩, rfl⟩

variable [DecidableEq I]

theorem hit_eq (d : PrSim.Tree I) (x : Bits I) (i : I) :
    d.hit i x = if PRBell.asked (toBell d) x i then 1 else 0 := by
  induction d with
  | stop => rfl
  | ask j k ih =>
    by_cases e : j = i
    · simp [PrSim.Tree.hit, toBell, PRBell.asked, e]
    · cases h : x j <;> simp [PrSim.Tree.hit, toBell, PRBell.asked, e, Ne.symm e, h, ih]

/-! ## Normalize the two integer laws and push them to the same leaves -/

variable [Fintype I] (P : PRBell.Laws I)

def normalize (m : Bits I → ℕ) (h : PRBell.mass m univ = P.Z) : Law (Bits I) where
  mass x := (m x : ℝ) / P.Z
  nonneg x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  total := by
    have hz : (P.Z : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
    rw [← sum_div, ← Nat.cast_sum, show ∑ x, m x = P.Z from h, div_self hz]

def laws : Bool → Law (Bits I)
  | false => normalize P P.m₀ P.total₀
  | true => normalize P P.m₁ P.total₁

theorem mix_eq {p : ℝ} (hp : Prior p) (x : Bits I) :
    (Law.mix (laws P) p hp).mass x = PRBell.mix P p x := rfl

theorem leaf_eq (m : Bits I → ℕ) (h : PRBell.mass m univ = P.Z)
    (d : PrSim.Tree I) (l : d.Leaf) :
    ((normalize P m h).map d.run).mass l =
      PRBell.leafProb P m (toBell d) (path d l) := by
  simp only [Law.map, normalize, PRBell.leafProb, PRBell.leafMass, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : d.run x = l <;> simp [← path_run, (path_injective d).eq_iff, hx]

theorem tv_eq (d : PrSim.Tree I) : PRBell.tv P (toBell d) = d.tau (laws P) := by
  unfold PRBell.tv PrSim.Tree.tau Law.tv
  congr 1
  symm
  refine sum_bij (fun l _ => path d l) (fun l _ => (path_range d _).mpr ⟨l, rfl⟩)
    (fun _ _ _ _ e => path_injective d e) ?_ ?_
  · intro s hs
    obtain ⟨l, rfl⟩ := (path_range d s).mp hs
    exact ⟨l, mem_univ _, rfl⟩
  · intro l _
    rw [laws, laws, leaf_eq, leaf_eq]

/-! ## Equality of the two local prices for an arbitrary real function -/

theorem mate_plug (i : I) (z : Others i Bool) :
    PRBell.mate i (plug i z false) = plug i z true := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [PRBell.mate]
  · simp [PRBell.mate, Function.update, hj, off_plug i z _ hj]

/-- Split at i before summing. Only the false completion indexes a pair.
The prior is evaluated from the two full inputs, even for adaptive trees. -/
theorem charge_eq (F : ℝ → ℝ) {p : ℝ} (hp : Prior p) (d : PrSim.Tree I) (i : I) :
    (∑ x : Bits I, if x i = false ∧ PRBell.asked (toBell d) x i then
      PRBell.J F (PRBell.mix P p x) (PRBell.mix P p (PRBell.mate i x)) else 0) =
    charge (Law.mix (laws P) p hp) F d i := by
  rw [sum_plug i, charge]
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.sum_bool, self_plug, Bool.true_eq_false, false_and, ↓reduceIte,
    zero_add, true_and, mate_plug, hit_eq, prior, weight, mix_eq, PRBell.J]
  split <;> simp

theorem cost_eq (F : ℝ → ℝ) {p : ℝ} (hp : Prior p) (d : PrSim.Tree I) :
    PRBell.cost P F p (toBell d) = price (Law.mix (laws P) p hp) F d :=
  sum_congr rfl fun i _ => charge_eq P F hp d i

/-- No loss in either direction and no regularity requirement on F. -/
theorem outer_iff (F : ℝ → ℝ) (L : ℝ) :
    OuterBound (laws P) F L ↔ ∀ (D : PRBell.Tree I) (p : ℝ), Prior p →
      L * F p * PRBell.tv P D ≤ PRBell.cost P F p D := by
  constructor
  · intro h D p hp
    have e := h (toSim D) p hp
    rwa [← tv_eq, ← cost_eq, toBell_toSim] at e
  · intro h d p hp
    rw [← tv_eq, ← cost_eq]
    exact h _ _ hp

/-- The raw uncontracted integer certificates used by PRBell.Table.recursion. -/
def Tables : Prop :=
  ∀ t u, (t,u) ∈ PRBell.Table.knots → ∃ B,
    PRBell.Certificate P (PRBell.edgeUnits P PRBell.Table.price 40 10000 t)
      (40 * 102438 * (60 * u)) B

/-- Equation (6), in the exact type expected by PrSim.composition. -/
theorem outer (symm : Reflected P) (tables : Tables P) :
    OuterBound (laws P) interpolation 10.2438 :=
  (outer_iff P _ _).mpr fun D _ hp =>
    PRBell.Table.recursion symm tables D hp.1 hp.2

/-- At one prior the integer certificate is also necessary, provided the
edge and stop units agree. This tests both normalizations in reverse. -/
theorem certificate_at_prior {q : I → Bits I → ℕ} {d : ℕ}
    {F : ℝ → ℝ} {p A L : ℝ} (hp : Prior p) (hA : 0 < A)
    (stop : (d : ℝ) = A * L * F p)
    (edge : ∀ i x, x i = false → (q i x : ℝ) =
      A * P.Z * PRBell.J F (PRBell.mix P p x) (PRBell.mix P p (PRBell.mate i x))) :
    (∃ B, PRBell.Certificate P q d B) ↔
      ∀ t : PrSim.Tree I, L * F p * t.tau (laws P) ≤ price (Law.mix (laws P) p hp) F t := by
  constructor
  · rintro ⟨_, h⟩ t
    rw [← tv_eq, ← cost_eq]
    exact h.sound hA stop edge _
  · intro h
    apply (PRBell.certificate_iff P q d).mpr
    intro D
    have hD := h (toSim D)
    rw [← tv_eq, ← cost_eq, toBell_toSim] at hD
    have hm := mul_le_mul_of_nonneg_left hD (mul_nonneg hA.le (Nat.cast_nonneg P.Z))
    have hr : (d : ℝ) * P.Z ≤ (PRBell.spent q D univ : ℝ) +
        d * (PRBell.overlap P D univ : ℝ) := by
      rw [PRBell.spent_scale P edge, PRBell.overlap_tv, stop]
      linarith only [hm]
    exact_mod_cast hr

/-- The converse needs no reflection. Reading the constraint at the six
listed priors recovers the exact integer factors, including the 60. -/
theorem tables_of_outer (h : OuterBound (laws P) interpolation 10.2438) :
    Tables P := by
  intro t u hu
  have units : ∀ a ∈ PRBell.Table.knots, a.1 ≤ 40 ∧
      PRBell.Table.price (40 - a.1) a.1 = 40 * (60 * a.2) := by decide
  obtain ⟨ht, he⟩ : t ≤ 40 ∧ PRBell.Table.price (40-t) t = 40 * (60 * u) :=
    units (t,u) hu
  have hp : Prior ((t : ℝ) / 40) :=
    ⟨div_nonneg (Nat.cast_nonneg _) (by norm_num),
      (div_le_one (by norm_num : (0 : ℝ) < 40)).mpr (by exact_mod_cast ht)⟩
  refine (certificate_at_prior P (F := interpolation) (L := 10.2438)
    (A := 40 * 10000 * 6000000) hp (by norm_num) ?_ ?_).mpr (fun d => h d _ hp)
  · have e := PRBell.Table.price_correct (40-t) t
    rw [he, PRBell.J, Nat.cast_sub ht, sub_add_cancel,
      PRBell.Table.profile_eq_interpolation] at e
    norm_num at e ⊢
    linarith only [e]
  · intro i x _
    rw [PRBell.edgeUnits, Nat.cast_mul, PRBell.Table.price_correct,
      PRBell.counts_eq P (by decide) ht, PRBell.counts_eq P (by decide) ht,
      PRBell.J_scale, PRBell.Table.profile_eq_interpolation]
    norm_num
    ring

theorem tables_iff (symm : Reflected P) :
    Tables P ↔ OuterBound (laws P) interpolation 10.2438 :=
  ⟨outer P symm, tables_of_outer P⟩

variable [DecidableEq K] [Fintype K]

/-- One tape law per physical tree, common to every outer input. -/
def Simulates (I : Type) [DecidableEq I] [Fintype I] (μ : Bool → Law (Bits K)) : Prop :=
  ∀ t : PrSim.Tree (I × K), ∃ (R : Type) (_ : Fintype R), Nonempty (Simulator μ t R)

/-- Attach the certified outer block above any priced inner law. -/
theorem step (symm : Reflected P) (tables : Tables P)
    {μ : Bool → Law (Bits K)} {C : ℝ} (hC : 0 ≤ C)
    (inner : Priced μ interpolation C) (sim : Simulates I μ) :
    Priced (compose (laws P) μ) interpolation (C * 10.2438) :=
  composition _ _ hC inner sim (outer P symm tables)

/-! ## Iterate above a fixed bottom block

At step n + 1 the new outer block is at the root. Each of its inputs
indexes a whole copy of the previous tree. All laws below use the actual
independent conditional draws of PrSim.compose.
-/

def Level (I K : Type) : ℕ → Type
  | 0 => K
  | n + 1 => I × Level I K n

instance levelDecEq : (n : ℕ) → DecidableEq (Level I K n)
  | 0 => inferInstanceAs (DecidableEq K)
  | n + 1 =>
    letI : DecidableEq (Level I K n) := levelDecEq n
    inferInstanceAs (DecidableEq (I × Level I K n))

instance levelFinite : (n : ℕ) → Fintype (Level I K n)
  | 0 => inferInstanceAs (Fintype K)
  | n + 1 =>
    letI : Fintype (Level I K n) := levelFinite n
    inferInstanceAs (Fintype (I × Level I K n))

variable (ν : Bool → Law (Bits I)) (μ : Bool → Law (Bits K))

def tower : (n : ℕ) → Bool → Law (Bits (Level I K n))
  | 0 => μ
  | n + 1 => compose ν (tower n)

def target (f : Bits I → Bool) (g : Bits K → Bool) :
    (n : ℕ) → Bits (Level I K n) → Bool
  | 0 => g
  | n + 1 => gate f (target f g n)

theorem target_support {f : Bits I → Bool} {g : Bits K → Bool}
    (hf : Supported ν f) (hg : Supported μ g) (n : ℕ) :
    Supported (tower ν μ n) (target f g n) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact supported_compose hf ih

/-- No simulation at or above the final height is needed. -/
def Simulations (n : ℕ) : Prop := ∀ j < n, Simulates I (tower ν μ j)

theorem iterate_price {F : ℝ → ℝ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (base : Priced μ F C) (bound : OuterBound ν F L)
    (n : ℕ) (sim : Simulations ν μ n) :
    Priced (tower ν μ n) F (C * L ^ n) := by
  induction n with
  | zero => simpa only [tower, pow_zero, mul_one] using base
  | succ n ih =>
    have prev := ih (fun j hj => sim j (Nat.lt_succ_of_lt hj))
    rw [tower, pow_succ, ← mul_assoc]
    exact composition ν _ (mul_nonneg hC (pow_nonneg hL n)) prev
      (sim n (Nat.lt_succ_self n)) bound

theorem iterated (symm : Reflected P) (tables : Tables P)
    {C : ℝ} (hC : 0 ≤ C) (base : Priced μ interpolation C)
    (n : ℕ) (sim : Simulations (laws P) μ n) :
    Priced (tower (laws P) μ n) interpolation (C * 10.2438 ^ n) :=
  iterate_price _ _ hC (by norm_num) base (outer P symm tables) n sim

/-! ## Fair root and a finite randomized tape -/

theorem fair : interpolation (1/2) = 1 := by
  norm_num [interpolation, min_def]

theorem at_most_one (p : ℝ) : interpolation p ≤ 1 := by
  have hm : min (1-p) p ≤ 1/2 := by
    rcases le_total p (1/2) with h | h
    · exact (min_le_right _ _).trans h
    · exact (min_le_left _ _).trans (by linarith)
  rw [← PRBell.Table.profile_eq_interpolation, PRBell.Table.profile,
    PRBell.Table.envelope, div_le_iff (by norm_num : (0:ℝ) < 6000000)]
  simp only [min_le_iff]
  right; right; right; right
  linarith only [hm]

/-- A local price bounded by one charges at most the ordinary distinct
probe cost. This comparison needs neither simulation nor correctness. -/
theorem price_le_mean {F : ℝ → ℝ} (bounded : ∀ p, Prior p → F p ≤ 1)
    (v : Law (Bits I)) (d : PrSim.Tree I) : price v F d ≤ v.mean d.cost := by
  unfold price PrSim.Tree.cost
  rw [Law.mean_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mean_hit]
  refine sum_le_sum fun z _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (bounded _ (prior_ok v i z)) (d.hit_nonneg _ _))
    (weight_nonneg v i z)

/-- The first certified block can serve as its own bottom, at the
recursion rate, without assuming a simulator for the identity. -/
theorem first_block (symm : Reflected P) (tables : Tables P) :
    Priced (laws P) interpolation 10.2438 := by
  intro d p hp
  exact (outer P symm tables d p hp).trans (price_le_mean (fun q _ => at_most_one q) _ d)

/-- One physical bit, allowing immediate stops and repeated reads. -/
theorem identity_price : Priced Sign.idLaw interpolation 1 := by
  intro t p hp
  rw [one_mul]
  cases t with
  | stop =>
    have same : ((Sign.idLaw false).map (PrSim.Tree.stop (Q := Unit)).run) =
        ((Sign.idLaw true).map (PrSim.Tree.stop (Q := Unit)).run) := by
      apply Law.by_test
      intro f
      simp only [Law.mean_map, PrSim.Tree.run, Law.mean_const]
    simp [PrSim.Tree.tau, same, Law.tv, Law.mean, PrSim.Tree.cost, PrSim.Tree.hit]
  | ask i k =>
    have cost : (PrSim.Tree.ask i k).cost = fun _ => (1 : ℝ) := by
      funext x
      cases i
      simp [PrSim.Tree.cost, PrSim.Tree.hit]
    rw [cost, Law.mean_const]
    have hτ : (PrSim.Tree.ask i k).tau Sign.idLaw ≤ 1 := by
      rw [PrSim.Tree.tau, Law.tv_overlap]
      exact sub_le_self _ (sum_nonneg fun _ _ => le_min (Law.nonneg _ _) (Law.nonneg _ _))
    have h₀ : 0 ≤ (PrSim.Tree.ask i k).tau Sign.idLaw :=
      div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
    exact (mul_le_of_le_one_left h₀ (at_most_one p)).trans hτ

/-- Read out a scale at the fair root, with pointwise error and a uniform
bound on expected distinct probes. The target need only agree on support. -/
theorem fair_lower {g : Bits K → Bool} {C : ℝ} (hC : 0 ≤ C)
    (priced : Priced μ interpolation C) (support : Supported μ g)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree K)
    (out : ∀ r, (d r).Leaf → Bool) {ε B : ℝ}
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) - bit (g y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2*ε) * C ≤ B := by
  have hp : Prior (1/2) := by constructor <;> norm_num
  have hc : 0 ≤ C * interpolation (1/2) := by rwa [fair, mul_one]
  simpa only [fair, mul_one] using
    randomized_lower ρ d out priced support hp hc accuracy budget

theorem iterated_lower (symm : Reflected P) (tables : Tables P)
    {C : ℝ} (hC : 0 ≤ C) (base : Priced μ interpolation C)
    {f : Bits I → Bool} {g : Bits K → Bool}
    (hf : Supported (laws P) f) (hg : Supported μ g)
    (n : ℕ) (sim : Simulations (laws P) μ n)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree (Level I K n))
    (out : ∀ r, (d r).Leaf → Bool) {ε B : ℝ}
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) -
      bit (target f g n y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2*ε) * (C * 10.2438 ^ n) ≤ B :=
  fair_lower _ (mul_nonneg hC (pow_nonneg (by norm_num) n))
    (iterated P μ symm tables hC base n sim) (target_support _ _ hf hg n)
    ρ d out accuracy budget

/-- With the identity at the bottom there is no separate base-table assumption. -/
theorem from_bit (symm : Reflected P) (tables : Tables P)
    {f : Bits I → Bool} (hf : Supported (laws P) f)
    (n : ℕ) (sim : Simulations (laws P) Sign.idLaw n)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree (Level I Unit n))
    (out : ∀ r, (d r).Leaf → Bool) {ε B : ℝ}
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) -
      bit (target f Sign.readBit n y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2*ε) * 10.2438 ^ n ≤ B := by
  simpa only [one_mul] using iterated_lower P Sign.idLaw symm tables
    zero_le_one identity_price hf Sign.id_support n sim ρ d out accuracy budget

/-! ## A check on the scope of the readout -/

/-- Even the six *integer* certificates and reflection together do not
supply a Boolean function with the requisite disjoint support. -/
theorem support_counterexample :
    ∃ Q : PRBell.Laws Unit, Reflected Q ∧ Tables Q ∧
      ¬ ∃ f, Supported (laws Q) f := by
  let m : Bits Unit → ℕ := fun _ => 1
  have e : PRBell.mass m univ = 2 := by
    simp [PRBell.mass, m, Fintype.card_fun]
  let Q : PRBell.Laws Unit := ⟨m, m, 2, by decide, e, e⟩
  refine ⟨Q, fun _ => rfl, ?_, ?_⟩
  · intro t u _
    apply (PRBell.certificate_iff _ _ _).mpr
    intro D
    have hov : PRBell.overlap Q D univ = Q.Z := by
      change (∑ s ∈ PRBell.leaves D, min (PRBell.leafMass m D univ s)
        (PRBell.leafMass m D univ s)) = 2
      simpa only [min_self, PRBell.leafMass_total] using
        (PRBell.leafMass_total m D univ).trans e
    rw [hov]
    exact Nat.le_add_left _ _
  · rintro ⟨f, hf⟩
    let x : Bits Unit := fun _ => false
    have h₀ : f x = false := hf false x (by norm_num [laws, normalize, Q, m])
    have h₁ : f x = true := hf true x (by norm_num [laws, normalize, Q, m])
    exact Bool.false_ne_true (h₀.symm.trans h₁)

/-! ## Identify a two-level integer law with the conditional product law

For each physical input the child function determines the only possible
intermediate word. Its integer mass is a product, with no sum over words.
-/

namespace Product

def count (b : Bool) := if b then P.m₁ else P.m₀

theorem mass_count (b : Bool) (x : Bits I) :
    (laws P b).mass x = (count P b x : ℝ) / P.Z := by
  cases b <;> rfl

theorem count_flip (h : Reflected P) (b : Bool) (x : Bits I) :
    count P b (PRBell.Table.flipWord x) = count P (!b) x := by
  cases b
  · exact h x
  · exact h.other x

variable (Q : PRBell.Laws K) (g : Bits K → Bool)

def outputs (w : Bits (I × K)) : Bits I := fun i => g (fun j => w (i,j))

def rows (b : Bool) (w : Bits (I × K)) : ℕ :=
  count P b (outputs g w) * ∏ i, count Q (outputs g w i) (fun j => w (i,j))

def total : ℕ := P.Z * Q.Z ^ Fintype.card I

theorem total_pos : 0 < total P Q := Nat.mul_pos P.pos (pow_pos Q.pos _)

theorem draws_mass (y : Bits I) (w : Bits (I × K)) :
    (draws μ y).mass w = ∏ i, (μ (y i)).mass (fun j => w (i,j)) := by
  unfold draws Law.map
  dsimp only
  rw [sum_eq_single (Function.curry w)]
  · rw [if_pos (show Function.uncurry (Function.curry w) = w by rfl)]
    rfl
  · intro x _ h
    exact if_neg (fun e => h (funext fun i => funext fun j => congrFun e (i,j)))
  · simp

/-- Sum out the intermediate word using support, before clearing denominators. -/
theorem product_mass (hg : Supported (laws Q) g) (b : Bool) (w : Bits (I × K)) :
    (compose (laws P) (laws Q) b).mass w = (rows P Q g b w : ℝ) / total P Q := by
  change (∑ y, (laws P b).mass y * (draws (laws Q) y).mass w) = _
  rw [sum_eq_single (outputs g w)]
  · simp only [draws_mass, mass_count, rows, total, Nat.cast_mul, Nat.cast_prod,
      Nat.cast_pow, prod_div_distrib, prod_const, card_univ, div_mul_div_comm]
  · intro y _ hy
    apply mul_eq_zero_of_right
    rw [draws_mass]
    by_contra h
    exact hy (funext (good_blocks hg (y := y) (x := Function.curry w) h)).symm
  · simp

theorem rows_total (hg : Supported (laws Q) g) (b : Bool) :
    PRBell.mass (rows P Q g b) univ = total P Q := by
  have h := (compose (laws P) (laws Q) b).total
  have hn : (total P Q : ℝ) ≠ 0 := by exact_mod_cast (total_pos P Q).ne'
  simp only [product_mass P Q g hg, ← sum_div, ← Nat.cast_sum, div_eq_iff hn, one_mul] at h
  unfold PRBell.mass
  exact_mod_cast h

def block (hg : Supported (laws Q) g) : PRBell.Laws (I × K) where
  m₀ := rows P Q g false
  m₁ := rows P Q g true
  Z := total P Q
  pos := total_pos P Q
  total₀ := rows_total P Q g hg false
  total₁ := rows_total P Q g hg true

theorem block_laws (hg : Supported (laws Q) g) :
    laws (block P Q g hg) = compose (laws P) (laws Q) := by
  funext b
  apply Law.by_test
  intro f
  refine sum_congr rfl fun w _ => ?_
  rw [product_mass P Q g hg]
  cases b <;> rfl

theorem block_reflected (hg : Supported (laws Q) g)
    (hP : Reflected P) (hQ : Reflected Q)
    (dual : ∀ x, g (PRBell.Table.flipWord x) = !(g x)) :
    Reflected (block P Q g hg) := by
  intro w
  have he : outputs g (PRBell.Table.flipWord w) = PRBell.Table.flipWord (outputs g w) :=
    funext fun i => dual (fun j => w (i,j))
  change rows P Q g false (PRBell.Table.flipWord w) = rows P Q g true w
  unfold rows
  rw [he, count_flip P hP]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  exact (count_flip Q hQ (!(outputs g w i)) (fun j => w (i,j))).trans
    (by rw [Bool.not_not])

end Product

/-! ## The V-over-L block of §4 -/

namespace Four

abbrev Row := Bits (Fin 4)

/-- Ties go to the head. Only unanimous tails can overrule it. -/
def maj (x : Row) : Bool :=
  if x 1 = x 2 ∧ x 1 = x 3 then x 1 else x 0

theorem maj_dual (x : Row) : maj (PRBell.Table.flipWord x) = !(maj x) := by
  have cancel (a b : Bool) : ((!a) = !b) ↔ a = b := by cases a <;> cases b <;> decide
  simp [maj, PRBell.Table.flipWord, apply_ite Bool.not, cancel]

def rowEquiv : (Bool × Bool × Bool × Bool) ≃ Row where
  toFun t i := if i = 0 then t.1 else if i = 1 then t.2.1 else
    if i = 2 then t.2.2.1 else t.2.2.2
  invFun x := (x 0, x 1, x 2, x 3)
  left_inv _ := rfl
  right_inv x := by
    funext i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl

theorem majority (x : Row) :
    maj x = true ↔ 3 ≤ 2 * (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat := by
  obtain ⟨⟨a,b,c,d⟩, rfl⟩ := rowEquiv.surjective x
  cases a <;> cases b <;> cases c <;> cases d <;> decide

structure Weights where
  w₀ : ℕ
  w₁ : ℕ
  w₂ : ℕ
  pos : 0 < w₀ + 3*w₁ + 3*w₂

variable (W : Weights)

/-- The omitted fourth weight, for three matching tails, is zero. -/
def rowMass (b : Bool) (x : Row) : ℕ :=
  let j := (x 0 == x 1).toNat + (x 0 == x 2).toNat + (x 0 == x 3).toNat
  if maj x = b then
    if j = 0 then W.w₀ else if j = 1 then W.w₁ else if j = 2 then W.w₂ else 0
  else 0

theorem row_total (b : Bool) :
    PRBell.mass (rowMass W b) univ = W.w₀ + 3*W.w₁ + 3*W.w₂ := by
  unfold PRBell.mass
  rw [← rowEquiv.sum_comp]
  cases b <;> simp (config := { decide := true }) [Fintype.sum_prod_type,
    Fintype.sum_bool, rowMass, rowEquiv, maj, Bool.toNat] <;> ring

def one : PRBell.Laws (Fin 4) :=
  ⟨rowMass W false, rowMass W true, _, W.pos, row_total W false, row_total W true⟩

theorem one_reflected : Reflected (one W) := by
  intro x
  change rowMass W false (PRBell.Table.flipWord x) = rowMass W true x
  have flip (i j : Fin 4) :
      (PRBell.Table.flipWord x i == PRBell.Table.flipWord x j) = (x i == x j) := by
    unfold PRBell.Table.flipWord
    cases x i <;> cases x j <;> rfl
  simp only [rowMass, maj_dual, flip]
  cases maj x <;> rfl

theorem one_support : Supported (laws (one W)) maj := by
  intro b x h
  by_contra hb
  apply h
  cases b <;> simp [laws, normalize, one, rowMass, hb]

def V : Weights := ⟨108, 53, 13, by decide⟩
def L : Weights := ⟨13, 6, 2, by decide⟩

def VL := Product.block (one V) (one L) maj (one_support L)

theorem VL_total : VL.Z = 573493266 := by decide

theorem VL_reflected : Reflected VL :=
  Product.block_reflected _ _ _ _ (one_reflected V) (one_reflected L) maj_dual

theorem VL_support : Supported (laws VL) (gate maj maj) := by
  rw [VL, Product.block_laws]
  exact supported_compose (one_support V) (one_support L)

theorem VL_outer (tables : Tables VL) :
    OuterBound (compose (laws (one V)) (laws (one L))) interpolation 10.2438 := by
  rw [← Product.block_laws _ _ maj (one_support L)]
  exact outer VL VL_reflected tables

abbrev Pair := Fin 4 × Fin 4

/-- One bottom pair of levels and n further pairs above it. -/
def evenTree := target (gate maj maj) (gate maj maj)

theorem even_zero (x : Bits Pair) :
    evenTree 0 x = maj (fun i => maj (fun j => x (i,j))) := rfl

theorem even_succ (n : ℕ) (x : Bits (Level Pair Pair (n+1))) :
    evenTree (n+1) x =
      maj (fun i => maj (fun j => evenTree n (fun k => x ((i,j),k)))) := rfl

/-- Height 2(n+1). At height two the simulation premise is empty. -/
theorem even_lower (tables : Tables VL)
    (n : ℕ) (sim : Simulations (laws VL) (laws VL) n)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree (Level Pair Pair n))
    (out : ∀ r, (d r).Leaf → Bool) {ε B : ℝ}
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) -
      bit (evenTree n y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2*ε) * 10.2438 ^ (n+1) ≤ B := by
  rw [pow_succ']
  exact iterated_lower VL (laws VL) VL_reflected tables (by norm_num : (0:ℝ) ≤ 10.2438)
    (first_block VL VL_reflected tables) VL_support VL_support n sim ρ d out accuracy budget

theorem growth (n : ℕ) (hn : 0 < n) :
    (16/5 : ℝ) ^ (2*n) < 10.2438 ^ n := by
  rw [pow_mul]
  exact pow_lt_pow_left (by norm_num) (by norm_num) hn.ne'

end Four

#print axioms tv_eq
#print axioms cost_eq
#print axioms outer_iff
#print axioms outer
#print axioms certificate_at_prior
#print axioms tables_iff
#print axioms step
#print axioms iterate_price
#print axioms iterated
#print axioms first_block
#print axioms iterated_lower
#print axioms from_bit
#print axioms support_counterexample
#print axioms Product.block_laws
#print axioms Four.majority
#print axioms Four.VL_total
#print axioms Four.VL_support
#print axioms Four.VL_reflected
#print axioms Four.VL_outer
#print axioms Four.even_lower
#print axioms Four.growth

end PRAttach
