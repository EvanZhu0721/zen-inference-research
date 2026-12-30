import Bellman
import Composition
import Online
import Physical
import Attach
import Interleaved
import Mathlib.Data.Real.Sqrt

/-!
# Recursive 4-MAJ from the six reduced integer witnesses

The only external proof obligations are the two-level Bellman inequalities
in `SixReduced`. The coordinate change acts on the integer certificate itself.
In particular it preserves the distinguished head in both coordinates.
-/

noncomputable section
open Finset PrSim PRAttach PRAttach.Four
open PRBell.Table (interpolation)
namespace PriceFull

/-! ## Transfer of arbitrary integer certificates between coordinate types -/

namespace Transfer
open PRBell

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {P : Laws I} {Q : Laws K} {e : I ≃ K}

/-- The word at the original addresses of a relabelled input. -/
def pull (e : I ≃ K) {α : Type} (x : K → α) : I → α := x ∘ e

theorem words_pull (e : I ≃ K) (c : Cube K) (x : Word K) :
    pull e x ∈ words (pull e c) ↔ x ∈ words c := by
  simp only [words, mem_filter, mem_univ, true_and, pull, Function.comp_apply]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact h i
  · exact fun h i => h (e i)

theorem mass_pull {m : Word I → ℕ} {n : Word K → ℕ}
    (h : ∀ x, m (pull e x) = n x) (c : Cube K) :
    mass m (words (pull e c)) = mass n (words c) := by
  symm
  exact sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
    (fun x => (words_pull e c x).symm) (fun x _ => (h x).symm)

theorem update_pull (e : I ≃ K) {α : Type} (x : K → α) (j : K) (v : α) :
    pull e (Function.update x j v) = Function.update (pull e x) (e.symm j) v := by
  simp [pull, Function.update_comp_equiv]

structure Same (P : Laws I) (Q : Laws K) (e : I ≃ K) : Prop where
  zero : ∀ x, P.m₀ (pull e x) = Q.m₀ x
  one : ∀ x, P.m₁ (pull e x) = Q.m₁ x

theorem Same.total (h : Same P Q e) : P.Z = Q.Z := by
  simpa only [show pull e (root K) = root I from rfl, words_root, P.total₀, Q.total₀]
    using mass_pull h.zero (root K)

theorem Same.toll_eq (h : Same P Q e) (w : ℕ → ℕ → ℕ) (N R t : ℕ)
    (c : Cube K) (j : K) :
    toll (edgeUnits P w N R t) (words (pull e c)) (e.symm j) =
      toll (edgeUnits Q w N R t) (words c) j := by
  symm
  apply Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl Bool))
  intro x
  change _ = if both (words (pull e c)) (e.symm j) (pull e x)
    then edgeUnits P w N R t (e.symm j) (pull e x) else 0
  have he : pull e x (e.symm j) = x j := by simp [pull]
  have hm : mate (e.symm j) (pull e x) = pull e (mate j x) :=
    (update_pull e x j true).symm
  simp only [both, hm, he, words_pull, edgeUnits, counts, h.zero, h.one]

theorem Same.certificate (h : Same P Q e) {w N R t d B}
    (cert : Certificate P (edgeUnits P w N R t) d B) :
    Certificate Q (edgeUnits Q w N R t) d (fun c => B (pull e c)) := by
  constructor
  · intro c
    simpa only [common, mass_pull h.zero, mass_pull h.one] using cert.stop_le (pull e c)
  · intro c j hj
    have hj' : pull e c (e.symm j) = none := by simp [pull, hj]
    simpa only [h.toll_eq, child, ← update_pull] using cert.ask_le _ _ hj'
  · rw [← h.total]
    exact cert.initial

theorem Same.tables (h : Same P Q e) (cert : Tables P) : Tables Q := by
  intro t u hu
  obtain ⟨B, hb⟩ := cert t u hu
  exact ⟨_, h.certificate hb⟩

end Transfer

/-! ## Explicit physical address map and equality of the two laws -/

/-- A, B, C, D in order. -/
def slot : PRLaw.Slot ≃ Fin 4 where
  toFun
    | none => 0
    | some none => 1
    | some (some false) => 2
    | some (some true) => 3
  invFun i := if i = 0 then none else if i = 1 then some none else
    if i = 2 then some (some false) else some (some true)
  left_inv i := by rcases i with _ | (_ | (_ | _)) <;> rfl
  right_inv i := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl

def address : PRLaw.BitPos ≃ Pair := slot.prodCongr slot

theorem gate_eq (x : Row) : PRLaw.gate (Transfer.pull slot x) = maj x := by
  simp only [PRLaw.gate, Fintype.sum_option, Fintype.sum_bool]
  change decide (3 ≤ 2 * (x 0).toNat + ((x 1).toNat + ((x 3).toNat + (x 2).toNat))) = _
  unfold maj
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

theorem outputs_eq (x : Bits Pair) :
    PRLaw.outputs (Transfer.pull address x) =
      Transfer.pull slot (Product.outputs maj x) :=
  funext fun i => gate_eq (fun j => x (slot i,j))

theorem root_eq (x : Bits Pair) :
    PRLaw.rootGate (Transfer.pull address x) = evenTree 0 x := by
  rw [PRLaw.rootGate, outputs_eq, gate_eq]
  rfl

/-- This count does not use the gate output as a proxy for the head. -/
theorem matches_eq (x : Row) :
    PRLaw.matchesHead (Transfer.pull slot x) =
      (x 0 == x 1).toNat + (x 0 == x 2).toNat + (x 0 == x 3).toNat := by
  simp only [PRLaw.matchesHead, Fintype.sum_option, Fintype.sum_bool]
  change (if x 1 = x 0 then 1 else 0) +
    ((if x 3 = x 0 then 1 else 0) + (if x 2 = x 0 then 1 else 0)) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

def weights (W : Weights) : PRLaw.Weights
  | 0 => W.w₀
  | 1 => W.w₁
  | 2 => W.w₂
  | _ => 0

theorem row_eq (W : Weights) (b : Bool) (x : Row) :
    PRLaw.row (weights W) b (Transfer.pull slot x) = Product.count (one W) b x := by
  have h (j : ℕ) : weights W j =
      if j = 0 then W.w₀ else if j = 1 then W.w₁ else if j = 2 then W.w₂ else 0 := by
    rcases j with _ | (_ | (_ | j)) <;> rfl
  rw [PRLaw.row, gate_eq, matches_eq, h]
  cases b <;> rfl

theorem weight_eq (U D : Weights) (b : Bool) (x : Bits Pair) :
    PRLaw.weight (weights U) (weights D) b (Transfer.pull address x) =
      Product.rows (one U) (one D) maj b x := by
  rw [PRLaw.weight, Product.rows, outputs_eq, row_eq]
  congr 1
  apply Fintype.prod_equiv slot
  intro i
  let z : Row := fun j => x (slot i, j)
  change weights D (PRLaw.matchesHead (Transfer.pull slot z)) =
    Product.count (one D) (maj z) z
  rw [← row_eq, PRLaw.row, gate_eq, if_pos rfl]

theorem sameVL : Transfer.Same PRLaw.laws VL address := by
  have v : weights V = PRLaw.V := by
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  have l : weights L = PRLaw.L := by
    funext j
    rcases j with _ | (_ | (_ | j)) <;> rfl
  have h := weight_eq V L
  rw [v,l] at h
  exact ⟨h false, h true⟩

/-- No numerical condition on the order used for canonical representatives. -/
def SixReduced (rank : PRLaw.RowKey → ℕ) : Prop :=
  ∀ t u, (t,u) ∈ PRBell.Table.knots →
    ∃ B, PRLaw.Reduced rank PRBell.Table.price 40 10000 t (40 * 102438 * (60 * u)) B

variable {rank : PRLaw.RowKey → ℕ}

theorem tablesVL (h : SixReduced rank) : Tables VL := by
  apply sameVL.tables
  intro t u hu
  obtain ⟨B, hb⟩ := h t u hu
  exact ⟨_, hb.lift⟩

theorem outerVL (h : SixReduced rank) :
    OuterBound (laws VL) interpolation 10.2438 :=
  outer VL VL_reflected (tablesVL h)

theorem simulations {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (ν : Bool → Law (Bits I)) (μ : Bool → Law (Bits K)) (n : ℕ) :
    Simulations ν μ n :=
  fun j _ => Multi.exists_simulator (tower ν μ j)

theorem even (h : SixReduced rank) (n : ℕ)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree (Level Pair Pair n))
    (out : ∀ r, (d r).Leaf → Bool) {ε B : ℝ}
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) -
      bit (evenTree n y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2 * ε) * 10.2438 ^ (n + 1) ≤ B :=
  even_lower (tablesVL h) n (simulations _ _ n) ρ d out accuracy budget

/-! ## Ordinary query cost for a bottom gate

A free query costs the whole mixed mass of its cube. The two endpoints
of each oriented edge are counted once in this expression. -/

namespace Bottom
open PRBell

variable {I : Type} [Fintype I] [DecidableEq I]

def ordinary (P : Laws I) (a b : ℕ) (i : I) (x : Word I) : ℕ :=
  (a * P.m₀ x + b * P.m₁ x) + (a * P.m₀ (mate i x) + b * P.m₁ (mate i x))

theorem ordinary_toll (P : Laws I) (a b : ℕ) {c : Cube I} {i : I} (hi : c i = none) :
    toll (ordinary P a b) (words c) i =
      a * mass P.m₀ (words c) + b * mass P.m₁ (words c) := by
  rw [toll_free _ hi, mass, mass, mul_sum, mul_sum, ← sum_add_distrib]
  let f := fun x => a * P.m₀ x + b * P.m₁ x
  change (∑ x ∈ words c, if x i = false then f x + f (mate i x) else 0) =
    ∑ x ∈ words c, f x
  have split (g : Word I → ℕ) :
      ∑ x ∈ words c, g x = ∑ z : Others i Bool, ∑ v : Bool,
        if plug i z v ∈ words c then g (plug i z v) else 0 := by
    have hs : ∑ x ∈ words c, g x = ∑ x, if x ∈ words c then g x else 0 := by
      rw [← sum_filter]
      simp
    rw [hs,
      ← (Equiv.funSplitAt i Bool).symm.sum_comp, Fintype.sum_prod_type_right]
    rfl
  rw [split, split f]
  refine sum_congr rfl fun z _ => ?_
  have hz : plug i z true ∈ words c ↔ plug i z false ∈ words c := by
    rw [← mate_plug, free_pair hi]
  simp only [Fintype.sum_bool, hz, self_plug, Bool.true_eq_false, ↓reduceIte, mate_plug]
  split <;> simp [add_comm]

/-- Integer prices a,b multiply the two unnormalized side masses. -/
theorem ordinary_bound (P : Laws I) {a b d : ℕ} {B : Cube I → ℕ}
    (cert : Certificate P (ordinary P a b) d B)
    (ha : 0 < (a : ℝ) + b) (t : PrSim.Tree I) :
    (d : ℝ) * t.tau (laws P) ≤
      a * (laws P false).mean t.cost + b * (laws P true).mean t.cost := by
  let p : ℝ := b / ((a : ℝ) + b)
  have hp : Prior p := ⟨div_nonneg (Nat.cast_nonneg _) ha.le,
    (div_le_one ha).mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  have e := (certificate_at_prior P (q := ordinary P a b) (d := d)
    (F := fun _ => 1) (L := d / ((a : ℝ) + b)) hp ha
    (by rw [mul_one, mul_div_cancel₀ _ ha.ne']) (by
      intro i x _
      have hz : (P.Z : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
      simp only [ordinary, Nat.cast_add, Nat.cast_mul, J, mix, p]
      field_simp [ha.ne'])).mp ⟨_, cert⟩ t
  have h := e.trans (price_le_mean (fun _ _ => le_rfl) _ t)
  rw [Law.mean_mix _ hp, mul_one] at h
  dsimp only [p] at h
  field_simp [ha.ne'] at h
  rw [div_le_div_right ha] at h
  exact h

def O : Weights := ⟨42,21,5,by decide⟩
abbrev Cell := Option Bool
abbrev Face := Cube (Fin 4)
abbrev Masses := ℕ × ℕ

def face (a b c d : Cell) : Face := fun i =>
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem all_four {p : Fin 4 → Prop} :
    (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  refine ⟨fun h => ⟨h _, h _, h _, h _⟩, ?_⟩
  rintro ⟨h₀,h₁,h₂,h₃⟩ i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> assumption

def twice (f : Bool → ℕ) := f true + f false

def fits (u : Cell) (x : Bool) : Bool := u == none || u == some x

/-- Expand one row to sixteen terms, avoiding a decidability instance for
enumerating functions. This evaluator is used only after proving equality. -/
def small (s : Face) (v : Bool) : ℕ :=
  twice fun a => twice fun b => twice fun c => twice fun d =>
    if fits (s 0) a && fits (s 1) b && fits (s 2) c && fits (s 3) d
    then rowMass O v (rowEquiv (a,b,c,d)) else 0

theorem small_eq (s : Face) (v : Bool) :
    mass (rowMass O v) (words s) = small s v := by
  rw [mass, words, sum_filter, ← rowEquiv.sum_comp]
  simp only [Fintype.sum_prod_type]
  have eq (a b c d : Bool) :
      (∀ i, s i = none ∨ s i = some (rowEquiv (a,b,c,d) i)) ↔
        (fits (s 0) a && fits (s 1) b && fits (s 2) c && fits (s 3) d) = true := by
    simp only [all_four, fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, and_assoc]
    rfl
  simp only [eq, Fintype.sum_bool, small, twice]

def pair (s : Face) : Masses := (small s false, small s true)

theorem pair_eq (s : Face) :
    pair s = (mass (one O).m₀ (words s), mass (one O).m₁ (words s)) := by
  rw [pair, ← small_eq, ← small_eq]
  rfl

/-- Side weights and stop price in common integer units.
Use three vertices and their reflections. -/
abbrev Vertex := ℕ × ℕ × ℕ

def vertices : List Vertex :=
  [(50,0,157), (750,250,3207), (250,125,1206),
   (125,250,1206), (250,750,3207), (0,50,157)]

/-- A lower potential, indexed only by the two masses.
The default zero needs no information about excluded assignments. -/
def value (v : Vertex) (m : Masses) : ℕ :=
  let (a,b,d) := v
  match m with
  | (120,120) => 120*d
  | (78,42) => min (42*d) (146*a + 126*b)
  | (42,78) => min (42*d) (126*a + 146*b)
  | (73,47) => min (47*d) (min (151*a + 115*b) (146*a + 94*b + 5*d))
  | (47,73) => min (47*d) (min (115*a + 151*b) (94*a + 146*b + 5*d))
  | (47,42) => 68*a + 84*b
  | (42,47) => 84*a + 68*b
  | (47,21) => 47*a + 21*b + min (5*d) (5*a + 21*b)
  | (21,47) => 21*a + 47*b + min (5*d) (21*a + 5*b)
  | (26,26) => 26*(a+b)
  | (21,42) => 21*a + 42*b
  | (42,21) => 42*a + 21*b
  | (5,21) => min (5*d) (5*a + 21*b)
  | (21,5) => min (5*d) (21*a + 5*b)
  | _ => 0

def checkStop (m : Masses) : Bool :=
  vertices.all fun v => value v m ≤ v.2.2 * min m.1 m.2

def checkAsk (m l r : Masses) : Bool :=
  vertices.all fun v =>
    value v m ≤ v.1 * m.1 + v.2.1 * m.2 + value v l + value v r

def checkFace (s : Face) : Bool :=
  checkStop (pair s) && [0,1,2,3].all fun i =>
    s i != none || checkAsk (pair s) (pair (child s i false)) (pair (child s i true))

set_option maxHeartbeats 500000 in
theorem checked : ∀ a b c d : Cell, checkFace (face a b c d) = true := by
  decide

theorem check_face (s : Face) : checkFace s = true := by
  have e : face (s 0) (s 1) (s 2) (s 3) = s := by
    funext i
    revert i
    rw [all_four]
    exact ⟨rfl,rfl,rfl,rfl⟩
  exact e ▸ checked (s 0) (s 1) (s 2) (s 3)

theorem certificate {a b d : ℕ} (hv : (a,b,d) ∈ vertices) :
    Certificate (one O) (ordinary (one O) a b) d (fun s => value (a,b,d) (pair s)) := by
  constructor
  · intro s
    have hc := check_face s
    rw [checkFace, Bool.and_eq_true] at hc
    have h := hc.1
    have hs := List.all_eq_true.mp h _ hv
    simpa only [decide_eq_true_eq, pair_eq, common] using hs
  · intro s i hi
    have hc := check_face s
    rw [checkFace, Bool.and_eq_true] at hc
    have h := hc.2
    have hm : i ∈ ([0,1,2,3] : List (Fin 4)) := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      simpa using this
    have ha := List.all_eq_true.mp h i hm
    simp only [hi, bne_self_eq_false, Bool.false_or] at ha
    have hs := List.all_eq_true.mp ha _ hv
    rw [ordinary_toll _ _ _ hi]
    simpa only [decide_eq_true_eq, pair_eq] using hs
  · rw [pair_eq, words_root, (one O).total₀, (one O).total₁]
    change d * 120 ≤ 120 * d
    exact le_of_eq (Nat.mul_comm _ _)

/-- For 0 ≤ p ≤ 1/2, the first two chords dominate lines three and
four of the envelope on the respective intervals. The final chord is flat.
The endpoint costs x,y can be arbitrary reals. -/
theorem half {x y τ p : ℝ} (hτ : 0 ≤ τ) (hp : 0 ≤ p) (hu : p ≤ 1/2)
    (h₀ : 157 * τ ≤ 50 * x)
    (h₁ : 3207 * τ ≤ 750 * x + 250 * y)
    (h₂ : 1206 * τ ≤ 250 * x + 125 * y)
    (h₃ : 1206 * τ ≤ 125 * x + 250 * y) :
    3.216 * interpolation p * τ ≤ (1-p)*x + p*y := by
  rw [show (3.216 : ℝ) = 402/125 by norm_num]
  have lines := congrFun PRBell.Table.profile_eq_interpolation p
  rw [PRBell.Table.profile, min_eq_right (by linarith : p ≤ 1-p)] at lines
  rcases le_total p (1/4) with h | h
  · have e : 402/125 * interpolation p ≤ 157/50 + 67/250*p := by
      rw [← lines]
      have lt : PRBell.Table.envelope 1 (40*p) ≤ 5856480 + 12480 * (40*p) := by
        simp [PRBell.Table.envelope, min_le_iff]
      linarith only [lt, hp]
    apply le_trans (mul_le_mul_of_nonneg_right e hτ)
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1-4*p by linarith),
      mul_le_mul_of_nonneg_left h₁ hp]
  rcases le_total p (1/3) with h' | h'
  · have e : 402/125 * interpolation p ≤ 159/50 + 27/250*p := by
      rw [← lines]
      have lt : PRBell.Table.envelope 1 (40*p) ≤ 5943330 + 3795 * (40*p) := by
        simp [PRBell.Table.envelope, min_le_iff]
      linarith only [lt, h]
    apply le_trans (mul_le_mul_of_nonneg_right e hτ)
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1-3*p by linarith),
      mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4*p-1 by linarith)]
  · have e : 402/125 * interpolation p ≤ 402/125 := by linarith only [at_most_one p]
    apply le_trans (mul_le_mul_of_nonneg_right e hτ)
    linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2-3*p by linarith),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*p-1 by linarith)]

theorem priced : Priced (laws (one O)) interpolation 3.216 := by
  intro t p hp
  have chk (a b d : ℕ) (hv : (a,b,d) ∈ vertices) (hab : 0 < (a : ℝ) + b) :=
    ordinary_bound _ (certificate hv) hab t
  have h₀ := chk 50 0 157 (by decide) (by norm_num)
  have h₁ := chk 750 250 3207 (by decide) (by norm_num)
  have h₂ := chk 250 125 1206 (by decide) (by norm_num)
  have h₃ := chk 125 250 1206 (by decide) (by norm_num)
  have h₄ := chk 250 750 3207 (by decide) (by norm_num)
  have h₅ := chk 0 50 157 (by decide) (by norm_num)
  norm_num at h₀ h₁ h₂ h₃ h₄ h₅
  have hτ : 0 ≤ t.tau (laws (one O)) :=
    div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  rw [Law.mean_mix]
  rcases le_total p (1/2) with h | h
  · exact half hτ hp.1 h h₀ h₁ h₂ h₃
  · have ref := half (y := (laws (one O) false).mean t.cost)
      hτ (sub_nonneg.mpr hp.2) (by linarith : 1-p ≤ 1/2)
      h₅ (by rwa [add_comm]) (by rwa [add_comm]) (by rwa [add_comm])
    rw [← PRBell.Table.profile_eq_interpolation, PRBell.Table.profile_flip,
      PRBell.Table.profile_eq_interpolation, sub_sub_cancel, add_comm] at ref
    exact ref

end Bottom

/-- A one-level base gives the full odd-height constant. -/
def oddTree := target (gate maj maj) maj

theorem odd (h : SixReduced rank) (n : ℕ)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree (Level Pair (Fin 4) n))
    (out : ∀ r, (d r).Leaf → Bool) {ε B : ℝ}
    (accuracy : ∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) -
      bit (oddTree n y)| ≤ ε)
    (budget : ∀ y, ρ.mean (fun r => (d r).cost y) ≤ B) :
    (1 - 2 * ε) * (3.216 * 10.2438 ^ n) ≤ B :=
  iterated_lower VL (laws (one Bottom.O)) VL_reflected (tablesVL h)
    (by norm_num : (0:ℝ) ≤ 3.216) Bottom.priced VL_support (one_support Bottom.O)
    n (simulations _ _ n) ρ d out accuracy budget

/-! ## The ungrouped function and its query complexity

An address consists of h successive choices of one of four children.
The extra Unit at the end is a singleton, including at height zero. -/

abbrev Index := Level (Fin 4) Unit
def g := target maj Sign.readBit

theorem g_zero (x : Bits (Index 0)) : g 0 x = x () := rfl

theorem g_succ (h : ℕ) (x : Bits (Index (h+1))) :
    g (h+1) x = maj (fun i => g h (fun j => x (i,j))) := rfl

theorem size (h : ℕ) : Fintype.card (Index h) = 4^h := by
  induction h with
  | zero => exact Fintype.card_unit
  | succ h ih =>
    change Fintype.card (Fin 4 × Index h) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

section Readdress

variable {I K : Type}

/-- Regrouping leaves the order of the two successive choices unchanged. -/
def group (b : ℕ) (e : K ≃ Index b) : (n : ℕ) → Level Pair K n ≃ Index (b+2*n)
  | 0 => e
  | n+1 => (Equiv.prodAssoc (Fin 4) (Fin 4) (Level Pair K n)).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (group b e n)))

theorem group_target (b : ℕ) (e : K ≃ Index b) {f : Bits K → Bool}
    (he : ∀ x, f (Transfer.pull e x) = g b x)
    (n : ℕ) (x : Bits (Index (b+2*n))) :
    target (gate maj maj) f n (Transfer.pull (group b e n) x) = g (b+2*n) x := by
  induction n with
  | zero => exact he x
  | succ n ih =>
    exact congrArg maj (funext fun i => congrArg maj (funext fun j =>
      ih (fun k => x (i,j,k))))

def readdress (e : K ≃ I) : PrSim.Tree I → PrSim.Tree K
  | .stop => .stop
  | .ask i k => .ask (e.symm i) (fun a => readdress e (k a))

theorem readdress_output (e : K ≃ I) (t : PrSim.Tree I) (out : t.Leaf → Bool) :
    ∃ v : (readdress e t).Leaf → Bool, ∀ x : Bits I,
      v ((readdress e t).run (Transfer.pull e x)) = out (t.run x) := by
  induction t with
  | stop => exact ⟨out, fun _ => rfl⟩
  | ask i k ih =>
    choose v hv using fun a => ih a (fun l => out ⟨a,l⟩)
    rw [readdress]
    refine ⟨fun l => v l.1 l.2, ?_⟩
    intro x
    have hi : Transfer.pull e x (e.symm i) = x i := by simp [Transfer.pull]
    simp only [PrSim.Tree.run, hv]
    rw [hi]

variable [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]

theorem readdress_cost (e : K ≃ I) (t : PrSim.Tree I) (x : Bits I) :
    (readdress e t).cost (Transfer.pull e x) = t.cost x := by
  symm
  apply Fintype.sum_equiv e.symm
  intro i
  induction t with
  | stop => rfl
  | ask j k ih =>
    have hj : Transfer.pull e x (e.symm j) = x j := by simp [Transfer.pull]
    simp only [readdress, PrSim.Tree.hit, hj, e.symm.injective.eq_iff, ih]

/-- B is a uniform upper bound on the expectation, not a depth limit.
Both quantifiers range over all inputs, including those of zero mass. -/
def Feasible (f : Bits I → Bool) (ε B : ℝ) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (ρ : Law R) (d : R → PrSim.Tree I)
    (out : ∀ r, (d r).Leaf → Bool),
    (∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) - bit (f y)| ≤ ε) ∧
    (∀ y, ρ.mean (fun r => (d r).cost y) ≤ B)

theorem Feasible.pull {f : Bits I → Bool} {k : Bits K → Bool} {ε B : ℝ}
    (h : Feasible f ε B) (e : K ≃ I) (he : ∀ x, k (Transfer.pull e x) = f x) :
    Feasible k ε B := by
  obtain ⟨R,hr,ρ,d,out,acc,bud⟩ := h
  choose v hv using fun r => readdress_output e (d r) (out r)
  have inv (y : Bits K) : Transfer.pull e (Transfer.pull e.symm y) = y := by
    funext j
    simp [Transfer.pull]
  refine ⟨R,hr,ρ,fun r => readdress e (d r),v,?_,?_⟩
  · intro y
    rw [← inv y]
    simp only [hv, he]
    exact acc _
  · intro y
    rw [← inv y]
    simp only [readdress_cost]
    exact bud _

end Readdress

def singleton : Fin 4 ≃ Index 1 where
  toFun i := (i,())
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem even_height (cert : SixReduced rank) (n : ℕ) {ε B : ℝ}
    (h : Feasible (g (2*n)) ε B) : (1-2*ε) * 10.2438^n ≤ B := by
  rw [← zero_add (2*n)] at h
  have f := h.pull (group 0 (Equiv.refl Unit) n)
    (group_target 0 (Equiv.refl Unit) (f := Sign.readBit) (fun _ => rfl) n)
  obtain ⟨R,hr,ρ,d,out,acc,bud⟩ := f
  exact from_bit VL VL_reflected (tablesVL cert) VL_support n
    (simulations _ _ n) ρ d out acc bud

theorem odd_height (cert : SixReduced rank) (n : ℕ) {ε B : ℝ}
    (h : Feasible (g (1+2*n)) ε B) : (1-2*ε) * (3.216 * 10.2438^n) ≤ B := by
  have f := h.pull (group 1 singleton n)
    (group_target 1 singleton (f := maj) (fun _ => rfl) n)
  obtain ⟨R,hr,ρ,d,out,acc,bud⟩ := f
  exact odd cert n ρ d out acc bud

theorem rate : (16/5 : ℝ) < Real.sqrt 10.2438 ∧ Real.sqrt 10.2438 < 3.216 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 16/5)).mpr
    norm_num
  · apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num

theorem lower (cert : SixReduced rank) (h : ℕ) {ε B : ℝ} (hε : ε ≤ 1/2)
    (ok : Feasible (g h) ε B) : (1-2*ε) * Real.sqrt 10.2438 ^ h ≤ B := by
  have sq : Real.sqrt 10.2438 ^ 2 = 10.2438 := Real.sq_sqrt (by norm_num)
  obtain ⟨b,n,hb,rfl⟩ : ∃ b n : ℕ, (b = 0 ∨ b = 1) ∧ h = b + 2*n :=
    ⟨h%2,h/2,by omega,by omega⟩
  rcases hb with rfl | rfl
  · rw [zero_add, pow_mul, sq]
    rw [zero_add] at ok
    exact even_height cert _ ok
  · rw [pow_add, pow_one, pow_mul, sq]
    refine le_trans ?_ (odd_height cert _ ok)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right rate.2.le (pow_nonneg (by norm_num) _)) (by linarith)

/-! ## Worst-input expectation and the infimum over algorithms -/

section Complexity
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Every query, including repeated ones on the same path. -/
def queries : PrSim.Tree I → Bits I → ℝ
  | .stop, _ => 0
  | .ask i k, y => 1 + queries (k (y i)) y

theorem distinct_le_queries (d : PrSim.Tree I) (y : Bits I) :
    d.cost y ≤ queries d y := by
  induction d with
  | stop => simp [PrSim.Tree.cost, PrSim.Tree.hit, queries]
  | ask j k ih =>
    rw [queries]
    refine le_trans ?_ (add_le_add_left (ih (y j)) 1)
    calc
      _ ≤ ∑ i, ((if j = i then 1 else 0) + (k (y j)).hit i y) := by
        apply sum_le_sum
        intro i _
        rw [PrSim.Tree.hit]
        split
        · exact le_add_of_nonneg_right ((k (y j)).hit_nonneg i y)
        · simp
      _ = _ := by simp [sum_add_distrib, PrSim.Tree.cost]

/-- Exactly the set of worst-input expected costs of finite randomized
algorithms with pointwise error at most ε. A maximum must be attained. -/
def costs (N : PrSim.Tree I → Bits I → ℝ) (f : Bits I → Bool) (ε : ℝ) : Set ℝ :=
  {B | ∃ (R : Type) (_ : Fintype R) (ρ : Law R) (d : R → PrSim.Tree I)
    (out : ∀ r, (d r).Leaf → Bool),
    (∀ y, |ρ.mean (fun r => bit (out r ((d r).run y))) - bit (f y)| ≤ ε) ∧
    IsGreatest (Set.range (fun y => ρ.mean (fun r => N (d r) y))) B}

def scan : List I → PrSim.Tree I
  | [] => .stop
  | i :: is => .ask i (fun _ => scan is)

theorem scan_agree (l : List I) {x y : Bits I} (h : (scan l).run x = (scan l).run y) :
    ∀ i ∈ l, x i = y i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [scan, PrSim.Tree.run, PrSim.Tree.run] at h
    have hx : x j = y j := congrArg Sigma.fst h
    have hl : (scan l).run x = (scan l).run y :=
      congrArg (fun a : (_ : Bool) × (scan l).Leaf => a.2) h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hx
    · exact ih hl i hi

/-- Scanning all addresses ensures that the infimum is taken over a
nonempty set, even for ε = 0 and a completely arbitrary Boolean function. -/
theorem costs_nonempty (N : PrSim.Tree I → Bits I → ℝ) (f : Bits I → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) : (costs N f ε).Nonempty := by
  let d := scan (univ : Finset I).toList
  have inj : Function.Injective d.run := by
    intro x y e
    exact funext (fun i => scan_agree _ e i (by simp))
  obtain ⟨x,_,hx⟩ := exists_max_image univ (N d) univ_nonempty
  refine ⟨N d x, Unit, inferInstance, Sign.point (), fun _ => d,
    fun _ l => f (Function.invFun d.run l), ?_, ?_⟩
  · intro y
    simpa only [Sign.at_point, Function.leftInverse_invFun inj y, sub_self,
      abs_zero] using hε
  · simp only [Sign.at_point]
    refine ⟨⟨x,rfl⟩, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact hx y (mem_univ y)

theorem cost_feasible {N : PrSim.Tree I → Bits I → ℝ} {f : Bits I → Bool} {ε B : ℝ}
    (hN : ∀ d y, PrSim.Tree.cost d y ≤ N d y) (h : B ∈ costs N f ε) :
    Feasible f ε B := by
  obtain ⟨R,hr,ρ,d,out,acc,bud⟩ := h
  exact ⟨R,hr,ρ,d,out,acc,fun y =>
    (ρ.mono (fun r => hN (d r) y)).trans (bud.2 ⟨y,rfl⟩)⟩

def Rexp (f : Bits I → Bool) (ε : ℝ) : ℝ := sInf (costs queries f ε)

end Complexity

theorem lower_inf (cert : SixReduced rank) (h : ℕ) {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε ≤ 1/2)
    {N : PrSim.Tree (Index h) → Bits (Index h) → ℝ}
    (hN : ∀ d y, PrSim.Tree.cost d y ≤ N d y) :
    (1-2*ε) * Real.sqrt 10.2438 ^ h ≤ sInf (costs N (g h) ε) := by
  apply le_csInf (costs_nonempty _ _ h₀)
  exact fun _ hB => lower cert h hε (cost_feasible hN hB)

/-- Theorem 3 for the ungrouped recursion, counting every query. -/
theorem theorem3 (cert : SixReduced rank) (h : ℕ) {ε : ℝ} (h₀ : 0 ≤ ε) (hε : ε ≤ 1/2) :
    (1-2*ε) * Real.sqrt 10.2438 ^ h ≤ Rexp (g h) ε :=
  lower_inf cert h h₀ hε distinct_le_queries

/-! ## Average error under the fair mixture -/

def mixture {I : Type} [Fintype I] [DecidableEq I] (μ : Bool → Law (Bits I)) : Law (Bits I) :=
  Law.mix μ (1/2) (by constructor <;> norm_num)

/-- No pointwise hypothesis on the algorithm is needed here. -/
theorem fair_average {I : Type} [Fintype I] [DecidableEq I]
    {μ : Bool → Law (Bits I)} {f : Bits I → Bool} {C : ℝ}
    (hC : 0 ≤ C) (priced : Priced μ interpolation C) (support : Supported μ f)
    {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree I)
    (out : ∀ r, (d r).Leaf → Bool) :
    (1 - 2 * (mixture μ).mean (fun y =>
      |ρ.mean (fun r => bit (out r ((d r).run y))) - bit (f y)|)) * C ≤
      (mixture μ).mean (fun y => ρ.mean (fun r => (d r).cost y)) := by
  let a := fun r y => bit (out r ((d r).run y))
  let u := fun y => ρ.mean (fun r => a r y)
  let err := fun y => |u y - bit (f y)|
  have low : (μ false).mean u ≤ (μ false).mean err := by
    refine (μ false).mono_on fun y hy => ?_
    simp only [err, support _ _ hy, show bit false = 0 from rfl, sub_zero]
    exact le_abs_self _
  have high : 1 - (μ true).mean u ≤ (μ true).mean err := by
    rw [show 1 - (μ true).mean u = (-1)*(μ true).mean u + 1 by ring, ← Law.mean_affine]
    refine (μ true).mono_on fun y hy => ?_
    simp only [err, support _ _ hy, show bit true = 1 from rfl]
    linarith only [neg_le_abs (u y - 1)]
  have gap : (μ true).mean u - (μ false).mean u ≤ ρ.mean (fun r => (d r).tau μ) := by
    have hs (v w : R → ℝ) :
        ρ.mean v - ρ.mean w = ρ.mean (fun r => v r - w r) := by
      simp only [Law.mean, mul_sub, sum_sub_distrib]
    dsimp only [u]
    rw [Law.exchange, Law.exchange (μ false), hs]
    exact ρ.mono (fun r => output_gap μ (d r) (out r))
  have lower : 1 - 2*(mixture μ).mean err ≤ ρ.mean (fun r => (d r).tau μ) := by
    rw [mixture, Law.mean_mix]
    linarith only [low, high, gap]
  rw [mul_comm, Law.exchange (mixture μ) ρ]
  refine le_trans (mul_le_mul_of_nonneg_left lower hC) ?_
  rw [← Law.mean_mul]
  exact ρ.mono (fun r => by
    simpa only [fair, mul_one, mixture] using
      priced (d r) (1/2) (by constructor <;> norm_num))

/-- One statement for either bottom, or for any other supported priced base. -/
theorem tower_average (cert : SixReduced rank) {K : Type} [Fintype K] [DecidableEq K]
    {μ : Bool → Law (Bits K)} {f : Bits K → Bool} {C : ℝ}
    (hC : 0 ≤ C) (base : Priced μ interpolation C) (support : Supported μ f)
    (n : ℕ) {R : Type} [Fintype R] (ρ : Law R) (d : R → PrSim.Tree (Level Pair K n))
    (out : ∀ r, (d r).Leaf → Bool) :
    let π := mixture (tower (laws VL) μ n)
    let G := target (gate maj maj) f n
    (1 - 2 * π.mean (fun y => |ρ.mean (fun r => bit (out r ((d r).run y))) -
      bit (G y)|)) * (C * 10.2438^n) ≤ π.mean (fun y => ρ.mean (fun r => (d r).cost y)) :=
  fair_average (mul_nonneg hC (pow_nonneg (by norm_num) n))
    (iterated VL μ VL_reflected (tablesVL cert) hC base n (simulations _ _ n))
    (target_support _ _ VL_support support n) ρ d out

#print axioms root_eq
#print axioms sameVL
#print axioms tablesVL
#print axioms outerVL
#print axioms simulations
#print axioms Bottom.certificate
#print axioms Bottom.priced
#print axioms even
#print axioms odd
#print axioms size
#print axioms rate
#print axioms lower
#print axioms theorem3
#print axioms tower_average

end PriceFull
end
