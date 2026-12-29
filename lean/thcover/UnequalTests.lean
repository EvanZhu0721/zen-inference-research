import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The three-word example in Chapter 7

Columns and point probabilities are rational. We allow arbitrary real mixtures
with convergent costs. No cutoff on the support is needed.
-/

namespace UnequalTests

def m (k : ℕ) : ℚ := (3 ^ k - 1) / (3 ^ k + 1)
def c (k : ℕ) : ℚ := 2 * k * m k

theorem m_nonneg (k : ℕ) : 0 ≤ m k := by
  have h := one_le_pow_of_one_le (by norm_num : (1 : ℚ) ≤ 3) k
  exact div_nonneg (sub_nonneg.mpr h) (by linarith)

theorem m_mono : Monotone m := by
  intro i j hij
  have hp := pow_le_pow_right (by norm_num : (1 : ℚ) ≤ 3) hij
  have h := one_le_pow_of_one_le (by norm_num : (1 : ℚ) ≤ 3) i
  unfold m
  rw [div_le_div_iff (by linarith) (by linarith)]
  linarith

theorem c_nonneg (k : ℕ) : 0 ≤ c k :=
  mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) (m_nonneg k)

theorem c_mono : Monotone c := by
  intro i j hij
  apply mul_le_mul _ (m_mono hij) (m_nonneg i)
  · exact mul_nonneg (by norm_num) (Nat.cast_nonneg j)
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by norm_num)

theorem large_cost {i : ℕ} (hi : 6 ≤ i) : 10 < c i :=
  lt_of_lt_of_le (by norm_num [c, m] : 10 < c 6) (c_mono hi)

/-- Four times unanimity at the sign pattern opposing the largest magnitude. -/
def opposed (u v w : ℚ) := 1 - u*v - u*w + v*w

def score (i j l : ℕ) : ℚ :=
  3 * (c i + c j + c l) + 32 * opposed (m i) (m j) (m l)


set_option maxHeartbeats 1600000 in
theorem bounded_comparison (i j l : ℕ) (hi : i ≤ 5) (hj : j ≤ i) (hl : l ≤ j) :
    30 ≤ score i j l ∧ (score i j l = 30 ↔
      (i = 1 ∧ j = 1 ∧ l = 0) ∨ (i = 2 ∧ j = 1 ∧ l = 1)) := by
  interval_cases i <;> interval_cases j <;> interval_cases l <;>
    norm_num [score, c, opposed, m]

abbrev Word := Bool × Bool × Bool

def sign (s : Bool) : ℚ := if s then 1 else -1

/-- Product distribution on the three corrected signs. -/
def law (u v w : ℚ) (x : Word) : ℚ :=
  (1 + u * sign x.1) * (1 + v * sign x.2.1) * (1 + w * sign x.2.2) / 8

def plus : Word := (true, true, true)
def minus : Word := (false, false, false)

theorem law_sum (u v w : ℚ) : ∑ x : Word, law u v w x = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, sign, Bool.false_eq_true,
    if_false, if_true]
  ring

def four (u v w : ℚ) := 4 * (law u v w plus + law u v w minus)

theorem four_eq (u v w : ℚ) : four u v w = 1 + u*v + u*w + v*w := by
  simp [four, law, plus, minus, sign]
  ring

theorem opposed_attains (u v w : ℚ) : four (-u) v w = opposed u v w := by
  rw [four_eq, opposed]
  ring

/-- The three gaps above the opposed pattern, divided by two, are
u(v+w), w(u-v) and v(u-w). This also covers zero and tied magnitudes. -/
theorem opposed_min {u v w : ℚ} (hu : v ≤ u) (hv : w ≤ v) (hw : 0 ≤ w)
    (a b d : Bool) :
    opposed u v w ≤ four (sign a * u) (sign b * v) (sign d * w) := by
  have hv' := hw.trans hv
  have h₁ := mul_nonneg (hv'.trans hu) (add_nonneg hv' hw)
  have h₂ := mul_nonneg hw (sub_nonneg.mpr hu)
  have h₃ := mul_nonneg hv' (sub_nonneg.mpr (hv.trans hu))
  rw [four_eq, opposed]
  cases a <;> cases b <;> cases d <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;>
    linarith only [h₁, h₂, h₃]

structure Test where
  k : ℕ
  pos : Bool

def Test.mean (a : Test) := sign a.pos * m a.k

abbrev Column := Test × Test × Test

def C (t : Column) := c t.1.k + c t.2.1.k + c t.2.2.k
def K (t : Column) : Word → ℚ := law t.1.mean t.2.1.mean t.2.2.mean
def U (t : Column) := K t plus + K t minus

theorem K_sum (t : Column) : ∑ x : Word, K t x = 1 := law_sum _ _ _

theorem m_le_one (k : ℕ) : m k ≤ 1 := by
  have h := one_le_pow_of_one_le (by norm_num : (1 : ℚ) ≤ 3) k
  rw [m, div_le_iff (by linarith)]
  linarith

private theorem factor_nonneg (a : Test) (x : Bool) : 0 ≤ 1 + a.mean * sign x := by
  obtain ⟨k,s⟩ := a
  cases s <;> cases x <;> simp [Test.mean, sign] <;> linarith [m_nonneg k, m_le_one k]

theorem K_nonneg (t : Column) (x : Word) : 0 ≤ K t x :=
  div_nonneg (mul_nonneg (mul_nonneg (factor_nonneg _ _) (factor_nonneg _ _))
    (factor_nonneg _ _)) (by norm_num)

theorem large_exclusion (a b d : Test) (h : 6 ≤ a.k) :
    10 < C (a,b,d) + (128/3) * U (a,b,d) := by
  have hu : 0 ≤ U (a,b,d) := add_nonneg (K_nonneg _ _) (K_nonneg _ _)
  change 10 < c a.k + c b.k + c d.k + (128/3) * U (a,b,d)
  linarith [large_cost h, c_nonneg b.k, c_nonneg d.k]

/-- All three placements of the opposed 2,1,1 pattern and their global flips. -/
def heavy (s : Bool) : Test := ⟨2, !s⟩
def light (s : Bool) : Test := ⟨1, s⟩

def Orbit (t : Column) : Prop :=
  ∃ s, t = (heavy s, light s, light s) ∨ t = (light s, heavy s, light s) ∨
    t = (light s, light s, heavy s)

def Certified (t : Column) : Prop :=
  10 ≤ C t + (128/3) * U t ∧
  (C t + (128/3) * U t = 10 → U t = 3/16 ∨ (U t = 9/80 ∧ Orbit t))

private theorem signs211 (a b d : Bool)
    (h : U (⟨2,a⟩,⟨1,b⟩,⟨1,d⟩) = 9/80) : Orbit (⟨2,a⟩,⟨1,b⟩,⟨1,d⟩) := by
  refine ⟨b, Or.inl ?_⟩
  cases a <;> cases b <;> cases d <;>
    norm_num [U, K, plus, minus, law, Test.mean, m, sign, heavy, light] at h ⊢

theorem sorted_certificate (a b d : Test) (hj : b.k ≤ a.k) (hl : d.k ≤ b.k) :
    Certified (a,b,d) := by
  rcases lt_or_ge a.k 6 with hi | hi
  · obtain ⟨hbound, heq⟩ := bounded_comparison a.k b.k d.k (by omega) hj hl
    have hm := opposed_min (m_mono hj) (m_mono hl) (m_nonneg d.k) a.pos b.pos d.pos
    change opposed (m a.k) (m b.k) (m d.k) ≤ 4 * U (a,b,d) at hm
    have hs : score a.k b.k d.k ≤ 3 * (C (a,b,d) + (128/3) * U (a,b,d)) := by
      change 3 * C (a,b,d) + 32 * opposed (m a.k) (m b.k) (m d.k) ≤ _
      linarith only [hm]
    refine ⟨by linarith only [hs, hbound], ?_⟩
    intro ht
    obtain ⟨ha,hb,hd⟩ | ⟨ha,hb,hd⟩ := heq.mp (by linarith only [hs, hbound, ht])
    · have hc : C (a,b,d) = 2 := by norm_num [C, ha, hb, hd, c, m]
      exact Or.inl (by linarith only [hc, ht])
    · have hc : C (a,b,d) = 26/5 := by norm_num [C, ha, hb, hd, c, m]
      have hu : U (a,b,d) = 9/80 := by linarith only [hc, ht]
      refine Or.inr ⟨hu, ?_⟩
      cases a; cases b; cases d
      simp only at ha hb hd
      subst_vars
      exact signs211 _ _ _ hu
  · have h := large_exclusion a b d hi
    exact ⟨h.le, fun he => (h.ne he.symm).elim⟩

/-- It suffices to prove a permutation-invariant property on sorted triples. -/
theorem by_sorting {α : Type*} (key : α → ℕ) (P : α → α → α → Prop)
    (ordered : ∀ a b d, key b ≤ key a → key d ≤ key b → P a b d)
    (front : ∀ a b d, P a b d → P b a d)
    (back : ∀ a b d, P a b d → P a d b) (a b d : α) : P a b d := by
  have step (x y z : α) (h : key y ≤ key x) : P x y z := by
    rcases le_total (key z) (key y) with hy | hy
    · exact ordered x y z h hy
    apply back
    rcases le_total (key z) (key x) with hx | hx
    · exact ordered x z y hx hy
    · exact front _ _ _ (ordered z x y hx h)
  rcases le_total (key b) (key a) with h | h
  · exact step _ _ _ h
  · exact front _ _ _ (step _ _ _ h)

private theorem transport {t t' : Column} (h : Certified t)
    (hc : C t' = C t) (hu : U t' = U t) (ho : Orbit t → Orbit t') : Certified t' := by
  unfold Certified
  rw [hc, hu]
  exact ⟨h.1, fun he => (h.2 he).imp_right fun e => ⟨e.1, ho e.2⟩⟩

/-- Equation (11) including the only possible unanimity levels at equality. -/
theorem certificate (t : Column) : Certified t := by
  refine by_sorting Test.k (fun a b d => Certified (a,b,d)) sorted_certificate ?_ ?_
    t.1 t.2.1 t.2.2
  · intro a b d h
    refine transport h (by simp only [C]; ring)
      (by simp only [U, K, law, plus, minus, mul_comm, mul_assoc, mul_left_comm]) ?_
    let flip (x : Column) : Column := (x.2.1, x.1, x.2.2)
    change Orbit (a,b,d) → Orbit (flip (a,b,d))
    rintro ⟨s, h₁ | h₂ | h₃⟩
    · rw [h₁]; exact ⟨s, Or.inr (Or.inl rfl)⟩
    · rw [h₂]; exact ⟨s, Or.inl rfl⟩
    · rw [h₃]; exact ⟨s, Or.inr (Or.inr rfl)⟩
  · intro a b d h
    refine transport h (by simp only [C]; ring)
      (by simp only [U, K, law, plus, minus, mul_comm, mul_assoc, mul_left_comm]) ?_
    let flip (x : Column) : Column := (x.1, x.2.2, x.2.1)
    change Orbit (a,b,d) → Orbit (flip (a,b,d))
    rintro ⟨s, h₁ | h₂ | h₃⟩
    · rw [h₁]; exact ⟨s, Or.inl rfl⟩
    · rw [h₂]; exact ⟨s, Or.inr (Or.inr rfl)⟩
    · rw [h₃]; exact ⟨s, Or.inr (Or.inl rfl)⟩

theorem column_bound (t : Column) : 10 ≤ C t + (128/3) * U t := (certificate t).1

theorem orbit_unequal {t : Column} (h : Orbit t) :
    ¬(t.1.k = t.2.1.k ∧ t.2.1.k = t.2.2.k) := by
  rcases h with ⟨s,rfl | rfl | rfl⟩ <;> simp [heavy, light]

/-! ## Real mixtures and the two binding constraints -/

/-- Equation (1) at b = 1/2, for one of the two faces of the card. -/
def target (face : Bool) : Word → ℚ :=
  law (sign face / 2) (sign face / 2) (sign face / 2)

def F (x : Word) := min (target true x) (target false x)

theorem capacity (x : Word) :
    F x = if x = plus ∨ x = minus then 1/64 else 3/64 := by
  obtain ⟨a,b,d⟩ := x
  cases a <;> cases b <;> cases d <;>
    norm_num [F, target, law, sign, plus, minus, min_def]

/-- Equation (4) with unnormalized weights. Any repeated columns are allowed.
`HasSum` specifies actual sums, including when the support is infinite. -/
structure Feasible {ι : Type*} (t : ι → Column) (α : ι → ℝ) (price : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ α i
  mass : HasSum α (5/18)
  cost : HasSum (fun i => α i * (C (t i) : ℝ)) price
  fits : ∀ x, ∃ y : ℝ, HasSum (fun i => α i * (K (t i) x : ℝ)) y ∧ y ≤ (F x : ℝ)

variable {ι : Type*} {t : ι → Column} {α : ι → ℝ} {price : ℝ}

theorem Feasible.unanimity (h : Feasible t α price) :
    ∃ u : ℝ, HasSum (fun i => α i * (U (t i) : ℝ)) u ∧ u ≤ 1/32 := by
  obtain ⟨p,hp,bp⟩ := h.fits plus
  obtain ⟨n,hn,bn⟩ := h.fits minus
  refine ⟨p+n, ?_, ?_⟩
  · simpa only [U, Rat.cast_add, mul_add] using hp.add hn
  · norm_num [capacity] at bp bn
    linarith

/-- Weighted order and its equality case on positive support, for any index type. -/
theorem average {f g : ι → ℝ} {a b : ℝ} (ha : ∀ i, 0 ≤ α i)
    (hf : HasSum (fun i => α i * f i) a) (hg : HasSum (fun i => α i * g i) b)
    (hle : ∀ i, 0 < α i → f i ≤ g i) :
    a ≤ b ∧ (b ≤ a → ∀ i, 0 < α i → f i = g i) := by
  have hall : ∀ i, α i * f i ≤ α i * g i := by
    intro i
    rcases (ha i).eq_or_lt with hz | hp
    · simp [← hz]
    · exact mul_le_mul_of_nonneg_left (hle i hp) hp.le
  refine ⟨hasSum_le hall hf hg, ?_⟩
  intro hab i hp
  rcases (hle i hp).eq_or_lt with he | hlt
  · exact he
  · exact (hab.not_lt (hasSum_lt hall (mul_lt_mul_of_pos_left hlt hp) hf hg)).elim

/-- Integrate (11) and retain equality on every positive-mass atom. -/
theorem Feasible.dual (h : Feasible t α price) {u : ℝ}
    (hu : HasSum (fun i => α i * (U (t i) : ℝ)) u) :
    (5/18 : ℝ) * 10 ≤ price + (128/3) * u ∧
    (price + (128/3) * u ≤ (5/18 : ℝ) * 10 →
      ∀ i, 0 < α i → C (t i) + (128/3) * U (t i) = 10) := by
  let g (i : ι) : ℝ := ↑(C (t i) + (128/3) * U (t i))
  have hg : HasSum (fun i => α i * g i) (price + (128/3) * u) := by
    refine (h.cost.add (hu.mul_left (128/3))).congr_fun ?_
    intro i
    dsimp only [g]
    push_cast
    ring
  have hle (i : ι) (_ : 0 < α i) : (10 : ℝ) ≤ g i := by
    simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (column_bound (t i))
  obtain ⟨hb, he⟩ := average (f := fun _ => 10) h.nonneg (h.mass.mul_right 10) hg hle
  refine ⟨hb, ?_⟩
  intro hopt i hi
  apply (Rat.cast_inj (α := ℝ)).mp
  simpa only [Rat.cast_ofNat] using (he hopt i hi).symm

theorem Feasible.lower_bound (h : Feasible t α price) : 13/9 ≤ price := by
  obtain ⟨u,hu,hcap⟩ := h.unanimity
  linarith only [hcap, (h.dual hu).1]

/-- The 1,1,0 equality case has too much unanimity. Even mixing a little
of it with 2,1,1 is impossible, since 9/80 already exhausts the budget. -/
theorem Feasible.rigidity (h : Feasible t α price) (hp : price ≤ 13/9) :
    ∀ i, 0 < α i → Orbit (t i) := by
  obtain ⟨u,hu,hcap⟩ := h.unanimity
  have he := (h.dual hu).2 (by linarith only [hp, hcap])
  have levels (i : ι) (hi : 0 < α i) := (certificate (t i)).2 (he i hi)
  have hle (i : ι) (hi : 0 < α i) : (9/80 : ℝ) ≤ (U (t i) : ℝ) := by
    rcases levels i hi with e | ⟨e,_⟩ <;> rw [e] <;> norm_num
  have all_eq := (average (f := fun _ => 9/80) h.nonneg
    (h.mass.mul_right (9/80)) hu hle).2 (by linarith only [hcap])
  intro i hi
  rcases levels i hi with e | ⟨_,ho⟩
  · have bad := all_eq i hi
    rw [e] at bad
    norm_num at bad
  · exact ho

theorem orbit_cost {s : Column} (h : Orbit s) : C s = 26/5 := by
  rcases h with ⟨z,rfl | rfl | rfl⟩ <;> norm_num [C, heavy, light, c, m]

theorem Feasible.optimal_iff (h : Feasible t α price) :
    price = 13/9 ↔ ∀ i, 0 < α i → Orbit (t i) := by
  refine ⟨fun he => h.rigidity he.le, ?_⟩
  intro ho
  have hc : HasSum (fun i => α i * (C (t i) : ℝ)) ((5/18) * (26/5)) := by
    refine (h.mass.mul_right (26/5)).congr_fun ?_
    intro i
    rcases (h.nonneg i).eq_or_lt with hz | hi
    · simp [← hz]
    · rw [orbit_cost (ho i hi)]
      norm_num
  rw [h.cost.unique hc]
  norm_num

theorem Feasible.some_positive (h : Feasible t α price) : ∃ i, 0 < α i := by
  by_contra! hn
  have hz : HasSum α 0 := hasSum_zero.congr_fun fun i => le_antisymm (hn i) (h.nonneg i)
  have bad := h.mass.unique hz
  norm_num at bad

theorem Feasible.unequal_required (h : Feasible t α price) (hp : price = 13/9) :
    ∃ i, 0 < α i ∧ ¬((t i).1.k = (t i).2.1.k ∧ (t i).2.1.k = (t i).2.2.k) := by
  obtain ⟨i, hi⟩ := h.some_positive
  exact ⟨i, hi, orbit_unequal (h.optimal_iff.mp hp i hi)⟩

/-! ## Attainment with a uniform placement and a fair global sign -/

abbrev Slot := Fin 3 × Bool

def design (r : Slot) : Column :=
  let a := heavy r.2
  let b := light r.2
  if r.1.val = 0 then (a,b,b) else if r.1.val = 1 then (b,a,b) else (b,b,a)

noncomputable def weight (_ : Slot) : ℝ := 5/108

def load (x : Word) : ℚ := (5/108) * ∑ r : Slot, K (design r) x

/-- Averaging over the two global signs cancels all odd terms. -/
theorem design_formula (x : Word) :
    load x = 5/144 - (11/1728) *
      (sign x.1 * sign x.2.1 + sign x.1 * sign x.2.2 + sign x.2.1 * sign x.2.2) := by
  have ht : sign true = 1 := rfl
  have hf : sign false = -1 := rfl
  norm_num [load, Slot, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool,
    design, heavy, light, K, law, Test.mean, ht, hf, m]
  ring

theorem design_load (x : Word) :
    load x = if x = plus ∨ x = minus then 1/64 else 71/1728 := by
  rw [design_formula]
  obtain ⟨a,b,d⟩ := x
  cases a <;> cases b <;> cases d <;> norm_num [sign, plus, minus]

theorem design_fits (x : Word) : load x ≤ F x := by
  rw [design_load, capacity]
  split <;> norm_num

theorem design_cost (r : Slot) : C (design r) = 26/5 := by
  unfold design
  dsimp only
  split_ifs <;> norm_num [C, heavy, light, c, m]

theorem design_feasible : Feasible design weight (13/9) := by
  constructor
  · intro _
    norm_num [weight]
  · convert hasSum_fintype weight using 1
    norm_num [weight, Slot, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
  · convert hasSum_fintype (fun r => weight r * (C (design r) : ℝ)) using 1
    norm_num [design_cost, weight, Slot, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fintype.sum_bool]
  · intro x
    refine ⟨(load x : ℝ), ?_, Rat.cast_le.mpr (design_fits x)⟩
    convert hasSum_fintype (fun r => weight r * (K (design r) x : ℝ)) using 1
    simp only [load, weight, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_sum, Finset.mul_sum]

/-! ## How many of the six signed columns are necessary? -/

def mixedWord (z : Slot) : Word :=
  let s := z.2
  if z.1.val = 0 then (!s,s,s) else if z.1.val = 1 then (s,!s,s) else (s,s,!s)

theorem mixed_capacity (z : Slot) : F (mixedWord z) = 3/64 := by
  obtain ⟨⟨i,hi⟩,s⟩ := z
  interval_cases i <;> cases s <;> norm_num [capacity, mixedWord, plus, minus]

/-- Kernel in units of 1/160 for the six non-unanimous words. -/
def ticks (r z : Slot) : ℕ :=
  if r.1.val = z.1.val then (if r.2 = z.2 then 81 else 1) else (if r.2 = z.2 then 3 else 27)

/-- Multipliers of the six capacity constraints if slots a and b are absent.
Opposite signs need only unit weights on the four remaining words.
For like signs use 3 on the survivor, 6 on its flip and 5 on the other two. -/
def multiplier (a b z : Slot) : ℕ :=
  if z = a ∨ z = b then 0 else
  if a.2 ≠ b.2 then 1 else
  if z.2 = a.2 then 3 else
  if z.1 = a.1 ∨ z.1 = b.1 then 5 else 6

private theorem obstruction :
    ∀ a b r : Slot, a ≠ b → r ≠ a → r ≠ b →
      (∑ z : Slot, multiplier a b z * 27) < ∑ z : Slot, multiplier a b z * ticks r z := by
  decide

theorem ticks_eq (r z : Slot) : 160 * K (design r) (mixedWord z) = (ticks r z : ℚ) := by
  obtain ⟨⟨i,hi⟩,s⟩ := r
  obtain ⟨⟨j,hj⟩,v⟩ := z
  interval_cases i <;> interval_cases j <;> cases s <;> cases v <;>
    norm_num [ticks, design, mixedWord, K, heavy, light, law, Test.mean, sign, m]

theorem design_injective : Function.Injective design := by
  intro r s he
  have h : ticks r r = ticks s r := by
    apply Nat.cast_injective (R := ℚ)
    rw [← ticks_eq, ← ticks_eq, he]
  exact (by decide : ∀ a b : Slot, ticks a a = ticks b a → a = b) r s h

theorem orbit_design {x : Column} (ho : Orbit x) : ∃ r, x = design r := by
  rcases ho with ⟨s,rfl | rfl | rfl⟩
  · exact ⟨(0,s), rfl⟩
  · exact ⟨(1,s), rfl⟩
  · exact ⟨(2,s), rfl⟩

/-- At least one supported column must pass any nonnegative combination of
the mixed-word constraints. The conditional limit in units of 1/160 is
160 * (3/64) / (5/18) = 27. -/
theorem Feasible.capacity_test (h : Feasible t α price) (w : Slot → ℕ) :
    ∃ i, 0 < α i ∧
      ∑ z : Slot, (w z : ℝ) * (160 * (K (t i) (mixedWord z) : ℝ)) ≤
      ∑ z : Slot, (w z : ℝ) * 27 := by
  choose y hy bound using fun z => h.fits (mixedWord z)
  let g (i : ι) := ∑ z : Slot, (w z : ℝ) * (160 * (K (t i) (mixedWord z) : ℝ))
  let limit := ∑ z : Slot, (w z : ℝ) * 27
  have hs : HasSum (fun i => α i * g i) (∑ z : Slot, (w z : ℝ) * (160 * y z)) := by
    refine (hasSum_sum (s := Finset.univ)
      (f := fun z i => (w z : ℝ) * (160 * (α i * (K (t i) (mixedWord z) : ℝ))))
      (a := fun z => (w z : ℝ) * (160 * y z))
      (fun z _ => ((hy z).mul_left 160).mul_left _)).congr_fun ?_
    intro i
    simp only [g, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
  have hb : (∑ z : Slot, (w z : ℝ) * (160 * y z)) ≤ (5/18) * limit := by
    dsimp only [limit]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    have hz := bound z
    rw [mixed_capacity] at hz
    norm_num at hz
    calc
      _ ≤ (w z : ℝ) * (160 * (3/64)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hz]) (Nat.cast_nonneg _)
      _ = _ := by ring
  by_contra! hn
  have he := (average (f := fun _ => limit) h.nonneg (h.mass.mul_right limit)
    hs (fun i hi => (hn i hi).le)).2 hb
  obtain ⟨i,hi⟩ := h.some_positive
  exact (hn i hi).ne (he i hi)

def Used (t : ι → Column) (α : ι → ℝ) (r : Slot) : Prop :=
  ∃ i, 0 < α i ∧ t i = design r

/-- At most one of the six distinct signed columns can be missing. -/
theorem Feasible.five_slots (h : Feasible t α price) (hp : price = 13/9)
    (a b : Slot) (hab : a ≠ b) : Used t α a ∨ Used t α b := by
  obtain ⟨i,hi,hw⟩ := h.capacity_test (multiplier a b)
  obtain ⟨r,hr⟩ := orbit_design (h.optimal_iff.mp hp i hi)
  by_cases ha : r = a
  · exact Or.inl ⟨i, hi, ha ▸ hr⟩
  by_cases hb : r = b
  · exact Or.inr ⟨i, hi, hb ▸ hr⟩
  have hk (z : Slot) : 160 * (K (t i) (mixedWord z) : ℝ) = (ticks r z : ℝ) := by
    rw [hr]
    exact_mod_cast ticks_eq r z
  simp only [hk] at hw
  have hlt := (Nat.cast_lt (α := ℝ)).mpr (obstruction a b r hab ha hb)
  push_cast at hlt
  exact (hlt.not_le hw).elim

/-- An asymmetric optimum omitting the first placement with positive majority. -/
def skew (r : Slot) : ℚ :=
  5/18 * (if r.1.val = 0 then (if r.2 then 0 else 1/6) else
    (if r.2 then 1/6 else 1/4))

theorem skew_fits (x : Word) : ∑ r : Slot, skew r * K (design r) x ≤ F x := by
  have ht : sign true = 1 := rfl
  have hf : sign false = -1 := rfl
  norm_num [Slot, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool,
    skew, design, K, law, heavy, light, ht, hf, Test.mean, m]
  ring_nf
  obtain ⟨a,b,d⟩ := x
  cases a <;> cases b <;> cases d <;> norm_num [sign, capacity, plus, minus]

theorem skew_feasible : Feasible design (fun r => (skew r : ℝ)) (13/9) := by
  constructor
  · intro r
    unfold skew
    split_ifs <;> norm_num
  · convert hasSum_fintype (fun r => (skew r : ℝ)) using 1
    norm_num [skew, Slot, Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_bool]
  · convert hasSum_fintype (fun r => (skew r : ℝ) * (C (design r) : ℝ)) using 1
    norm_num [design_cost, skew, Slot, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fintype.sum_bool]
  · intro x
    refine ⟨_, hasSum_fintype _, ?_⟩
    simpa only [Rat.cast_sum, Rat.cast_mul] using (Rat.cast_le (K := ℝ)).mpr (skew_fits x)

theorem five_suffice :
    Feasible design (fun r => (skew r : ℝ)) (13/9) ∧
    ∀ r, Used design (fun s => (skew s : ℝ)) r ↔ r ≠ (0,true) := by
  have omit : ¬Used design (fun s => (skew s : ℝ)) (0,true) := by
    rintro ⟨r,hp,he⟩
    rw [design_injective he] at hp
    norm_num [skew] at hp
  refine ⟨skew_feasible, fun r => ⟨?_, ?_⟩⟩
  · exact fun hr he => omit (he ▸ hr)
  · exact fun hn => (skew_feasible.five_slots rfl r (0,true) hn).resolve_right omit

/-- The price set of (4). Indexing allows several atoms at one column. -/
def Prices : Set ℝ :=
  {p | ∃ (ι : Type) (t : ι → Column) (α : ι → ℝ), Feasible t α p}

theorem optimal : IsLeast Prices (13/9) := by
  refine ⟨⟨Slot, design, weight, design_feasible⟩, ?_⟩
  rintro p ⟨ι, t, α, h⟩
  exact h.lower_bound

#print axioms opposed_min
#print axioms opposed_attains
#print axioms large_exclusion
#print axioms bounded_comparison
#print axioms certificate
#print axioms capacity
#print axioms average
#print axioms Feasible.lower_bound
#print axioms Feasible.optimal_iff
#print axioms Feasible.unequal_required
#print axioms design_feasible
#print axioms optimal
#print axioms design_injective
#print axioms Feasible.five_slots
#print axioms five_suffice

end UnequalTests
