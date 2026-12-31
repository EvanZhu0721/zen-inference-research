import ProbeBox

/-!
# Why the witness depends on the probe

A finite family of channels, even with different report alphabets, misses
an entire interval of counterexamples. All distances and prices here are
in probability units. The parameter ε counts units of 1/35.
-/

open Finset
open scoped Classical
noncomputable section

namespace Passive.NoList

open ProbeBox

section Residual

variable {S Z : Type} [Fintype S] [Fintype Z]
variable {x : S → ℝ}

private lemma off_add (v : S → ℝ) (k : S) :
    off v k + max (v k) 0 = ∑ s, max (v s) 0 := by
  unfold off
  exact sum_erase_add _ _ (mem_univ k)

/-- With zero total displacement, Qₖ - Pₖ = xₖ. -/
lemma off_difference (hx : ∑ s, x s = 0) (k : S) :
    off (-x) k - off x k = x k := by
  unfold off
  rw [← sum_sub_distrib]
  have step (s : S) : max ((-x) s) 0 - max (x s) 0 = -x s := by
    simp only [Pi.neg_apply]
    rcases le_total (x s) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_sub]
  simp only [step, sum_neg_distrib]
  have h := sum_erase_add univ x (mem_univ k)
  rw [hx] at h
  linarith

/-- Translate the null-space criterion into the two inequalities in the text. -/
theorem condition_iff (p : Probe S) (ha : ∀ s, p.a s = p.d * p.m s + x s)
    (hx : ∑ s, x s = 0) :
    condition p x ↔ ∀ k, off x k ≤ p.task.c k ∧ off (-x) k ≤ 2 * p.a k := by
  unfold condition
  apply forall_congr'
  intro k
  change _ ↔ off x k ≤ p.m k - p.a k ∧ _
  have ht := off_difference hx k
  have hs := ha k
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Each side of the residual box can be certified independently by either
the off-state mass or the half-distance. The conclusion holds for every
minimizing null-space vector u, with residual r = x - u. -/
theorem nearest_in_box (E : Channel S Z) (p : Probe S)
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0)
    (h : ∀ k, min (off x k) (distance E x / 2) ≤ p.task.c k ∧
      min (off (-x) k) (distance E x / 2) ≤ 2 * p.a k)
    {u : S → ℝ} (hu : u ∈ E.nulls) (hmin : L (x - u) = distance E x) :
    inBox p u := by
  have hr : ∑ s, (x - u) s = 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, hx, E.centered hu, sub_zero]
  intro k
  have hc := balanced_coord hr k
  rw [hmin, Pi.sub_apply] at hc
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hc
  obtain ⟨hu₁, hu₂⟩ := nearest_bounds E hx hu hmin k
  have ht := off_difference hx k
  have hl : u k - x k ≤ p.m k - p.a k :=
    le_trans (le_min (by linarith only [ht, hu₂]) (by linarith only [hd₁])) (h k).1
  have hh : x k - u k ≤ 2 * p.a k :=
    le_trans (le_min (by linarith only [ht, hu₁]) hd₂) (h k).2
  constructor <;> linarith only [ha k, hl, hh]

/-- If zero is nearest in the kernel, the residual x itself works. -/
theorem price_of_full_distance (E : Channel S Z) (p : Probe S)
    (ha : ∀ s, p.a s = p.d * p.m s + x s) (hx : ∑ s, x s = 0)
    (hd : 0 ≤ p.d) (he : distance E x = L x) :
    price p.task E = distance E x / 2 := by
  refine (price_iff E p ha hx).mpr ⟨0, E.nulls.zero_mem, by rw [sub_zero, he], ?_⟩
  intro k
  have ha₀ := (p.bounds k).1
  have hm := ha₀.trans (p.bounds k).2
  exact ⟨neg_nonpos.mpr (add_nonneg (mul_nonneg hd hm) ha₀),
    mul_nonneg (sub_nonneg.mpr (abs_le.mp p.bias).2) hm⟩

end Residual

/-- A single interval for a finite family of contraction factors. A factor
of one must be handled separately. The argument also covers an empty family. -/
theorem common_window {I : Type*} [Finite I] (ρ : I → ℝ)
    (hρ : ∀ i, ρ i ≤ 1) {b A : ℝ} (hb : 0 < b) (hA : 0 < A) :
    ∃ η ∈ Set.Ioo 0 A, ∀ ε ∈ Set.Ioc 0 η, ∀ i, ρ i = 1 ∨ (b + ε) * ρ i ≤ b := by
  letI := Fintype.ofFinite I
  let slack (i : I) := if ρ i = 1 then A else b * (1 - ρ i)
  let caps := insert (A / 2) (univ.image slack)
  have hm : A / 2 ∈ caps := mem_insert_self _ _
  have hn : caps.Nonempty := ⟨_, hm⟩
  have hp : 0 < caps.min' hn := by
    have hmem := caps.min'_mem hn
    rcases mem_insert.mp hmem with h | h
    · rw [h]
      exact half_pos hA
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    rw [← hi]
    by_cases he : ρ i = 1
    · simpa only [slack, if_pos he] using hA
    · simpa only [slack, if_neg he] using
        mul_pos hb (sub_pos.mpr (lt_of_le_of_ne (hρ i) he))
  refine ⟨caps.min' hn, ⟨hp, (min'_le _ _ hm).trans_lt (half_lt_self hA)⟩, ?_⟩
  intro ε hε i
  by_cases he : ρ i = 1
  · exact Or.inl he
  have hi : slack i ∈ caps := mem_insert_of_mem (mem_image_of_mem slack (mem_univ i))
  have hle := hε.2.trans (min'_le _ _ hi)
  simp only [slack, if_neg he] at hle
  right
  linarith only [hle, mul_le_mul_of_nonneg_left (hρ i) hε.1.le]

/-! The fixed law, in state order none, some true, some false. -/

open Boundary (triple)

abbrev State := Option Bool

def law : State → ℝ := triple (7 / 35) (14 / 35) (14 / 35)

theorem law_spec : Fintype.card State = 3 ∧ (∀ s, 0 < law s) ∧
    ∑ s, law s = 1 ∧ (0 : ℝ) < 3 / 7 ∧ (3 : ℝ) / 7 < 1 ∧
    (fun s => 3 / 7 * law s) = triple (3 / 35) (6 / 35) (6 / 35) := by
  refine ⟨by simp [State], ?_, ?_, by norm_num, by norm_num, ?_⟩
  · rintro (_ | (_ | _)) <;> norm_num [law, triple]
  · norm_num [law, Fintype.sum_option, Fintype.sum_bool, triple]
  · funext s
    rcases s with _ | (_ | _) <;> norm_num [law, triple]

def x (ε : ℝ) : State → ℝ := triple 0 ((4 + ε) / 35) (-((4 + ε) / 35))

theorem centered (ε : ℝ) : ∑ s, x ε s = 0 := by
  simp [x, Fintype.sum_option, Fintype.sum_bool, triple]

variable {ε : ℝ}

/-- The read mass is (3, 10 + ε, 2 - ε) in units of 1/35. -/
def probe (hε : ε ∈ Set.Ioo (0 : ℝ) 1) : Probe State where
  m := law
  a := triple (3 / 35) ((10 + ε) / 35) ((2 - ε) / 35)
  d := 3 / 7
  mass := law_spec.2.2.1
  bounds := by
    rcases hε with ⟨hl, hh⟩
    rintro (_ | (_ | _)) <;> norm_num [law, triple] <;> constructor <;> linarith
  bias := by rw [abs_le]; norm_num

theorem displacement (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (s : State) :
    (probe hε).a s = (probe hε).d * (probe hε).m s + x ε s := by
  rcases s with _ | (_ | _) <;> norm_num [probe, law, x, triple] <;> ring

/-- P and Q for this ray. The positive mass is all at state 2 and
the negative mass is all at state 3. -/
theorem off_values (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    off (x ε) = triple ((4 + ε) / 35) 0 ((4 + ε) / 35) ∧
    off (-(x ε)) = triple ((4 + ε) / 35) ((4 + ε) / 35) 0 := by
  have ht : 0 ≤ (4 + ε) / 35 := by linarith only [hε.1]
  have hp : off (x ε) = triple ((4 + ε) / 35) 0 ((4 + ε) / 35) := by
    funext k
    have h := off_add (x ε) k
    rcases k with _ | (_ | _) <;>
      simp [x, Fintype.sum_option, Fintype.sum_bool, triple,
        max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)] at h ⊢ <;> linarith
  refine ⟨hp, ?_⟩
  funext k
  have h := off_difference (centered ε) k
  rw [hp] at h
  rcases k with _ | (_ | _) <;> simp [x, triple] at h ⊢ <;> linarith

/-- Only P₁ ≤ c₁ fails. The critical cap is exactly 4/35. -/
theorem unique_failure (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (probe hε).task.c none = 4 / 35 ∧
    (∀ k, (probe hε).task.c k < off (x ε) k ↔ k = none) ∧
    (∀ k, off (-(x ε)) k ≤ 2 * (probe hε).a k) := by
  obtain ⟨hp, hq⟩ := off_values hε
  rw [hp, hq]
  refine ⟨by norm_num [Probe.task, probe, law, triple], ?_, ?_⟩
  · rintro (_ | (_ | _)) <;> norm_num [Probe.task, probe, law, triple] <;>
      linarith only [hε.1, hε.2]
  · rintro (_ | (_ | _)) <;> norm_num [probe, triple] <;> linarith only [hε.1, hε.2]

/-- Every member of the interval admits a positive binary witness,
without reference to any proposed test family. -/
theorem gap (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ W : Channel State Bool, (∀ s z, 0 < W.e s z) ∧
      distance W (x ε) / 2 < price (probe hε).task W := by
  apply positive_witness _ (displacement hε) (centered ε)
  rw [condition_iff _ (displacement hε) (centered ε)]
  intro h
  have hbad := ((unique_failure hε).2.1 none).mpr rfl
  exact hbad.not_le (h none).1

section Single

variable {Z : Type} [Fintype Z] (E : Channel State Z)

def rho := distance E (triple 0 1 (-1)) / 2

private lemma direction_norm : L (triple 0 1 (-1)) = 2 := by
  norm_num [L, Fintype.sum_option, Fintype.sum_bool, triple]

theorem rho_bounds : 0 ≤ rho E ∧ rho E ≤ 1 := by
  have h := distance_self E (triple 0 1 (-1))
  rw [direction_norm] at h
  unfold rho
  exact ⟨div_nonneg (distance_nn E _) (by norm_num), by linarith⟩

/-- The same slope works throughout the interval. Both outputs are in
probability units, including the factor of one half. -/
theorem scaling (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    distance E (x ε) / 2 = (4 + ε) * rho E / 35 ∧ L (x ε) / 2 = (4 + ε) / 35 := by
  have ht : 0 < (4 + ε) / 35 := by linarith only [hε.1]
  have hs : x ε = ((4 + ε) / 35) • triple 0 1 (-1) := by
    funext s
    rcases s with _ | (_ | _) <;> simp [x, triple]
  rw [hs, distance_scale E ht, L_scale ht.le, direction_norm]
  unfold rho
  constructor <;> ring

/-- In the contracted case, the half-distance protects the only failed
inequality. In the uncontracted case, zero is itself nearest. -/
theorem passes (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (h : rho E = 1 ∨ (4 + ε) * rho E ≤ 4) :
    price (probe hε).task E = distance E (x ε) / 2 := by
  obtain ⟨hd, hn⟩ := scaling E hε
  rcases h with he | ht
  · apply price_of_full_distance E _ (displacement hε) (centered ε)
    · change (0 : ℝ) ≤ 3 / 7
      norm_num
    · rw [he, mul_one] at hd
      linarith only [hd, hn]
  obtain ⟨u, hu, hmin⟩ := (nearest E (x ε)).1
  refine (price_iff E _ (displacement hε) (centered ε)).mpr ⟨u, hu, hmin, ?_⟩
  refine nearest_in_box E _ (displacement hε) (centered ε) ?_ hu hmin
  obtain ⟨hc, hp, hq⟩ := unique_failure hε
  intro k
  refine ⟨?_, (min_le_left _ _).trans (hq k)⟩
  by_cases hk : k = none
  · rw [hk, hc, hd]
    exact (min_le_right _ _).trans (div_le_div_of_nonneg_right ht (by norm_num))
  · exact (min_le_left _ _).trans (le_of_not_gt (mt (hp k).mp hk))

end Single

universe u

/-- Even the same finite family of tests misses a whole interval.
The report alphabet is allowed to vary with the index. -/
theorem missed_interval {I : Type u} [Finite I] {Z : I → Type}
    [∀ i, Fintype (Z i)] (E : ∀ i, Channel State (Z i)) :
    ∃ η ∈ Set.Ioo (0 : ℝ) 1, ∀ ε (hε : ε ∈ Set.Ioo (0 : ℝ) 1), ε ≤ η →
      (∀ i, price (probe hε).task (E i) = distance (E i) (x ε) / 2) ∧
      ∃ W : Channel State Bool, (∀ s z, 0 < W.e s z) ∧
        distance W (x ε) / 2 < price (probe hε).task W := by
  obtain ⟨η, hη, h⟩ := common_window (fun i => rho (E i)) (fun i => (rho_bounds (E i)).2)
    (b := 4) (A := 1) (by norm_num) (by norm_num)
  refine ⟨η, hη, ?_⟩
  intro ε hε hle
  exact ⟨fun i => passes (E i) hε (h ε ⟨hε.1, hle⟩ i), gap hε⟩

/-- The state law and bias precede the universal quantifier over lists.
All listed equalities and the strict inequality refer to the same probe. -/
theorem no_finite_list :
    ∃ (m : State → ℝ) (d : ℝ),
      m = triple (7 / 35) (14 / 35) (14 / 35) ∧ d = 3 / 7 ∧
      (∀ s, 0 < m s) ∧ ∑ s, m s = 1 ∧ 0 < d ∧ d < 1 ∧
      ∀ (I : Type u) [Finite I] (Z : I → Type) [∀ i, Fintype (Z i)]
        (E : ∀ i, Channel State (Z i)),
      ∃ (ε : ℝ) (p : Probe State), 0 < ε ∧ ε < 1 ∧ p.m = m ∧ p.d = d ∧
        (∀ s, p.a s = d * m s + x ε s) ∧ ∑ s, x ε s = 0 ∧
        (∀ i, price p.task (E i) = distance (E i) (x ε) / 2) ∧
        ∃ W : Channel State Bool, (∀ s z, 0 < W.e s z) ∧
          distance W (x ε) / 2 < price p.task W := by
  obtain ⟨_, hp, hm, hd, hd', _⟩ := law_spec
  refine ⟨law, 3 / 7, rfl, rfl, hp, hm, hd, hd', ?_⟩
  intro I _ Z _ E
  obtain ⟨η, hη, h⟩ := missed_interval E
  exact ⟨η, probe hη, hη.1, hη.2, rfl, rfl, displacement hη, centered η,
    h η hη le_rfl⟩

#print axioms off_difference
#print axioms condition_iff
#print axioms nearest_in_box
#print axioms price_of_full_distance
#print axioms common_window
#print axioms law_spec
#print axioms centered
#print axioms displacement
#print axioms off_values
#print axioms unique_failure
#print axioms gap
#print axioms rho_bounds
#print axioms scaling
#print axioms passes
#print axioms missed_interval
#print axioms no_finite_list

end Passive.NoList
