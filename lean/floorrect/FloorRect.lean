import FloorProd
import CyclicLaw

/-!
# Floors of positive channels with bounded odds ratios

Theorems 1 and 3 of `monograph/papers/common-mass.md`. We keep the input and
output types separate. In particular, infima on an arbitrary input type need
not be attained. For finite inputs we can even prescribe a minimizing input
for each output, allowing ties and unused inputs.
-/

open Finset
noncomputable section
namespace FloorRect

variable {J I Ω : Type*} [Fintype J] {R : ℝ} {m : J → ℝ}

/-- The probability constraints and (1), with all pairs of inputs compared. -/
structure Channel (R : ℝ) (P : Ω → J → ℝ) : Prop where
  pos : ∀ p j, 0 < P p j
  norm : ∀ p, ∑ j, P p j = 1
  odds : ∀ p q j k, P p j * P q k ≤ R * (P p k * P q j)

/-- Each floor is a lower bound and belongs to the actual column range. -/
def Minima (P : Ω → J → ℝ) (m : J → ℝ) : Prop :=
  ∀ j, IsLeast (Set.range fun p => P p j) (m j)

variable {P : Ω → J → ℝ}

theorem Channel.reindex (hP : Channel R P) (f : I → Ω) : Channel R (P ∘ f) :=
  ⟨fun i => hP.pos (f i), fun i => hP.norm (f i), fun i l => hP.odds (f i) (f l)⟩

theorem Minima.reindex (hm : Minima P m) {f : I → Ω} (hf : Function.Surjective f) :
    Minima (P ∘ f) m := by
  intro j
  obtain ⟨p, hp⟩ := (hm j).1
  obtain ⟨i, rfl⟩ := hf p
  refine ⟨⟨i, hp⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact (hm j).2 ⟨f k, rfl⟩

/-- Summing (1) over the second letter gives a *uniform* column bound. -/
theorem Channel.compare (hP : Channel R P) (p q : Ω) (j : J) :
    P p j ≤ R * P q j := by
  have h := sum_le_sum (s := univ) (fun k _ => hP.odds p q j k)
  simpa only [← mul_sum, ← sum_mul, hP.norm, mul_one, one_mul] using h

theorem Channel.inf_le (hP : Channel R P) (p : Ω) (j : J) :
    (⨅ q, P q j) ≤ P p j := by
  apply ciInf_le _ p
  exact ⟨0, by rintro _ ⟨q, rfl⟩; exact (hP.pos q j).le⟩

/-- Theorem 1, necessity for arbitrary nonempty input types.
A single positive reference row gives a positive bound even without compactness. -/
theorem Channel.test_of_inf [Nonempty Ω] [Nonempty J] (hP : Channel R P)
    (hR : 1 < R) (hm : ∀ j, (⨅ p, P p j) = m j) :
    (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧ R ≤ ∏ j, (1 + (R - 1) * m j) := by
  obtain ⟨p⟩ := ‹Nonempty Ω›
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hR0 := zero_lt_one.trans hR
    rw [← hm j]
    refine (div_pos (hP.pos p j) hR0).trans_le (le_ciInf fun q => ?_)
    rw [div_le_iff hR0, mul_comm]
    exact hP.compare p q j
  · rw [← hP.norm p]
    exact sum_le_sum fun j _ => (hm j).symm.le.trans (hP.inf_le p j)
  · have h := FloorProd.floor_product P hP.pos hP.norm R hR fun p q i j => by
      rw [mul_assoc]
      exact hP.odds p q j i
    simpa only [hm] using h

theorem Channel.test_of_min [Nonempty Ω] [Nonempty J] (hP : Channel R P)
    (hR : 1 < R) (hm : Minima P m) :
    (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧ R ≤ ∏ j, (1 + (R - 1) * m j) :=
  hP.test_of_inf hR fun j => (hm j).csInf_eq

/-- Theorem 1 with one row per letter. The cyclic normalization argument
also works for a singleton. It needs neither a strict root nor distinct rows. -/
theorem square_iff [Nonempty J] (hR : 1 < R) (m : J → ℝ) :
    (∃ P : J → J → ℝ, Channel R P ∧ Minima P m) ↔
      (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧ R ≤ ∏ j, (1 + (R - 1) * m j) := by
  constructor
  · rintro ⟨P, hP, hmin⟩
    exact hP.test_of_min hR hmin
  · rintro ⟨hm, hsum, htest⟩
    letI := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
    obtain ⟨s, ⟨hs, hle⟩, hmass⟩ := CyclicLaw.normalizer m hR hsum htest
    have hprod : (∏ j, (1 + s * m j)) = 1 + s := by
      rw [CyclicLaw.full_product, hmass, mul_one]
    have hpos (i j : J) := (hm j).trans_le (CyclicLaw.row_floor hm hs i j)
    refine ⟨CyclicLaw.row m s, ⟨hpos, CyclicLaw.row_sum hm hs hmass, ?_⟩, ?_⟩
    · intro i l j k
      exact (CyclicLaw.row_compatible hm hs hprod i l j k).trans
        (mul_le_mul_of_nonneg_right (le_sub_iff_add_le'.mp hle)
          (mul_pos (hpos i k) (hpos l j)).le)
    · intro j
      refine ⟨⟨j, CyclicLaw.row_diag m s j⟩, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact CyclicLaw.row_floor hm hs i j

/-- Theorem 1 for sets of laws. Only the witness in the reverse direction
is built from a finite table. The forward direction allows unattained infima. -/
theorem family_iff [Nonempty J] (hR : 1 < R) (m : J → ℝ) :
    (∃ S : Set (J → ℝ), S.Nonempty ∧ Channel R (fun p : S => p.val) ∧
      ∀ j, (⨅ p : S, p.val j) = m j) ↔
      (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧ R ≤ ∏ j, (1 + (R - 1) * m j) := by
  constructor
  · rintro ⟨S, hS, hP, hm⟩
    letI := hS.to_subtype
    exact hP.test_of_inf hR hm
  · intro ht
    obtain ⟨P, hP, hm⟩ := (square_iff hR m).mpr ht
    refine ⟨Set.range P, Set.range_nonempty P, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨_, i, rfl⟩
      exact hP.pos i
    · rintro ⟨_, i, rfl⟩
      exact hP.norm i
    · rintro ⟨_, i, rfl⟩ ⟨_, l, rfl⟩
      exact hP.odds i l
    · intro j
      have e : Set.range (fun p : Set.range P => p.val j) = Set.range (fun i => P i j) := by
        ext x
        constructor
        · rintro ⟨⟨_, i, rfl⟩, rfl⟩
          exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩
          exact ⟨Set.rangeFactorization P i, rfl⟩
      rw [iInf, e, (hm j).csInf_eq]

/-! ## Grouping and proportional splitting -/

section Fibers
variable [DecidableEq I] (a : J → I)

/-- Total mass of each fiber, with value zero on unused labels. -/
def block (a : J → I) (x : J → ℝ) (i : I) : ℝ :=
  ∑ j ∈ univ.filter (fun j => a j = i), x j

theorem sum_block [Fintype I] (x : J → ℝ) : ∑ i, block a x i = ∑ j, x j :=
  sum_fiberwise univ a x

theorem block_pos (ha : Function.Surjective a) (hx : ∀ j, 0 < m j) (i : I) :
    0 < block a m i := by
  obtain ⟨j, hj⟩ := ha i
  exact sum_pos (fun k _ => hx k) ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩

/-- Sum the odds comparison over the Cartesian product of two fibers.
Positivity of every resulting column is the only use of surjectivity. -/
theorem Channel.group [Fintype I] (hP : Channel R P) (ha : Function.Surjective a) :
    Channel R (fun p => block a (P p)) := by
  refine ⟨fun p => block_pos a ha (hP.pos p), fun p => (sum_block a _).trans (hP.norm p), ?_⟩
  intro p q i l
  let A (b : I) := univ.filter (fun j => a j = b)
  calc
    _ = ∑ j ∈ A i, ∑ k ∈ A l, P p j * P q k := by
      simp only [block, A, sum_mul, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ j ∈ A i, ∑ k ∈ A l, R * (P p k * P q j) :=
      sum_le_sum fun j _ => sum_le_sum fun k _ => hP.odds p q j k
    _ = _ := by
      rw [sum_comm]
      simp only [block, A, ← mul_sum, ← sum_mul]

/-- Distribute a vector on the groups using fixed weights within each fiber. -/
def split (a : J → I) (w : J → ℝ) (x : I → ℝ) (j : J) : ℝ :=
  x (a j) * (w j / block a w (a j))

theorem split_pos {w : J → ℝ} {x : I → ℝ} (ha : Function.Surjective a)
    (hw : ∀ j, 0 < w j) (hx : ∀ i, 0 < x i) (j : J) : 0 < split a w x j :=
  mul_pos (hx _) (div_pos (hw _) (block_pos a ha hw _))

/-- Grouping is a left inverse to proportional splitting. -/
theorem block_split {w : J → ℝ} (ha : Function.Surjective a) (hw : ∀ j, 0 < w j)
    (x : I → ℝ) : block a (split a w x) = x := by
  funext i
  calc
    _ = ∑ j ∈ univ.filter (fun j => a j = i), x i * (w j / block a w i) := by
      refine sum_congr rfl fun j hj => ?_
      rw [split, (mem_filter.mp hj).2]
    _ = x i * (block a w i / block a w i) := by rw [← mul_sum, ← sum_div]; rfl
    _ = x i := by rw [div_self (block_pos a ha hw i).ne', mul_one]

/-- Each side of (1) acquires exactly the same positive multiplier. -/
theorem Channel.split [Fintype I] {Q : Ω → I → ℝ} (hQ : Channel R Q)
    (ha : Function.Surjective a) (hm : ∀ j, 0 < m j) :
    Channel R (fun p => FloorRect.split a m (Q p)) := by
  refine ⟨fun p => split_pos a ha hm (hQ.pos p), ?_, ?_⟩
  · intro p
    rw [← sum_block a, block_split a ha hm, hQ.norm]
  · intro p q j k
    let w (j : J) := m j / block a m (a j)
    have hw (u : J) : 0 < w u := div_pos (hm u) (block_pos a ha hm _)
    calc
      _ = Q p (a j) * Q q (a k) * (w j * w k) := mul_mul_mul_comm _ _ _ _
      _ ≤ R * (Q p (a k) * Q q (a j)) * (w j * w k) :=
        mul_le_mul_of_nonneg_right (hQ.odds p q _ _) (mul_pos (hw j) (hw k)).le
      _ = _ := by
        rw [mul_assoc R, mul_comm (w j), mul_mul_mul_comm (Q p (a k))]
        rfl

end Fibers

/-- A specified minimizing row for each column. Other rows may tie. -/
def Assigned (a : J → I) (P : I → J → ℝ) (m : J → ℝ) : Prop :=
  (∀ j, P (a j) j = m j) ∧ ∀ i j, m j ≤ P i j

variable {a : J → I} {T : I → J → ℝ}

theorem Assigned.minima (h : Assigned a T m) : Minima T m := by
  intro j
  refine ⟨⟨a j, h.1 j⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact h.2 i j

theorem Minima.exists_assignment (h : Minima T m) : ∃ a, Assigned a T m := by
  choose a ha using fun j => (h j).1
  exact ⟨a, ha, fun i j => (h j).2 ⟨i, rfl⟩⟩

/-- A fiber has one simultaneous minimizer, including in the case of ties. -/
theorem Assigned.group [DecidableEq I] (h : Assigned a T m) :
    Minima (fun i => block a (T i)) (block a m) := by
  intro i
  refine ⟨⟨i, sum_congr rfl fun j hj => ?_⟩, ?_⟩
  · change T i j = m j
    rw [← (mem_filter.mp hj).2, h.1]
  · rintro _ ⟨l, rfl⟩
    exact sum_le_sum fun j _ => h.2 l j

/-- Splitting by the target floors recovers each of them on its assigned row. -/
theorem split_assigned [DecidableEq I] {Q : I → I → ℝ} (ha : Function.Surjective a)
    (hm : ∀ j, 0 < m j) (hd : ∀ i, Q i i = block a m i)
    (hl : ∀ i l, block a m l ≤ Q i l) :
    Assigned a (fun i => split a m (Q i)) m := by
  have cancel (j : J) : block a m (a j) * (m j / block a m (a j)) = m j :=
    mul_div_cancel₀ _ (block_pos a ha hm _).ne'
  constructor
  · intro j
    change split a m (Q (a j)) j = m j
    rw [split, hd, cancel]
  · intro i j
    exact (cancel j).symm.le.trans (mul_le_mul_of_nonneg_right (hl i (a j))
      (div_pos (hm j) (block_pos a ha hm _)).le)


section Rectangles
variable [Nonempty J] [Fintype I] [DecidableEq I]

/-- First work over occupied groups. The grouped square witness may be
reindexed by any choice of its minimizing rows before it is split. -/
theorem onto_iff (hR : 1 < R) (ha : Function.Surjective a) (m : J → ℝ) :
    (∃ T : I → J → ℝ, Channel R T ∧ Assigned a T m) ↔
      (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧
      R ≤ ∏ i, (1 + (R - 1) * block a m i) := by
  letI : Nonempty I := Nonempty.map a ‹Nonempty J›
  constructor
  · rintro ⟨T, hT, hf⟩
    obtain ⟨hm, hs, _⟩ := hT.test_of_min hR hf.minima
    exact ⟨hm, hs, ((hT.group a ha).test_of_min hR hf.group).2.2⟩
  · rintro ⟨hm, hs, hprod⟩
    obtain ⟨Q, hQ, hmin⟩ := (square_iff hR (block a m)).mpr
      ⟨block_pos a ha hm, by rwa [sum_block], hprod⟩
    obtain ⟨f, hd, hl⟩ := hmin.exists_assignment
    exact ⟨_, (hQ.reindex f).split a ha hm,
      split_assigned (Q := Q ∘ f) ha hm hd (fun i => hl (f i))⟩

/-- Dropping unused labels does not change the test. Each missing factor is one. -/
theorem prod_range (a : J → I) (m : J → ℝ) (s : ℝ) :
    (∏ i : Set.range a, (1 + s * block (Set.rangeFactorization a) m i)) =
      ∏ i, (1 + s * block a m i) := by
  apply Fintype.prod_of_injective (fun i : Set.range a => i.val) Subtype.val_injective
  · intro i hi
    have he : block a m i = 0 := by
      apply sum_eq_zero
      intro j hj
      exact (hi ⟨Set.rangeFactorization a j, (mem_filter.mp hj).2⟩).elim
    rw [he, mul_zero, add_zero]
  · intro i
    have e : block (Set.rangeFactorization a) m i = block a m i.val := by
      unfold block
      have hf : (univ.filter fun j => Set.rangeFactorization a j = i) =
          univ.filter fun j => a j = i.val := by
        ext j
        simp only [mem_filter, Subtype.ext_iff, Set.rangeFactorization_coe]
      rw [hf]
    rw [e]

/-- With a prescribed assignment, the grouped product is necessary and
sufficient. Empty groups need no probability law. Duplicate an occupied row
for their input slots, without changing any prescribed minimum. -/
theorem assigned_iff (hR : 1 < R) (a : J → I) (m : J → ℝ) :
    (∃ T : I → J → ℝ, Channel R T ∧ Assigned a T m) ↔
      (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧
      R ≤ ∏ i, (1 + (R - 1) * block a m i) := by
  let b := Set.rangeFactorization a
  let e : Set.range a → I := Subtype.val
  letI := (Set.range_nonempty a).to_subtype
  rw [← prod_range a m, ← onto_iff hR (show Function.Surjective b from
    Set.surjective_onto_range) m]
  constructor
  · rintro ⟨T, hT, hd, hl⟩
    exact ⟨_, hT.reindex e, hd, fun i => hl (e i)⟩
  · rintro ⟨Q, hQ, hd, hl⟩
    have he : Function.LeftInverse (Function.invFun e) e :=
      Function.leftInverse_invFun Subtype.val_injective
    refine ⟨_, hQ.reindex (Function.invFun e), fun j => ?_, fun i => hl _⟩
    change Q (Function.invFun e (e (b j))) j = m j
    rw [he, hd]

/-- Theorem 3. The left side is an actual rectangular channel. On the
right the assignment can use any number of labels up to the row count. -/
theorem rect_iff (hR : 1 < R) (m : J → ℝ) :
    (∃ T : I → J → ℝ, Channel R T ∧ Minima T m) ↔
      (∀ j, 0 < m j) ∧ (∑ j, m j) ≤ 1 ∧
      ∃ a : J → I, R ≤ ∏ i, (1 + (R - 1) * block a m i) := by
  constructor
  · rintro ⟨T, hT, hmin⟩
    obtain ⟨a, ha⟩ := hmin.exists_assignment
    obtain ⟨hm, hs, hprod⟩ := (assigned_iff hR a m).mp ⟨T, hT, ha⟩
    exact ⟨hm, hs, a, hprod⟩
  · rintro ⟨hm, hs, a, hprod⟩
    obtain ⟨T, hT, ha⟩ := (assigned_iff hR a m).mpr ⟨hm, hs, hprod⟩
    exact ⟨T, hT, ha.minima⟩

end Rectangles

/-- In the single-input case the full mass is necessary and sufficient. -/
theorem one_row_iff (hR : 1 < R) (m : J → ℝ) :
    (∃ T : Fin 1 → J → ℝ, Channel R T ∧ Minima T m) ↔
      (∀ j, 0 < m j) ∧ (∑ j, m j) = 1 := by
  constructor
  · rintro ⟨T, hT, hmin⟩
    have e : m = T 0 := by
      funext j
      obtain ⟨i, hi⟩ := (hmin j).1
      rw [Subsingleton.elim i 0] at hi
      exact hi.symm
    rw [e]
    exact ⟨hT.pos 0, hT.norm 0⟩
  · rintro ⟨hm, hs⟩
    refine ⟨fun _ => m, ⟨fun _ => hm, fun _ => hs, ?_⟩, fun j => ⟨⟨0, rfl⟩, ?_⟩⟩
    · intro _ _ j k
      rw [mul_comm (m j)]
      exact le_mul_of_one_le_left (mul_pos (hm k) (hm j)).le hR.le
    · rintro _ ⟨_, rfl⟩
      exact le_rfl

/-! ## The sharp common mass -/

/-- The geometric-sum form of the paper's bound, including the endpoint. -/
def B (r : ℕ) (R : ℝ) : ℝ :=
  (r : ℝ) / ∑ k ∈ range r, Real.exp (k * Real.log R / r)

theorem B_one {r : ℕ} (hr : 0 < r) : B r 1 = 1 := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  simp [B, div_self hr', hr.ne']

/-- Two identities for the equal step, stated for the real power. -/
theorem step_spec {r : ℕ} (hr : 0 < r) (hR : 1 < R) :
    1 < R ^ (1 / (r : ℝ)) ∧ (R ^ (1 / (r : ℝ))) ^ r = R := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hR' := zero_lt_one.trans hR
  rw [Real.rpow_def_of_pos hR', ← mul_div_assoc, mul_one, ← Real.exp_nat_mul]
  refine ⟨Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hR) hr'), ?_⟩
  rw [mul_div_cancel₀ _ hr'.ne', Real.exp_log hR']

/-- Identification with the formula in Section 4. -/
theorem B_eq {r : ℕ} (hr : 0 < r) (hR : 1 < R) :
    B r R = (r : ℝ) * ((R ^ (1 / (r : ℝ)) - 1) / (R - 1)) := by
  let q := R ^ (1 / (r : ℝ))
  obtain ⟨hq, he⟩ := step_spec hr hR
  have step (k : ℕ) : Real.exp (k * Real.log R / r) = q ^ k := by
    dsimp only [q]
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hR), ← Real.exp_nat_mul,
      ← mul_div_assoc, mul_one, ← mul_div_assoc]
  unfold B
  simp only [step]
  have hsum : 0 < ∑ k ∈ range r, q ^ k :=
    sum_pos (fun _ _ => pow_pos (zero_lt_one.trans hq) _) (nonempty_range_iff.mpr hr.ne')
  have geom : (∑ k ∈ range r, q ^ k) * (q - 1) = R - 1 :=
    (geom_sum_mul q r).trans (by rw [show q ^ r = R from he])
  rw [← mul_div_assoc, div_eq_div_iff hsum.ne' (sub_pos.mpr hR).ne', ← geom]
  ring

/-- A constant floor vector passes the square test at equality. -/
theorem equal_floors {r : ℕ} (hr : 0 < r) (hR : 1 < R) :
    ∃ u : Fin r → ℝ, (∀ j, 0 < u j) ∧ (∑ j, u j) = B r R ∧
      (∑ j, u j) ≤ 1 ∧ (∏ j, (1 + (R - 1) * u j)) = R ∧ ∀ j k, u j = u k := by
  let q := R ^ (1 / (r : ℝ))
  let c := (q - 1) / (R - 1)
  have hq : 1 < q ∧ q ^ r = R := step_spec hr hR
  have hR' := sub_pos.mpr hR
  have hsum : (∑ _ : Fin r, c) = (r : ℝ) * c := by simp
  have factor : 1 + (R - 1) * c = q := by
    rw [show (R - 1) * c = q - 1 from mul_div_cancel₀ _ hR'.ne', add_sub_cancel]
  refine ⟨fun _ => c, fun _ => div_pos (sub_pos.mpr hq.1) hR', ?_, ?_, ?_, fun _ _ => rfl⟩
  · rw [hsum, B_eq hr hR]
  · have h := one_add_mul_le_pow (show -2 ≤ q - 1 by linarith only [hq.1]) r
    rw [add_sub_cancel, hq.2] at h
    rw [hsum]
    change (r : ℝ) * ((q - 1) / (R - 1)) ≤ 1
    rw [← mul_div_assoc, div_le_iff hR']
    linarith only [h]
  · simp only [factor, prod_const, card_univ, Fintype.card_fin, hq.2]

section Sharp
variable [Fintype I] [Nonempty I] [Nonempty J]

/-- On finite inputs the column infima really are minima. -/
theorem Channel.minima_inf (hT : Channel R T) :
    Minima T (fun j => ⨅ i, T i j) := by
  intro j
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => T i j)
  rw [inf'_univ_eq_ciInf] at hi
  refine ⟨⟨i, hi.symm⟩, ?_⟩
  rintro _ ⟨l, rfl⟩
  exact hT.inf_le l j

/-- Compare the dimensions directly. In the rows-smaller case, apply the
mean bound to the grouped vector *including* the zero masses. -/
theorem Channel.mass_lower (hT : Channel R T) (hR : 1 < R) :
    B (min (Fintype.card I) (Fintype.card J)) R ≤ ∑ j, ⨅ i, T i j := by
  classical
  rcases le_total (Fintype.card I) (Fintype.card J) with h | h
  · rw [min_eq_left h]
    let m : J → ℝ := fun j => ⨅ i, T i j
    obtain ⟨hm, _, a, hp⟩ := (rect_iff (I := I) hR m).mp ⟨T, hT, hT.minima_inf⟩
    have hn (i : I) : 0 ≤ block a m i := sum_nonneg fun j _ => (hm j).le
    exact (FloorProd.sum_of_product (block a m) hn R hR hp).trans_eq (sum_block a m)
  · rw [min_eq_right h]
    exact FloorProd.floor_sum T hT.pos hT.norm R hR fun p q i j => by
      rw [mul_assoc]
      exact hT.odds p q j i

/-- A finite nonempty target of no larger cardinality can label every source
element with all labels used. -/
theorem onto_fin {r : ℕ} (hr : 0 < r) (h : r ≤ Fintype.card I) :
    ∃ f : I → Fin r, Function.Surjective f := by
  letI : NeZero r := ⟨hr.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card I by rwa [Fintype.card_fin])
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

/-- Attainment for *any* admissible number of active groups. Split the
equal floors among the letters, then pad the input dimension by repetition. -/
theorem attain {r : ℕ} (hr : 0 < r) (hR : 1 < R)
    (hi : r ≤ Fintype.card I) (hj : r ≤ Fintype.card J) :
    ∃ T : I → J → ℝ, Channel R T ∧ (∑ j, ⨅ i, T i j) = B r R := by
  obtain ⟨a, ha⟩ := onto_fin hr hj
  obtain ⟨f, hf⟩ := onto_fin hr hi
  obtain ⟨u, hu, hsum, hle, hprod, _⟩ := equal_floors hr hR
  let w : J → ℝ := fun _ => 1
  have hw : ∀ j, 0 < w j := fun _ => zero_lt_one
  let m := split a w u
  have hg : block a m = u := block_split a ha hw u
  have hs : ∑ j, m j = ∑ i, u i := by rw [← sum_block a m, hg]
  have ht : R ≤ ∏ i, (1 + (R - 1) * block a m i) := by rw [hg, hprod]
  obtain ⟨Q, hQ, hmin⟩ := (onto_iff hR ha m).mpr
    ⟨split_pos a ha hw hu, hs.trans_le hle, ht⟩
  refine ⟨Q ∘ f, hQ.reindex f, Eq.trans ?_ (hs.trans hsum)⟩
  exact sum_congr rfl fun j _ => (hmin.minima.reindex hf j).csInf_eq

/-- Theorem 3, sharpness. The minimum is over the actual common masses of
positive normalized rectangular tables satisfying all odds comparisons. -/
theorem sharp (I J : Type*) [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (hR : 1 < R) :
    IsLeast {x : ℝ | ∃ T : I → J → ℝ, Channel R T ∧ (∑ j, ⨅ i, T i j) = x}
      (B (min (Fintype.card I) (Fintype.card J)) R) := by
  refine ⟨attain (lt_min Fintype.card_pos Fintype.card_pos) hR
    (min_le_left _ _) (min_le_right _ _), ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact hT.mass_lower hR

end Sharp

/-! ## Why the total mass alone cannot replace the partition -/

/-- Equality in the mean bound forces every factor to be the same. The
logarithm of a positive ratio lies strictly below its tangent away from one. -/
theorem product_at_bound_iff [Nonempty J] (hR : 1 < R) (hm : ∀ j, 0 ≤ m j)
    (hs : ∑ j, m j = B (Fintype.card J) R) :
    (R ≤ ∏ j, (1 + (R - 1) * m j)) ↔
      ∀ j, m j = (R ^ (1 / (Fintype.card J : ℝ)) - 1) / (R - 1) := by
  let q := R ^ (1 / (Fintype.card J : ℝ))
  have hq : 1 < q ∧ q ^ Fintype.card J = R := step_spec Fintype.card_pos hR
  have hq0 := zero_lt_one.trans hq.1
  have hR' := sub_pos.mpr hR
  let f (j : J) := 1 + (R - 1) * m j
  have hf (j : J) : 0 < f j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hR'.le (hm j))
  constructor
  · intro ht
    have hsum : ∑ j, f j = (Fintype.card J : ℝ) * q := by
      dsimp only [f]
      rw [sum_add_distrib, ← mul_sum, hs, B_eq Fintype.card_pos hR, sum_const, card_univ,
        nsmul_eq_mul, mul_left_comm (R - 1), mul_div_cancel₀ _ hR'.ne']
      dsimp only [q]
      ring
    have htangent : ∑ j, (f j / q - 1) = 0 := by
      rw [sum_sub_distrib, ← sum_div, hsum, mul_div_cancel_right₀ _ hq0.ne',
        sum_const, card_univ, nsmul_eq_mul, mul_one, sub_self]
    have hlog : 0 ≤ ∑ j, Real.log (f j / q) := by
      simp only [Real.log_div (hf _).ne' hq0.ne', sum_sub_distrib, sum_const, card_univ,
        nsmul_eq_mul, sub_nonneg]
      rw [← Real.log_prod univ f (fun j _ => (hf j).ne'), ← Real.log_pow, hq.2]
      exact Real.log_le_log (zero_lt_one.trans hR) ht
    intro j
    have he : f j / q = 1 := by
      by_contra hn
      have hlt : ∑ k, Real.log (f k / q) < ∑ k, (f k / q - 1) :=
        sum_lt_sum (fun k _ => Real.log_le_sub_one_of_pos (div_pos (hf k) hq0))
          ⟨j, mem_univ _, Real.log_lt_sub_one_of_pos (div_pos (hf j) hq0) hn⟩
      exact (htangent ▸ hlt : ∑ k, Real.log (f k / q) < 0).not_le hlog
    have hj : 1 + (R - 1) * m j = q := (div_eq_one_iff_eq hq0.ne').mp he
    change m j = (q - 1) / (R - 1)
    rw [eq_div_iff hR'.ne', mul_comm]
    linarith only [hj]
  · intro he
    have factor (j : J) : 1 + (R - 1) * m j = q := by
      rw [he, mul_div_cancel₀ _ hR'.ne', add_sub_cancel]
    simp only [factor, prod_const, card_univ, hq.2, le_refl]

section Equality
variable [Nonempty J] [Fintype I] [Nonempty I] [DecidableEq I]

/-- At the row-count bound feasibility is exactly equal-mass partitioning. -/
theorem rect_at_bound_iff (hR : 1 < R) (hm : ∀ j, 0 < m j)
    (hs : ∑ j, m j = B (Fintype.card I) R) :
    (∃ T : I → J → ℝ, Channel R T ∧ Minima T m) ↔
      ∃ a : J → I, ∀ i, block a m i =
        (R ^ (1 / (Fintype.card I : ℝ)) - 1) / (R - 1) := by
  obtain ⟨u, _, hu, hle, _⟩ := equal_floors (r := Fintype.card I) Fintype.card_pos hR
  have hmass : ∑ j, m j ≤ 1 := (hs.trans hu.symm).trans_le hle
  rw [rect_iff hR, and_iff_right hm, and_iff_right hmass]
  exact exists_congr fun a => product_at_bound_iff hR
    (fun i => show 0 ≤ block a m i from sum_nonneg fun j _ => (hm j).le)
    ((sum_block a m).trans hs)

/-- Uniform floors at the row-count bound would require equal fiber sizes. -/
theorem uniform_divides {c : ℝ} (hR : 1 < R) (hT : Channel R T)
    (hmin : Minima T (fun _ => c)) (hs : (∑ _ : J, c) = B (Fintype.card I) R) :
    Fintype.card I ∣ Fintype.card J := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨i⟩ := ‹Nonempty I›
  have hc : 0 < c := (hT.test_of_min hR hmin).1 j
  obtain ⟨a, ha⟩ := (rect_at_bound_iff hR (fun _ => hc) hs).mp ⟨T, hT, hmin⟩
  let A := univ.filter (fun j => a j = i)
  have he : (Fintype.card J : ℝ) * c = (Fintype.card I : ℝ) * A.card * c := by
    calc
      _ = ∑ _ : J, c := by simp
      _ = ∑ k, block a (fun _ => c) k := (sum_block a _).symm
      _ = ∑ _ : I, block a (fun _ => c) i :=
        sum_congr rfl fun k _ => (ha k).trans (ha i).symm
      _ = _ := by simp [block, A, mul_assoc]
  refine ⟨A.card, ?_⟩
  exact_mod_cast mul_right_cancel₀ hc.ne' he

end Equality

/-- The paper's obstruction: the unrestricted test passes, and the sum is
the sharp two-input bound. Nevertheless no two-input table works. -/
theorem three_letters :
    let m : Fin 3 → ℝ := fun _ => 2 / 9
    (∃ P : Fin 3 → Fin 3 → ℝ, Channel 4 P ∧ Minima P m) ∧
    (∑ j, m j) = B 2 4 ∧
    ¬ ∃ T : Fin 2 → Fin 3 → ℝ, Channel 4 T ∧ Minima T m := by
  intro m
  have hR : (1 : ℝ) < 4 := by norm_num
  have hsum : ∑ j, m j = B 2 4 := by
    obtain ⟨hq, he⟩ := step_spec (r := 2) (by decide) hR
    have h : (4 : ℝ) ^ (1 / (2 : ℕ) : ℝ) = 2 := by nlinarith only [hq, he]
    rw [B_eq (by decide) hR, h]
    norm_num [m]
  refine ⟨(square_iff hR m).mpr ?_, hsum, ?_⟩
  · norm_num [m, prod_const]
  · rintro ⟨T, hT, hmin⟩
    have h := uniform_divides (c := 2 / 9) hR hT hmin (by rwa [Fintype.card_fin])
    rw [Fintype.card_fin, Fintype.card_fin] at h
    exact (by decide : ¬ 2 ∣ 3) h

end FloorRect

#print axioms FloorRect.Channel.test_of_inf
#print axioms FloorRect.square_iff
#print axioms FloorRect.family_iff
#print axioms FloorRect.onto_iff
#print axioms FloorRect.assigned_iff
#print axioms FloorRect.rect_iff
#print axioms FloorRect.one_row_iff
#print axioms FloorRect.B_eq
#print axioms FloorRect.Channel.mass_lower
#print axioms FloorRect.attain
#print axioms FloorRect.sharp
#print axioms FloorRect.product_at_bound_iff
#print axioms FloorRect.rect_at_bound_iff
#print axioms FloorRect.uniform_divides
#print axioms FloorRect.three_letters
