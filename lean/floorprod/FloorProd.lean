import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Probability floors under a pairwise cross-ratio bound

The graph estimate is a deterministic induction with two weights per vertex.
A log-envelope argument then selects a single label valid for every row.
-/

open Finset

namespace FloorProd

variable {ι Ω : Type*}

/-- A homogeneous form of the weighted graph inequality. The first product
accounts for the empty set. Each summand allows one distinguished vertex. -/
theorem graph_bound [DecidableEq ι] (s : Finset ι) (t : ι → ι → ℝ)
    (ht : ∀ j k, 0 ≤ t j k) (hpair : ∀ j k, t j k + t k j ≤ 1)
    (b x : ι → ℝ) (hb : ∀ k, 0 ≤ b k) (hx : ∀ k, 0 ≤ x k) :
    (∏ k ∈ s, b k) + (∑ j ∈ s, x j * ∏ k ∈ s.erase j, (b k + t j k * x k))
      ≤ ∏ k ∈ s, (b k + x k) := by
  have ht1 (j k) : t j k ≤ 1 := (le_add_of_nonneg_right (ht k j)).trans (hpair j k)
  induction s using Finset.induction_on generalizing b x with
  | empty => simp
  | @insert i s hi ih =>
    -- Split the old summands by their dependence on the new vertex.
    let F (j : ι) := x j * ∏ k ∈ s.erase j, (b k + t j k * x k)
    have split_sum :
        (∑ j ∈ s, x j * ∏ k ∈ (insert i s : Finset ι).erase j, (b k + t j k * x k))
          = b i * (∑ j ∈ s, F j) + x i * (∑ j ∈ s, t j i * F j) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
      have his : i ∉ s.erase j := fun h => hi (mem_of_mem_erase h)
      rw [erase_insert_of_ne hij, prod_insert his]
      dsimp only [F]
      ring
    -- In the coefficient of x i, transfer a fraction t i k of each x k
    -- to its base weight. This preserves b k + x k and enlarges every
    -- factor in a product belonging to a remaining vertex.
    let B (k : ι) := b k + t i k * x k
    let X (k : ι) := (1 - t i k) * x k
    have hB (k) : 0 ≤ B k := add_nonneg (hb k) (mul_nonneg (ht i k) (hx k))
    have hX (k) : 0 ≤ X k := mul_nonneg (sub_nonneg.mpr (ht1 i k)) (hx k)
    have total (k) : B k + X k = b k + x k := by dsimp only [B, X]; ring
    have part : (∏ k ∈ s, B k) + (∑ j ∈ s, t j i * F j) ≤ ∏ k ∈ s, (b k + x k) := by
      have h := ih B X hB hX
      simp only [total] at h
      refine le_trans (add_le_add_left (sum_le_sum ?_) _) h
      intro j _
      dsimp only [F]
      rw [← mul_assoc]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr (hpair j i)) (hx j))
        (prod_le_prod ?_ ?_) (prod_nonneg ?_) (hX j)
      · exact fun k _ => add_nonneg (hb k) (mul_nonneg (ht j k) (hx k))
      · intro k _
        dsimp only [B, X]
        linarith only [mul_nonneg (sub_nonneg.mpr (ht1 j k)) (mul_nonneg (ht i k) (hx k))]
      · exact fun k _ => add_nonneg (hb k) (mul_nonneg (ht j k) (hx k))
    rw [prod_insert hi, sum_insert hi, erase_insert hi, split_sum, prod_insert hi, add_mul]
    refine le_trans (le_of_eq ?_) (add_le_add
      (mul_le_mul_of_nonneg_left (ih b x hb hx) (hb i))
      (mul_le_mul_of_nonneg_left part (hx i)))
    dsimp only [F, B]
    ring

/-- Take the supremum separately for each ordered pair. A fixed reference
row bounds all the differences, even for an infinite row type. -/
theorem log_envelope [Nonempty Ω] (u : Ω → ι → ℝ) (D : ℝ)
    (hd : ∀ p q i j, (u p j - u p i) + (u q i - u q j) ≤ D) :
    ∃ L : ι → ι → ℝ, (∀ p i j, u p j - u p i ≤ L i j) ∧
      (∀ i, L i i = 0) ∧ (∀ i j k, L i k ≤ L i j + L j k) ∧
      (∀ j k, L j k + L k j ≤ D) := by
  obtain ⟨q₀⟩ := ‹Nonempty Ω›
  let L (i j : ι) := ⨆ p, u p j - u p i
  have major (p : Ω) (i j : ι) : u p j - u p i ≤ L i j := by
    refine le_ciSup (f := fun q => u q j - u q i) ?_ p
    refine ⟨D - (u q₀ i - u q₀ j), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact le_sub_iff_add_le.mpr (hd q q₀ i j)
  refine ⟨L, major, ?_, ?_, ?_⟩
  · intro i
    simp [L]
  · intro i j k
    refine ciSup_le fun p => ?_
    linarith only [major p i j, major p j k]
  · intro j k
    refine le_sub_iff_add_le.mp (ciSup_le fun p => ?_)
    rw [le_sub_iff_add_le, add_comm]
    refine le_sub_iff_add_le.mp (ciSup_le fun q => ?_)
    linarith only [hd p q j k]

/-- The chord of the exponential between zero and log (1 + x). -/
theorem exp_chord {t x : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hx : 0 ≤ x) :
    Real.exp (t * Real.log (1 + x)) ≤ 1 + t * x := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log (1 + x))) (Set.mem_univ 0)
    h0 (sub_nonneg.mpr h1) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_zero, add_zero, Real.exp_zero, Real.exp_log (by linarith : 0 < 1 + x)] at h
  linarith only [h]

variable [Fintype ι] [Nonempty ι]

/-- Select a row by minimizing its weighted sum of directed distances.
The distances may be negative. Only the triangle and round-trip bounds
are used, together with the zero diagonal. -/
theorem exists_small_row (L : ι → ι → ℝ) (D : ℝ) (hD : 0 < D)
    (diag : ∀ i, L i i = 0) (tri : ∀ i j k, L i k ≤ L i j + L j k)
    (diam : ∀ j k, L j k + L k j ≤ D)
    (x : ι → ℝ) (hx : ∀ j, 0 ≤ x j) (hw : (∑ k, Real.log (1 + x k)) = D) :
    ∃ i, 1 + (∑ j, x j * Real.exp (L i j)) ≤ ∏ k, (1 + x k) := by
  classical
  let w (k : ι) := Real.log (1 + x k)
  let a (j : ι) := ∑ k, L j k * w k
  obtain ⟨i, _, hmin⟩ := exists_min_image univ a univ_nonempty
  let t (j k : ι) := (L i j + L j k - L i k) / D
  have ht (j k) : 0 ≤ t j k := div_nonneg (sub_nonneg.mpr (tri i j k)) hD.le
  have hpair (j k) : t j k + t k j ≤ 1 := by
    dsimp only [t]
    rw [← add_div, div_le_iff hD]
    linarith only [diam j k]
  have ht1 (j k) : t j k ≤ 1 := (le_add_of_nonneg_right (ht k j)).trans (hpair j k)
  have row (j) : L i j ≤ ∑ k, t j k * w k := by
    have identity : (∑ k, t j k * w k) * D = L i j * D + a j - a i := by
      calc
        _ = ∑ k, (L i j + L j k - L i k) * w k := by
          rw [sum_mul]
          refine sum_congr rfl fun k _ => ?_
          dsimp only [t]
          rw [mul_right_comm, div_mul_cancel₀ _ hD.ne']
        _ = L i j * D + a j - a i := by
          simp only [sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
          rw [show (∑ k, w k) = D from hw]
    exact le_of_mul_le_mul_right (by rw [identity]; linarith only [hmin j (mem_univ j)]) hD
  have chord (j) : Real.exp (L i j) ≤ ∏ k ∈ univ.erase j, (1 + t j k * x k) := by
    apply le_trans (Real.exp_le_exp.mpr (row j))
    rw [Real.exp_sum]
    have drop := prod_erase_mul univ (fun k => 1 + t j k * x k) (mem_univ j)
    have tjj : t j j = 0 := by simp [t, diag]
    simp only [tjj, zero_mul, add_zero, mul_one] at drop
    rw [drop]
    exact prod_le_prod (fun k _ => (Real.exp_pos _).le)
      (fun k _ => exp_chord (ht j k) (ht1 j k) (hx k))
  refine ⟨i, ?_⟩
  have g := graph_bound univ t ht hpair (fun _ => 1) x (fun _ => zero_le_one) hx
  rw [prod_const_one] at g
  exact le_trans (add_le_add_left (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (chord j) (hx j)) 1) g

variable [Nonempty Ω]

/-- A common label for arbitrary positive rows, even before normalization.
The label is chosen once, before the row p is known. -/
theorem exists_uniform_label (P : Ω → ι → ℝ) (hp : ∀ p j, 0 < P p j)
    (R : ℝ) (hR : 1 < R)
    (cross : ∀ p q i j, P p j * P q i ≤ R * P p i * P q j)
    (x : ι → ℝ) (hx : ∀ j, 0 < x j) (hprod : (∏ j, (1 + x j)) = R) :
    ∃ i, ∀ p, x i * (∑ j, P p j) ≤ (R - 1) * P p i := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let u (p : Ω) (j : ι) := Real.log (P p j) - Real.log (x j)
  have hd (p q : Ω) (i j : ι) :
      (u p j - u p i) + (u q i - u q j) ≤ Real.log R := by
    have h := Real.log_le_log (mul_pos (hp p j) (hp q i)) (cross p q i j)
    rw [Real.log_mul (hp p j).ne' (hp q i).ne',
        Real.log_mul (mul_pos hR0 (hp p i)).ne' (hp q j).ne',
        Real.log_mul hR0.ne' (hp p i).ne'] at h
    dsimp only [u]
    linarith only [h]
  obtain ⟨L, major, diag, tri, diam⟩ := log_envelope u (Real.log R) hd
  have hw : (∑ k, Real.log (1 + x k)) = Real.log R := by
    rw [← Real.log_prod univ (fun k => 1 + x k) (fun k _ => (add_pos zero_lt_one (hx k)).ne'),
      hprod]
  obtain ⟨i, hi⟩ := exists_small_row L _ (Real.log_pos hR) diag tri diam x
    (fun j => (hx j).le) hw
  rw [hprod] at hi
  refine ⟨i, fun p => ?_⟩
  have hu (j) : Real.exp (u p j) = P p j / x j := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_log (hp p j), Real.exp_log (hx j)]
  calc
    _ ≤ (∑ j, x j * Real.exp (L i j)) * P p i := by
      rw [mul_sum, sum_mul]
      refine sum_le_sum fun j _ => ?_
      have h := Real.exp_le_exp.mpr (major p i j)
      rw [Real.exp_sub, hu j, hu i, div_le_iff (div_pos (hp p i) (hx i)),
        ← mul_div_assoc, div_le_div_iff (hx j) (hx i)] at h
      linarith only [h]
    _ ≤ (R - 1) * P p i := mul_le_mul_of_nonneg_right (by linarith only [hi]) (hp p i).le

/-- If the product is too small, a common positive shift of all entries
hits the desired product exactly. This requires no division by a floor. -/
theorem exists_shift (a : ι → ℝ) (ha : ∀ j, 0 ≤ a j) (R : ℝ) (hR : 1 < R)
    (hlt : (∏ j, (1 + a j)) < R) :
    ∃ d : ℝ, 0 < d ∧ (∏ j, (1 + (a j + d))) = R := by
  classical
  let f (d : ℝ) := ∏ j, (1 + (a j + d))
  have cont : Continuous f := by
    apply continuous_finset_prod
    exact fun j _ => continuous_const.add (continuous_const.add continuous_id)
  have lo : f 0 < R := by simpa [f] using hlt
  have hi : R ≤ f R := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have rest : (∏ _ ∈ univ.erase i, (1 : ℝ)) ≤ ∏ j ∈ univ.erase i, (1 + (a j + R)) :=
      prod_le_prod (fun _ _ => zero_le_one) (fun j _ => by linarith [ha j])
    rw [prod_const_one] at rest
    dsimp only [f]
    rw [← prod_erase_mul univ _ (mem_univ i)]
    exact le_trans (by linarith [ha i] : R ≤ 1 + (a i + R))
      (le_mul_of_one_le_left (by linarith [ha i]) rest)
  obtain ⟨d, hd, heq⟩ := intermediate_value_Icc (zero_lt_one.trans hR).le cont.continuousOn
    (show R ∈ Set.Icc (f 0) (f R) from ⟨lo.le, hi⟩)
  exact ⟨d, lt_of_le_of_ne hd.1 (fun e => lo.ne (e.symm ▸ heq)), heq⟩

/-- Product bound for the actual column infima of any nonempty family of
strictly positive probability vectors on a finite, nonempty alphabet. -/
theorem floor_product (P : Ω → ι → ℝ) (hp : ∀ p j, 0 < P p j)
    (mass : ∀ p, (∑ j, P p j) = 1) (R : ℝ) (hR : 1 < R)
    (cross : ∀ p q i j, P p j * P q i ≤ R * P p i * P q j) :
    R ≤ ∏ j, (1 + (R - 1) * ⨅ p, P p j) := by
  let a (j : ι) := (R - 1) * ⨅ p, P p j
  have hr : 0 < R - 1 := sub_pos.mpr hR
  have ha (j) : 0 ≤ a j := mul_nonneg hr.le (le_ciInf fun p => (hp p j).le)
  by_contra! hlt
  obtain ⟨d, hd, heq⟩ := exists_shift a ha R hR hlt
  obtain ⟨i, hi⟩ := exists_uniform_label P hp R hR cross (fun j => a j + d)
    (fun j => add_pos_of_nonneg_of_pos (ha j) hd) heq
  have lower : (a i + d) / (R - 1) ≤ ⨅ p, P p i := by
    refine le_ciInf fun p => (div_le_iff hr).mpr ?_
    simpa only [mass, mul_one, mul_comm (P p i)] using hi p
  have impossible : a i + d ≤ a i := by
    rw [div_le_iff hr, mul_comm _ (R - 1)] at lower
    exact lower
  linarith only [impossible, hd]

/-- The finite corollary uses the finite minimum operator explicitly. -/
theorem floor_product_finite [Fintype Ω] (P : Ω → ι → ℝ) (hp : ∀ p j, 0 < P p j)
    (mass : ∀ p, (∑ j, P p j) = 1) (R : ℝ) (hR : 1 < R)
    (cross : ∀ p q i j, P p j * P q i ≤ R * P p i * P q j) :
    R ≤ ∏ j, (1 + (R - 1) * univ.inf' univ_nonempty (fun p => P p j)) := by
  simp only [Finset.inf'_univ_eq_ciInf]
  exact floor_product P hp mass R hR cross

/-- Convert a product certificate into the common-mass bound. The tangent
inequality for exp at log R / n supplies the arithmetic-mean step. -/
theorem sum_of_product (m : ι → ℝ) (hm : ∀ j, 0 ≤ m j) (R : ℝ) (hR : 1 < R)
    (cert : R ≤ ∏ j, (1 + (R - 1) * m j)) :
    (Fintype.card ι : ℝ) / (∑ h ∈ range (Fintype.card ι),
      Real.exp (h * Real.log R / Fintype.card ι)) ≤ ∑ j, m j := by
  let n := Fintype.card ι
  let b := Real.log R / n
  let q := Real.exp b
  let f (j : ι) := 1 + (R - 1) * m j
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  have hR0 := zero_lt_one.trans hR
  have hb : (n : ℝ) * b = Real.log R := by
    dsimp only [b]
    rw [mul_comm, div_mul_cancel₀ _ hn.ne']
  have hq : 0 < q - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hR) hn))
  have hf (j) : 0 < f j :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hR.le) (hm j))
  have logs : Real.log R ≤ ∑ j, Real.log (f j) := by
    rw [← Real.log_prod univ f (fun j _ => (hf j).ne')]
    exact Real.log_le_log hR0 cert
  have tangent (j) : (Real.log (f j) - b + 1) * q ≤ f j := by
    have h := Real.add_one_le_exp (Real.log (f j) - b)
    rw [Real.exp_sub, Real.exp_log (hf j)] at h
    exact (le_div_iff (Real.exp_pos b)).mp h
  have mean : (n : ℝ) * q ≤ ∑ j, f j := by
    refine le_trans ?_ (sum_le_sum (fun j _ => tangent j))
    rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
      nsmul_eq_mul, nsmul_eq_mul, mul_one]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos b).le
    change (n : ℝ) ≤ _ - (n : ℝ) * b + n
    rw [hb]
    linarith only [logs]
  have total : (∑ j, f j) = (n : ℝ) + (R - 1) * ∑ j, m j := by
    simp [f, sum_add_distrib, ← mul_sum, n]
  rw [total] at mean
  have geom : (∑ h ∈ range n, q ^ h) * (q - 1) = R - 1 := by
    rw [geom_sum_mul, ← Real.exp_nat_mul, hb, Real.exp_log hR0]
  have hsum : 0 < ∑ h ∈ range n, q ^ h := by
    exact sum_pos (fun _ _ => pow_pos (Real.exp_pos _) _)
      (nonempty_range_iff.mpr Fintype.card_pos.ne')
  have term (h : ℕ) : Real.exp (h * Real.log R / n) = q ^ h := by
    rw [mul_div_assoc, Real.exp_nat_mul]
  change (n : ℝ) / (∑ h ∈ range n, Real.exp (h * Real.log R / n)) ≤ _
  simp only [term]
  apply (div_le_iff hsum).mpr
  apply le_of_mul_le_mul_right _ hq
  rw [mul_assoc, geom]
  linarith only [mean]

/-- The second inequality in (1) for the same family and the same R. -/
theorem floor_sum (P : Ω → ι → ℝ) (hp : ∀ p j, 0 < P p j)
    (mass : ∀ p, (∑ j, P p j) = 1) (R : ℝ) (hR : 1 < R)
    (cross : ∀ p q i j, P p j * P q i ≤ R * P p i * P q j) :
    (Fintype.card ι : ℝ) / (∑ h ∈ range (Fintype.card ι),
      Real.exp (h * Real.log R / Fintype.card ι)) ≤ ∑ j, ⨅ p, P p j :=
  sum_of_product (fun j => ⨅ p, P p j) (fun j => le_ciInf fun p => (hp p j).le)
    R hR (floor_product P hp mass R hR cross)

/-- Testing all rows against one common reference, in both directions,
does not suffice for any R > 1. The two outer rows exchange their entries. -/
theorem reference_only_fails (R : ℝ) (hR : 1 < R) :
    ∃ P : Option Bool → Bool → ℝ, (∀ p j, 0 < P p j) ∧
      (∀ p, (∑ j, P p j) = 1) ∧
      (∀ p q i j, p = none ∨ q = none → P p j * P q i ≤ R * P p i * P q j) ∧
      (∏ j, (1 + (R - 1) * ⨅ p, P p j)) < R := by
  have hr := zero_lt_one.trans hR
  let m := (1 + R)⁻¹
  have hm : 0 < m := inv_pos.mpr (add_pos zero_lt_one hr)
  have total : m + R * m = 1 := by
    rw [← one_add_mul]
    exact mul_inv_cancel (add_pos zero_lt_one hr).ne'
  have gap : m < R * m := lt_mul_of_one_lt_left hm hR
  let P : Option Bool → Bool → ℝ
    | none, _ => 1 / 2
    | some b, j => if b = j then m else R * m
  have bounds (p j) : m ≤ P p j ∧ P p j ≤ R * m := by
    cases p with
    | none => change m ≤ 1 / 2 ∧ 1 / 2 ≤ R * m; constructor <;> linarith only [gap, total]
    | some b => by_cases h : b = j <;> simp [P, h, gap.le]
  have ref (p i j) : P p j * P none i ≤ R * P p i * P none j := by
    have h := (bounds p j).2.trans (mul_le_mul_of_nonneg_left (bounds p i).1 hr.le)
    exact mul_le_mul_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨P, fun p j => hm.trans_le (bounds p j).1, ?_, ?_, ?_⟩
  · intro p
    rw [Fintype.sum_bool]
    cases p with
    | none => norm_num [P]
    | some b => cases b <;> simp [P, total, add_comm (R * m) m]
  · intro p q i j h
    rcases h with rfl | rfl
    · linarith only [ref q j i]
    · exact ref p i j
  · have floor_eq (j) : (⨅ p, P p j) = m := by
      refine le_antisymm ?_ (le_ciInf fun p => (bounds p j).1)
      have below : BddBelow (Set.range (fun p => P p j)) := by
        refine ⟨m, ?_⟩
        rintro _ ⟨p, rfl⟩
        exact (bounds p j).1
      exact (ciInf_le below (some j)).trans_eq (by simp [P])
    rw [Fintype.prod_bool, floor_eq, floor_eq, ← sq]
    calc
      _ = (m + R * m + (R - 1) * m) ^ 2 := by rw [total]
      _ < R * (m + R * m) ^ 2 := by
        linarith only [mul_pos hr (sq_pos_of_pos (sub_pos.mpr gap))]
      _ = R := by rw [total]; ring

#print axioms FloorProd.graph_bound
#print axioms FloorProd.exists_uniform_label
#print axioms FloorProd.floor_product
#print axioms FloorProd.floor_product_finite
#print axioms FloorProd.floor_sum
#print axioms FloorProd.reference_only_fails

end FloorProd
