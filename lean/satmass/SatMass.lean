import StrictReply
import WordGrid

/-!
# The finite saturation threshold for shared inputs

The order in (17) tends to infinity with the channel and all dimensions
fixed. Below the threshold we instead use one finite order uniformly over
the entire feasible set. These two steps have different quantifiers.
-/

noncomputable section
open Filter Topology Real ReverseGrid StrictReply
namespace SatMass

variable {n V T : ℕ} {D β : ℝ}

/-- The two frozen developments use the same normalization. -/
theorem same_B (V : ℕ) (D : ℝ) : WordGrid.B V D = B V D := rfl

private theorem tail_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun b : ℝ => 1 - exp (-b * x)) atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hx)
  simpa only [Function.comp_def, id_eq, neg_mul, sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub h

/-- The limit is allowed to be strictly below one. -/
theorem bracket_limit (n T : ℕ) (hV : 0 < V) (hD : 0 < D) :
    Tendsto (bracket n V T D) atTop (𝓝 ((V : ℝ) ^ T / n)) := by
  have hratio : Tendsto (tailRatio V D) atTop (𝓝 1) := by
    have hx := div_pos hD (Nat.cast_pos.mpr hV : 0 < (V : ℝ))
    simpa only [one_div, inv_one] using (tail_limit hx).div (tail_limit hD) one_ne_zero
  simpa only [one_pow, mul_one] using (hratio.pow T).const_mul ((V : ℝ) ^ T / n)

/-- The full right side of (17) converges at every positive list size.
Continuity at the limiting pair uses its nonzero first coordinate. -/
theorem equation17_limit (T : ℕ) (hn : 0 < n) (hV : 0 < V) (hD : 0 < D) :
    Tendsto (fun b : ℝ => B V D ^ T * bracket n V T D b ^ b⁻¹) atTop
      (𝓝 (B V D ^ T)) := by
  have hpos : 0 < (V : ℝ) ^ T / n :=
    div_pos (pow_pos (Nat.cast_pos.mpr hV) T) (Nat.cast_pos.mpr hn)
  have h := (bracket_limit n T hV hD).rpow tendsto_inv_atTop_zero (.inl hpos.ne')
  simpa only [Real.rpow_zero, mul_one] using h.const_mul (B V D ^ T)

variable {I W : Type} [Fintype I] [Nonempty I] [Fintype W]

/-- No restriction on the number of inputs, or on the representation of
the finite output type of a reply. -/
theorem commonMass_lower {P : Channel I W} (hV : 0 < V) (hD : 0 < D)
    (tree : Reply P (List.replicate T (V, D))) :
    B V D ^ T ≤ commonMass P := by
  apply le_of_tendsto (equation17_limit T (Fintype.card_pos (α := I)) hV hD)
  exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hb => equation17 hV hD hb tree

/-- The feasible values in (2) on the fixed alphabet of words. -/
def masses (I : Type) [Fintype I] [Nonempty I] (V T : ℕ) (D : ℝ) : Set ℝ :=
  {m | ∃ P : Channel I (WordGrid.Word (Fin V) T),
    Reply P (List.replicate T (V, D)) ∧ commonMass P = m}

/-- Repetition of one row makes the sum of the minima equal to one. -/
theorem commonMass_identical (P : Channel I W)
    (same : ∀ i k w, (P i).mass w = (P k).mass w) : commonMass P = 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  unfold commonMass
  refine Eq.trans (Finset.sum_congr rfl ?_) (P i).total
  intro w _
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_univ i))
    (Finset.le_inf' _ _ fun k _ => (same i k w).le)

private theorem repeated_label {A : Type} [Fintype A] (C : Channel A A)
    (T : ℕ) (w : WordGrid.Word A T) (i k : I) (u : WordGrid.Word A T) :
    (WordGrid.grid C T (fun _ : I => w) i).mass u =
      (WordGrid.grid C T (fun _ : I => w) k).mass u := by
  induction T with
  | zero => rfl
  | succ t ih =>
    exact congrArg ((C w.1).mass u.1 * ·) (ih w.2 u.2)

/-- A single shared label works for every nonempty list, including one input. -/
theorem one_mem (I : Type) [Fintype I] [Nonempty I] (T : ℕ)
    (hV : 0 < V) (hD : 0 < D) : 1 ∈ masses I V T D := by
  have hword : Nonempty (WordGrid.Word (Fin V) T) := by
    rw [← Fintype.card_pos_iff, WordGrid.card_word, Fintype.card_fin]
    exact pow_pos hV T
  obtain ⟨w⟩ := hword
  have tree := WordGrid.grid_reply (WordGrid.cyclic_bounded hV hD) T (fun _ : I => w)
  rw [Fintype.card_fin] at tree
  exact ⟨_, tree, commonMass_identical _ (repeated_label _ T w)⟩

theorem masses_nonempty (I : Type) [Fintype I] [Nonempty I] (T : ℕ)
    (hV : 0 < V) (hD : 0 < D) : (masses I V T D).Nonempty :=
  ⟨1, one_mem I T hV hD⟩

/-! ## The exponential form of (5) -/

/-- Equation (3) using its hyperbolic sine formula for the grid moment. -/
def K (r : ℕ) (D b : ℝ) : ℝ :=
  b * log (A r D) + log (A r (b * D))

private theorem moment_pos {r : ℕ} {x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < A r x := by
  have hs : ∀ y : ℝ, 0 < y → 0 < sinh y := by
    intro y hy
    rw [Real.sinh_eq]
    exact div_pos (sub_pos.mpr (exp_lt_exp.mpr ((neg_lt_zero.mpr hy).trans hy))) zero_lt_two
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [A, if_neg hx.ne']
  exact div_pos (hs _ (div_pos hx zero_lt_two))
    (mul_pos hr' (hs _ (div_pos hx (mul_pos zero_lt_two hr'))))

/-- Conversion of the product in the frozen fixed-horizon bound. -/
theorem exp_product {r : ℕ} (T : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hD : 0 < D) (hβ : 0 < β) :
    exp (-(log n + T * K r D β) / β) = (n : ℝ) ^ (-β⁻¹) * L r D β ^ T := by
  have hA : (A r D)⁻¹ = exp (-log (A r D)) := by
    rw [exp_neg, exp_log (moment_pos hr hD)]
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn), L, hA,
    Real.rpow_def_of_pos (moment_pos hr (mul_pos hβ hD)), ← exp_add,
    ← exp_nat_mul, ← exp_add]
  congr 1
  unfold K
  field_simp [hβ.ne']
  ring

/-- Equation (5) for the infimum, with the smaller of the two dimensions. -/
theorem equation5 (I : Type) [Fintype I] [Nonempty I] (T : ℕ)
    (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β) :
    exp (-(log (Fintype.card I) + T * K (min (Fintype.card I) V) D β) / β) ≤
      sInf (masses I V T D) := by
  rw [exp_product T Fintype.card_pos (lt_min Fintype.card_pos hV) hD hβ]
  refine le_csInf (masses_nonempty I T hV hD) ?_
  rintro m ⟨P, tree, rfl⟩
  exact SharedReply.fixed_horizon hβ tree

/-! ## Infimum and attainment -/

/-- Allow any finite output type on which the frozen reply predicate holds.
The output type is existentially quantified inside a proposition. -/
def replyMasses (I : Type) [Fintype I] [Nonempty I] (V T : ℕ) (D : ℝ) : Set ℝ :=
  {m | ∃ (W : Type) (_ : Fintype W) (P : Channel I W),
    Reply P (List.replicate T (V, D)) ∧ commonMass P = m}

theorem masses_subset : masses I V T D ⊆ replyMasses I V T D := by
  rintro m ⟨P, tree, rfl⟩
  exact ⟨_, _, P, tree, rfl⟩

/-- A uniform gap survives taking the infimum, even over different output
representations. Pointwise strict inequality would not suffice. -/
theorem sInf_strict {S : Set ℝ} (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D)
    (hfew : Fintype.card I < V ^ T) (hne : S.Nonempty) (hs : S ⊆ replyMasses I V T D) :
    B V D ^ T < sInf S := by
  obtain ⟨c, hc, gap⟩ := uniform_gap Fintype.card_pos hV hT hD hfew
  refine hc.trans_le (le_csInf hne ?_)
  intro m hm
  obtain ⟨W, _, P, tree, rfl⟩ := hs hm
  exact gap I W rfl P tree

/-- Any family containing the canonical word replies and consisting only of
valid replies has the same saturation threshold. We use the construction
only for the implication from cardinality to membership. -/
theorem saturation_between {S : Set ℝ} (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D)
    (includeWords : masses I V T D ⊆ S) (valid : S ⊆ replyMasses I V T D) :
    S.Nonempty ∧ BddBelow S ∧
      (sInf S = B V D ^ T ↔ V ^ T ≤ Fintype.card I) ∧
      (B V D ^ T ∈ S ↔ V ^ T ≤ Fintype.card I) := by
  have hv := Nat.zero_lt_two.trans_le hV
  have hne := (masses_nonempty I T hv hD).mono includeWords
  have lower : ∀ m ∈ S, B V D ^ T ≤ m := by
    intro m hm
    obtain ⟨W, _, P, tree, rfl⟩ := valid hm
    exact commonMass_lower hv hD tree
  have hb : BddBelow S := ⟨_, lower⟩
  have realize : V ^ T ≤ Fintype.card I → B V D ^ T ∈ S := by
    intro hcard
    apply includeWords
    rw [← same_B]
    exact WordGrid.attain hv hD hcard
  have minimize : B V D ^ T ∈ S → sInf S = B V D ^ T :=
    fun hm => le_antisymm (csInf_le hb hm) (le_csInf hne lower)
  have necessary : sInf S = B V D ^ T → V ^ T ≤ Fintype.card I := by
    intro he
    exact le_of_not_gt fun h => (sInf_strict hV hT hD h hne valid).ne he.symm
  exact ⟨hne, hb, ⟨necessary, minimize ∘ realize⟩, ⟨necessary ∘ minimize, realize⟩⟩

/-- Theorem 2, finite threshold for the infimum in (2). -/
theorem saturation (I : Type) [Fintype I] [Nonempty I]
    (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D) :
    (masses I V T D).Nonempty ∧ BddBelow (masses I V T D) ∧
      (sInf (masses I V T D) = B V D ^ T ↔ V ^ T ≤ Fintype.card I) := by
  obtain ⟨hne, hb, he, _⟩ := saturation_between (I := I) hV hT hD (Set.Subset.refl _) masses_subset
  exact ⟨hne, hb, he⟩

/-- An actual channel attains the universal lower bound exactly at and
above the threshold. This is an existence statement. -/
theorem attain_iff (I : Type) [Fintype I] [Nonempty I]
    (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D) :
    (∃ P : Channel I (WordGrid.Word (Fin V) T),
      Reply P (List.replicate T (V, D)) ∧ commonMass P = B V D ^ T) ↔
      V ^ T ≤ Fintype.card I :=
  (saturation_between (I := I) hV hT hD (Set.Subset.refl _) masses_subset).2.2.2

/-- Both equivalences also hold for the union over finite output types. -/
theorem saturation_all (I : Type) [Fintype I] [Nonempty I]
    (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D) :
    (replyMasses I V T D).Nonempty ∧ BddBelow (replyMasses I V T D) ∧
      (sInf (replyMasses I V T D) = B V D ^ T ↔ V ^ T ≤ Fintype.card I) ∧
      (B V D ^ T ∈ replyMasses I V T D ↔ V ^ T ≤ Fintype.card I) :=
  saturation_between hV hT hD masses_subset (Set.Subset.refl _)

/-! ## Boundary cases -/

/-- At length one, the threshold is exactly the alphabet size. -/
theorem one_letter (I : Type) [Fintype I] [Nonempty I] (hV : 2 ≤ V) (hD : 0 < D) :
    sInf (masses I V 1 D) = B V D ↔ V ≤ Fintype.card I := by
  simpa only [pow_one] using (saturation I hV (T := 1) le_rfl hD).2.2

/-- With only one input the whole feasible set is a singleton. -/
theorem one_input (T : ℕ) (hV : 0 < V) (hD : 0 < D) (hn : Fintype.card I = 1) :
    masses I V T D = {1} ∧ sInf (masses I V T D) = 1 := by
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp hn
  have only : ∀ m ∈ masses I V T D, m = 1 := by
    rintro m ⟨P, _, rfl⟩
    exact commonMass_identical P (fun j k w => by rw [hi j, hi k])
  have eq := Set.eq_singleton_iff_unique_mem.mpr ⟨one_mem I T hV hD, only⟩
  exact ⟨eq, by rw [eq, csInf_singleton]⟩

/-- Even above the threshold there are admissible channels strictly above
the floor. A repeated row has mass one at every list size. -/
theorem nonattaining (I : Type) [Fintype I] [Nonempty I]
    (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D) :
    ∃ P : Channel I (WordGrid.Word (Fin V) T),
      Reply P (List.replicate T (V, D)) ∧ B V D ^ T < commonMass P := by
  have hv := Nat.zero_lt_two.trans_le hV
  obtain ⟨P, tree, hm⟩ := one_mem I T hv hD
  refine ⟨P, tree, ?_⟩
  rw [hm]
  have hfew : Fintype.card Unit < V ^ T := by
    rw [Fintype.card_unit]
    exact one_lt_pow (show 1 < V from hV) (Nat.ne_of_gt hT)
  exact (sInf_strict hV hT hD hfew (masses_nonempty Unit T hv hD) masses_subset).trans_eq
    (one_input T hv hD Fintype.card_unit).2

end SatMass
end

#print axioms SatMass.same_B
#print axioms SatMass.bracket_limit
#print axioms SatMass.equation17_limit
#print axioms SatMass.commonMass_lower
#print axioms SatMass.commonMass_identical
#print axioms SatMass.one_mem
#print axioms SatMass.masses_nonempty
#print axioms SatMass.exp_product
#print axioms SatMass.equation5
#print axioms SatMass.masses_subset
#print axioms SatMass.sInf_strict
#print axioms SatMass.saturation_between
#print axioms SatMass.saturation
#print axioms SatMass.attain_iff
#print axioms SatMass.saturation_all
#print axioms SatMass.one_letter
#print axioms SatMass.one_input
#print axioms SatMass.nonattaining
