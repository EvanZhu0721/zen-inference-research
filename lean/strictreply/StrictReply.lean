import SharedReply

/-!
# A uniform strict gap for replies with fewer inputs than words

For (17) in *Common mass for sequences with a shared input*, we apply the
alphabet side of the one-step estimate directly. The prior still has exactly
`card I` atoms, even when this is less than the size of the alphabet.
-/

open Real ReverseGrid
noncomputable section
namespace StrictReply

variable {I W : Type} [Fintype I] [Fintype W] {P : Channel I W}
    {n V T : ℕ} {D β : ℝ}

/-- Local comparison before any exchange of rows and columns. -/
theorem alphabet_weight (p : Law I) (hβ : 0 < β) (hd : Bounded (exp D) P) :
    L (Fintype.card W) D β ≤ Z β p P :=
  le_of_not_gt fun h => SharedReply.no_violation hβ (local_violation p P hβ hd h)

/-- The alphabet-only version of (5). A uniform prior costs one factor per
reply, and the posterior at each prefix is handled by `reply_Z_of`. -/
theorem alphabet_bound [Nonempty I] (hβ : 0 < β)
    (tree : Reply P (List.replicate T (V, D))) :
    (Fintype.card I : ℝ) ^ (-β⁻¹) * L V D β ^ T ≤ commonMass P := by
  refine le_trans ?_ (uniform_Z_le_common P hβ)
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (ReverseGrid.card_pos I) _).le
  let f : ℕ × ℝ → ℝ := fun s => L s.1 s.2 β
  have hz := reply_Z_of (uniform I) β tree f (fun _ => L_nonneg _ _ _)
    (fun p _ _ _ hd => alphabet_weight p hβ hd)
  simpa only [List.map_replicate, List.prod_replicate, f] using hz

/-- The one-letter constant in Theorem 2. -/
def B (V : ℕ) (D : ℝ) : ℝ := V * (exp (D / V) - 1) / (exp D - 1)

/-- The ratio inside the T-th power in (17). -/
def tailRatio (V : ℕ) (D β : ℝ) : ℝ :=
  (1 - exp (-β * (D / V))) / (1 - exp (-β * D))

theorem B_pos (hV : 0 < V) (hD : 0 < D) : 0 < B V D := by
  have hv : 0 < (V : ℝ) := Nat.cast_pos.mpr hV
  exact div_pos (mul_pos hv (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos hD hv))))
    (sub_pos.mpr (one_lt_exp_iff.mpr hD))

private theorem tail_pos {x : ℝ} (hx : 0 < x) (hβ : 0 < β) :
    0 < 1 - exp (-β * x) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) hx))

theorem tailRatio_pos (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β) :
    0 < tailRatio V D β :=
  div_pos (tail_pos (div_pos hD (Nat.cast_pos.mpr hV)) hβ) (tail_pos hD hβ)

/-- Undo the centering in the grid moment using the length transform.
The exponent `1 + β` on the alphabet size contributes the extra factor V. -/
theorem grid_moment (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β) :
    L V D β ^ (-β) = (B V D ^ β * (V * tailRatio V D β))⁻¹ := by
  have hv : 0 < (V : ℝ) := Nat.cast_pos.mpr hV
  have hx := div_pos hD hv
  have h1 : (1 : ℝ) + β ≠ 0 := (add_pos one_pos hβ).ne'
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hD)
  have hf := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [L_power V D hβ, ← SharedReply.grid hβ hD hV, LetterBound.limit,
    Real.div_rpow (LogMeans.f_pos hβ hD).le (mul_pos hv (LogMeans.f_pos hβ hx)).le,
    Real.mul_rpow hv.le (LogMeans.f_pos hβ hx).le,
    LetterBound.power hβ hD, LetterBound.power hβ hx, Real.rpow_one_add' hv.le h1,
    B, tailRatio, Real.div_rpow (mul_pos hv hf).le he.le, Real.mul_rpow hv.le hf.le,
    ← mul_div_assoc (V : ℝ), div_mul_div_comm, inv_div]
  ring

/-- Local factorization valid at every strictly positive finite order. -/
theorem alphabet_factor (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β) :
    L V D β = B V D * (V * tailRatio V D β) ^ β⁻¹ := by
  have hb := B_pos hV hD
  have hr := mul_pos (Nat.cast_pos.mpr hV : 0 < (V : ℝ)) (tailRatio_pos hV hD hβ)
  have hp := mul_pos (Real.rpow_pos_of_pos hb β) hr
  have h := congrArg (fun x : ℝ => x ^ (-β⁻¹)) (grid_moment hV hD hβ)
  dsimp only at h
  rw [← Real.rpow_mul (L_nonneg V D β), neg_mul_neg, mul_inv_cancel hβ.ne',
    Real.rpow_one, Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv,
    Real.mul_rpow (Real.rpow_pos_of_pos hb β).le hr.le, ← Real.rpow_mul hb.le,
    mul_inv_cancel hβ.ne', Real.rpow_one] at h
  exact h

/-- The full bracket in (17), with the actual number of inputs. -/
def bracket (n V T : ℕ) (D β : ℝ) : ℝ :=
  (V : ℝ) ^ T / n * tailRatio V D β ^ T

/-- Exact conversion of the lower bound, before choosing an order. -/
theorem factorization (hn : 0 < n) (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β) :
    (n : ℝ) ^ (-β⁻¹) * L V D β ^ T =
      B V D ^ T * bracket n V T D β ^ β⁻¹ := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr := mul_pos (Nat.cast_pos.mpr hV : 0 < (V : ℝ)) (tailRatio_pos hV hD hβ)
  rw [alphabet_factor hV hD hβ, mul_pow, ← Real.rpow_mul_natCast hr.le,
    mul_comm β⁻¹ (T : ℝ), Real.rpow_natCast_mul hr.le, bracket,
    div_mul_eq_mul_div, ← mul_pow, Real.div_rpow (pow_pos hr T).le hn'.le,
    Real.rpow_neg hn'.le, div_eq_mul_inv]
  ring

/-- Equation (17) for all input counts, without a comparison between n and V. -/
theorem equation17 [Nonempty I] (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β)
    (tree : Reply P (List.replicate T (V, D))) :
    B V D ^ T * bracket (Fintype.card I) V T D β ^ β⁻¹ ≤ commonMass P := by
  rw [← factorization Fintype.card_pos hV hD hβ]
  exact alphabet_bound hβ tree

/-! ## Choosing a finite order

Write a = 1 - n / V^T. It suffices to make T exp(-β D / V) < a.
The extra 1 inside the logarithm enforces strictness even at the cutoff.
-/

def cutoff (n V T : ℕ) (D : ℝ) : ℝ :=
  log (1 + (T : ℝ) / (1 - (n : ℝ) / (V : ℝ) ^ T)) / (D / V)

private theorem slack_pos (hV : 0 < V) (hfew : n < V ^ T) :
    0 < 1 - (n : ℝ) / (V : ℝ) ^ T := by
  have hp := pow_pos (Nat.cast_pos.mpr hV : 0 < (V : ℝ)) T
  apply sub_pos.mpr
  apply (div_lt_one hp).mpr
  exact_mod_cast hfew

theorem cutoff_pos (hV : 0 < V) (hT : 0 < T) (hD : 0 < D) (hfew : n < V ^ T) :
    0 < cutoff n V T D :=
  div_pos (Real.log_pos (lt_add_of_pos_right _
    (div_pos (Nat.cast_pos.mpr hT) (slack_pos hV hfew))))
    (div_pos hD (Nat.cast_pos.mpr hV))

/-- One-sided estimate at every order at least the explicit cutoff. -/
theorem tail_small (hV : 0 < V) (hT : 0 < T) (hD : 0 < D) (hfew : n < V ^ T)
    (hβ : cutoff n V T D ≤ β) :
    (T : ℝ) * exp (-β * (D / V)) < 1 - (n : ℝ) / (V : ℝ) ^ T := by
  let a := 1 - (n : ℝ) / (V : ℝ) ^ T
  have ha : 0 < a := slack_pos hV hfew
  have hx := div_pos hD (Nat.cast_pos.mpr hV : 0 < (V : ℝ))
  have ht : 0 < (T : ℝ) / a := div_pos (Nat.cast_pos.mpr hT) ha
  have hlog : log (1 + (T : ℝ) / a) ≤ β * (D / V) := (div_le_iff hx).mp hβ
  have he := exp_le_exp.mpr hlog
  rw [exp_log (add_pos one_pos ht)] at he
  have h := (lt_add_of_pos_left ((T : ℝ) / a) one_pos).trans_le he
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_lt_iff (exp_pos _)]
  exact (div_lt_iff' ha).mp h

/-- Bernoulli's inequality only needs the numerator of the ratio.
The denominator lies in (0,1), so dropping it gives a lower bound. -/
theorem tail_power (hV : 0 < V) (hD : 0 < D) (hβ : 0 < β) :
    1 - T * exp (-β * (D / V)) ≤ tailRatio V D β ^ T := by
  have hp := tail_pos (div_pos hD (Nat.cast_pos.mpr hV : 0 < (V : ℝ))) hβ
  have hden : 1 - exp (-β * D) ≤ 1 := sub_le_self _ (exp_pos _).le
  have hnum : 1 - exp (-β * (D / V)) ≤ tailRatio V D β :=
    (le_div_iff (tail_pos hD hβ)).mpr (mul_le_of_le_one_right hp.le hden)
  refine le_trans ?_ (pow_le_pow_left hp.le hnum T)
  have h := one_add_mul_le_pow (a := -exp (-β * (D / V))) (by linarith only [hp]) T
  simpa only [mul_neg, sub_eq_add_neg] using h

/-- In particular the bracket exceeds one at the cutoff itself. -/
theorem bracket_gt_one (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) (hD : 0 < D)
    (hfew : n < V ^ T) (hβ : cutoff n V T D ≤ β) :
    1 < bracket n V T D β := by
  have hp := pow_pos (Nat.cast_pos.mpr hV : 0 < (V : ℝ)) T
  have hs := tail_small hV hT hD hfew hβ
  have hb := (cutoff_pos hV hT hD hfew).trans_le hβ
  rw [bracket, div_mul_eq_mul_div, lt_div_iff (Nat.cast_pos.mpr hn : 0 < (n : ℝ)),
    one_mul, ← div_lt_iff' hp]
  refine lt_of_lt_of_le ?_ (tail_power (T := T) hV hD hb)
  linarith only [hs]

/-- The analytic improvement depends only on the parameters and the order. -/
theorem strict_factor (hn : 0 < n) (hV : 0 < V) (hT : 0 < T) (hD : 0 < D)
    (hfew : n < V ^ T) (hβ : cutoff n V T D ≤ β) :
    B V D ^ T < B V D ^ T * bracket n V T D β ^ β⁻¹ := by
  have hb := (cutoff_pos hV hT hD hfew).trans_le hβ
  exact lt_mul_of_one_lt_right (pow_pos (B_pos hV hD) T)
    (Real.one_lt_rpow (bracket_gt_one hn hV hT hD hfew hβ) (inv_pos.mpr hb))

/-- Strict necessity in Theorem 2. The lower bound is chosen before the
input type, the output type, the channel and its reply tree. -/
theorem uniform_gap (hn : 0 < n) (hV : 2 ≤ V) (hT : 1 ≤ T) (hD : 0 < D)
    (hfew : n < V ^ T) :
    ∃ c : ℝ, B V D ^ T < c ∧
      ∀ (I W : Type) [Fintype I] [Fintype W] [Nonempty I], Fintype.card I = n →
        ∀ P : Channel I W, Reply P (List.replicate T (V, D)) → c ≤ commonMass P := by
  have hv : 0 < V := lt_of_lt_of_le Nat.zero_lt_two hV
  have hb := cutoff_pos hv hT hD hfew
  let b := cutoff n V T D
  refine ⟨B V D ^ T * bracket n V T D b ^ b⁻¹, strict_factor hn hv hT hD hfew le_rfl, ?_⟩
  intro I W _ _ _ hcard P tree
  simpa only [hcard] using equation17 hv hD hb tree

end StrictReply
end

#print axioms StrictReply.alphabet_bound
#print axioms StrictReply.factorization
#print axioms StrictReply.equation17
#print axioms StrictReply.bracket_gt_one
#print axioms StrictReply.strict_factor
#print axioms StrictReply.uniform_gap
