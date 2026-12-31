import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Real Finset

namespace BalanceStep

variable {J : Type*} [Fintype J] [Nonempty J]

/-- A lower bound on the increment on the positive half-line.
Multiplying by exp (y - x) absorbs the entire linear increment of the log. -/
private theorem slope (c x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    (1 + c) * (y - x) ≤
      (log (exp y - 1) + c * y) - (log (exp x - 1) + c * x) := by
  have hp : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have hm : exp (y - x) * (exp x - 1) ≤ exp y - 1 := by
    rw [mul_sub, mul_one, ← exp_add, sub_add_cancel]
    exact sub_le_sub_left (one_le_exp (sub_nonneg.mpr hxy)) _
  have hl := log_le_log (mul_pos (exp_pos _) hp) hm
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at hl
  linarith only [hl]

/-- Strong monotonicity on positive inputs, in the form needed for summation. -/
theorem monotone_dot (c x y : ℝ) (hc : 0 ≤ c) (hx : 0 < x) (hy : 0 < y) :
    (1+c) * (x-y)^2 ≤ (x-y) * ((log (exp x-1)+c*x) - (log (exp y-1)+c*y)) := by
  -- The increment estimate itself holds for any real linear coefficient.
  clear hc
  rcases le_total y x with h | h
  · linarith only [mul_le_mul_of_nonneg_left (slope c y x hy h) (sub_nonneg.mpr h)]
  · linarith only [mul_le_mul_of_nonneg_left (slope c x y hx h) (sub_nonneg.mpr h)]


/-- A strictly increasing family with a common target has a continuous
solution whenever each section is continuous and brackets the target.
At any fixed test point the sign of the residual locates the solution. -/
private theorem continuousLevel {X : Type*} [TopologicalSpace X]
    (F : X → ℝ → ℝ) (d : ℝ)
    (hpar : ∀ t, Continuous fun u => F u t)
    (hcont : ∀ u, Continuous (F u))
    (hmono : ∀ u, StrictMono (F u))
    (hlo : ∀ u, ∃ a, F u a ≤ d)
    (hhi : ∀ u, ∃ b, d ≤ F u b) :
    ∃ r : X → ℝ, Continuous r ∧ ∀ u, F u (r u) = d := by
  have hex : ∀ u, ∃ t, F u t = d := fun u =>
    mem_range_of_exists_le_of_exists_ge (hcont u) (hlo u) (hhi u)
  choose r hr using hex
  refine ⟨r, continuous_iff_continuousAt.mpr (fun u => tendsto_order.mpr ⟨?_, ?_⟩), hr⟩
  · intro a ha
    have h : F u a < d := (hmono u ha).trans_eq (hr u)
    exact ((hpar a).continuousAt.eventually_lt continuousAt_const h).mono fun v hv =>
      (hmono v).lt_iff_lt.mp (hv.trans_eq (hr v).symm)
  · intro b hb
    have h : d < F u b := (hr u).symm.trans_lt (hmono u hb)
    exact (continuousAt_const.eventually_lt (hpar b).continuousAt h).mono fun v hv =>
      (hmono v).lt_iff_lt.mp ((hr v).trans_lt hv)


/-- Invert the positive branch without evaluating its logarithm at zero.
For a given t the equivalent equation x = log (exp (t - c*x) + 1)
has a globally increasing residual and a finite bracket. -/
private theorem scalarInverse (c : ℝ) (hc : 0 ≤ c) :
    ∃ r : ℝ → ℝ, Continuous r ∧ StrictMono r ∧
      (∀ t, 0 < r t) ∧ (∀ t, log (exp (r t) - 1) + c * r t = t) ∧
      ∀ x, 0 < x → ∃ t, r t = x := by
  let s (z : ℝ) := log (exp z + 1)
  have hp (z : ℝ) : 0 < exp z + 1 := add_pos (exp_pos z) one_pos
  have hs : Continuous s :=
    (continuous_id.rexp.add continuous_const).log fun z => (hp z).ne'
  have hspos (z : ℝ) : 0 < s z := log_pos (lt_add_of_pos_left 1 (exp_pos z))
  have hsm : Monotone s := fun a b h =>
    log_le_log (hp a) (add_le_add_right (exp_monotone h) 1)
  have hback (z : ℝ) : log (exp (s z) - 1) = z := by
    change log (exp (log (exp z + 1)) - 1) = z
    rw [exp_log (hp z), add_sub_cancel_right, log_exp]
  let F (t x : ℝ) := x - s (t - c * x)
  have hpar (x : ℝ) : Continuous fun t => F t x :=
    continuous_const.sub (hs.comp (continuous_id.sub continuous_const))
  have hcont (t : ℝ) : Continuous (F t) :=
    continuous_id.sub (hs.comp (continuous_const.sub (continuous_const.mul continuous_id)))
  have hm (t : ℝ) : StrictMono (F t) := by
    intro x y hxy
    have h := hsm (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy.le hc) t)
    exact (sub_lt_sub_right hxy _).trans_le (sub_le_sub_left h y)
  have hlo (t : ℝ) : ∃ a, F t a ≤ 0 :=
    ⟨0, sub_nonpos.mpr (hspos _).le⟩
  have hhi (t : ℝ) : ∃ b, 0 ≤ F t b :=
    ⟨s t, sub_nonneg.mpr (hsm (sub_le_self _ (mul_nonneg hc (hspos t).le)))⟩
  obtain ⟨r, hr, heq⟩ := continuousLevel F 0 hpar hcont hm hlo hhi
  have hfix (t : ℝ) : r t = s (t - c * r t) := sub_eq_zero.mp (heq t)
  have hpos (t : ℝ) : 0 < r t := (hspos _).trans_eq (hfix t).symm
  let g (x : ℝ) := log (exp x - 1) + c * x
  have hinv (t : ℝ) : g (r t) = t := by
    have h := hback (t - c * r t)
    rw [← hfix t] at h
    exact eq_sub_iff_add_eq.mp h
  have hg : StrictMonoOn g (Set.Ioi 0) := by
    intro x hx y _ hxy
    have h1 : 0 < 1 + c := add_pos_of_pos_of_nonneg one_pos hc
    exact sub_pos.mp ((mul_pos h1 (sub_pos.mpr hxy)).trans_le (slope c x y hx hxy.le))
  refine ⟨r, hr, ?_, hpos, hinv, ?_⟩
  · intro a b hab
    apply (hg.lt_iff_lt (hpos a) (hpos b)).mp
    rwa [hinv, hinv]
  · intro x hx
    exact ⟨g x, hg.injOn (hpos _) hx (hinv _)⟩


/-- A continuous positive response for every real input vector.
The shared shift normalizes the sum to D. -/
theorem response (D c : ℝ) (hD : 0 < D) (hc : 0 ≤ c) :
    ∃ T : (J → ℝ) → (J → ℝ), Continuous T ∧
      ∀ u, (∀ j, 0 < T u j) ∧ (∑ j, T u j) = D ∧
      ∃ C : ℝ, ∀ j, log (exp (T u j) - 1) + c * T u j = C + u j := by
  obtain ⟨r, hr, hm, hp, hinv, honto⟩ := scalarInverse c hc
  let F (u : J → ℝ) (b : ℝ) := ∑ j, r (b + u j)
  have hpar (b : ℝ) : Continuous fun u => F u b :=
    continuous_finset_sum univ fun j _ => hr.comp (continuous_const.add (continuous_apply j))
  have hcont (u : J → ℝ) : Continuous (F u) :=
    continuous_finset_sum univ fun _ _ => hr.comp (continuous_id.add continuous_const)
  have hmono (u : J → ℝ) : StrictMono (F u) := by
    intro a b hab
    exact sum_lt_sum_of_nonempty univ_nonempty fun j _ => hm (add_lt_add_right hab (u j))
  -- At shift t - u j, coordinate j equals the target mean. Bound all
  -- these shifts simultaneously to bracket the total, including for a singleton.
  have hn : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨t, ht⟩ := honto _ (div_pos hD hn)
  have htotal : (∑ _j : J, r t) = D := by
    rw [sum_const, card_univ, nsmul_eq_mul, ht, mul_div_cancel₀ _ hn.ne']
  have hlo (u : J → ℝ) : ∃ a, F u a ≤ D := by
    obtain ⟨a, ha⟩ := (Set.finite_range fun j => t - u j).bddBelow
    refine ⟨a, le_trans ?_ htotal.le⟩
    exact sum_le_sum fun j _ => hm.monotone (le_sub_iff_add_le.mp (ha (Set.mem_range_self j)))
  have hhi (u : J → ℝ) : ∃ b, D ≤ F u b := by
    obtain ⟨b, hb⟩ := (Set.finite_range fun j => t - u j).bddAbove
    refine ⟨b, le_trans htotal.ge ?_⟩
    exact sum_le_sum fun j _ => hm.monotone (sub_le_iff_le_add.mp (hb (Set.mem_range_self j)))
  obtain ⟨C, hC, hsum⟩ := continuousLevel F D hpar hcont hmono hlo hhi
  refine ⟨fun u j => r (C u + u j), continuous_pi ?_, ?_⟩
  · exact fun j => hr.comp (hC.add (continuous_apply j))
  · exact fun u => ⟨fun _ => hp _, hsum u, C u, fun _ => hinv _⟩

#print axioms response
#print axioms monotone_dot

end BalanceStep
