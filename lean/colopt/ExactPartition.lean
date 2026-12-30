import Prices
import GateSupport
import GateSigns
import GateLower
import ColorTotal

/-!
# Exact prices for sampling from iterated ternary majority

Correctness holds at every input. The price is an expectation under a
mixture of the two hard input laws. The same seed distribution even
attains the stated price at each point of their combined support.
-/

noncomputable section
namespace Unread
open Finset ColorCoin

variable {Y : Type} [Fintype Y]

theorem family_sampler (h : ℕ) (K : Bool → Y → ℝ) (hK : ∀ b, IsLaw (K b)) :
    ∃ A : Sampler (Tape (Addr 3 h) Y) (Addr 3 h) Y,
      (∀ x, A.law x = K (root truth3 h x)) ∧
      ∀ x, Color.good h x → A.cost x = (seq3 0 h).1 * delta K := by
  have hR : Fintype.card (Addr 3 h) ≠ 0 := by rw [card_addr]; positivity
  obtain ⟨A,ho,hc⟩ := realize_uniform hR hK (Color.family_regular h)
  refine ⟨A, fun x => funext (ho x), fun x hx => ?_⟩
  rw [hc, Color.family_average_width h x hx, mul_comm]

theorem bill_constant (h : ℕ) (p c : ℝ) (g : Bits (Addr 3 h) → ℝ)
    (hg : ∀ x, Color.good h x → g x = c) :
    bill (iterLaw w3 h) p g = c := by
  have hb (b : Bool) : (∑ x, iterLaw w3 h b x * g x) = c := by
    calc
      _ = ∑ x, iterLaw w3 h b x * c := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : iterLaw w3 h b x = 0
        · simp only [hx, zero_mul]
        · rw [hg x (iter_good h b x hx)]
      _ = c := by rw [← sum_mul, (iter_prob w3_prob h).total, one_mul]
  unfold bill
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hb]
  ring

/-- The two minima exist and coincide for every finite output alphabet. -/
theorem exact_partition_prices (h : ℕ) (K : Bool → Y → ℝ) (hK : ∀ b, IsLaw (K b))
    {p : ℝ} (hl : 1/3 ≤ p) (hr : p ≤ 2/3) :
    IsLeast (disjointPrices (iterLaw w3 h) p (fun x => K (root truth3 h x)))
      ((seq3 0 h).1 * delta K) ∧
    IsLeast (fractionalPrices (iterLaw w3 h) p (fun x => K (root truth3 h x)))
      ((seq3 0 h).1 * delta K) := by
  obtain ⟨A,ho,hc⟩ := family_sampler h K hK
  have hd : (seq3 0 h).1 * delta K ∈
      disjointPrices (iterLaw w3 h) p (fun x => K (root truth3 h x)) :=
    ⟨Tape (Addr 3 h) Y, inferInstance, A, ho, bill_constant h p _ _ hc⟩
  have hb := (three_cert (k := 0) le_rfl (by norm_num) h).price_lower (K3_add h)
    (three_visible le_rfl (by norm_num) h hl hr) (iter_support support3 h) K
  exact ⟨⟨hd, fun _ hz => hb _ (disjoint_subset _ _ _ hz)⟩,
    ⟨disjoint_subset _ _ _ hd, fun _ hz => hb _ hz⟩⟩

/-- At height two and above the common minimum is strictly below the
cost of every adaptive bit protocol with a nonconstant output channel. -/
theorem protocol_gap {R : Type} [Fintype R] {h : ℕ} (hh : 2 ≤ h)
    {p : ℝ} (hl : 1/3 ≤ p) (hr : p ≤ 2/3)
    (K : Bool → Y → ℝ) (hk : 0 < delta K)
    (A : M3Coins.Protocol R (Addr 3 h) Y)
    (ho : ∀ x, A.channel id x = K (root truth3 h x)) :
    (seq3 0 h).1 * delta K <
      (1-p) * A.average (iterLaw w3 h false) id + p * A.average (iterLaw w3 h true) id := by
  have hs := seq3_strict (k := 0) (l := 1/4) le_rfl (by norm_num) (by norm_num) hh
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hs hk)
  exact (three_cert (k := 1/4) (by norm_num) le_rfl h).protocol_sampling
    (three_visible (by norm_num) le_rfl h hl hr) (iter_support support3 h) A K ho

end Unread

#print axioms Unread.family_sampler
#print axioms Unread.bill_constant
#print axioms Unread.exact_partition_prices
#print axioms Unread.protocol_gap
