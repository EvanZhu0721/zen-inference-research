import ColorCoin
import ColorCover
import GateRead

/-!
# Prices attainable by partitions

Both sets below quantify over all finite index spaces. In particular no
fixed bound on the number of seeds is supplied to the lower bound.
-/

noncomputable section
namespace Unread
open Finset ColorCoin
open scoped Classical

variable {Q S Y : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [Fintype Y]

def bill (μ : Law Q) (p : ℝ) (g : Bits Q → ℝ) : ℝ :=
  ∑ x, ((1-p)*μ false x + p*μ true x) * g x

def disjointPrices (μ : Law Q) (p : ℝ) (K : Bits Q → Y → ℝ) : Set ℝ :=
  {z | ∃ (R : Type) (_ : Fintype R) (A : Sampler R Q Y),
    (∀ x, A.law x = K x) ∧ bill μ p A.cost = z}

def fractionalPrices (μ : Law Q) (p : ℝ) (K : Bits Q → Y → ℝ) : Set ℝ :=
  {z | ∃ (I : Type) (_ : Fintype I) (M : I → Mask Q) (a : I → ℝ) (L : I → Y → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∀ x, Fraction.polynomial M a x = 1) ∧
    (∀ i y, 0 ≤ L i y) ∧ (∀ i, ∑ y, L i y = 1) ∧
    (∀ x, Fraction.channel M a L x = K x) ∧ Fraction.cost μ M a p = z}

namespace ColorCoin

/-- A partition always computes a constant function. This permits using
the generic transport identity without assuming it computes the target. -/
def Partition.trivialCode (P : Partition Q) : Color.Code Q where
  tag := fun _ => 0
  cell := P.cell
  ext := fun _ _ => P.cell

theorem Partition.trivial_regular (P : Partition Q) :
    Color.Regular (fun _ => false) P.trivialCode := by
  refine ⟨P.hit, fun x y hy => ⟨rfl, rfl, P.stable x y hy⟩,
    fun _ _ x _ => P.hit x, ?_⟩
  intro b c x y h hy
  have hd : Color.Domain (fun _ => false) P.trivialCode b c y := h
  exact ⟨hd, P.stable x y hy⟩

def Sampler.emitRow (A : Sampler S Q Y) (i : S × Mask Q) (y : Y) : ℝ :=
  if A.emit i.1 i.2 = y then 1 else 0

theorem Sampler.cover_channel (A : Sampler S Q Y) (x : Bits Q) :
    Fraction.channel Prod.snd
      (Color.coverWeight (fun s => (A.part s).trivialCode) A.weight) A.emitRow x =
      A.law x := by
  funext y
  have h := Color.cover_sum (fun s => (A.part s).trivial_regular) A.weight x
    (fun i => A.emitRow i y)
  unfold Fraction.channel M3Coins.output
  simp only [ite_mul, zero_mul]
  rw [show (∑ i, if inside i.2 x then
      Color.coverWeight (fun s => (A.part s).trivialCode) A.weight i * A.emitRow i y
      else 0) = _ from h]
  simp [law, answer, emitRow, Partition.trivialCode]

end ColorCoin

theorem disjoint_subset (μ : Law Q) (p : ℝ) (K : Bits Q → Y → ℝ) :
    disjointPrices μ p K ⊆ fractionalPrices μ p K := by
  rintro z ⟨R, inst, A, hok, rfl⟩
  let P := fun s => (A.part s).trivialCode
  have hr : ∀ s, Color.Regular (fun _ => false) (P s) :=
    fun s => (A.part s).trivial_regular
  refine ⟨R × Mask Q, inferInstance, Prod.snd, Color.coverWeight P A.weight,
    A.emitRow, Color.coverWeight_nonneg A.valid.nn,
    Color.cover_polynomial hr A.valid.total, ?_, ?_, ?_, ?_⟩
  · intro i y
    unfold Sampler.emitRow
    split <;> norm_num
  · intro i
    simp [Sampler.emitRow]
  · intro x
    exact (A.cover_channel x).trans (hok x)
  · exact Color.cover_cost hr A.weight μ p

theorem Certificate.price_lower {μ : Law Q} {F : Price} {C : Mask Q → V}
    {t p : ℝ} {f : Bits Q → Bool} (hc : Certificate μ C F t) (ha : Additive C)
    (hv : Visible F t p) (hf : ∀ b x, μ b x ≠ 0 → f x = b) (K : Bool → Y → ℝ) :
    ∀ z ∈ fractionalPrices μ p (fun x => K (f x)), t * delta K ≤ z := by
  rintro z ⟨I, inst, M, a, L, hn, hm, hl, ht, hok, rfl⟩
  exact hc.fraction_sampling ha hv hf hn hm L hl ht K hok

end Unread

#print axioms Unread.disjoint_subset
#print axioms Unread.Certificate.price_lower
