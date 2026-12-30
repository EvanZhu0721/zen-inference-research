import TernaryGrid
import GridExtension
import Move

/-!
# From the 35 entries to a potential for ternary moves

The two encodings of a row put the factors in different orders. We identify
them before using the certificate, then match the finite sums in the move
model. All conversions after interpolation hold on the full real cube.
-/

noncomputable section

namespace M3Surface

open Zen M3Interp M3Interp.Ternary
open Zen.M3Grid (Knot)
open M3Move (AxisConcave cube shape)
open M3Move.Ternary (J)

section Rows

variable {R : Type} [LinearOrderedCommRing R]

/-- The selected likelihood comes first, including at the minority position. -/
def oriented (b : Bool) (x : R) : R × R := (L b x, L (!b) x)

theorem rowB_eq_charge (h : R → R → R) (a b c : Bool) (x y z : R) :
    rowB h a b c x y z =
      M3Grid.charge h (oriented a x) (oriented b y) (oriented c z) := by
  simp only [rowB, Pi.add_apply, tensor, localScore, M3Grid.charge, oriented,
    mul_comm, mul_left_comm, mul_assoc]

/-- The outside factors retain their original bits in each of the nine terms. -/
theorem bill_eq_rows (h : R → R → R) (x y z : R) :
    bill h x y z = M3Grid.rows (M3Grid.charge h) (M3Grid.L x) (M3Grid.L y) (M3Grid.L z) := by
  simp only [bill, Pi.add_apply, rowB_eq_charge]
  rfl

/-- One identity for the integer tests and the real normalization. -/
theorem payoff_eq_scaled (x y z : R) :
    payoff x y z = M3Grid.scaled (M3Grid.L x) (M3Grid.L y) (M3Grid.L z) := by
  rw [payoff, bill_eq_rows]
  rfl

end Rows

theorem integer_payoff (x y z : ℤ) : payoff x y z = M3Grid.payoff x y z :=
  payoff_eq_scaled x y z

theorem real_payoff (x y z : ℝ) : G x y z = M3Grid.G x y z := by
  rw [← payoff_eq_G, payoff_eq_scaled, M3Grid.scaled_eq]

section Indexing

/-- Extend the five labels to integer arguments. Only the five preimages
specified by `decode_coord` are ever needed by the interpolation. -/
def decode (x : ℤ) : Knot :=
  if x = -7 then .m7 else if x = -1 then .m1 else
  if x = 1 then .p1 else if x = 7 then .p7 else .zero

theorem decode_coord (t : Knot) : decode (M3Grid.coord t) = t := by
  cases t <;> rfl

def label : ℕ → Knot
  | 0 => .m7
  | 1 => .m1
  | 2 => .zero
  | 3 => .p1
  | _ => .p7

theorem coord_label (i : ℕ) : M3Grid.coord (label i) = knot i := by
  match i with
  | 0 | 1 | 2 | 3 | _ + 4 => rfl

theorem point_node (t : Knot) : M3Grid.point t ∈ K.nodes := by
  cases t
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩

variable (v : Knot → Knot → Knot → ℤ)

def reindex : Table := fun x y z => v (decode x) (decode y) (decode z)

theorem reindex_coord (x y z : Knot) :
    reindex v (M3Grid.coord x) (M3Grid.coord y) (M3Grid.coord z) = v x y z := by
  simp only [reindex, decode_coord]

/-- This also checks the floor-based extension in `data` at negative knots. -/
theorem surface_coord (x y z : Knot) :
    surface (reindex v) (M3Grid.point x) (M3Grid.point y) (M3Grid.point z) =
      (v x y z : ℝ) := by
  rw [surface, tri_node _ (point_node x) (point_node y) (point_node z)]
  unfold M3Grid.point
  rw [data_cast, reindex_coord]

/-- Both tests weight each endpoint by the length of the opposite interval. -/
theorem chords_of_slopes (f : ℤ → ℤ)
    (h : M3Grid.Slopes M3Grid.coord (fun t => f (M3Grid.coord t))) : IntChords f := by
  intro i hi
  have cases₃ : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases₃ with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem finite_tests (h : M3Grid.Certificate M3Grid.coord v M3Grid.payoff) :
    IntTests (reindex v) ∧ IntMajorizes (reindex v) ∧ reindex v 0 0 0 = 0 := by
  refine ⟨?_, ?_, h.center⟩
  · intro i _ j _
    rw [← coord_label i, ← coord_label j]
    obtain ⟨hx, hy, hz⟩ := h.lines (label i) (label j)
    refine ⟨chords_of_slopes _ ?_, chords_of_slopes _ ?_, chords_of_slopes _ ?_⟩
    · simpa only [reindex_coord] using hx
    · simpa only [reindex_coord] using hy
    · simpa only [reindex_coord] using hz
  · intro i _ j _ k _
    rw [integer_payoff, ← coord_label i, ← coord_label j, ← coord_label k, reindex_coord]
    exact h.vertex _ _ _

end Indexing

/-- The actual integer certificate discharges all three finite obligations. -/
theorem interpolated :
    SeparatelyConcave K K K (surface (reindex M3Grid.table)) ∧
    Below Grid.domain K K K G (surface (reindex M3Grid.table)) ∧
    surface (reindex M3Grid.table) 0 0 0 = 0 :=
  (M3Interp.Ternary.certificate_iff _).mpr
    (finite_tests M3Grid.table M3Grid.integerCertificate)

section MoveFormulas

/-- Read a three-variable scalar field in the coordinate order used by the tree. -/
def vectorize (f : Field3) (s : J → ℝ) : ℝ := f (s 0) (s 1) (s 2)

theorem move_mass (b : Bool) (s : J → ℝ) :
    M3Move.Ternary.M b (shape 7 s) = vectorize (M b) s := by
  simp only [M3Move.Ternary.M, Fin.sum_univ_three, Fin.prod_univ_three]
  change masses b (s 0) (s 1) (s 2) / 3 = (1 / 3 : ℝ) * masses b (s 0) (s 1) (s 2)
  rw [div_eq_mul_inv, one_div, mul_comm]

/-- The erased product contains precisely the two other child factors.
This works for every assignment of the row bits. -/
theorem move_row (s : J → ℝ) (w : J → Bool) :
    (∑ j : J, M3Move.Ternary.charge (shape 7 s) w j) =
      rowB H (w 0) (w 1) (w 2) (s 0) (s 1) (s 2) := by
  have e₀ : Finset.univ.erase (0 : J) = {1, 2} := by decide
  have e₁ : Finset.univ.erase (1 : J) = {0, 2} := by decide
  have e₂ : Finset.univ.erase (2 : J) = {0, 1} := by decide
  rw [Fin.sum_univ_three, rowB_eq_charge]
  simp only [M3Move.Ternary.charge, e₀, e₁, e₂,
    Finset.prod_insert (show (1 : J) ∉ ({2} : Finset J) by decide),
    Finset.prod_insert (show (0 : J) ∉ ({2} : Finset J) by decide),
    Finset.prod_insert (show (0 : J) ∉ ({1} : Finset J) by decide),
    Finset.prod_singleton]
  rfl

theorem move_bill (s : J → ℝ) :
    M3Move.Ternary.B (shape 7 s) = vectorize B s := by
  rw [M3Move.Ternary.B, Fin.sum_univ_three, move_row, move_row, move_row]
  change bill H (s 0) (s 1) (s 2) / 3 = (1 / 3 : ℝ) * bill H (s 0) (s 1) (s 2)
  rw [div_eq_mul_inv, one_div, mul_comm]

/-- The factor 2250 and the coefficient 131/50 are unchanged on all real inputs. -/
theorem move_G (s : J → ℝ) : M3Move.Ternary.G s = vectorize G s := by
  rw [M3Move.Ternary.G, M3Move.Ternary.gap, M3Move.Ternary.score,
    move_mass, move_mass, move_bill]
  rfl

end MoveFormulas

/-- Separate concavity on any common interval gives the vector Jensen inequality
for a move in just one coordinate. The weights may include zero. -/
theorem axis_of_separate {g : Grid} {r : ℝ} (hd : g.domain = Set.Icc (-r) r)
    {f : Field3} (h : SeparatelyConcave g g g f) : AxisConcave r (vectorize f) := by
  intro j x y hx hy fixed a b ha hb hab
  have mx (i : J) : x i ∈ g.domain := hd.symm ▸ (show x i ∈ Set.Icc (-r) r from hx i)
  have my (i : J) : y i ∈ g.domain := hd.symm ▸ (show y i ∈ Set.Icc (-r) r from hy i)
  have keep (i : J) (hi : i ≠ j) : a * x i + b * y i = x i := by
    rw [← fixed i hi, ← add_mul, hab, one_mul]
  have cases₃ := (show ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 by decide) j
  dsimp only [vectorize]
  rcases cases₃ with rfl | rfl | rfl
  · rw [keep 1 (by decide), keep 2 (by decide), ← fixed 1 (by decide), ← fixed 2 (by decide)]
    exact (h.1 _ (mx 1) _ (mx 2)).2 (mx 0) (my 0) ha hb hab
  · rw [keep 0 (by decide), keep 2 (by decide), ← fixed 0 (by decide), ← fixed 2 (by decide)]
    exact (h.2.1 _ (mx 0) _ (mx 2)).2 (mx 1) (my 1) ha hb hab
  · rw [keep 0 (by decide), keep 1 (by decide), ← fixed 0 (by decide), ← fixed 1 (by decide)]
    exact (h.2.2 _ (mx 0) _ (mx 1)).2 (mx 2) (my 2) ha hb hab

def F := vectorize (surface (reindex M3Grid.table))

theorem F_node (x y z : Knot) :
    F ![M3Grid.point x, M3Grid.point y, M3Grid.point z] = M3Grid.value x y z :=
  surface_coord M3Grid.table x y z

theorem move_integer (x y z : ℤ) :
    M3Move.Ternary.G ![(x : ℝ), (y : ℝ), (z : ℝ)] = (M3Grid.payoff x y z : ℝ) := by
  rw [move_G, M3Grid.payoff_eq_G]
  exact real_payoff _ _ _

/-- All analytic inputs for the move comparison, with equality at the center. -/
theorem surface_properties :
    AxisConcave 7 F ∧ (∀ s, cube 7 s → M3Move.Ternary.G s ≤ F s) ∧ F (fun _ => 0) = 0 := by
  obtain ⟨hc, hg, h₀⟩ := interpolated
  refine ⟨axis_of_separate K_domain hc, ?_, h₀⟩
  intro s hs
  have mem (i : J) : s i ∈ K.domain := by rw [K_domain]; exact hs i
  rw [move_G]
  exact hg _ (mem 0) _ (mem 1) _ (mem 2)

theorem exists_majorant :
    ∃ f : (J → ℝ) → ℝ, AxisConcave 7 f ∧
      (∀ s, cube 7 s → M3Move.Ternary.G s ≤ f s) ∧ f (fun _ => 0) ≤ 0 :=
  ⟨F, surface_properties.1, surface_properties.2.1, surface_properties.2.2.le⟩

/-- Apply the move theorem without any external analytic hypothesis. -/
theorem comparison {Ω : Type*} [Fintype Ω] (P : M3Move.Laws J Ω) (T : M3Move.Tree J Ω) :
    131/50 * T.leaves M3Move.root (fun A => M3Move.Ternary.score (P.ell A)) ≤
      T.leaves M3Move.root (fun A => M3Move.Ternary.B (P.ell A)) := by
  obtain ⟨_, hc, hg, h₀⟩ := exists_majorant
  exact M3Move.Ternary.comparison P T hc hg h₀

section Obstructions

private theorem midway (s : J → ℝ) :
    (1/2 : ℝ) • s + (1/2 : ℝ) • (-s) = (fun _ => 0) := by
  funext i
  simp [mul_neg]

private theorem neg_cube {s : J → ℝ} (h : cube 7 s) : cube 7 (-s) := by
  intro i
  exact ⟨neg_le_neg (h i).2, neg_le.mp (h i).1⟩

/-- Two varying coordinates already defeat Jensen for this interpolant.
The positive endpoint values come from the table itself. -/
theorem two_axis_failure :
    ∃ s : J → ℝ, cube 7 s ∧ cube 7 (-s) ∧ s 1 = (-s) 1 ∧
      F ((1/2 : ℝ) • s + (1/2 : ℝ) • (-s)) < (1/2 : ℝ) * F s + (1/2 : ℝ) * F (-s) := by
  let s : J → ℝ := ![-1, 0, 1]
  have hs : cube 7 s := by norm_num [cube, s, J, Fin.forall_fin_succ]
  have hn : -s = ![1, 0, -1] := by
    apply funext
    norm_num [s, J, Fin.forall_fin_succ]
  have left : F s = 4200 := by
    have h := F_node .m1 .zero .p1
    change _ = ((4200 : ℤ) : ℝ) at h
    simpa [M3Grid.point, M3Grid.coord, s] using h
  have right : F (-s) = 4200 := by
    have h := F_node .p1 .zero .m1
    change _ = ((4200 : ℤ) : ℝ) at h
    rw [hn]
    simpa [M3Grid.point, M3Grid.coord] using h
  refine ⟨s, hs, neg_cube hs, ?_, ?_⟩
  · rw [hn]
    rfl
  · rw [midway, surface_properties.2.2, left, right]
    norm_num

/-- Opposite cube corners force a positive center for every jointly concave
majorant. This bound uses the payoff alone and is independent of the table. -/
theorem joint_origin_bound {f : (J → ℝ) → ℝ}
    (hg : ∀ s, cube 7 s → M3Move.Ternary.G s ≤ f s)
    (hc : ConcaveOn ℝ {s | cube 7 s} f) : 226380 ≤ f (fun _ => 0) := by
  let s : J → ℝ := ![7, 7, -7]
  have hs : cube 7 s := by norm_num [cube, s, J, Fin.forall_fin_succ]
  have hn : -s = ![-7, -7, 7] := by
    apply funext
    norm_num [s, J, Fin.forall_fin_succ]
  have left : M3Move.Ternary.G s = 765576 := by
    have h := move_integer 7 7 (-7)
    change _ = ((765576 : ℤ) : ℝ) at h
    simpa [s] using h
  have right : M3Move.Ternary.G (-s) = -312816 := by
    have h := move_integer (-7) (-7) 7
    change _ = ((-312816 : ℤ) : ℝ) at h
    rw [hn]
    simpa using h
  have h := hc.2 (show s ∈ {x | cube 7 x} from hs)
    (show -s ∈ {x | cube 7 x} from neg_cube hs)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  rw [midway, smul_eq_mul, smul_eq_mul] at h
  linarith only [h, left, right, hg s hs, hg (-s) (neg_cube hs)]

theorem no_joint_majorant {f : (J → ℝ) → ℝ}
    (hg : ∀ s, cube 7 s → M3Move.Ternary.G s ≤ f s) (h₀ : f (fun _ => 0) ≤ 0) :
    ¬ ConcaveOn ℝ {s | cube 7 s} f := by
  intro hc
  exact (by norm_num : ¬ (226380 : ℝ) ≤ 0) ((joint_origin_bound hg hc).trans h₀)

end Obstructions

#print axioms M3Grid.integerCertificate
#print axioms finite_tests
#print axioms interpolated
#print axioms move_G
#print axioms F_node
#print axioms move_integer
#print axioms surface_properties
#print axioms exists_majorant
#print axioms comparison
#print axioms two_axis_failure
#print axioms joint_origin_bound
#print axioms no_joint_majorant

end M3Surface
