import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! E models measures annihilating affine functions, T the ambient signed measures. -/
open Filter
noncomputable section
namespace Reserve
variable {E T : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup T] [Module ℝ T]

structure Model (E T : Type*) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup T] [Module ℝ T] where
  emb : E →ₗ[ℝ] T
  K : Set T
  zero : 0 ∈ K
  add : ∀ {x y}, x ∈ K → y ∈ K → x + y ∈ K
  scale : ∀ {a : ℝ} {x}, 0 < a → x ∈ K → a • x ∈ K
  H : T → ℝ
  hom : ∀ {a : ℝ} {x}, 0 < a → x ∈ K → H (a • x) = a * H x

namespace Model
variable (M : Model E T)

def Quote (v : E) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ a b : T, a ∈ M.K ∧ b ∈ M.K ∧ b - a = M.emb v ∧
    ∀ z ∈ M.K, M.H (z + b) ≤ M.H (z + a) + c

theorem addQuote {u v : E} {c d : ℝ} (hu : M.Quote u c) (hv : M.Quote v d) :
    M.Quote (u + v) (c + d) := by
  obtain ⟨hc, a, b, ha, hb, hu', hu⟩ := hu
  obtain ⟨hd, f, g, hf, hg, hv', hv⟩ := hv
  refine ⟨add_nonneg hc hd, a + f, b + g, M.add ha hf, M.add hb hg, ?_, ?_⟩
  · rw [map_add, ← hu', ← hv']
    abel
  intro z hz
  calc M.H (z + (b + g)) = M.H (z + b + g) := by rw [add_assoc]
    _ ≤ M.H (z + b + f) + d := hv _ (M.add hz hb)
    _ = M.H (z + f + b) + d := by rw [add_right_comm z b f]
    _ ≤ M.H (z + f + a) + c + d := add_le_add_right (hu _ (M.add hz hf)) _
    _ = M.H (z + (a + f)) + (c + d) := by rw [add_right_comm z f a, add_assoc z, add_assoc]

theorem scaleQuote {u : E} {c t : ℝ} (ht : 0 < t) (hu : M.Quote u c) :
    M.Quote (t • u) (t * c) := by
  obtain ⟨hc, a, b, ha, hb, h, hq⟩ := hu
  refine ⟨mul_nonneg ht.le hc, t • a, t • b, M.scale ht ha, M.scale ht hb, ?_, ?_⟩
  · rw [map_smul, ← h, smul_sub]
  intro z hz
  have hi := M.scale (inv_pos.mpr ht) hz
  have hmul := mul_le_mul_of_nonneg_left (hq _ hi) ht.le
  rw [mul_add, ← M.hom ht (M.add hi hb), ← M.hom ht (M.add hi ha),
    smul_add, smul_add, smul_inv_smul₀ ht.ne'] at hmul
  exact hmul

theorem nat_mem {x : T} (hx : x ∈ M.K) (n : ℕ) : n • x ∈ M.K := by
  induction n with
  | zero => simpa using M.zero
  | succ n ih => rw [succ_nsmul]; exact M.add ih hx

theorem repeatQuote {a b x y : T} {c : ℝ} (hx : x ∈ M.K) (hy : y ∈ M.K)
    (h : b - a = y - x) (hq : ∀ z ∈ M.K, M.H (z + b) ≤ M.H (z + a) + c)
    (n : ℕ) (z : T) (hz : z ∈ M.K) :
    M.H (z + n • y + a) ≤ M.H (z + n • x + a) + (n : ℝ) * c := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he : y + a = x + b := by
      rw [add_comm x b, ← sub_eq_sub_iff_add_eq_add]; exact h.symm
    rw [succ_nsmul, succ_nsmul, Nat.cast_succ]
    calc M.H (z + (n • y + y) + a) = M.H (z + n • y + x + b) := by
          rw [← add_assoc z, add_assoc _ y, he, ← add_assoc]
      _ ≤ M.H (z + n • y + x + a) + c := hq _ (M.add (M.add hz (M.nat_mem hy n)) hx)
      _ = M.H (z + x + n • y + a) + c := by rw [add_right_comm z]
      _ ≤ M.H (z + x + n • x + a) + (n : ℝ) * c + c :=
        add_le_add_right (ih _ (M.add hz hx)) _
      _ = M.H (z + (n • x + x) + a) + ((n : ℝ) + 1) * c := by
        rw [add_right_comm z x, add_assoc z, add_mul, one_mul, add_assoc]

/-- This condition is needed only for the desired experiments. -/
def ExactAt (x y : T) : Prop :=
  ∀ {v : E} {c : ℝ}, M.Quote v c → y - x = M.emb v → M.H y - M.H x ≤ c

theorem cancel (limit : ∀ {r x}, r ∈ M.K → x ∈ M.K →
    Tendsto (fun n : ℕ => M.H (r + n • x) / (n : ℝ)) atTop (nhds (M.H x)))
    {x y : T} (hx : x ∈ M.K) (hy : y ∈ M.K) : M.ExactAt x y := by
  intro v c hq h
  obtain ⟨_, a, b, ha, _, hba, hu⟩ := hq
  apply le_of_tendsto_of_tendsto ((limit ha hy).sub (limit ha hx)) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi := M.repeatQuote hx hy (hba.trans h.symm) hu n 0 M.zero
  rw [zero_add, zero_add, add_comm _ a, add_comm (n • x) a] at hi
  change M.H (a + n • y) / (n : ℝ) - M.H (a + n • x) / (n : ℝ) ≤ c
  rw [← sub_div, div_le_iff hp]
  linarith

set_option linter.hashCommand false in
#print axioms cancel

/-- Alternate cancellation without any continuity. The predicate means
that the reserve has the chosen barycenter. The last two inequalities
come from dilution and free collapse at that barycenter. -/
theorem cancelBalanced {x y : T} (hx : x ∈ M.K) (hy : y ∈ M.K)
    (center : T → Prop)
    (correct : ∀ a ∈ M.K, ∃ z ∈ M.K, center (z + a))
    (upper : ∀ r, center r → ∀ n : ℕ,
      M.H (r + n • x) ≤ M.H r + (n : ℝ) * M.H x)
    (lower : ∀ r, center r → ∀ n : ℕ,
      (n : ℝ) * M.H y ≤ M.H (r + n • y)) : M.ExactAt x y := by
  intro v c hq h
  obtain ⟨_, a, b, ha, _, hba, hu⟩ := hq
  obtain ⟨z, hz, hc⟩ := correct a ha
  by_contra! hbad
  have hp : 0 < M.H y - M.H x - c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (M.H (z + a) / (M.H y - M.H x - c))
  have hlt := (div_lt_iff hp).mp hn
  have hi := M.repeatQuote hx hy (hba.trans h.symm) hu n z hz
  rw [add_right_comm z (n • y) a, add_right_comm z (n • x) a] at hi
  linarith only [hlt, hi, upper _ hc n, lower _ hc n]

set_option linter.hashCommand false in
#print axioms cancelBalanced

def price (v : E) := sInf {c | M.Quote v c}

theorem price_le {v : E} {c : ℝ} (h : M.Quote v c) : M.price v ≤ c :=
  csInf_le ⟨0, fun _ ha => ha.1⟩ h


theorem le_price (finite : ∀ v, ∃ c, M.Quote v c) {v : E} {x : ℝ} (hx : ∀ c, M.Quote v c → x ≤ c) : x ≤ M.price v :=
  le_csInf (finite v) hx

theorem addPrice (finite : ∀ v, ∃ c, M.Quote v c) (v w : E) : M.price (v+w) ≤ M.price v + M.price w := by
  rw [← sub_le_iff_le_add]
  apply M.le_price finite
  intro b hb
  rw [sub_le_iff_le_add, add_comm b (M.price w), ← sub_le_iff_le_add]
  apply M.le_price finite
  intro a ha
  rw [sub_le_iff_le_add]
  rw [add_comm a b]
  exact M.price_le (M.addQuote hb ha)

theorem homPrice (finite : ∀ v, ∃ c, M.Quote v c) (a : ℝ) (ha : 0 < a) (v : E) : M.price (a • v) = a * M.price v := by
  apply le_antisymm
  · rw [mul_comm, ← div_le_iff ha]
    apply M.le_price finite
    intro c hc
    rw [div_le_iff ha, mul_comm]
    exact M.price_le (M.scaleQuote ha hc)
  · apply M.le_price finite
    intro c hc
    have h := M.price_le (M.scaleQuote (inv_pos.mpr ha) hc)
    rw [inv_smul_smul₀ ha.ne', ← div_eq_inv_mul, le_div_iff ha, mul_comm] at h
    exact h

theorem support (finite : ∀ v, ∃ c, M.Quote v c) (v : E) :
    ∃ g : E →ₗ[ℝ] ℝ, g v = M.price v ∧ ∀ w c, M.Quote w c → g w ≤ c := by
  have hn (x : E) : 0 ≤ M.price x := M.le_price finite (fun _ h => h.1)
  by_cases hv : v = 0
  · subst v
    refine ⟨0, ?_, fun _ _ h => h.1⟩
    apply le_antisymm (hn _)
    exact M.price_le ⟨le_rfl, 0, 0, M.zero, M.zero, by simp, by simp⟩
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton v (M.price v) hv
  have hf : ∀ x : f.domain, f x ≤ M.price x := by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [LinearPMap.mkSpanSingleton'_apply]
    change t * M.price v ≤ M.price (t • v)
    rcases le_or_lt t 0 with ht | ht
    · exact (mul_nonpos_of_nonpos_of_nonneg ht (hn v)).trans (hn _)
    · rw [M.homPrice finite t ht]
  obtain ⟨g, hg, hle⟩ := exists_extension_of_le_sublinear f M.price
    (M.homPrice finite) (M.addPrice finite) hf
  refine ⟨g, ?_, fun w _ h => (hle w).trans (M.price_le h)⟩
  rw [← f.domain.coe_mk v (Submodule.mem_span_singleton_self _), hg,
      LinearPMap.mkSpanSingleton'_apply_self]

set_option linter.hashCommand false in
#print axioms support

/-- The price is supported at every target by a single linear functional
calibrated simultaneously at all experiments and nonpositive on free moves. -/
theorem representation {I : Type*} (j : I → E) (base law : I → T) (cost : I → ℝ)
    (exactAt : ∀ i, M.ExactAt (base i) (law i))
    (difference : ∀ i, law i - base i = M.emb (j i))
    (value : ∀ i, M.H (law i) - M.H (base i) = cost i)
    (split : ∀ i, M.Quote (j i) (cost i))
    (merge : ∀ i, M.Quote (-j i) 0)
    (jordan : ∀ v, ∃ (i k : I) (t : ℝ), 0 < t ∧ v = t • (j i - j k))
    (target : I) :
    ∃ g : E →ₗ[ℝ] ℝ, g (j target) = cost target ∧
      (∀ i, 0 ≤ g (j i) ∧ g (j i) ≤ cost i) ∧
      (∀ w, M.Quote w 0 → g w ≤ 0) := by
  have finite : ∀ v, ∃ c, M.Quote v c := by
    intro v
    obtain ⟨i, k, t, ht, rfl⟩ := jordan v
    rw [sub_eq_add_neg]
    exact ⟨_, M.scaleQuote ht (M.addQuote (split i) (merge k))⟩
  obtain ⟨g, hg, hle⟩ := M.support finite (j target)
  refine ⟨g, ?_, ?_, fun w => hle w 0⟩
  · rw [hg]
    refine le_antisymm (M.price_le (split target)) (M.le_price finite ?_)
    intro c hc
    rw [← value]
    exact exactAt target hc (difference target)
  · intro i
    have h := hle _ _ (merge i)
    rw [map_neg, neg_nonpos] at h
    exact ⟨h, hle _ _ (split i)⟩

set_option linter.hashCommand false in
#print axioms representation

/-- The same finite rule acts on projected atoms or scalar potentials. -/
structure Grid (D : Type*) where
  size : ℕ
  x : Fin size → D
  weight : Fin size → ℝ

variable {D I : Type*}

def Grid.gap (s : Grid D) (atom : D → E) (p : D) : E :=
  (∑ i, s.weight i • atom (s.x i)) - atom p

theorem Grid.eval (s : Grid D) (atom : D → E) (p : D) (g : E →ₗ[ℝ] ℝ) :
    g (s.gap atom p) = s.gap (fun q => g (atom q)) p := by
  simp only [Grid.gap, map_sub, map_sum, map_smul]

def Jensen (blend : ℝ → D → D → D) (F : D → ℝ) :=
  ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y,
    F (blend t x y) ≤ t * F x + (1 - t) * F y

/-- Recover a potential using two-point disposals and lower/upper finite
grids. Convergence is required only on convex scalar functions. -/
theorem recover (atom : D → E) (blend : ℝ → D → D → D)
    (two : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y,
      M.Quote (atom (blend t x y) - (t • atom x + (1 - t) • atom y)) 0)
    (j : I → E) (mean : I → D) (J : (D → ℝ) → I → ℝ)
    (approx : ∀ i, ∃ lo hi : ℕ → Grid D,
      (∀ n, M.Quote ((lo n).gap atom (mean i) - j i) 0) ∧
      (∀ n, M.Quote (j i - (hi n).gap atom (mean i)) 0) ∧
      ∀ F, Jensen blend F →
        Tendsto (fun n => (lo n).gap F (mean i)) atTop (nhds (J F i)) ∧
        Tendsto (fun n => (hi n).gap F (mean i)) atTop (nhds (J F i)))
    (g : E →ₗ[ℝ] ℝ) (free : ∀ w, M.Quote w 0 → g w ≤ 0) :
    Jensen blend (fun x => g (atom x)) ∧
      ∀ i, J (fun x => g (atom x)) i = g (j i) := by
  have hF : Jensen blend (fun x => g (atom x)) := by
    intro t ht hle x y
    have h := free _ (two t ht hle x y)
    rw [map_sub, map_add, map_smul, map_smul, sub_nonpos] at h
    exact h
  refine ⟨hF, fun i => ?_⟩
  obtain ⟨lo, hi, hlo, hhi, hlim⟩ := approx i
  obtain ⟨hl, hu⟩ := hlim _ hF
  apply le_antisymm
  · apply le_of_tendsto' hl
    intro n
    have h := free _ (hlo n)
    rw [map_sub, Grid.eval, sub_nonpos] at h
    exact h
  · apply ge_of_tendsto' hu
    intro n
    have h := free _ (hhi n)
    rw [map_sub, Grid.eval, sub_nonpos] at h
    exact h

set_option linter.hashCommand false in
#print axioms recover

/-- Joint conclusion for every target. The model-specific inputs are
the tagged split, free disposals, Jordan decomposition, and grids. -/
theorem ups {I : Type*} (j : I → E) (base law : I → T) (cost : I → ℝ)
    (exactAt : ∀ i, M.ExactAt (base i) (law i))
    (difference : ∀ i, law i - base i = M.emb (j i))
    (value : ∀ i, M.H (law i) - M.H (base i) = cost i)
    (split : ∀ i, M.Quote (j i) (cost i))
    (merge : ∀ i, M.Quote (-j i) 0)
    (jordan : ∀ v, ∃ (i k : I) (t : ℝ), 0 < t ∧ v = t • (j i - j k))
    (atom : D → E) (blend : ℝ → D → D → D)
    (two : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ x y,
      M.Quote (atom (blend t x y) - (t • atom x + (1 - t) • atom y)) 0)
    (mean : I → D) (J : (D → ℝ) → I → ℝ)
    (approx : ∀ i, ∃ lo hi : ℕ → Grid D,
      (∀ n, M.Quote ((lo n).gap atom (mean i) - j i) 0) ∧
      (∀ n, M.Quote (j i - (hi n).gap atom (mean i)) 0) ∧
      ∀ F, Jensen blend F →
        Tendsto (fun n => (lo n).gap F (mean i)) atTop (nhds (J F i)) ∧
        Tendsto (fun n => (hi n).gap F (mean i)) atTop (nhds (J F i)))
    (target : I) :
    ∃ F, Jensen blend F ∧ J F target = cost target ∧
      ∀ i, 0 ≤ J F i ∧ J F i ≤ cost i := by
  obtain ⟨g, hg, hall, hfree⟩ := M.representation j base law cost exactAt difference
    value split merge jordan target
  obtain ⟨hc, hJ⟩ := M.recover atom blend two j mean J approx g hfree
  refine ⟨_, hc, (hJ target).trans hg, fun i => ?_⟩
  rw [hJ]
  exact hall i

set_option linter.hashCommand false in
#print axioms ups

end Model
end Reserve
