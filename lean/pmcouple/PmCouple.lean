import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Coupling by a hypothetical input

Finite real probability laws. A tree index denotes an entire deterministic
strategy. It can be queried at several inputs with the *same* index.
-/
noncomputable section
open scoped BigOperators Classical
namespace PmCouple

/-- A probability law on a finite space, with arbitrary real masses. -/
@[ext] structure Law (I : Type) [Fintype I] where
  mass : I → ℝ
  nonneg : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def expect (p : Law I) (f : I → ℝ) : ℝ := ∑ i, p.mass i * f i

def point (i : I) : Law I where
  mass j := if i = j then 1 else 0
  nonneg j := by dsimp; split <;> norm_num
  total := by simp

def bind (p : Law I) (k : I → Law J) : Law J where
  mass j := p.expect fun i => (k i).mass j
  nonneg j := Finset.sum_nonneg fun i _ => mul_nonneg (p.nonneg i) ((k i).nonneg j)
  total := by
    unfold expect
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, Law.total, mul_one]
    exact p.total

def map (p : Law I) (f : I → J) : Law J := p.bind fun i => point (f i)

theorem mass_map (p : Law I) (f : I → J) (j : J) :
    (p.map f).mass j = ∑ i, if f i = j then p.mass i else 0 := by
  simp [map, bind, expect, point, mul_ite]

theorem positive_image (p : Law I) (f : I → J) {i : I} (hi : 0 < p.mass i) :
    0 < (p.map f).mass (f i) := by
  rw [mass_map]
  have hn : ∀ a ∈ Finset.univ, 0 ≤ (if f a = f i then p.mass a else 0) := by
    intro a _
    split
    · exact p.nonneg a
    · exact le_rfl
  have h := Finset.single_le_sum hn (Finset.mem_univ i)
  rw [if_pos rfl] at h
  exact lt_of_lt_of_le hi h

@[simp] theorem expect_point (i : I) (f : I → ℝ) : (point i).expect f = f i := by
  simp [point, expect, ite_mul]

@[simp] theorem expect_const (p : Law I) (a : ℝ) : p.expect (fun _ => a) = a := by
  simp [expect, ← Finset.sum_mul, p.total]

theorem expect_bind (p : Law I) (k : I → Law J) (f : J → ℝ) :
    (p.bind k).expect f = p.expect fun i => (k i).expect f := by
  simp only [expect, bind, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem expect_map (p : Law I) (g : I → J) (f : J → ℝ) :
    (p.map g).expect f = p.expect fun i => f (g i) := by
  simp [map, expect_bind]

theorem bind_congr (p : Law I) {k l : I → Law J}
    (h : ∀ i, 0 < p.mass i → k i = l i) : p.bind k = p.bind l := by
  ext j
  apply Finset.sum_congr rfl
  intro i _
  rcases (p.nonneg i).eq_or_lt with hz | hp
  · simp [← hz]
  · simp only [h i hp]

@[simp] theorem point_bind (i : I) (k : I → Law J) : (point i).bind k = k i := by
  ext j
  exact expect_point i (fun a => (k a).mass j)

@[simp] theorem bind_const (p : Law I) (q : Law J) : p.bind (fun _ => q) = q := by
  ext j
  exact p.expect_const (q.mass j)

@[simp] theorem bind_point (p : Law I) : p.bind point = p := by
  ext j
  simp [bind, point, expect, mul_ite]

theorem bind_assoc (p : Law I) (k : I → Law J) (l : J → Law K) :
    (p.bind k).bind l = p.bind fun i => (k i).bind l := by
  ext a
  exact p.expect_bind k (fun j => (l j).mass a)

theorem map_bind (p : Law I) (g : I → J) (k : J → Law K) :
    (p.map g).bind k = p.bind fun i => k (g i) := by
  ext a
  exact p.expect_map g (fun j => (k j).mass a)

theorem bind_comm (p : Law I) (q : Law J) (k : I → J → Law K) :
    (p.bind fun i => q.bind (k i)) = q.bind fun j => p.bind fun i => k i j := by
  ext a
  simp only [bind, expect, Finset.mul_sum, mul_left_comm]
  rw [Finset.sum_comm]

/-- At a null event there is no specified conditional distribution. -/
def given (p : Law I) (f : I → J) (fallback : J → Law I) (y : J) : Law I :=
  if h : 0 < (p.map f).mass y then
    { mass := fun i => (if f i = y then p.mass i else 0) / (p.map f).mass y
      nonneg := by
        intro i
        apply div_nonneg _ h.le
        split
        · exact p.nonneg i
        · exact le_rfl
      total := by
        rw [← Finset.sum_div, ← p.mass_map f y]
        exact div_self h.ne' }
  else fallback y

variable (p : Law I) (f : I → J) (b : J → Law I)

theorem given_null {y : J} (h : (p.map f).mass y = 0) :
    p.given f b y = b y := by
  simp [given, h]

/-- A zero row entry kills every contribution, even with an arbitrary fallback. -/
theorem weighted_given (y : J) (i : I) :
    (p.map f).mass y * (p.given f b y).mass i = if f i = y then p.mass i else 0 := by
  rcases ((p.map f).nonneg y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
    split
    next h =>
      rcases (p.nonneg i).eq_or_lt with hi | hi
      · exact hi
      · exact False.elim ((p.positive_image f hi).ne (h.symm ▸ hz))
    · rfl
  · rw [given, dif_pos hp, mul_comm]
    exact div_mul_cancel₀ _ hp.ne'

theorem support_given {y : J} (hy : 0 < (p.map f).mass y) {i : I} :
    0 < (p.given f b y).mass i ↔ f i = y ∧ 0 < p.mass i := by
  rw [given, dif_pos hy]
  by_cases hi : f i = y <;> simp [hi, div_pos_iff_of_pos_right hy]

theorem given_map {y : J} (hy : 0 < (p.map f).mass y) :
    (p.given f b y).map f = point y := by
  refine Eq.trans ?_ ((p.given f b y).bind_const (point y))
  apply bind_congr
  intro i hi
  simp only [((p.support_given f b hy).mp hi).1]

/-- Resampling from the true row reconstructs even the hidden tree index. -/
theorem remix : (p.map f).bind (p.given f b) = p := by
  ext i
  change (∑ y, (p.map f).mass y * (p.given f b y).mass i) = p.mass i
  simp [weighted_given]

/-- Among externally supplied rows supported on feasible events, only the
true row can restore the original law. -/
theorem remix_iff (q : Law J) (hs : ∀ y, 0 < q.mass y → 0 < (p.map f).mass y) :
    q.bind (p.given f b) = p ↔ q = p.map f := by
  constructor
  · intro h
    calc
      q = q.bind point := q.bind_point.symm
      _ = q.bind (fun y => (p.given f b y).map f) := by
        exact q.bind_congr fun y hy => (p.given_map f b (hs y hy)).symm
      _ = (q.bind (p.given f b)).map f := (bind_assoc _ _ _).symm
      _ = p.map f := by rw [h]
  · rintro rfl
    exact p.remix f b

/-- Even an externally supplied channel has no freedom on positive events
if it must both obey the test and restore the primary law. -/
theorem channel_iff (q : Law J) (k : J → Law I) :
    (q.bind k = p ∧ ∀ y, 0 < q.mass y → ∀ i, 0 < (k y).mass i → f i = y) ↔
    (q = p.map f ∧ ∀ y, 0 < q.mass y → k y = p.given f b y) := by
  constructor
  · rintro ⟨hm, hs⟩
    have hq : q = p.map f := by
      rw [← hm, map, bind_assoc]
      refine q.bind_point.symm.trans (q.bind_congr ?_)
      intro y hy
      refine ((k y).bind_const (point y)).symm.trans ((k y).bind_congr ?_)
      intro i hi
      simp only [hs y hy i hi]
    have off (y : J) (i : I) (hne : f i ≠ y) : q.mass y * (k y).mass i = 0 := by
      rcases (q.nonneg y).eq_or_lt with hz | hy
      · rw [← hz, zero_mul]
      rcases ((k y).nonneg i).eq_or_lt with hz | hi
      · rw [← hz, mul_zero]
      exact (hne (hs y hy i hi)).elim
    refine ⟨hq, ?_⟩
    intro y hy
    ext i
    apply mul_left_cancel₀ hy.ne'
    conv_rhs => rw [hq, weighted_given]
    split
    next hf =>
      subst y
      rw [← hm]
      change _ = ∑ a, q.mass a * (k a).mass i
      symm
      exact Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _)
        (fun a _ ha => off a i ha.symm)
    next hf => exact off y i hf
  · rintro ⟨rfl, hk⟩
    refine ⟨((p.map f).bind_congr hk).trans (p.remix f b), ?_⟩
    intro y hy i hi
    rw [hk y hy] at hi
    exact ((p.support_given f b hy).mp hi).1

theorem map_map (p : Law I) (f : I → J) (g : J → K) :
    (p.map f).map g = p.map (fun i => g (f i)) := p.map_bind f _

theorem bind_map (p : Law I) (k : I → Law J) (g : J → K) :
    (p.bind k).map g = p.bind fun i => (k i).map g := p.bind_assoc k _

@[simp] theorem map_point (i : I) (f : I → J) : (point i).map f = point (f i) :=
  point_bind _ _

theorem map_congr (p : Law I) {f g : I → J}
    (h : ∀ i, 0 < p.mass i → f i = g i) : p.map f = p.map g :=
  p.bind_congr fun i hi => congrArg point (h i hi)

/-- Keep the input of a random transition as part of the result. -/
def joint (p : Law I) (k : I → Law J) : Law (I × J) :=
  p.bind fun i => (k i).map (Prod.mk i)

theorem joint_bind (p : Law I) (k : I → Law J) (l : I × J → Law K) :
    (p.joint k).bind l = p.bind fun i => (k i).bind fun j => l (i, j) := by
  simp only [joint, bind_assoc, map_bind]

theorem joint_map (p : Law I) (k : I → Law J) (g : I × J → K) :
    (p.joint k).map g = p.bind fun i => (k i).map fun j => g (i, j) :=
  p.joint_bind k _

@[simp] theorem joint_fst (p : Law I) (k : I → Law J) :
    (p.joint k).map Prod.fst = p := by
  simp [map, joint_bind]

theorem joint_snd (p : Law I) (k : I → Law J) :
    (p.joint k).map Prod.snd = p.bind k := by
  simp [map, joint_bind]

theorem joint_expect (p : Law I) (k : I → Law J) (f : I × J → ℝ) :
    (p.joint k).expect f = p.expect fun i => (k i).expect fun j => f (i, j) := by
  simp only [joint, expect_bind, expect_map]

theorem joint_mass (p : Law I) (k : I → Law J) (i : I) (j : J) :
    (p.joint k).mass (i, j) = p.mass i * (k i).mass j := by
  change (∑ a, p.mass a * ((k a).map (Prod.mk a)).mass (i,j)) = _
  simp [mass_map, ite_and, mul_ite]

theorem joint_pos (p : Law I) (k : I → Law J) (i : I) (j : J) :
    0 < (p.joint k).mass (i, j) ↔ 0 < p.mass i ∧ 0 < (k i).mass j := by
  rw [joint_mass, mul_pos_iff]
  simp only [not_lt_of_ge (p.nonneg i), false_and, or_false]

/-- Relabel both stages of a random transition. The implementation may
use different random seeds for each source state. -/
theorem joint_push {A B : Type} [Fintype A] [Fintype B]
    (p : Law I) (k : I → Law J) (f : I → A) (g : I → J → B) (d : A → Law B)
    (h : ∀ i, 0 < p.mass i → (k i).map (g i) = d (f i)) :
    (p.joint k).map (fun ij => (f ij.1, g ij.1 ij.2)) = (p.map f).joint d := by
  rw [joint_map, joint, map_bind]
  apply p.bind_congr
  intro i hi
  rw [← h i hi, map_map]

end Law

section Protocol

variable {T U V H Y Z : Type} [Fintype T] [Fintype U] [Fintype H]
  [Fintype Y] [Fintype Z]
variable (p : Law T) (q : Law U) (test : V → T → Y) (aux : V → U → Y)
  (word : H → V) (fallback : H → Y → Law T)

/-- The auxiliary and primary tests have identical rows at each legal word. -/
def Compatible : Prop := ∀ v, q.map (aux v) = p.map (test v)

/-- Equation (8) at one history. Only the generated letter and history are
used to redraw the primary tree. The index u is the original auxiliary draw. -/
def pick (uh : U × H) : Law T :=
  p.given (test (word uh.2)) (fallback uh.2) (aux (word uh.2) uh.1)

/-- The actual sequence of random draws. The history generator may depend on
the complete auxiliary tree. Keep the latent variables for the audit. -/
def draw (search : U → Law H) : Law ((U × H) × T) :=
  (q.joint search).joint (pick p test aux word fallback)

/-- Observation retained on type I. -/
def visible (a : (U × H) × T) : H × T := (a.1.2, a.2)

/-- Observation before the conditional draw. -/
def request (uh : U × H) : H × Y := (uh.2, aux (word uh.2) uh.1)

/-- Simulation by three finite random generators. Only local pushforwards
at reachable seed prefixes are specified. The full trace law follows. -/
theorem draw_pushforward {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (search : U → Law H) (src : Law I) (logSeeds : I → Law J)
    (treeSeeds : I × J → Law K) (f : I → U) (g : I → J → H) (l : I × J → K → T)
    (hf : src.map f = q)
    (hg : ∀ i, 0 < src.mass i → (logSeeds i).map (g i) = search (f i))
    (hl : ∀ i, 0 < src.mass i → ∀ j, 0 < (logSeeds i).mass j →
      (treeSeeds (i,j)).map (l (i,j)) = pick p test aux word fallback (f i, g i j)) :
    ((src.joint logSeeds).joint treeSeeds).map
        (fun a => ((f a.1.1, g a.1.1 a.1.2), l a.1 a.2)) =
      draw p q test aux word fallback search := by
  let decode := fun ij : I × J => (f ij.1, g ij.1 ij.2)
  have hlog : (src.joint logSeeds).map decode = q.joint search := by
    rw [← hf]
    exact src.joint_push logSeeds f g search hg
  unfold draw
  rw [← hlog]
  refine (src.joint logSeeds).joint_push treeSeeds decode l _ ?_
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := (src.joint_pos logSeeds i j).mp hij
  exact hl i hi j hj

theorem event_positive (hc : Compatible p q test aux) (v : V) {u : U}
    (hu : 0 < q.mass u) : 0 < (p.map (test v)).mass (aux v u) := by
  rw [← hc v]
  exact q.positive_image (aux v) hu

theorem pick_support (hc : Compatible p q test aux) {u : U} (hu : 0 < q.mass u)
    (h : H) {t : T} :
    0 < (pick p test aux word fallback (u,h)).mass t ↔
      test (word h) t = aux (word h) u ∧ 0 < p.mass t :=
  p.support_given _ _ (event_positive p q test aux hc (word h) hu)

/-- Exact support of the generated trace, including zero-weight indices. -/
theorem trace_support (hc : Compatible p q test aux) (search : U → Law H)
    (u : U) (h : H) (t : T) :
    0 < (draw p q test aux word fallback search).mass ((u,h),t) ↔
      (0 < q.mass u ∧ 0 < (search u).mass h) ∧
      (test (word h) t = aux (word h) u ∧ 0 < p.mass t) := by
  rw [draw, Law.joint_pos, Law.joint_pos]
  by_cases hu : 0 < q.mass u
  · rw [pick_support p q test aux word fallback hc hu]
  · simp [hu]

/-- Any two implementations on null events give the same full trace law. -/
theorem fallback_irrelevant (hc : Compatible p q test aux) (search : U → Law H)
    (other : H → Y → Law T) :
    draw p q test aux word fallback search = draw p q test aux word other search := by
  unfold draw
  simp only [Law.joint, Law.bind_assoc, Law.map_bind]
  apply Law.bind_congr
  intro u hu
  apply Law.bind_congr
  intro h _
  have hp := event_positive p q test aux hc (word h) hu
  simp only [pick, Law.given, dif_pos hp]

/-- Recover the originally requested letter, keeping both the auxiliary
index and the history. Valid even for dependent searches. -/
theorem readback (hc : Compatible p q test aux) (search : U → Law H) :
    (draw p q test aux word fallback search).map
        (fun a => (a.1, test (word a.1.2) a.2)) =
      (q.joint search).map (fun uh => (uh, aux (word uh.2) uh.1)) := by
  rw [draw, Law.joint_map, Law.joint_bind, Law.joint_map]
  apply Law.bind_congr
  intro u hu
  apply Law.bind_congr
  intro h _
  have hp := event_positive p q test aux hc (word h) hu
  have hg := p.given_map (test (word h)) (fallback h) hp
  have he := congrArg (fun r => r.map (Prod.mk (u,h))) hg
  simpa only [Law.map_map, Law.map_point, pick] using he

/-- Exact boundary for type I. The history may depend on the auxiliary
index as long as its joint law with the requested letter is right. No
division by the probability of a history is needed. -/
theorem restore_iff (hc : Compatible p q test aux) (search : U → Law H) (r : Law H) :
    (draw p q test aux word fallback search).map visible = r.joint (fun _ => p) ↔
      (q.joint search).map (request aux word) =
        r.joint (fun h => p.map (test (word h))) := by
  constructor
  · intro h
    have hb := readback p q test aux word fallback hc search
    calc
      _ = ((q.joint search).map (fun uh => (uh, aux (word uh.2) uh.1))).map
            (fun a => (a.1.2, a.2)) := (Law.map_map _ _ _).symm
      _ = ((draw p q test aux word fallback search).map visible).map
            (fun ht => (ht.1, test (word ht.1) ht.2)) := by
              rw [← hb, Law.map_map, Law.map_map]
              rfl
      _ = _ := by
        rw [h, Law.joint_map]
        simp only [Law.joint, Law.map_map]
  · intro h
    let k := fun hy : H × Y => (p.given (test (word hy.1)) (fallback hy.1) hy.2).map
      (Prod.mk hy.1)
    calc
      _ = ((q.joint search).map (request aux word)).bind k := by
        rw [draw, Law.joint_map, Law.map_bind]
        rfl
      _ = _ := by
        rw [h, Law.joint_bind]
        apply r.bind_congr (l := fun i => p.map (Prod.mk i))
        intro i _
        change ((p.map (test (word i))).bind fun y =>
          (p.given (test (word i)) (fallback i) y).map (Prod.mk i)) = _
        rw [← Law.bind_map, Law.remix]

/-- Independent history generation on a fixed type-I instance restores
the joint product law of the history and the *whole* primary tree. -/
theorem restore (hc : Compatible p q test aux) (r : Law H) :
    (draw p q test aux word fallback (fun _ => r)).map visible =
      r.joint (fun _ => p) := by
  apply (restore_iff p q test aux word fallback hc _ r).mpr
  rw [Law.joint_map]
  unfold request
  simp only [Law.map]
  rw [Law.bind_comm]
  simp only [Law.joint, Law.map, Law.bind_assoc, Law.point_bind]
  apply r.bind_congr
  intro h _
  simpa only [Law.map, Law.bind_assoc, Law.point_bind] using
    congrArg (fun law => law.map (Prod.mk h)) (hc (word h))

/-- The downstream consumer can be randomized and can inspect the history. -/
theorem continue_I (hc : Compatible p q test aux) (r : Law H) (k : H → T → Law Z) :
    (draw p q test aux word fallback (fun _ => r)).bind
        (fun a => k a.1.2 a.2) = r.bind fun h => p.bind (k h) := by
  have he := congrArg (fun m => m.bind (fun ht => k ht.1 ht.2))
    (restore p q test aux word fallback hc r)
  simpa only [Law.map_bind, visible, Law.joint_bind] using he

/-- A type-II search may be randomized. Only supported pairs have to
witness the auxiliary answer on the actual word d. -/
def Witnesses (search : U → Law H) (d : V) : Prop :=
  ∀ u, 0 < q.mass u → ∀ h, 0 < (search u).mass h → aux (word h) u = aux d u

theorem replay (hc : Compatible p q test aux) (search : U → Law H)
    (d : V) (hw : Witnesses q aux word search d) :
    (draw p q test aux word fallback search).map
        (fun a => (a.1, test (word a.1.2) a.2)) =
      (q.joint search).map (fun uh => (uh, aux d uh.1)) := by
  rw [readback p q test aux word fallback hc, Law.joint_map, Law.joint_map]
  apply q.bind_congr
  intro u hu
  apply Law.map_congr
  intro h hh
  simp only [hw u hu h hh]

theorem continue_II (hc : Compatible p q test aux) (search : U → Law H)
    (d : V) (hw : Witnesses q aux word search d) (k : U → H → Y → Law Z) :
    (draw p q test aux word fallback search).bind
        (fun a => k a.1.1 a.1.2 (test (word a.1.2) a.2)) =
      q.bind fun u => (search u).bind fun h => k u h (aux d u) := by
  have he := congrArg (fun m => m.bind (fun a => k a.1.1 a.1.2 a.2))
    (replay p q test aux word fallback hc search d hw)
  simpa only [Law.map_bind, Law.joint_bind] using he

/-- The output visible on type I comes from running the primary tree at x,
which need not be any of the representative inputs. -/
theorem output_I (hc : Compatible p q test aux) (r : Law H) (run : T → Y) :
    (draw p q test aux word fallback (fun _ => r)).map (fun a => run a.2) =
      p.map run := by
  simpa only [Law.map, Law.bind_const] using
    continue_I p q test aux word fallback hc r (fun _ t => Law.point (run t))

theorem output_II (hc : Compatible p q test aux) (search : U → Law H)
    (d : V) (hw : Witnesses q aux word search d) :
    (draw p q test aux word fallback search).map
        (fun a => test (word a.1.2) a.2) = q.map (aux d) := by
  simpa only [Law.map, Law.bind_const] using
    continue_II p q test aux word fallback hc search d hw (fun _ _ y => Law.point y)

/-- Select from the legal words using only the deterministic index and
letter. The default is needed only for letters outside this tree's range. -/
def nameWord (v₀ : V) (u : U) (y : Y) : V :=
  if h : ∃ v, aux v u = y then Classical.choose h else v₀

theorem nameWord_iff (v₀ : V) (u : U) (y : Y) :
    aux (nameWord aux v₀ u y) u = y ↔ ∃ v, aux v u = y := by
  refine ⟨fun h => ⟨_, h⟩, fun h => ?_⟩
  rw [nameWord, dif_pos h]
  exact Classical.choose_spec h

/-- A right inverse on legal words suffices to encode them as histories.
The policy receives u and its answer, with no direct access to d. -/
def force (encode : V → H) (v₀ : V) (u : U) (y : Y) : Law H :=
  Law.point (encode (nameWord aux v₀ u y))

theorem force_witnesses (encode : V → H) (he : ∀ v, word (encode v) = v)
    (v₀ d : V) :
    Witnesses q aux word (fun u => force aux encode v₀ u (aux d u)) d := by
  intro u _ h hh
  have hc : encode (nameWord aux v₀ u (aux d u)) = h := by
    by_contra hn
    simp [force, Law.point, hn] at hh
  rw [← hc, he]
  exact (nameWord_iff aux v₀ u _).mpr ⟨d, rfl⟩

end Protocol

section TwoTypes

variable {X V B T U H Y : Type} [Fintype T] [Fintype U] [Fintype H] [Fintype Y]
variable (A : X → B) (D : V → B) (rep : B → X) (τ : B → Law Y)
  (p : Law T) (q : Law U) (primary : X → T → Y) (aux : V → U → Y)
  (word : H → V) (fallback : H → Y → Law T)

/-- The test that defines the conditioning event in (8). -/
def atRep (v : V) : T → Y := primary (rep (D v))

theorem rows_match (hr : ∀ b, A (rep b) = b)
    (hp : ∀ x, p.map (primary x) = τ (A x))
    (hq : ∀ v, q.map (aux v) = τ (D v)) :
    Compatible p q (atRep D rep primary) aux := by
  intro v
  rw [hq, atRep, hp, hr]

/-- One sampling kernel, evaluated under the two different physical reply
semantics. The same conditioning rule is used on both branches. -/
def delivered (independent : X → Law H) (plan : V → U → Law H) :
    X ⊕ V → Law Y
  | .inl x =>
    (draw p q (atRep D rep primary) aux word fallback (fun _ => independent x)).map
      (fun a => primary x a.2)
  | .inr d =>
    (draw p q (atRep D rep primary) aux word fallback (plan d)).map
      (fun a => atRep D rep primary (word a.1.2) a.2)

theorem both_types (hr : ∀ b, A (rep b) = b)
    (hp : ∀ x, p.map (primary x) = τ (A x))
    (hq : ∀ v, q.map (aux v) = τ (D v))
    (independent : X → Law H) (plan : V → U → Law H)
    (hw : ∀ d, Witnesses q aux word (plan d) d) (i : X ⊕ V) :
    delivered D rep p q primary aux word fallback independent plan i =
      τ (Sum.elim A D i) := by
  have hc := rows_match A D rep τ p q primary aux hr hp hq
  cases i with
  | inl x =>
    exact (output_I p q _ aux word fallback hc (independent x) (primary x)).trans (hp x)
  | inr d =>
    exact (output_II p q _ aux word fallback hc (plan d) d (hw d)).trans (hq d)

/-- A generated input may be correlated with arbitrary retained context.
After observing the output, the consumer can perform any finite transition.
This version constructs the type-II plan from a word encoder. -/
theorem generated [Fintype X] [Fintype V] {C Z : Type} [Fintype C] [Fintype Z]
    (hr : ∀ b, A (rep b) = b)
    (hp : ∀ x, p.map (primary x) = τ (A x))
    (hq : ∀ v, q.map (aux v) = τ (D v))
    (independent : X → Law H) (encode : V → H) (he : ∀ v, word (encode v) = v)
    (v₀ : V) (source : Law (C × (X ⊕ V))) (k : C → (X ⊕ V) → Y → Law Z) :
    (source.bind fun ci =>
      (delivered D rep p q primary aux word fallback independent
        (fun d u => force aux encode v₀ u (aux d u)) ci.2).bind (k ci.1 ci.2)) =
    source.bind fun ci => (τ (Sum.elim A D ci.2)).bind (k ci.1 ci.2) := by
  apply source.bind_congr
  intro ci _
  rw [both_types A D rep τ p q primary aux word fallback hr hp hq independent _
    (force_witnesses q aux word encode he v₀)]

end TwoTypes

section Prices

variable {I : Type} [Fintype I]

theorem Law.expect_le (p : Law I) {f g : I → ℝ}
    (h : ∀ i, 0 < p.mass i → f i ≤ g i) : p.expect f ≤ p.expect g := by
  apply Finset.sum_le_sum
  intro i _
  rcases (p.nonneg i).eq_or_lt with hz | hp
  · simp only [← hz, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h i hp) hp.le

theorem Law.expect_affine (p : Law I) (a b : ℝ) (f : I → ℝ) :
    p.expect (fun i => a + b * f i) = a + b * p.expect f := by
  unfold Law.expect
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.total, one_mul]
  rw [Finset.mul_sum]
  simp only [mul_left_comm]

variable {T U V H Y : Type} [Fintype T] [Fintype U] [Fintype H] [Fintype Y]
  (p : Law T) (q : Law U) (test : V → T → Y) (aux : V → U → Y)
  (word : H → V) (fallback : H → Y → Law T)

/-- Type-I cost transfer in (7). The cost can already be averaged over
fresh inner orders conditional on the complete trace. -/
theorem cost_I (hc : Compatible p q test aux) (r : Law H)
    (cost : (U × H) × T → ℝ) (outer : H → ℝ) (probes : T → ℝ)
    {s w z : ℝ} (hw : 0 ≤ w) (hs : r.expect outer ≤ s) (hz : p.expect probes ≤ z)
    (hcost : ∀ a, 0 < (draw p q test aux word fallback (fun _ => r)).mass a →
      cost a ≤ outer a.1.2 + w * probes a.2) :
    (draw p q test aux word fallback (fun _ => r)).expect cost ≤ s + w * z := by
  let charge := fun ht : H × T => outer ht.1 + w * probes ht.2
  calc
    _ ≤ ((draw p q test aux word fallback (fun _ => r)).map visible).expect charge := by
      rw [Law.expect_map]
      exact Law.expect_le _ hcost
    _ = r.expect outer + w * p.expect probes := by
      rw [restore p q test aux word fallback hc, Law.joint_expect]
      simp only [charge, Law.expect_affine]
      simp only [Law.expect, mul_add, Finset.sum_add_distrib,
        ← Finset.sum_mul, r.total, one_mul]
    _ ≤ _ := add_le_add hs (mul_le_mul_of_nonneg_left hz hw)

/-- The forced miss count for N auxiliary probes at t shares per probe. -/
def misses (e t N : ℝ) : ℕ := ⌈t * N / (e - 1)⌉₊

theorem room_for_hit {e t N m : ℝ} {slots : ℕ}
    (he : 1 < e) (ht : 0 ≤ t) (hN : N ≤ m) (hslots : 2 + misses e t m ≤ slots) :
    misses e t N + 2 ≤ slots := by
  rw [add_comm]
  apply le_trans _ hslots
  apply Nat.add_le_add_left
  unfold misses
  apply Nat.ceil_mono
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN ht) (sub_pos.mpr he).le

/-- Price of the first headers including the final hit, up to two headers
per remaining search, then the inner reads. -/
def plannedCost (e t J c n N : ℝ) : ℝ :=
  e * ((misses e t N : ℝ) + 1) + 2 * (J - 1) * e + 3 * J * c * n

theorem plannedCost_le {e t N : ℝ} (J c n : ℝ) (he : 1 < e) (ht : 0 ≤ t)
    (hN : 0 ≤ N) :
    plannedCost e t J c n N ≤
      (2 * J * e + 3 * J * c * n) + e / (e - 1) * t * N := by
  have hm : (misses e t N : ℝ) ≤ t * N / (e - 1) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg ht hN) (sub_pos.mpr he).le)).le
  have he' : 0 ≤ e := le_trans zero_le_one he.le
  calc
    _ ≤ e * (t * N / (e - 1) + 1 + 1) + 2 * (J - 1) * e + 3 * J * c * n :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hm le_rfl) he')
        le_rfl) le_rfl
    _ = _ := by ring

/-- Type-II accounting needs no correctness assumption on the selected
tree. The first projection always has the original auxiliary law. -/
theorem cost_II (search : U → Law H)
    (cost : (U × H) × T → ℝ) (probes : U → ℝ)
    {e t J c n z : ℝ} (he : 1 < e) (ht : 0 ≤ t) (hn : ∀ u, 0 ≤ probes u)
    (hz : q.expect probes ≤ z)
    (hcost : ∀ a, 0 < (draw p q test aux word fallback search).mass a →
      cost a ≤ plannedCost e t J c n (probes a.1.1)) :
    (draw p q test aux word fallback search).expect cost ≤
      e / (e - 1) * t * z + 2 * J * e + 3 * J * c * n := by
  let a := 2 * J * e + 3 * J * c * n
  let b := e / (e - 1) * t
  have hb : 0 ≤ b :=
    mul_nonneg (div_nonneg (le_trans zero_le_one he.le) (sub_pos.mpr he).le) ht
  calc
    _ ≤ (draw p q test aux word fallback search).expect
          (fun x => a + b * probes x.1.1) := by
      apply Law.expect_le
      intro x hx
      exact (hcost x hx).trans (plannedCost_le J c n he ht (hn _))
    _ = a + b * q.expect probes := by
      simp only [draw, Law.joint_expect, Law.expect_const, Law.expect_affine]
    _ ≤ a + b * z := add_le_add le_rfl (mul_le_mul_of_nonneg_left hz hb)
    _ = _ := by dsimp [a, b]; ring

end Prices

namespace Boundary

/-- Both primary indices are constant trees. The two auxiliary indices
answer oppositely, reversing their roles at the second word. -/
def fair : Law Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def constantTree (_ t : Bool) : Bool := t

def switchTree (v u : Bool) : Bool := if v then !u else u

theorem fair_not_fixed : fair ≠ Law.point false := by
  intro h
  have h' := congrArg (fun r => r.mass true) h
  norm_num [fair, Law.point] at h'

theorem fair_constant (v : Bool) : fair.map (constantTree v) = fair := fair.bind_point

theorem fair_switch : Compatible fair fair constantTree switchTree := by
  intro v
  rw [fair_constant]
  ext y
  rw [Law.mass_map]
  cases v <;> cases y <;> norm_num [Fintype.sum_bool, fair, switchTree]

/-- An externally supplied word can have exactly the prescribed marginal
and every fixed word can have the right row, yet the actual answer is
biased. Here the supplied word equals the auxiliary index. -/
theorem correlated_word (b : Bool → Bool → Law Bool) (x : Bool) :
    Compatible fair fair constantTree switchTree ∧
    (fair.joint Law.point).map Prod.snd = fair ∧
    (draw fair fair constantTree switchTree id b Law.point).map
        (fun a => constantTree x a.2) = Law.point false ∧
    Law.point false ≠ fair.map (constantTree x) := by
  refine ⟨fair_switch, ?_, ?_, ?_⟩
  · rw [Law.joint_snd, Law.bind_point]
  · have hr := readback fair fair constantTree switchTree id b fair_switch Law.point
    have hh := congrArg (fun m => m.map Prod.snd) hr
    have hself : ∀ u, switchTree u u = false := by
      intro u
      cases u <;> rfl
    simp only [Law.map_map] at hh
    simpa only [Law.joint_map, Law.map_point, id, hself, Law.bind_const,
      constantTree] using hh
  · rw [fair_constant]
    exact fair_not_fixed.symm

/-- An external letter may have positive marginal probability while no
legal word produces it on the sampled deterministic auxiliary tree. -/
theorem no_word_for_letter (v : Bool) :
    0 < fair.mass false ∧ 0 < (fair.map (constantTree v)).mass true ∧
    ¬ ∃ w, constantTree w false = true := by
  rw [fair_constant]
  norm_num [fair, constantTree]

/-- If one merely picks a supported tree passing the test, a constant
test allows the picker to erase all randomness needed on another input. -/
def twoRuns (v t : Bool) : Bool := if v then t else false

theorem arbitrary_pick :
    (∀ y, 0 < (fair.map (twoRuns false)).mass y →
      ∀ t, 0 < (Law.point false).mass t → twoRuns false t = y ∧ 0 < fair.mass t) ∧
    (((fair.map (twoRuns false)).bind (fun _ => Law.point false)).map (twoRuns true)
      ≠ fair.map (twoRuns true)) := by
  constructor
  · intro y hy t _
    cases y
    · norm_num [twoRuns, fair]
    · rw [Law.mass_map] at hy
      simp [twoRuns] at hy
  · have he : fair.map (twoRuns true) = fair := fair.bind_point
    rw [Law.bind_const, Law.map_point, he]
    exact fair_not_fixed.symm

/-- A fixed external word poses no independence problem, but can violate
the witness condition on type II. Here the two rows are disjoint. -/
def copyWord (v : Bool) (_ : Unit) : Bool := v

theorem wrong_witness (b : Bool → Bool → Law Unit) :
    let p := Law.point ()
    let search := fun _ : Unit => Law.point true
    Compatible p p copyWord copyWord ∧
    ¬ Witnesses p copyWord id search false ∧
    (draw p p copyWord copyWord id b search).map
      (fun a => copyWord a.1.2 a.2) ≠ p.map (copyWord false) := by
  intro p search
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro h
    have he := h () (by simp [p, Law.point]) true (by simp [search, Law.point])
    contradiction
  · have hr := readback p p copyWord copyWord id b (fun _ => rfl) search
    have hh := congrArg (fun m => m.map Prod.snd) hr
    simp only [Law.map_map, Law.joint_map, p, search, Law.map_point, Law.point_bind,
      id, copyWord] at hh
    change (draw _ _ _ _ _ _ _).map (fun a => a.1.2) ≠ _
    rw [hh, Law.map_point]
    intro he
    have h := congrArg (fun m => m.mass true) he
    norm_num [Law.point, copyWord] at h

end Boundary

/- Kernel dependency audit for the main claims and counterexamples. -/
#print axioms Law.given_null
#print axioms Law.weighted_given
#print axioms Law.support_given
#print axioms Law.remix
#print axioms Law.remix_iff
#print axioms Law.channel_iff
#print axioms draw_pushforward
#print axioms event_positive
#print axioms trace_support
#print axioms fallback_irrelevant
#print axioms readback
#print axioms restore_iff
#print axioms restore
#print axioms continue_I
#print axioms replay
#print axioms continue_II
#print axioms output_I
#print axioms output_II
#print axioms nameWord_iff
#print axioms force_witnesses
#print axioms rows_match
#print axioms both_types
#print axioms generated
#print axioms cost_I
#print axioms room_for_hit
#print axioms plannedCost_le
#print axioms cost_II
#print axioms Boundary.correlated_word
#print axioms Boundary.no_word_for_letter
#print axioms Boundary.arbitrary_pick
#print axioms Boundary.wrong_witness

end PmCouple
