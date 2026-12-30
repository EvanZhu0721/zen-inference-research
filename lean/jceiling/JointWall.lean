import JointLower

/-!
# Sharp rates for two classes of one-gate comparisons

A record stores three ordered mass pairs. A split refines one pair only.
An arbitrary balanced list instead obeys eight simultaneous product equations.
Both tests use the very same unrestricted functions on the same records.
-/

noncomputable section
namespace JointCost.Wall

abbrev Endpoint := Pair → ℝ
abbrev Charge := ℝ → ℝ → Pair → ℝ

def scale (t : ℝ) (x : Pair) : Pair := (t*x.1, t*x.2)

/-- Boundary data sufficient for the obstructions. All function arguments
are restricted to their nonnegative domains. -/
structure Boundary (U : Endpoint) (J : Charge) : Prop where
  unit : U (1,1) = 1
  horiz : ∀ a : ℝ, 0 ≤ a → U (a,0) = 0
  vert : ∀ a : ℝ, 0 ≤ a → U (0,a) = 0
  hom : ∀ t x, 0 ≤ t → NN x → U (scale t x) = t * U x
  left : ∀ c x, 0 ≤ c → NN x → J c 0 x = c * U x
  right : ∀ d x, 0 ≤ d → NN x → J 0 d x = d * U x.swap
  diag : ∀ c d a, 0 ≤ c → 0 ≤ d → 0 ≤ a → J c d (a,a) = (c+d)*a
  pureL : ∀ c d a, 0 ≤ c → 0 ≤ d → 0 ≤ a → J c d (a,0) = 0
  pureR : ∀ c d a, 0 ≤ c → 0 ≤ d → 0 ≤ a → J c d (0,a) = 0

/-- The witnesses also obey separate homogeneity and label symmetry. -/
structure Laws (U : Endpoint) (J : Charge) extends Boundary U J : Prop where
  coeff : ∀ t c d x, 0 ≤ t → 0 ≤ c → 0 ≤ d → NN x → J (t*c) (t*d) x = t * J c d x
  mass : ∀ t c d x, 0 ≤ t → 0 ≤ c → 0 ≤ d → NN x → J c d (scale t x) = t * J c d x
  swap : ∀ c d x, 0 ≤ c → 0 ≤ d → NN x → J c d x = J d c x.swap

structure Row where
  x : Pair
  y : Pair
  z : Pair

def Good (r : Row) := NN r.x ∧ NN r.y ∧ NN r.z

def root : Row := ⟨(1,1), (1,1), (1,1)⟩

def score (U : Endpoint) (J : Charge) (s : ℝ) (r : Row) : ℝ :=
  J (C r.y r.z) (D r.y r.z) r.x +
  J (C r.z r.x) (D r.z r.x) r.y +
  J (C r.x r.y) (D r.x r.y) r.z - s * U (parent r.x r.y r.z)

abbrev Pattern := Bool × Bool × Bool
abbrev Records := List (ℝ × Row)

def column (p : Pattern) (r : Row) : ℝ :=
  pick p.1 r.x * pick p.2.1 r.y * pick p.2.2 r.z

def total (f : Row → ℝ) (l : Records) : ℝ :=
  (l.map (fun e => e.1 * f e.2)).sum

theorem total_append (f : Row → ℝ) (l m : Records) :
    total f (l ++ m) = total f l + total f m := by
  simp [total]

def Legal (l : Records) := ∀ e ∈ l, 0 ≤ e.1 ∧ Good e.2

def Balanced (l : Records) := Legal l ∧ ∀ p, total (column p) l = 1

/-- A derivation is a finite binary split tree. Leaves have unit weight
and are concatenated with multiplicity. No balance equation is built in. -/
inductive Split : Row → Records → Prop
  | stop {r} (ok : Good r) : Split r [(1,r)]
  | first {x y z a b l k} (eq : x = a+b)
      (left : Split ⟨a,y,z⟩ l) (right : Split ⟨b,y,z⟩ k) : Split ⟨x,y,z⟩ (l ++ k)
  | second {x y z a b l k} (eq : y = a+b)
      (left : Split ⟨x,a,z⟩ l) (right : Split ⟨x,b,z⟩ k) : Split ⟨x,y,z⟩ (l ++ k)
  | third {x y z a b l k} (eq : z = a+b)
      (left : Split ⟨x,y,a⟩ l) (right : Split ⟨x,y,b⟩ k) : Split ⟨x,y,z⟩ (l ++ k)

def TreeTest (U : Endpoint) (J : Charge) (s : ℝ) :=
  ∀ l, Split root l → total (score U J s) l ≤ 9 - 3*s

def ListTest (U : Endpoint) (J : Charge) (s : ℝ) :=
  ∀ l, Balanced l → total (score U J s) l ≤ 9 - 3*s

theorem Split.legal {r l} (h : Split r l) : Legal l := by
  induction h with
  | stop g => simpa [Legal] using g
  | first _ _ _ i j | second _ _ _ i j | third _ _ _ i j =>
    intro e he
    exact (List.mem_append.mp he).elim (i e) (j e)

theorem Split.columns {r l} (h : Split r l) (p : Pattern) :
    total (column p) l = column p r := by
  have plus (i : Bool) (a b : Pair) : pick i (a+b) = pick i a + pick i b := by
    cases i <;> rfl
  induction h with
  | stop _ => simp [total]
  | first eq _ _ i j | second eq _ _ i j | third eq _ _ i j =>
    rw [total_append, i, j, eq]
    simp only [column, plus, add_mul, mul_add]

theorem Split.balanced {l} (h : Split root l) : Balanced l := by
  refine ⟨h.legal, fun p => ?_⟩
  rw [h.columns]
  simp [root, column, pick]

theorem ListTest.tree {U J s} (h : ListTest U J s) : TreeTest U J s :=
  fun l hl => h l hl.balanced

section Obstructions

variable {U : Endpoint} {J : Charge} {s : ℝ}

def Axis (a : Pair) := a.1 = 0 ∨ a.2 = 0

theorem pure_score (b : Boundary U J) {x y z} (hx : NN x) (hy : NN y) (hz : NN z)
    (ax : Axis x) (ay : Axis y) (az : Axis z) : score U J s ⟨x,y,z⟩ = 0 := by
  have cut {a b' c : Pair} (ha : NN a) (hb : NN b') (hc : NN c) (pa : Axis a) :
      J (C b' c) (D b' c) a = 0 := by
    have hC := add_nonneg (mul_nonneg hb.2 hc.1) (mul_nonneg hb.1 hc.2)
    have hD := mul_nonneg hb.1 hc.1
    rcases a with ⟨v,w⟩
    rcases pa with h | h
    · change v = 0 at h
      subst v
      exact b.pureR _ _ _ hC hD ha.2
    · change w = 0 at h
      subst w
      exact b.pureL _ _ _ hC hD ha.1
  have prod (a b' c : Pair) (ha : NN a) (hb : NN b') (hc : NN c) : 0 ≤ P a b' c :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg ha.2 hb.1) hc.1)
      (mul_nonneg (mul_nonneg ha.1 hb.2) hc.1)) (mul_nonneg (mul_nonneg ha.1 hb.1) hc.2)
  have hp := prod x y z hx hy hz
  have hq := prod x.swap y.swap z.swap ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩ ⟨hz.2,hz.1⟩
  have disjoint : P x y z = 0 ∨ P x.swap y.swap z.swap = 0 := by
    rcases ax with a|a <;> rcases ay with d|d <;> rcases az with f|f <;>
      simp [P, a, d, f]
  have hpq : U (parent x y z) = 0 := by
    unfold parent
    rcases disjoint with h | h
    · rw [h, b.vert _ hq]
    · rw [h, b.horiz _ hp]
  simp [score, cut hx hy hz ax, cut hy hz hx ay, cut hz hx hy az, hpq]

/-- Actual leaf lists can be combined without exposing their lengths. -/
def Attains (f : Row → ℝ) (r : Row) (v : ℝ) :=
  ∃ l, Split r l ∧ total f l = v

namespace Attains

variable {f : Row → ℝ} {x y z a d : Pair} {v w : ℝ}

theorem stop {r : Row} (h : Good r) (e : f r = v) : Attains f r v :=
  ⟨_, .stop h, by simp [total, e]⟩

theorem first (eq : x = a+d) (l : Attains f ⟨a,y,z⟩ v) (k : Attains f ⟨d,y,z⟩ w) :
    Attains f ⟨x,y,z⟩ (v+w) := by
  obtain ⟨_,hl,rfl⟩ := l
  obtain ⟨_,hk,rfl⟩ := k
  exact ⟨_, .first eq hl hk, total_append ..⟩

theorem second (eq : y = a+d) (l : Attains f ⟨x,a,z⟩ v) (k : Attains f ⟨x,d,z⟩ w) :
    Attains f ⟨x,y,z⟩ (v+w) := by
  obtain ⟨_,hl,rfl⟩ := l
  obtain ⟨_,hk,rfl⟩ := k
  exact ⟨_, .second eq hl hk, total_append ..⟩

theorem third (eq : z = a+d) (l : Attains f ⟨x,y,a⟩ v) (k : Attains f ⟨x,y,d⟩ w) :
    Attains f ⟨x,y,z⟩ (v+w) := by
  obtain ⟨_,hl,rfl⟩ := l
  obtain ⟨_,hk,rfl⟩ := k
  exact ⟨_, .third eq hl hk, total_append ..⟩

/-- Resolve all remaining coordinates, including unanimous outcomes. -/
theorem resolve (b : Boundary U J) (hx : NN x) (hy : NN y) (hz : NN z) :
    Attains (score U J s) ⟨x,y,z⟩ 0 := by
  have split (p : Pair) : p = (p.1,0) + (0,p.2) := by simp [Prod.mk_add_mk]
  have last (p q : Pair) (hp : NN p) (hq : NN q) (ap : Axis p) (aq : Axis q) :
      Attains (score U J s) ⟨p,q,z⟩ 0 := by
    have l : NN (z.1,0) := ⟨hz.1, le_rfl⟩
    have k : NN (0,z.2) := ⟨le_rfl, hz.2⟩
    simpa only [add_zero] using third (split z)
      (stop ⟨hp,hq,l⟩ (pure_score (s := s) b hp hq l ap aq (.inr rfl)))
      (stop ⟨hp,hq,k⟩ (pure_score (s := s) b hp hq k ap aq (.inl rfl)))
  have mid (p : Pair) (hp : NN p) (ap : Axis p) : Attains (score U J s) ⟨p,y,z⟩ 0 := by
    simpa only [add_zero] using second (split y)
      (last p _ hp ⟨hy.1, le_rfl⟩ ap (.inr rfl))
      (last p _ hp ⟨le_rfl, hy.2⟩ ap (.inl rfl))
  simpa only [add_zero] using first (split x)
    (mid _ ⟨hx.1, le_rfl⟩ (.inr rfl)) (mid _ ⟨le_rfl, hx.2⟩ (.inl rfl))

end Attains

/- A is pure zero, E pure one, I fresh, H continuing, W departing.
T is the unscaled departure used in the balanced witness. -/
def A : Pair := (1,0)
def E : Pair := (0,1)
def I : Pair := (1,1)
def H : Pair := (1/2,0)
def W : Pair := (1/2,1)
def T : Pair := (1,2)

theorem halve (b : Boundary U J) : U (1,1/2) = U (2,1) / 2 := by
  have h := b.hom (1/2) (2,1) (by norm_num) (by norm_num [NN])
  norm_num [scale] at h
  linarith only [h]

theorem departure_one (b : Boundary U J) :
    score U J s ⟨W,A,A⟩ = U (2,1) / 2 := by
  norm_num [score, W, A, C, D, parent, P, Prod.swap]
  rw [b.right, b.pureL, b.horiz] <;> norm_num [NN, Prod.swap, halve b]

theorem departure_two (b : Boundary U J) :
    score U J s ⟨H,W,A⟩ = U (2,1) / 4 := by
  norm_num [score, H, W, A, C, D, parent, P, Prod.swap]
  rw [b.pureL, b.right, b.pureL, b.horiz] <;> norm_num [NN, Prod.swap, halve b]
  ring

theorem continue_one (b : Boundary U J) :
    score U J s ⟨H,I,I⟩ = (4 - s * U (2,1)) / 2 := by
  norm_num [score, H, I, C, D, parent, P, Prod.swap]
  rw [b.pureL, b.diag, halve b] <;> norm_num
  ring

theorem continue_two (b : Boundary U J) :
    score U J s ⟨H,H,I⟩ = 1 / 4 := by
  norm_num [score, H, I, C, D, parent, P, Prod.swap]
  rw [b.pureL, b.diag, b.horiz] <;> norm_num

private theorem fresh : I = A + E := by norm_num [I, A, E, Prod.mk_add_mk]
private theorem attempt : I = W + H := by norm_num [I, W, H, Prod.mk_add_mk]

theorem first_exit (b : Boundary U J) :
    Attains (score U J s) ⟨W,I,I⟩ (U (2,1) / 2) := by
  have w : NN W := by norm_num [NN, W]
  have a : NN A := by norm_num [NN, A]
  have e : NN E := by norm_num [NN, E]
  have i : NN I := by norm_num [NN, I]
  have h := Attains.third fresh
    (Attains.stop ⟨w,a,a⟩ (departure_one (s := s) b))
    (Attains.resolve b w a e)
  simpa only [add_zero] using Attains.second fresh h (Attains.resolve b w e i)

theorem try_once (b : Boundary U J) :
    Attains (score U J s) root (U (2,1) / 2 + (4 - s * U (2,1)) / 2) :=
  Attains.first attempt (first_exit b)
    (Attains.stop (by norm_num [Good, NN, H, I]) (continue_one b))

theorem try_twice (b : Boundary U J) :
    Attains (score U J s) root (3 * U (2,1) / 4 + 1 / 4) := by
  have h : NN H := by norm_num [NN, H]
  have w : NN W := by norm_num [NN, W]
  have a : NN A := by norm_num [NN, A]
  have e : NN E := by norm_num [NN, E]
  have i : NN I := by norm_num [NN, I]
  have exit := Attains.third fresh
    (Attains.stop ⟨h,w,a⟩ (departure_two (s := s) b))
    (Attains.resolve b h w e)
  have tail := Attains.second attempt exit (Attains.stop ⟨h,h,i⟩ (continue_two b))
  rw [show 3 * U (2,1) / 4 + 1 / 4 =
      U (2,1) / 2 + (U (2,1) / 4 + 0 + 1 / 4) by ring]
  exact Attains.first attempt (first_exit b) tail

theorem tree_tests (b : Boundary U J) (test : TreeTest U J s) :
    U (2,1) / 2 + (4 - s * U (2,1)) / 2 ≤ 9 - 3*s ∧
    3 * U (2,1) / 4 + 1 / 4 ≤ 9 - 3*s := by
  obtain ⟨l,hl,e⟩ := try_once (s := s) b
  obtain ⟨k,hk,d⟩ := try_twice (s := s) b
  rw [← e, ← d]
  exact ⟨test l hl, test k hk⟩

/- Every pointwise shortfall can be filled, even outside the hard support. -/
def bit (i : Bool) : Pair := if i then E else A

def atom (p : Pattern) : Row := ⟨bit p.1, bit p.2.1, bit p.2.2⟩

def patterns : List Pattern :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

def fill (w : Pattern → ℝ) : Records := patterns.map (fun p => (w p, atom p))

def shortfall (l : Records) (p : Pattern) : ℝ := 1 - total (column p) l

def complete (l : Records) := l ++ fill (shortfall l)

theorem fill_column (w : Pattern → ℝ) (p : Pattern) :
    total (column p) (fill w) = w p := by
  rcases p with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;>
    simp [total, fill, patterns, atom, bit, E, A, pick, column]

theorem fill_zero {w : Pattern → ℝ} {f : Row → ℝ}
    (h : ∀ p, w p * f (atom p) = 0) : total f (fill w) = 0 := by
  simp [total, fill, patterns, h]

private theorem bit_ok (i : Bool) : NN (bit i) ∧ Axis (bit i) := by
  cases i <;> norm_num [bit, NN, Axis, A, E]

theorem complete_balanced {l : Records} (ok : Legal l)
    (h : ∀ p, total (column p) l ≤ 1) : Balanced (complete l) := by
  constructor
  · intro r hr
    rcases List.mem_append.mp hr with a|a
    · exact ok r a
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
    exact ⟨sub_nonneg.mpr (h p), (bit_ok _).1, (bit_ok _).1, (bit_ok _).1⟩
  · intro p
    rw [complete, total_append, fill_column, shortfall]
    ring

theorem complete_score (b : Boundary U J) (l : Records) :
    total (score U J s) (complete l) = total (score U J s) l := by
  have h (p : Pattern) : score U J s (atom p) = 0 :=
    pure_score b (bit_ok _).1 (bit_ok _).1 (bit_ok _).1
      (bit_ok _).2 (bit_ok _).2 (bit_ok _).2
  rw [complete, total_append, fill_zero (by intro p; rw [h, mul_zero]), add_zero]

def triples : Records := [(1/3,⟨A,A,T⟩), (1/3,⟨A,T,A⟩), (1/3,⟨T,A,A⟩)]
def single : Records := [(1,⟨A,I,I⟩)]

theorem triples_balanced : Balanced (complete triples) := by
  apply complete_balanced
  · simp [Legal, triples]
    all_goals norm_num [Good, NN, A, T]
  · rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> norm_num [total, triples, column, pick, A, T]

theorem single_balanced : Balanced (complete single) := by
  apply complete_balanced
  · norm_num [Legal, single, Good, NN, A, I]
  · rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> norm_num [total, single, column, pick, A, I]

theorem cycle_parent (x y z : Pair) : parent z x y = parent x y z := by
  unfold parent P
  congr 1 <;> ring

theorem cycle_score (U : Endpoint) (J : Charge) (s : ℝ) (x y z : Pair) :
    score U J s ⟨z,x,y⟩ = score U J s ⟨x,y,z⟩ := by
  simp only [score, cycle_parent x y z]
  ring

theorem triples_score (b : Boundary U J) :
    total (score U J s) (complete triples) = U (2,1) := by
  have h : score U J s ⟨A,A,T⟩ = U (2,1) := by
    norm_num [score, A, T, C, D, parent, P, Prod.swap]
    rw [b.pureL, b.right, b.horiz] <;> norm_num [NN, Prod.swap]
  rw [complete_score b]
  simp only [triples, total, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    cycle_score U J s T A A, cycle_score U J s A A T, h]
  ring

theorem single_score (b : Boundary U J) :
    total (score U J s) (complete single) = 4 - s * U (2,1) := by
  rw [complete_score b]
  norm_num [total, single, score, A, I, C, D, parent, P, Prod.swap]
  rw [b.pureL, b.diag] <;> norm_num

theorem list_tests (b : Boundary U J) (test : ListTest U J s) :
    U (2,1) ≤ 9 - 3*s ∧ 4 - s * U (2,1) ≤ 9 - 3*s := by
  rw [← single_score (s := s) b, ← triples_score (s := s) b]
  exact ⟨test _ triples_balanced, test _ single_balanced⟩

abbrev listRate : ℝ := 1 + 2 * Real.sqrt 6 / 3
abbrev listCoeff : ℝ := 5 - 2 * Real.sqrt 6

theorem tree_poly (b : Boundary U J) (test : TreeTest U J s) (hs : 1 ≤ s) :
    12*s^2 - 29*s - 7 ≤ 0 := by
  obtain ⟨h,k⟩ := tree_tests b test
  linarith only [h, mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hs)]

theorem list_poly (b : Boundary U J) (test : ListTest U J s) (hs : 0 ≤ s) :
    3*s^2 - 6*s - 5 ≤ 0 := by
  obtain ⟨h,k⟩ := list_tests b test
  linarith only [mul_le_mul_of_nonneg_left h hs, k]

theorem tree_ceiling (b : Boundary U J) (test : TreeTest U J s) : s ≤ rate := by
  by_contra! gt
  have hn := Real.sqrt_nonneg 1177
  have hs : 1 ≤ s := by unfold rate at gt; linarith only [gt, hn]
  have lt : Real.sqrt 1177 < 24*s-29 := by unfold rate at gt; linarith only [gt]
  linarith only [tree_poly b test hs, mul_self_lt_mul_self hn lt,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1177)]

theorem list_ceiling (b : Boundary U J) (test : ListTest U J s) : s ≤ listRate := by
  by_contra! gt
  have hn := Real.sqrt_nonneg 6
  have hs : 0 ≤ s := by unfold listRate at gt; linarith only [gt, hn]
  have lt : Real.sqrt 6 < (3*s-3)/2 := by unfold listRate at gt; linarith only [gt]
  linarith only [list_poly b test hs, mul_self_lt_mul_self hn lt,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

theorem list_rates : 0 ≤ listCoeff ∧ listCoeff ≤ 1 ∧ 0 < listRate ∧
    3*listRate = 8-listCoeff ∧ 3*listRate*listCoeff = 1-2*listCoeff := by
  have lo : (2:ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hi : Real.sqrt 6 < 5/2 := (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold listRate listCoeff
  refine ⟨by linarith only [hi], by linarith only [lo], by linarith only [lo], by ring, ?_⟩
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]

/-- An optimal comparison is forced at odds two, regardless of its interior. -/
theorem tree_rigidity (b : Boundary U J) (test : TreeTest U J rate) :
    U (2,1) = 1 + coefficient := by
  obtain ⟨h,k⟩ := tree_tests b test
  have ht : Rates coefficient rate := rates_sqrt
  obtain ⟨_,hc,_,a,d⟩ := ht
  have hr : 0 < rate-1 := by linarith only [a,hc]
  apply le_antisymm
  · linarith only [k,a]
  · apply (mul_le_mul_left hr).mp
    linarith only [h,a,d]

theorem list_rigidity (b : Boundary U J) (test : ListTest U J listRate) :
    U (2,1) = 1 + listCoeff := by
  obtain ⟨h,k⟩ := list_tests b test
  obtain ⟨_,_,hr,a,d⟩ := list_rates
  apply le_antisymm
  · linarith only [h,a]
  · apply (mul_le_mul_left hr).mp
    linarith only [k,a,d]

theorem rate_gap : listRate < rate := by
  have hi : Real.sqrt 6 < 49/20 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have lo : (343:ℝ)/10 < Real.sqrt 1177 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold listRate rate
  linarith only [hi,lo]

end Obstructions

/- A separating quantity for the two domains. -/
def hinge (p : Pair) : ℝ := max (2*p.1 - p.2) 0

def product (r : Row) : ℝ := hinge r.x * hinge r.y * hinge r.z

theorem hinge_add (a b : Pair) : hinge (a+b) ≤ hinge a + hinge b := by
  unfold hinge
  apply max_le
  · change 2*(a.1+b.1) - (a.2+b.2) ≤ _
    rw [show 2*(a.1+b.1) - (a.2+b.2) = 2*a.1 - a.2 + (2*b.1-b.2) by ring]
    exact add_le_add (le_max_left ..) (le_max_left ..)
  · exact add_nonneg (le_max_right ..) (le_max_right ..)

theorem Split.product_le {r l} (h : Split r l) : product r ≤ total product l := by
  have nn (p : Pair) : 0 ≤ hinge p := le_max_right ..
  induction h with
  | stop _ => simp [total]
  | @first x y z a b l k eq _ _ i j =>
    rw [total_append, eq]
    apply le_trans _ (add_le_add i j)
    simpa only [product, add_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hinge_add a b) (nn y)) (nn z)
  | @second x y z a b l k eq _ _ i j =>
    rw [total_append, eq]
    apply le_trans _ (add_le_add i j)
    simpa only [product, mul_add, add_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hinge_add a b) (nn x)) (nn z)
  | @third x y z a b l k eq _ _ i j =>
    rw [total_append, eq]
    apply le_trans _ (add_le_add i j)
    simpa only [product, mul_add] using
      mul_le_mul_of_nonneg_left (hinge_add a b) (mul_nonneg (nn x) (nn y))

theorem triples_product : total product (complete triples) = 0 := by
  have h : ∀ p, shortfall triples p * product (atom p) = 0 := by
    rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;>
      norm_num [product, hinge, atom, bit, A, E, max_def, shortfall, triples,
        total, column, pick, T]
  rw [complete, total_append, fill_zero h]
  norm_num [product, hinge, max_def, total, triples, A, T]

/-- Failure of the split invariant excludes even a different ordering
of the same weighted rows whenever the product sum is below one. -/
theorem split_floor {l} (h : Split root l) : 1 ≤ total product l := by
  have e : product root = 1 := by norm_num [product, root, hinge, max_def]
  rw [← e]
  exact h.product_le

theorem separation : Balanced (complete triples) ∧ ¬ Split root (complete triples) := by
  refine ⟨triples_balanced, fun h => ?_⟩
  have q := split_floor h
  rw [triples_product] at q
  exact one_ne_zero (le_antisymm q zero_le_one)

/- Attainment uses the original joint charge F at all arguments. -/
def discount (u : ℝ) (x : Pair) := m x + u * e x

theorem model_laws (u : ℝ) : Laws (discount u) (F u) := by
  have hm (x : Pair) {t : ℝ} (ht : 0 ≤ t) : m (scale t x) = t * m x := by
    simp only [scale, m, mul_min_of_nonneg _ _ ht]
  have he (x : Pair) {t : ℝ} (ht : 0 ≤ t) : e (scale t x) = t * e x := by
    simp only [scale, e, mul_min_of_nonneg _ _ ht, mul_max_of_nonneg _ _ ht, mul_zero, mul_sub]
  have flip (c d : ℝ) (x : Pair) : F u c d x = F u d c x.swap := by
    simp only [F, m, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, min_comm x.2 x.1]
    ring
  have left (c : ℝ) (x : Pair) (hc : 0 ≤ c) : F u c 0 x = c * discount u x := by
    have h : - (2*c) ≤ 0 := neg_nonpos.mpr (mul_nonneg (by norm_num) hc)
    simp [F, discount, max_eq_left hc, max_eq_right h]
    ring
  have axis (a : ℝ) (ha : 0 ≤ a) : m (a,0) = 0 ∧ e (a,0) = 0 ∧ e (0,a) = 0 := by
    simp [m, e, min_eq_right ha, min_eq_left ha, max_eq_left ha,
      max_eq_right (neg_nonpos.mpr ha)]
  have pure (c d a : ℝ) (ha : 0 ≤ a) : F u c d (a,0) = 0 := by
    obtain ⟨hm₀,he₀,he₁⟩ := axis a ha
    simp [F, hm₀, he₀, Prod.swap, he₁]
  constructor
  · constructor
    · norm_num [discount, m, e, max_def, min_def]
    · intro a ha
      simp [discount, (axis a ha).1, (axis a ha).2.1]
    · intro a ha
      simp [discount, (axis a ha).2.2, m, min_eq_left ha]
    · intro t x ht _
      rw [discount, hm x ht, he x ht, discount]
      ring
    · exact fun c x hc _ => left c x hc
    · intro d x hd _
      rw [flip, left d _ hd]
    · intro c d a _ _ ha
      simp [F, m, e, Prod.swap, min_eq_left ha]
    · exact fun c d a _ _ ha => pure c d a ha
    · intro c d a _ _ ha
      rw [flip]
      exact pure d c a ha
  · intro t c d x ht _ _ _
    have h (i j : ℝ) : max (t*i - 2*(t*j)) 0 = t * max (i - 2*j) 0 := by
      rw [mul_max_of_nonneg _ _ ht, mul_zero, mul_sub, mul_left_comm t 2 j]
    rw [F, F, h, h]
    ring
  · intro t c d x ht _ _ _
    rw [F, F, hm x ht, he x ht, show (scale t x).swap = scale t x.swap by rfl, he x.swap ht]
    ring
  · exact fun c d x _ _ _ => flip c d x

/-- Both proofs sum the same pointwise comparison. Only the multiplier
of the product distinguishes the two global budgets. -/
theorem sum_bound {f : Row → ℝ} {α β : ℝ}
    (localBound : ∀ r, Good r → f r ≤ α * column (false,false,false) r - β * product r)
    {l : Records} (hl : Legal l) :
    total f l ≤ α * total (column (false,false,false)) l - β * total product l := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    obtain ⟨hw,hg⟩ := hl e (by simp)
    have h := mul_le_mul_of_nonneg_left (localBound _ hg) hw
    have k := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
    simp only [total, List.map_cons, List.sum_cons] at k ⊢
    linarith only [h,k]

theorem tree_budget {u r : ℝ} (hr : Rates u r) {l : Records} (hl : Balanced l) :
    total (score (discount u) (F u) r) l ≤ 1 + u - u/4 * total product l := by
  have hv := valid_of_grid _ _ hr (grid_of_rates _ _ hr)
  have bound (t : Row) (g : Good t) :
      score (discount u) (F u) r t ≤
        (1+u) * column (false,false,false) t - u/4 * product t := by
    have h := (hv t.x t.y t.z g.1 g.2.1 g.2.2).1
    unfold N V B at h
    simp only [score, discount, column, pick, product, hinge, Bool.false_eq_true, if_false]
    linarith only [h]
  have h := sum_bound bound hl.1
  rwa [hl.2 (false,false,false), mul_one] at h

theorem tree_attains {u r : ℝ} (hr : Rates u r) :
    TreeTest (discount u) (F u) r := by
  intro l hl
  have h := tree_budget hr hl.balanced
  linarith only [h, mul_le_mul_of_nonneg_left (split_floor hl) hr.1, hr.2.2.2.1]

theorem tree_sharp :
    IsGreatest {s : ℝ | ∃ U J, Laws U J ∧ TreeTest U J s} rate := by
  constructor
  · exact ⟨_, _, model_laws coefficient, tree_attains rates_sqrt⟩
  · rintro s ⟨U,J,b,h⟩
    exact tree_ceiling b.toBoundary h

/-- All optimal tree comparisons overspend by the same strictly positive
amount on a single balanced list. The witness does not depend on U or J. -/
theorem forced_excess {U J} (b : Boundary U J) (test : TreeTest U J rate) :
    total (score U J rate) (complete triples) - (9-3*rate) = coefficient/4 ∧
    0 < coefficient/4 := by
  rw [triples_score b, tree_rigidity b test]
  constructor
  · have h : Rates coefficient rate := rates_sqrt
    linarith only [h.2.2.2.1]
  · have h : Real.sqrt 1177 < 35 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold coefficient
    linarith only [h]

/-- For the concrete tree optimizer this unavoidable excess is the
largest possible over all balanced lists, with no bound on their size. -/
theorem worst_excess :
    IsGreatest {v : ℝ | ∃ l, Balanced l ∧
      total (score (discount coefficient) (F coefficient) rate) l - (9-3*rate) = v}
      (coefficient/4) := by
  have h : Rates coefficient rate := rates_sqrt
  constructor
  · exact ⟨_, triples_balanced,
      (forced_excess (model_laws coefficient).toBoundary (tree_attains h)).1⟩
  · rintro v ⟨l,hl,rfl⟩
    have nn : 0 ≤ total product l := by
      unfold total
      apply List.sum_nonneg
      intro x hx
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
      exact mul_nonneg (hl.1 _ he).1 (mul_nonneg
        (mul_nonneg (le_max_right ..) (le_max_right ..)) (le_max_right ..))
    have k := tree_budget h hl
    linarith only [k, mul_nonneg h.1 nn, h.2.2.2.1]

namespace Fractional

/-- With zero product coefficient the local numerator changes, as do
both affine coefficients on the right hand side. -/
def raw (u : ℝ) (x y z : Pair) : ℝ :=
  B u x y z - (1+u)*x.1*y.1*z.1

def LocalBound (u r : ℝ) (x y z : Pair) :=
  raw u x y z ≤ r * discount u (parent x y z)

def Parameters (u r : ℝ) : Prop :=
  0 ≤ u ∧ u ≤ 1 ∧ 0 < r ∧ 3*r = 8-u ∧ 3*r*u = 1-2*u

open KnotCertificate

def checkRay (t : ℤ) (x y z : Point) : Bool :=
  let w := (weight x y z, weight x.swap y.swap z.swap)
  let n := charge t x y z + charge t y z x + charge t z x y - (1+t)*x.1*y.1*z.1
  decide (3*n ≤ (8-t)*overlap w + (1-2*t)*excess w)

theorem rays : (five fun x => five fun y => five fun z =>
    checkRay 0 x y z && checkRay 1 x y z) = true := by decide

def AtEnd (t : ℝ) (x y z : Pair) : Prop :=
  3 * raw t x y z ≤ (8-t)*m (parent x y z) + (1-2*t)*e (parent x y z)

theorem cast_ray {t : ℤ} {x y z : Point} (h : checkRay t x y z = true) :
    AtEnd t (embed x) (embed y) (embed z) := by
  unfold checkRay at h
  have k := (Int.cast_le (R := ℝ)).mpr (of_decide_eq_true h)
  simp [cast_charge, overlap, excess, weight, embed, Int.cast_min, Int.cast_max] at k
  simpa [AtEnd, raw, B, parent, P, m, e, embed] using k

theorem on_grid {u r : ℝ} (hr : Parameters u r) {x y z}
    (hx : Knots x) (hy : Knots y) (hz : Knots z) : LocalBound u r x y z := by
  obtain ⟨i,rfl,hi⟩ := select rays hx
  obtain ⟨j,rfl,hj⟩ := select hi hy
  obtain ⟨k,rfl,hk⟩ := select hj hz
  rw [Bool.and_eq_true] at hk
  have a : AtEnd 0 (embed i) (embed j) (embed k) := by simpa using cast_ray hk.1
  have b : AtEnd 1 (embed i) (embed j) (embed k) := by simpa using cast_ray hk.2
  obtain ⟨hu,hu',_,ha,hb⟩ := hr
  have affineRaw (p q v : Pair) :
      3 * raw u p q v = (1-u) * (3 * raw 0 p q v) + u * (3 * raw 1 p q v) := by
    unfold raw B F
    ring
  unfold LocalBound discount
  apply (mul_le_mul_left (by norm_num : (0:ℝ) < 3)).mp
  calc
    _ = _ := affineRaw _ _ _
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu'))
      (mul_le_mul_of_nonneg_left b hu)
    _ = (8-u) * m (parent (embed i) (embed j) (embed k)) +
        (1-2*u) * e (parent (embed i) (embed j) (embed k)) := by ring
    _ = _ := by rw [← ha, ← hb]; ring

/-- The hinge is linear on each blend supplied by the five-ray decomposition.
This lets us *remove* the tree correction from the subadditivity theorem. -/
theorem hinge_eq {x : Pair} (hx : NN x) : hinge x = 2*x.1 - m x - e x.swap := by
  simp only [hinge, m, e, Prod.fst_swap, Prod.snd_swap]
  rcases le_total x.1 x.2 with h|h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
    rcases le_total x.2 (2*x.1) with d|d
    · rw [max_eq_left (sub_nonneg.mpr d), min_eq_left (by linarith only [d])]
      ring
    · rw [max_eq_right (sub_nonpos.mpr d), min_eq_right (by linarith only [d])]
      ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), min_eq_left hx.1,
        max_eq_left (by linarith only [h,hx.1])]
    ring

theorem knot_good {x} (h : Knots x) : NN x := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> norm_num [NN]

theorem raw_sub {u a b : ℝ} {x p q y z : Pair} (hu : 0 ≤ u)
    (hx : NN x) (hp : NN p) (hq : NN q) (hy : NN y) (hz : NN z)
    (h : Cone.Blend a b x p q) :
    raw u x y z ≤ a * raw u p y z + b * raw u q y z := by
  have lin : hinge x = a * hinge p + b * hinge q := by
    rw [hinge_eq hx, hinge_eq hp, hinge_eq hq, h.fst, h.overlap, h.reverse]
    ring
  have rel (w : Pair) : N u w y z = raw u w y z + u/4 * hinge w * hinge y * hinge z := by
    unfold N V raw hinge
    ring
  have sub := Cone.N_sub hu hy hz h
  rw [rel, rel, rel, lin] at sub
  linarith only [sub]

theorem extend_first {u r : ℝ} (hr : Parameters u r) {x y z}
    (hx : NN x) (hy : NN y) (hz : NN z)
    (bound : ∀ p, Knots p → LocalBound u r p y z) : LocalBound u r x y z := by
  obtain ⟨a,b,p,q,hp,hq,h⟩ := Cone.decompose hx
  have par : a * discount u (parent p y z) + b * discount u (parent q y z) ≤
      discount u (parent x y z) := by
    apply Cone.score_super hr.1 hr.2.1 h.ha h.hb
    · simp only [parent, P, h.fst, h.snd]
      ring
    · simp only [parent, P, Prod.fst_swap, Prod.snd_swap, h.fst, h.snd]
      ring
  unfold LocalBound at bound ⊢
  calc
    _ ≤ _ := raw_sub hr.1 hx (knot_good hp) (knot_good hq) hy hz h
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (bound p hp) h.ha)
      (mul_le_mul_of_nonneg_left (bound q hq) h.hb)
    _ = r * (a * discount u (parent p y z) + b * discount u (parent q y z)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left par hr.2.2.1.le

theorem rotate {u r : ℝ} {x y z} (h : LocalBound u r x y z) :
    LocalBound u r z x y := by
  have eq : raw u z x y = raw u x y z := by unfold raw B; ring
  rwa [LocalBound, eq, cycle_parent x y z]

theorem everywhere {u r : ℝ} (hr : Parameters u r) {x y z}
    (hx : NN x) (hy : NN y) (hz : NN z) : LocalBound u r x y z := by
  apply extend_first hr hx hy hz
  intro p hp
  apply rotate
  apply extend_first hr hy hz (knot_good hp)
  intro q hq
  apply rotate
  apply extend_first hr hz (knot_good hp) (knot_good hq)
  intro v hv
  exact rotate (on_grid hr hp hq hv)

end Fractional

/-- Only the 000 equation is needed on the attainment side. -/
theorem list_attains {u r : ℝ} (hr : Fractional.Parameters u r) :
    ListTest (discount u) (F u) r := by
  have bound (t : Row) (g : Good t) :
      score (discount u) (F u) r t ≤
        (1+u) * column (false,false,false) t - 0 * product t := by
    have h := Fractional.everywhere hr g.1 g.2.1 g.2.2
    unfold Fractional.LocalBound Fractional.raw B at h
    simp only [score, column, pick, Bool.false_eq_true, if_false, zero_mul, sub_zero]
    linarith only [h]
  intro l hl
  have h := sum_bound bound hl.1
  rw [hl.2 (false,false,false), zero_mul] at h
  linarith only [h, hr.2.2.2.1]

theorem list_sharp :
    IsGreatest {s : ℝ | ∃ U J, Laws U J ∧ ListTest U J s} listRate := by
  constructor
  · exact ⟨_, _, model_laws listCoeff, list_attains list_rates⟩
  · rintro s ⟨U,J,b,h⟩
    exact list_ceiling b.toBoundary h

end JointCost.Wall

#print axioms JointCost.Wall.tree_tests
#print axioms JointCost.Wall.list_tests
#print axioms JointCost.Wall.tree_ceiling
#print axioms JointCost.Wall.list_ceiling
#print axioms JointCost.Wall.tree_rigidity
#print axioms JointCost.Wall.list_rigidity
#print axioms JointCost.Wall.separation
#print axioms JointCost.Wall.forced_excess
#print axioms JointCost.Wall.worst_excess
#print axioms JointCost.Wall.rate_gap
#print axioms JointCost.Wall.tree_sharp
#print axioms JointCost.Wall.list_sharp
