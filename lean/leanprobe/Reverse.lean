import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real-valued delivery on any finite parent tree. -/

noncomputable section
open Finset
namespace Prefix

variable {V : Type} [Fintype V] [DecidableEq V]

structure Tree (V : Type) where
  root : V
  par : V → V
  depth : V → ℕ
  lower : ∀ v, v ≠ root → depth (par v) < depth v

namespace Tree

variable (T : Tree V)

def kids (s : V → ℝ) (v : V) :=
  ∑ w, if w = T.root then 0 else if T.par w = v then s w else 0

def stop (s : V → ℝ) (v : V) := s v - T.kids s v

def prev (f : V → ℝ) (v : V) := if v = T.root then 0 else f (T.par v)

def atom (v u : V) : ℝ := if u = v then 1 else 0

/-- Total reward on the unique path, including both endpoints. -/
def path (f : V → ℝ) (v : V) : ℝ :=
  f v + if h : v = T.root then 0 else path f (T.par v)
termination_by T.depth v
decreasing_by exact T.lower _ h

theorem path_step (f : V → ℝ) (v : V) :
    T.path f v = f v + T.prev (T.path f) v := by
  rw [path, prev]
  split <;> rfl

/-- The coefficient is the number of occurrences of u on the path to v. -/
def cut (μ : V → ℝ) (u : V) := ∑ v, T.path (atom u) v * μ v

theorem climb {p : V → Prop} (step : ∀ v, (v ≠ T.root → p (T.par v)) → p v) :
    ∀ v, p v := by
  intro v
  induction v using (measure T.depth).wf.induction with
  | h v ih => exact step v (fun h => ih _ (T.lower v h))

theorem indicator (u v : V) :
    T.path (atom u) v = 0 ∨ T.path (atom u) v = 1 := by
  suffices stronger : ∀ w, (T.path (atom u) w = 0 ∨ T.path (atom u) w = 1) ∧
      (T.depth w < T.depth u → T.path (atom u) w = 0) from (stronger v).1
  refine T.climb ?_
  intro w ih
  rw [path_step, prev]
  by_cases h : w = T.root
  · rw [if_pos h]
    by_cases e : w = u
    · simp [atom,e]
    · simp [atom,e]
  rw [if_neg h]
  by_cases e : w = u
  · have lt := T.lower w h
    rw [(ih h).2 (by rwa [← e])]
    simp [atom,e]
  · simp only [atom, if_neg e, zero_add]
    exact ⟨(ih h).1, fun lt => (ih h).2 (lt_trans (T.lower w h) lt)⟩

/-- Each nonroot contribution occurs once, at its parent. -/
theorem telescope (f s : V → ℝ) :
    ∑ v, f v * T.stop s v = ∑ v, (f v - T.prev f v) * s v := by
  simp only [stop, mul_sub, sub_mul, sum_sub_distrib]
  congr 1
  simp only [kids, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases h : w = T.root
  · simp [prev,h]
  · simp [prev,h,mul_ite]

theorem cut_stop (s : V → ℝ) : T.cut (T.stop s) = s := by
  funext u
  rw [cut, telescope]
  have h (v : V) : T.path (atom u) v - T.prev (T.path (atom u)) v = atom u v := by
    rw [path_step, add_sub_cancel_right]
  simp [h, atom, ite_mul]

theorem expand (f : V → ℝ) : ∀ v, ∑ u, f u * T.path (atom u) v = T.path f v := by
  refine T.climb ?_
  intro v ih
  conv_lhs => arg 2; ext u; rw [path_step]
  rw [path_step]
  by_cases h : v = T.root
  · simp [prev,h,atom,mul_ite]
  · simp [prev,h,atom,mul_add,sum_add_distrib,mul_ite,ih h]

theorem primitive (f : V → ℝ) : ∀ v, T.path (fun w => f w - T.prev f w) v = f v := by
  refine T.climb ?_
  intro v ih
  rw [path_step, prev, prev]
  split
  · simp
  · next h => rw [ih h, sub_add_cancel]

theorem stop_cut (μ : V → ℝ) : T.stop (T.cut μ) = μ := by
  funext u
  have h := T.telescope (atom u) (T.cut μ)
  simp only [cut, mul_sum] at h
  rw [sum_comm] at h
  have dual (v : V) :
      ∑ w, (atom u w - T.prev (atom u) w) * (T.path (atom w) v * μ v)
      = atom u v * μ v := by
    simp only [← mul_assoc, ← sum_mul]
    rw [T.expand (fun w => atom u w - T.prev (atom u) w), T.primitive]
  simp only [dual] at h
  simpa [atom, ite_mul, cut] using h


theorem root_cut (μ : V → ℝ) : T.cut μ T.root = ∑ v, μ v := by
  have h : ∀ v, T.path (atom T.root) v = 1 := by
    refine T.climb ?_
    intro v ih
    rw [path_step, prev]
    by_cases e : v = T.root
    · simp [atom,e]
    · simp [atom,e,ih e]
  simp [cut,h]

theorem kids_sub (s b : V → ℝ) (v : V) :
    T.kids (fun w => s w - b w) v = T.kids s v - T.kids b v := by
  rw [kids, kids, kids, ← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  split
  · simp
  · split <;> simp

theorem kids_nn {s : V → ℝ} (hs : ∀ v, 0 ≤ s v) (u : V) : 0 ≤ T.kids s u := by
  apply sum_nonneg
  intro w _
  split
  · exact le_rfl
  · split
    · exact hs w
    · exact le_rfl

/-- Input mass is μ. When visiting v, either halt there or emit a symbol
along one of its child edges. The edge probability is indexed by its child. -/
structure Policy where
  halt : V → ℝ
  go : V → ℝ
  halt_nn : ∀ v, 0 ≤ halt v
  go_nn : ∀ v, 0 ≤ go v
  row : ∀ v, halt v + T.kids go v = 1

variable {T}

namespace Policy

variable (P : T.Policy)

def visit (μ : V → ℝ) (v : V) : ℝ :=
  μ v + if h : v = T.root then 0 else visit μ (T.par v) * P.go v
termination_by T.depth v
decreasing_by exact T.lower _ h

def edge (μ : V → ℝ) (v : V) := T.prev (P.visit μ) v * P.go v

def out (μ : V → ℝ) (v : V) := P.visit μ v * P.halt v

theorem visit_eq (μ : V → ℝ) (v : V) :
    P.visit μ v = μ v + P.edge μ v := by
  rw [visit, edge, prev]
  split <;> simp

theorem nonneg {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) :
    ∀ v, 0 ≤ P.visit μ v := by
  refine T.climb ?_
  intro v ih
  rw [visit]
  apply add_nonneg (h v)
  split
  · exact le_rfl
  · next e => exact mul_nonneg (ih e) (P.go_nn v)

theorem edge_nn {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (v : V) : 0 ≤ P.edge μ v := by
  rw [edge, prev]
  apply mul_nonneg _ (P.go_nn v)
  split
  · exact le_rfl
  · exact P.nonneg h _

theorem out_nn {μ : V → ℝ} (h : ∀ v, 0 ≤ μ v) (v : V) : 0 ≤ P.out μ v :=
  mul_nonneg (P.nonneg h _) (P.halt_nn v)

theorem balance (μ : V → ℝ) (v : V) :
    P.out μ v + T.kids (P.edge μ) v = μ v + P.edge μ v := by
  have h : T.kids (P.edge μ) v = P.visit μ v * T.kids P.go v := by
    rw [kids, kids, mul_sum]
    apply sum_congr rfl
    intro w _
    by_cases e : w = T.root
    · simp [e]
    by_cases f : T.par w = v
    · simp [edge, prev, e, f]
    · simp [e,f]
  rw [h, out, ← mul_add, P.row, mul_one, ← visit_eq]

theorem gains (μ : V → ℝ) (v : V) :
    T.cut (P.out μ) v = T.cut μ v + P.edge μ v := by
  have h : T.stop (fun w => T.cut (P.out μ) w - T.cut μ w) = T.stop (P.edge μ) := by
    funext w
    have a := congrFun (T.stop_cut (P.out μ)) w
    have b := congrFun (T.stop_cut μ) w
    unfold stop at a b ⊢
    rw [kids_sub]
    dsimp only
    linarith [P.balance μ w]
  apply_fun T.cut at h
  rw [cut_stop,cut_stop] at h
  exact (sub_eq_iff_eq_add'.mp (congrFun h v))

theorem total (μ : V → ℝ) : ∑ v, P.out μ v = ∑ v, μ v := by
  simpa [root_cut, edge, prev] using P.gains μ T.root

end Policy

variable (T)

def need (b s : V → ℝ) (v : V) := T.stop b v + (s v - b v)

theorem split_need (b s : V → ℝ) (v : V) :
    T.need b s v = T.stop s v + T.kids (fun w => s w - b w) v := by
  rw [need, stop, stop, kids_sub]
  ring

/-- A zero-traffic row halts deterministically. -/
def haltAt (b s : V → ℝ) (v : V) : ℝ :=
  if T.need b s v = 0 then 1 else T.stop s v / T.need b s v

def goTo (b s : V → ℝ) (w : V) : ℝ :=
  (s w - b w) / T.need b s (T.par w)

theorem go_sum (b s : V → ℝ) (v : V) :
    T.kids (T.goTo b s) v = T.kids (fun w => s w - b w) v / T.need b s v := by
  rw [kids, kids, sum_div]
  apply sum_congr rfl
  intro w _
  by_cases e : w = T.root
  · simp [e]
  by_cases f : T.par w = v <;> simp [e,f,goTo]

variable {T} {s b : V → ℝ}

structure Legal (T : Tree V) (b s : V → ℝ) : Prop where
  source : ∀ v, 0 ≤ T.stop b v
  dest : ∀ v, 0 ≤ T.stop s v
  root : s T.root = b T.root
  grows : ∀ v, b v ≤ s v

namespace Legal

variable (h : T.Legal b s)

theorem nn (v : V) : 0 ≤ T.need b s v :=
  add_nonneg (h.source v) (sub_nonneg.mpr (h.grows v))

def policy : T.Policy where
  halt := T.haltAt b s
  go := T.goTo b s
  halt_nn v := by
    rw [haltAt]
    split
    · exact zero_le_one
    · exact div_nonneg (h.dest v) (h.nn v)
  go_nn w := div_nonneg (sub_nonneg.mpr (h.grows w)) (h.nn _)
  row v := by
    rw [haltAt, go_sum]
    split
    · next e => simp [e]
    · next e => rw [← add_div, ← split_need, div_self e]

theorem paid (v : V) :
    T.need b s v * h.policy.halt v = T.stop s v := by
  change T.need b s v * T.haltAt b s v = _
  rw [haltAt]
  split
  · next e =>
    rw [e, zero_mul]
    have a := T.kids_nn (s := fun w => s w - b w)
      (fun w => sub_nonneg.mpr (h.grows w)) v
    linarith [T.split_need b s v, h.dest v]
  · next e => exact mul_div_cancel₀ _ e

theorem routed (w : V) (ne : w ≠ T.root) :
    T.need b s (T.par w) * h.policy.go w = s w - b w := by
  change T.need b s (T.par w) * ((s w - b w) / T.need b s (T.par w)) = _
  by_cases e : T.need b s (T.par w) = 0
  · have le : s w - b w ≤ T.kids (fun v => s v - b v) (T.par w) := by
      unfold kids
      apply le_trans _ (single_le_sum _ (mem_univ w))
      · simp [ne]
      intro v _
      dsimp only
      split
      · exact le_rfl
      split
      · exact sub_nonneg.mpr (h.grows v)
      · exact le_rfl
    rw [e, zero_mul]
    linarith [T.split_need b s (T.par w), h.dest (T.par w), h.grows w]
  · exact mul_div_cancel₀ _ e

theorem visits : ∀ v, h.policy.visit (T.stop b) v = T.need b s v := by
  refine T.climb ?_
  intro v ih
  rw [Policy.visit]
  split
  · next e => simp [need,e,h.root]
  · next e => rw [ih e, h.routed v e]; rfl

theorem implements : h.policy.out (T.stop b) = T.stop s := by
  funext v
  rw [Policy.out, h.visits, h.paid]

end Legal

theorem transport_iff (T : Tree V) (μ s : V → ℝ) (hμ : ∀ v, 0 ≤ μ v) :
    (∃ P : T.Policy, T.cut (P.out μ) = s) ↔
    (∀ v, 0 ≤ T.stop s v) ∧ s T.root = T.cut μ T.root ∧ ∀ v, T.cut μ v ≤ s v := by
  constructor
  · rintro ⟨P,rfl⟩
    rw [stop_cut,root_cut,root_cut,P.total]
    exact ⟨P.out_nn hμ, rfl, fun v => by rw [P.gains]; exact le_add_of_nonneg_right (P.edge_nn hμ v)⟩
  · rintro ⟨d,r,g⟩
    have ok : T.Legal (T.cut μ) s := ⟨by rw [stop_cut]; exact hμ,d,r,g⟩
    have eq := ok.implements
    rw [stop_cut] at eq
    exact ⟨ok.policy,by rw [eq,cut_stop]⟩


variable {J : Type} [Fintype J]

def blend (w : J → ℝ) (m : J → V → ℝ) (v : V) := ∑ i, w i * m i v

theorem cut_blend (T : Tree V) (w : J → ℝ) (m : J → V → ℝ) :
    T.cut (blend w m) = blend w (fun i => T.cut (m i)) := by
  funext v
  simp only [cut, blend, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro u _
  ring

theorem stop_blend (T : Tree V) (w : J → ℝ) (m : J → V → ℝ) :
    T.stop (blend w m) = blend w (fun i => T.stop (m i)) := by
  have h := T.cut_blend w (fun i => T.stop (m i))
  simp only [cut_stop] at h
  rw [← h, stop_cut]

theorem Policy.visit_blend (P : T.Policy) (w : J → ℝ) (m : J → V → ℝ) :
    ∀ v, P.visit (blend w m) v = blend w (fun i => P.visit (m i)) v := by
  refine T.climb ?_
  intro v ih
  rw [visit]
  conv_rhs => unfold blend; arg 2; ext i; dsimp only; rw [visit]
  by_cases h : v = T.root
  · simp [blend,h]
  · simp [blend,h,ih h,mul_add,sum_add_distrib,sum_mul,mul_assoc]

theorem Policy.out_blend (P : T.Policy) (w : J → ℝ) (m : J → V → ℝ) :
    P.out (blend w m) = blend w (fun i => P.out (m i)) := by
  funext v
  rw [Policy.out, P.visit_blend]
  simp only [blend, sum_mul, Policy.out, mul_assoc]

end Tree
end Prefix
end

/-!
A common reverse experiment tested by binary emissions.
All path tables are real. Zero rows are handled without division.
-/

open Finset

namespace ReverseProbe

variable {X I : Type} [Fintype X] [DecidableEq X]

/-- Full histories in newest-first order. Stage zero already has a state. -/
def Hist (X : Type) : ℕ → Type
  | 0 => X
  | n+1 => X × Hist X n

instance histFinite : (n : ℕ) → Fintype (Hist X n)
  | 0 => inferInstanceAs (Fintype X)
  | n+1 => @instFintypeProd X (Hist X n) _ (histFinite n)

instance histEq : (n : ℕ) → DecidableEq (Hist X n)
  | 0 => inferInstanceAs (DecidableEq X)
  | n+1 => @instDecidableEqProd X (Hist X n) _ (histEq n)

def tip : {n : ℕ} → Hist X n → X
  | 0, x => x
  | _+1, h => h.1

variable {n : ℕ}

def block (p : Hist X n → ℝ) (x : X) (h : Hist X n) : ℝ :=
  if tip h = x then p h else 0

def mass (p : Hist X n → ℝ) (x : X) : ℝ := ∑ h, block p x h

def forget (p : Hist X (n+1) → ℝ) (h : Hist X n) : ℝ :=
  ∑ z : X, p (z,h)

theorem sum_hist (f : Hist X (n+1) → ℝ) :
    ∑ h, f h = ∑ z : X, ∑ h : Hist X n, f (z,h) :=
  by
    change (∑ a : X × Hist X n, f a) = _
    exact Fintype.sum_prod_type

theorem mass_step (p : Hist X (n+1) → ℝ) (z : X) :
    mass p z = ∑ h : Hist X n, p (z,h) := by
  rw [mass, sum_hist]
  rw [sum_eq_single z]
  · simp [block, tip]
  · intro x _ hx
    simp [block, tip, hx]
  · simp

theorem mass_nn {p : Hist X n → ℝ} (hp : ∀ h, 0 ≤ p h) (x : X) :
    0 ≤ mass p x := by
  apply sum_nonneg
  intro h _
  unfold block
  split
  · exact hp h
  · exact le_rfl

theorem forget_nn {p : Hist X (n+1) → ℝ} (hp : ∀ h, 0 ≤ p h) (h : Hist X n) :
    0 ≤ forget p h :=
  sum_nonneg fun z _ => hp (z,h)

theorem moment_step (p : Hist X (n+1) → ℝ) (z : X) (f : Hist X n → ℝ) :
    ∑ a, block p z a * f a.2 = ∑ h : Hist X n, p (z,h) * f h := by
  rw [sum_hist]
  simp [block, tip, ite_mul, sum_ite_irrel]

structure Kernel (X : Type) [Fintype X] where
  a : ℕ → X → X → ℝ
  nn : ∀ k z x, 0 ≤ a k z x
  row : ∀ k z, ∑ x, a k z x = 1

variable (K : Kernel X)

/-- The row at index k moves from stage k+1 to stage k. -/
def back : (n : ℕ) → Hist X n → ℝ
  | 0, _ => 1
  | k+1, h => K.a k h.1 (tip h.2) * back k h.2

def avg (f : Hist X n → ℝ) (x : X) :=
  ∑ h, block (back K n) x h * f h

def mix (k : ℕ) (u : X → ℝ) (z : X) :=
  ∑ x, K.a k z x * u x

theorem regroup (c : X → ℝ) (f : Hist X n → ℝ) :
    ∑ x, c x * avg K f x = ∑ h, c (tip h) * back K n h * f h := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp [block, ite_mul, mul_ite, mul_assoc]

theorem mass_back (n : ℕ) (x : X) : mass (back K n) x = 1 := by
  induction n generalizing x with
  | zero =>
    change (∑ y : X, if y = x then (1 : ℝ) else 0) = 1
    simp
  | succ k ih =>
    rw [mass_step]
    have h := regroup K (K.a k x) (fun _ : Hist X k => 1)
    simp only [avg, mul_one] at h
    unfold mass at ih
    simp only [back, ← h, ih, mul_one, K.row]


/-- The final law may be arbitrary, including a point mass or a subprobability. -/
def Factor (p : Hist X n → ℝ) : Prop :=
  ∀ h, p h = mass p (tip h) * back K n h

variable {K}

theorem mass_of_scale {p : Hist X n → ℝ} {c : X → ℝ}
    (eq : ∀ h, p h = c (tip h) * back K n h) (x : X) :
    mass p x = c x := by
  calc
    _ = c x * mass (back K n) x := by
      rw [mass, mass, mul_sum]
      apply sum_congr rfl
      intro h _
      unfold block
      split
      · next hx => rw [eq h, hx]
      · exact (mul_zero _).symm
    _ = _ := by rw [mass_back, mul_one]

theorem factor_of_scale {p : Hist X n → ℝ} {c : X → ℝ}
    (eq : ∀ h, p h = c (tip h) * back K n h) : Factor K p :=
  fun h => by rw [mass_of_scale eq, eq h]

theorem Factor.split {p : Hist X (n+1) → ℝ} (r : Factor K p) (z : X) (h : Hist X n) :
    p (z,h) = mass p z * K.a n z (tip h) * back K n h := by
  rw [r (z,h), back, tip, mul_assoc]

theorem Factor.prefix_eq {p : Hist X (n+1) → ℝ} (r : Factor K p) (h : Hist X n) :
    forget p h = (∑ z, mass p z * K.a n z (tip h)) * back K n h := by
  rw [forget, sum_mul]
  exact sum_congr rfl fun z _ => r.split z h

theorem Factor.prefix {p : Hist X (n+1) → ℝ} (r : Factor K p) :
    Factor K (forget p) :=
  factor_of_scale (c := fun x => ∑ z, mass p z * K.a n z x) r.prefix_eq

theorem Factor.support {p : Hist X (n+1) → ℝ} (r : Factor K p) (hp : ∀ h, 0 ≤ p h)
    (z x : X) (hz : 0 < mass p z) (ha : 0 < K.a n z x) :
    0 < mass (forget p) x := by
  rw [mass_of_scale (c := fun y => ∑ w, mass p w * K.a n w y) r.prefix_eq]
  exact lt_of_lt_of_le (mul_pos hz ha)
    (single_le_sum (f := fun w => mass p w * K.a n w x)
      (fun w _ => mul_nonneg (mass_nn hp w) (K.nn n w x)) (mem_univ z))

def Cond (p f : Hist X n → ℝ) (u : X → ℝ) : Prop :=
  ∀ x, ∑ h, block p x h * f h = mass p x * u x

theorem Factor.cond {p : Hist X n → ℝ} (r : Factor K p) (f : Hist X n → ℝ) :
    Cond p f (avg K f) := by
  intro x
  rw [avg, mul_sum]
  apply sum_congr rfl
  intro h _
  unfold block
  split
  · next hx => rw [r h, hx, mul_assoc]
  · simp

theorem Factor.carry {p : Hist X (n+1) → ℝ} (r : Factor K p) (f : Hist X n → ℝ) :
    Cond p (fun a => f a.2) (mix K n (avg K f)) := by
  intro z
  rw [moment_step p z f, mix, regroup, mul_sum]
  apply sum_congr rfl
  intro h _
  rw [r.split z h]
  simp only [mul_assoc]


/-- Only actual input-wise support is used to transport a conditional value. -/
def Supported (K : Kernel X) (p : I → Hist X (n+1) → ℝ) : Prop :=
  ∀ i z x, 0 < mass (p i) z → 0 < K.a n z x → 0 < mass (forget (p i)) x

/-- Emit one binary symbol with probability f(h) of true before seeing z.
Both symbol probabilities must survive the next observation. -/
def Pass (K : Kernel X) (p : I → Hist X (n+1) → ℝ) (f : Hist X n → ℝ) : Prop :=
  ∃ u v : X → ℝ, (∀ i, Cond (forget (p i)) f u) ∧
    (∀ i, Cond (p i) (fun a => f a.2) v) ∧
    ∀ i z, 0 < mass (p i) z →
      mix K n u z ≤ v z ∧ mix K n (fun x => 1 - u x) z ≤ 1 - v z

def Probes (K : Kernel X) : (n : ℕ) → (I → Hist X n → ℝ) → Prop
  | 0, _ => True
  | k+1, p => Probes K k (fun i => forget (p i)) ∧ Supported K p ∧
      ∀ f : Hist X k → ℝ, (∀ h, 0 ≤ f h ∧ f h ≤ 1) → Pass K p f

theorem mix_complement (K : Kernel X) (n : ℕ) (u : X → ℝ) (z : X) :
    mix K n (fun x => 1 - u x) z = 1 - mix K n u z := by
  simp only [mix, mul_sub, mul_one, sum_sub_distrib, K.row]

theorem factors_pass {p : I → Hist X (n+1) → ℝ}
    (r : ∀ i, Factor K (p i)) (f : Hist X n → ℝ) : Pass K p f := by
  refine ⟨avg K f, mix K n (avg K f), fun i => (r i).prefix.cond f,
    fun i => (r i).carry f, fun _ _ _ => ⟨le_rfl, ?_⟩⟩
  exact le_of_eq (mix_complement _ _ _ _)

theorem factors_test {p : I → Hist X n → ℝ} (hp : ∀ i h, 0 ≤ p i h)
    (r : ∀ i, Factor K (p i)) : Probes K n p := by
  induction n with
  | zero => trivial
  | succ k ih =>
    exact ⟨ih (fun i => forget_nn (hp i)) (fun i => (r i).prefix),
      fun i => (r i).support (hp i), fun f _ => factors_pass r f⟩

theorem Cond.unique {p f : Hist X n → ℝ} {u v : X → ℝ}
    (hu : Cond p f u) (hv : Cond p f v) {x : X} (hx : 0 < mass p x) : u x = v x :=
  mul_left_cancel₀ hx.ne' ((hu x).symm.trans (hv x))

/-- A single past probe already determines a present moment if the shorter
path has been recovered. No value assigned to a null row enters the proof. -/
theorem Pass.moment {p : I → Hist X (n+1) → ℝ} {f : Hist X n → ℝ}
    (test : Pass K p f) (s : Supported K p) (i : I)
    (r : Factor K (forget (p i))) (z : X) (hz : 0 < mass (p i) z) :
    ∑ h : Hist X n, p i (z,h) * f h = mass (p i) z * mix K n (avg K f) z := by
  obtain ⟨u,v,hu,hv,limits⟩ := test
  obtain ⟨a,b⟩ := limits i z hz
  rw [mix_complement] at b
  have eq : v z = mix K n u z := by linarith
  rw [← moment_step, hv i z, eq]
  congr 1
  apply sum_congr rfl
  intro x _
  rcases (K.nn n z x).eq_or_lt with hx | hx
  · rw [← hx, zero_mul, zero_mul]
  · rw [(hu i).unique (r.cond f) (s i z x hz hx)]

/-- It even suffices to emit the membership bit of a single history. -/
def Singles (K : Kernel X) : (n : ℕ) → (I → Hist X n → ℝ) → Prop
  | 0, _ => True
  | k+1, p => Singles K k (fun i => forget (p i)) ∧ Supported K p ∧
      ∀ h : Hist X k, Pass K p (fun b => if b = h then 1 else 0)

theorem Probes.singles {p : I → Hist X n → ℝ} (a : Probes K n p) :
    Singles K n p := by
  induction n with
  | zero => trivial
  | succ k ih =>
    obtain ⟨pr,s,t⟩ := a
    refine ⟨ih pr,s,fun h => t _ ?_⟩
    intro b
    dsimp only
    split <;> simp

theorem singles_factor {p : I → Hist X n → ℝ} (hp : ∀ i h, 0 ≤ p i h)
    (tests : Singles K n p) : ∀ i, Factor K (p i) := by
  induction n with
  | zero =>
    intro i h
    change p i h = (∑ y : X, if y = h then p i y else 0) * 1
    simp
  | succ k ih =>
    obtain ⟨prior,s,allTests⟩ := tests
    intro i a
    obtain ⟨z,h⟩ := a
    have r := ih (fun j => forget_nn (hp j)) prior i
    rcases (mass_nn (hp i) z).eq_or_lt with null | pos
    · have h0 := null.symm
      rw [mass_step] at h0
      have zero := (sum_eq_zero_iff_of_nonneg
        (fun b _ => hp i (z,b))).mp h0 h (mem_univ _)
      rw [tip, ← null, zero_mul, zero]
    · have e := (allTests h).moment s i r z pos
      rw [mix, regroup] at e
      simpa [mul_ite, tip, back] using e

theorem singles_iff {p : I → Hist X n → ℝ} (hp : ∀ i h, 0 ≤ p i h) :
    Singles K n p ↔ Probes K n p :=
  ⟨fun h => factors_test hp (singles_factor hp h), Probes.singles⟩

theorem tests_factor {p : I → Hist X n → ℝ} (hp : ∀ i h, 0 ≤ p i h)
    (tests : Probes K n p) : ∀ i, Factor K (p i) :=
  singles_factor hp tests.singles

/-- Binary probes at every cut characterize the full common path product. -/
theorem probe_iff {p : I → Hist X n → ℝ} (hp : ∀ i h, 0 ≤ p i h) :
    Probes K n p ↔ ∀ i, Factor K (p i) :=
  ⟨tests_factor hp, factors_test hp⟩


/-- Specialization to the chapter's revealed terminal state. -/
theorem terminal_iff {p : I → Hist X n → ℝ} (hp : ∀ i h, 0 ≤ p i h)
    (label : I → X) (last : ∀ i x, mass (p i) x = if x = label i then 1 else 0) :
    Probes K n p ↔ ∀ i h,
      p i h = if tip h = label i then back K n h else 0 := by
  rw [probe_iff hp]
  simp only [Factor, last, ite_mul, one_mul, zero_mul]

/-! Exact conditioning on the whole future. A suffix is fixed, never averaged. -/

def sectionAt {k : ℕ} : (zs : List X) → (Hist X (k + zs.length) → ℝ) → Hist X k → ℝ
  | [], p => p
  | z :: zs, p => sectionAt zs (fun h => p (z,h))

theorem Factor.sectionAt {k : ℕ} (zs : List X) {p : Hist X (k + zs.length) → ℝ}
    (r : Factor K p) : Factor K (ReverseProbe.sectionAt (k := k) zs p) := by
  induction zs with
  | nil => exact r
  | cons z zs ih =>
    apply ih (p := fun h => p (z,h))
    exact factor_of_scale
      (c := fun x => mass p z * K.a (k + zs.length) z x) (r.split z)

/-- This is a joint-mass identity even when the conditioning event is null. -/
theorem future_cond {k : ℕ} (zs : List X) {p : I → Hist X (k + zs.length) → ℝ}
    (hp : ∀ i h, 0 ≤ p i h) (tests : Probes K (k + zs.length) p)
    (i : I) (f : Hist X k → ℝ) :
    Cond (sectionAt zs (p i)) f (avg K f) :=
  ((tests_factor hp tests i).sectionAt zs).cond f

theorem back_nn (K : Kernel X) (n : ℕ) (h : Hist X n) : 0 ≤ back K n h := by
  induction n with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg (K.nn k _ _) (ih h.2)

theorem avg_mono (K : Kernel X) {f g : Hist X n → ℝ} (le : ∀ h, f h ≤ g h) (x : X) :
    avg K f x ≤ avg K g x := by
  apply sum_le_sum
  intro h _
  apply mul_le_mul_of_nonneg_left (le h)
  unfold block
  split
  · exact back_nn _ _ _
  · exact le_rfl

theorem avg_const (K : Kernel X) (n : ℕ) (c : ℝ) (x : X) :
    avg K (fun _ : Hist X n => c) x = c := by
  rw [avg, ← sum_mul]
  change mass (back K n) x * c = c
  rw [mass_back, one_mul]

theorem avg_carry (K : Kernel X) (f : Hist X n → ℝ) (z : X) :
    avg K (n := n+1) (fun a => f a.2) z = mix K n (avg K f) z := by
  rw [avg, moment_step (back K (n+1)) z f, mix, regroup]
  simp only [back]

/-- Conditional prefix events can grow when the sampler emits more symbols. -/
theorem delivery_bound (K : Kernel X) (f : Hist X n → ℝ) (g : Hist X (n+1) → ℝ)
    (extend : ∀ a, f a.2 ≤ g a) (z : X) :
    mix K n (avg K f) z ≤ avg K g z := by
  rw [← avg_carry]
  exact avg_mono K extend z


/-- Unlike a test after marginalizing the future, each reverse transition
here is tested separately inside every exact suffix. -/
def Future (K : Kernel X) : (n : ℕ) → (Hist X n → ℝ) → Prop
  | 0, _ => True
  | k+1, p => ∀ z : X,
      Future K k (fun h => p (z,h)) ∧
      ∀ x, mass (fun h : Hist X k => p (z,h)) x = mass p z * K.a k z x

theorem future_iff (p : Hist X n → ℝ) : Future K n p ↔ Factor K p := by
  induction n with
  | zero =>
    refine ⟨fun _ h => ?_,fun _ => trivial⟩
    change p h = (∑ y : X, if y = h then p y else 0) * 1
    simp
  | succ k ih =>
    constructor
    · intro test a
      obtain ⟨z,h⟩ := a
      have e := (ih (fun b => p (z,b))).mp (test z).1 h
      dsimp only at e
      rw [(test z).2] at e
      simpa only [tip,back,mul_assoc] using e
    · intro r z
      have eq : ∀ h : Hist X k, p (z,h) =
          (fun x => mass p z * K.a k z x) (tip h) * back K k h := r.split z
      exact ⟨(ih _).mpr (factor_of_scale (c := fun x => mass p z * K.a k z x) eq),
        mass_of_scale (c := fun x => mass p z * K.a k z x) eq⟩

#print axioms singles_iff
#print axioms future_iff

/-! The adjacent reverse rows do not control the older past. -/

/-- The joint law of the immediately preceding state and the current state. -/
def Adjacent (K : Kernel X) : (n : ℕ) → (Hist X n → ℝ) → Prop
  | 0, _ => True
  | k+1, p => Adjacent K k (forget p) ∧ ∀ z x,
      (∑ h : Hist X k, if tip h = x then p (z,h) else 0) = mass p z * K.a k z x

theorem Factor.adjacent {p : Hist X n → ℝ} (r : Factor K p) : Adjacent K n p := by
  induction n with
  | zero => trivial
  | succ k ih =>
    refine ⟨ih r.prefix, fun z x => ?_⟩
    have hm := mass_of_scale (K := K) (p := fun h => p (z,h))
      (c := fun y => mass p z * K.a k z y) (r.split z) x
    exact hm

noncomputable section
namespace Echo

/-- false is the only used state at the middle (erased) stage. -/
def kernel : Kernel Bool where
  a k _ x := if k = 1 then (if x then 0 else 1) else 1/2
  nn := by intro k z x; cases x <;> by_cases h : k = 1 <;> simp [h]
  row := by intro k z; by_cases h : k = 1 <;> simp [Fintype.sum_bool, h]

def law (mask i : Bool) (h : Hist Bool 3) : ℝ :=
  if h.1 = i ∧ h.2.2.1 = false ∧ h.2.1 = (if mask && i then !h.2.2.2 else h.2.2.2)
    then 1/2 else 0

theorem nn (m i : Bool) (h : Hist Bool 3) : 0 ≤ law m i h := by
  unfold law
  split <;> split <;> norm_num

theorem last (m i x : Bool) : mass (law m i) x = if x = i then 1 else 0 := by
  cases m <;> cases i <;> cases x <;>
    norm_num [mass_step, sum_hist, Hist, law, Fintype.sum_bool]

theorem card_zero : Fintype.card (Hist Bool 0) = 2 := by
  change Fintype.card Bool = 2
  exact Fintype.card_bool

theorem adjacent (m i : Bool) : Adjacent kernel 3 (law m i) := by
  refine ⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩ <;> intro z x <;>
    cases m <;> cases i <;> cases z <;> cases x <;>
    norm_num [card_zero, mass_step, sum_hist, forget, tip, law, kernel, Fintype.sum_bool, Hist]

theorem not_probes (m : Bool) : ¬ Probes kernel 3 (law m) := by
  intro h
  have e := (terminal_iff (nn m) id (last m)).mp h false (false,false,false,false)
  norm_num [tip, law, back, kernel] at e

theorem strict (m : Bool) :
    (∀ i, Adjacent kernel 3 (law m i)) ∧ ¬ (∀ i, Future kernel 3 (law m i)) := by
  refine ⟨adjacent m,fun h => not_probes m ?_⟩
  exact (probe_iff (nn m)).mpr (fun i => (future_iff _).mp (h i))

def bit (b : Bool) : ℝ := if b then 1 else 0

def second (m i : Bool) := forget (law m i)
def first (m i : Bool) := forget (second m i)

/-- Deliver the initial bit immediately. The future observation can change its law. -/
theorem actual (i : Bool) :
    Cond (first false i) (fun a => bit a.2) (fun _ => 1/2) ∧
    Cond (second false i) (fun a => bit a.2.2) bit ∧
    bit false < mix kernel 1 (fun _ => 1/2) false := by
  refine ⟨?_,?_,?_⟩
  · intro x
    cases i <;> cases x <;> norm_num [card_zero, first, second, forget, mass_step, sum_hist,
      block, tip, bit, law, Hist, Fintype.sum_bool]
  · intro x
    cases i <;> cases x <;> norm_num [second, forget, mass_step, sum_hist,
      block, tip, bit, law, Hist, Fintype.sum_bool]
  · norm_num [mix, kernel, bit, Fintype.sum_bool]

theorem no_common :
    ¬ ∃ u, ∀ i, Cond (second true i) (fun a => bit a.2.2) u := by
  rintro ⟨u,h⟩
  have e := h false false
  have d := h true false
  norm_num [second, forget, mass_step, sum_hist, block, tip, bit, law, Hist,
    Fintype.sum_bool] at e d
  linarith


/-- Proposed true probabilities at stages zero through three. -/
def flat (k : ℕ) (x : Bool) := if k = 0 then bit x else 1/2

theorem fake_feasible (k : ℕ) (x : Bool) :
    (0 ≤ flat k x ∧ flat k x ≤ 1) ∧
    mix kernel k (flat k) x = flat (k+1) x ∧
    mix kernel k (fun y => 1 - flat k y) x = 1 - flat (k+1) x := by
  rw [mix_complement]
  cases x <;> by_cases h : k = 0 <;> by_cases j : k = 1 <;>
    norm_num [h, j, flat, bit, mix, kernel, Fintype.sum_bool] at *

/-- Even on the one fixed input false, the proposed conditionals cannot come
from increasing true-emission probabilities, regardless of randomization. -/
theorem fake_impossible :
    ¬ ∃ f : Hist Bool 0 → ℝ, ∃ g : Hist Bool 2 → ℝ,
      Cond (forget (first false false)) f (flat 0) ∧
      Cond (second false false) g (flat 2) ∧
      ∀ a : Hist Bool 2, f a.2.2 ≤ g a := by
  rintro ⟨f,g,hf,hg,le⟩
  have a := hf true
  have b := hg true
  have c := le (true,false,true)
  norm_num [first, second, forget, mass_step, sum_hist, mass, block, tip, bit,
    flat, law, Hist, Fintype.sum_bool] at a b
  linarith

/-- A null predecessor is dangerous if arbitrary conditional versions there
may absorb positive kernel mass. -/
def point (_ : Unit) (a : Hist Bool 1) : ℝ :=
  if a.1 = false ∧ a.2 = false then 1 else 0

theorem null_trap :
    (∀ f, Pass kernel point f) ∧ ¬ Supported kernel point ∧
      ¬ Factor kernel (point ()) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    refine ⟨fun _ => f false, fun _ => f false, ?_, ?_, ?_⟩
    · intro i x
      cases x <;> simp [mass, block, tip, forget, point, Hist, Fintype.sum_bool]
    · intro i x
      cases x <;> simp [mass_step, sum_hist, block, tip, point, Hist, Fintype.sum_bool]
    · intro i z _
      rw [mix_complement]
      norm_num [mix, kernel, Fintype.sum_bool]
      constructor <;> linarith
  · intro s
    have h := s () false true
    norm_num [mass_step, mass, sum_hist, forget, block, tip, point, kernel, Hist,
      Fintype.sum_bool] at h
    have mem := (Finset.ext_iff.mp h) false
    simp at mem
  · intro r
    have h := r (false,false)
    norm_num [mass_step, tip, back, point, kernel, Hist, Fintype.sum_bool] at h

end Echo
end

#print axioms probe_iff
#print axioms terminal_iff
#print axioms future_cond
#print axioms delivery_bound
#print axioms Factor.adjacent
#print axioms Echo.adjacent
#print axioms Echo.not_probes
#print axioms Echo.strict
#print axioms Echo.actual
#print axioms Echo.no_common
#print axioms Echo.fake_feasible
#print axioms Echo.fake_impossible
#print axioms Echo.null_trap

end ReverseProbe

noncomputable section
namespace Delivery
open Finset Prefix Prefix.Tree ReverseProbe

variable {X V I : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
variable {T : Prefix.Tree V} (K : Kernel X)

abbrev Table (X V : Type) := ℕ → X → V → ℝ
abbrev Sampler (X : Type) (T : Prefix.Tree V) := ℕ → X → T.Policy
abbrev HistoryLaw (X V : Type) := (k : ℕ) → Hist X k → V → ℝ

def incoming (T : Prefix.Tree V) (S : Table X V) : ℕ → X → V → ℝ
  | 0, _ => T.cut (atom T.root)
  | k+1, z => blend (K.a k z) (S k)

def summarize (T : Prefix.Tree V) (F : HistoryLaw X V) : Table X V :=
  fun k z => T.cut (blend (block (back K k) z) (F k))

theorem summarize_eq (T : Prefix.Tree V) (F : HistoryLaw X V) (k : ℕ) (z : X) (u : V) :
    summarize K T F k z u = avg K (fun h => T.cut (F k h) u) z := by
  rw [summarize, cut_blend]
  rfl

def run (P : Sampler X T) : HistoryLaw X V
  | 0, h => (P 0 (tip h)).out (atom T.root)
  | k+1, h => (P (k+1) (tip h)).out (run P k h.2)

def start (P : Sampler X T) : HistoryLaw X V
  | 0, _ => atom T.root
  | k+1, h => run P k h.2

theorem shared_start (P : Sampler X T) (k : ℕ) (z : X) :
    summarize K T (start P) k z = incoming K T (summarize K T (run P)) k z := by
  funext u
  rw [summarize_eq]
  cases k with
  | zero => exact avg_const K 0 (T.cut (atom T.root) u) z
  | succ k =>
    simp only [start]
    rw [avg_carry K (fun h => T.cut (run P k h) u)]
    simp only [mix,incoming,blend,summarize_eq]

theorem rollout (P : Sampler X T) (k : ℕ) (z : X) :
    summarize K T (run P) k z =
      T.cut ((P k z).out (T.stop (incoming K T (summarize K T (run P)) k z))) := by
  rw [← shared_start, summarize, summarize, stop_cut, Policy.out_blend]
  apply congrArg T.cut
  funext v
  apply sum_congr rfl
  intro h _
  have en : run P k h = (P k (tip h)).out (start P k h) := by cases k <;> rfl
  rw [en,block]
  split
  · next eq => rw [eq]
  · simp


def Feasible (T : Prefix.Tree V) (n : ℕ) (S : Table X V) : Prop :=
  ∀ k, k ≤ n → ∀ z, S k z T.root = 1 ∧ (∀ v, 0 ≤ T.stop (S k z) v) ∧
    ∀ v, incoming K T S k z v ≤ S k z v

/-- A history-dependent law after averaging out any private randomness.
The last field is the pointwise event inclusion for every prefix. -/
structure Adapted (T : Prefix.Tree V) (n : ℕ) (F : HistoryLaw X V) : Prop where
  prob : ∀ k, k ≤ n → ∀ h v, 0 ≤ F k h v
  total : ∀ k, k ≤ n → ∀ h, ∑ v, F k h v = 1
  grows : ∀ k, k < n → ∀ (a : Hist X (k+1)) v,
    T.cut (F k a.2) v ≤ T.cut (F (k+1) a) v

theorem root_base (T : Prefix.Tree V) (v : V) :
    T.cut (atom T.root) v = atom T.root v := by
  have a : T.path (atom v) T.root = atom v T.root := by
    rw [path_step]
    simp [prev]
  rw [cut]
  simp [atom, mul_ite, a, eq_comm]

theorem adapted_necessary {n : ℕ} {F : HistoryLaw X V} (a : Adapted T n F) :
    Feasible K T n (summarize K T F) := by
  intro k hk z
  have unit : summarize K T F k z T.root = 1 := by
    rw [summarize_eq]
    simp only [root_cut, a.total k hk, avg_const]
  have nn : ∀ v, 0 ≤ T.stop (summarize K T F k z) v := by
    rw [summarize, stop_cut]
    intro v
    apply sum_nonneg
    intro h _
    apply mul_nonneg _ (a.prob k hk h v)
    rw [block]
    split
    · exact back_nn _ _ _
    · exact le_rfl
  refine ⟨unit, nn, ?_⟩
  intro v
  cases k with
  | zero =>
    change T.cut (atom T.root) v ≤ _
    rw [root_base]
    by_cases e : v = T.root
    · simp [e,atom,unit]
    rw [atom,if_neg e]
    have h := nn
    rw [summarize, stop_cut] at h
    rw [summarize,cut]
    apply sum_nonneg
    intro w _
    apply mul_nonneg _ (h w)
    rcases T.indicator v w with l | l <;> simp [l]
  | succ k =>
    simp only [incoming, blend, summarize_eq]
    exact delivery_bound K (fun h => T.cut (F k h) v)
      (fun h => T.cut (F (k+1) h) v) (fun h => a.grows k hk h v) z

theorem run_adapted (P : Sampler X T) (n : ℕ) : Adapted T n (run P) := by
  have valid : ∀ k h, (∀ v, 0 ≤ run P k h v) ∧ ∑ v, run P k h v = 1 := by
    intro k
    induction k with
    | zero =>
      intro h
      rw [run]
      exact ⟨Policy.out_nn _ (fun v => by simp [atom]; split <;> simp),
        by rw [Policy.total]; simp [atom]⟩
    | succ k ih =>
      intro h
      rw [run]
      exact ⟨Policy.out_nn _ (ih h.2).1, by rw [Policy.total]; exact (ih h.2).2⟩
  refine ⟨fun k _ h => (valid k h).1, fun k _ h => (valid k h).2, ?_⟩
  intro k _ a v
  conv_rhs => rw [run,Policy.gains]
  exact le_add_of_nonneg_right (Policy.edge_nn _ (valid k a.2).1 v)


variable {K} {n : ℕ} {S : Table X V}

theorem Feasible.local_step (h : Feasible K T n S) (k : ℕ) (hk : k ≤ n) (z : X) :
    T.Legal (incoming K T S k z) (S k z) := by
  obtain ⟨unit,d,g⟩ := h k hk z
  refine ⟨?_,d,unit.trans ?_,g⟩
  · cases k with
    | zero =>
      change ∀ v, 0 ≤ T.stop (T.cut (atom T.root)) v
      rw [stop_cut]
      intro v
      unfold atom
      split <;> simp
    | succ k =>
      change ∀ v, 0 ≤ T.stop (blend (K.a k z) (S k)) v
      rw [stop_blend]
      intro v
      exact sum_nonneg fun x _ => mul_nonneg (K.nn _ _ _) ((h k (by omega) x).2.1 v)
  · cases k with
    | zero =>
      change 1 = T.cut (atom T.root) T.root
      simp [root_cut, atom]
    | succ k =>
      have u (x : X) := (h k (show k ≤ n by omega) x).1
      simp [incoming,blend,u,K.row]

def idle (T : Prefix.Tree V) : T.Policy where
  halt _ := 1
  go _ := 0
  halt_nn _ := zero_le_one
  go_nn _ := le_rfl
  row _ := by simp [kids]

def compile (h : Feasible K T n S) : Sampler X T :=
  fun k z => if hk : k ≤ n then (h.local_step k hk z).policy else idle T

theorem realize (h : Feasible K T n S) (k : ℕ) (hk : k ≤ n) :
    summarize K T (run (compile h)) k = S k := by
  induction k with
  | zero =>
    funext z
    rw [rollout]
    have eq : incoming K T (summarize K T (run (compile h))) 0 z = incoming K T S 0 z := rfl
    rw [eq]
    have step : compile h 0 z = (h.local_step 0 hk z).policy := dif_pos hk
    rw [step,Legal.implements,cut_stop]
  | succ k ih =>
    funext z
    rw [rollout]
    have eq : incoming K T (summarize K T (run (compile h))) (k+1) z =
        incoming K T S (k+1) z := by simp only [incoming,ih (by omega)]
    have step : compile h (k+1) z = (h.local_step (k+1) hk z).policy := dif_pos hk
    rw [eq,step,Legal.implements,cut_stop]

theorem program_iff :
    Feasible K T n S ↔ ∃ P : Sampler X T,
      ∀ k, k ≤ n → summarize K T (run P) k = S k := by
  constructor
  · intro h
    exact ⟨compile h,realize h⟩
  · rintro ⟨P,e⟩ k hk z
    have a := adapted_necessary K (run_adapted P n) k hk z
    have eq : incoming K T (summarize K T (run P)) k z = incoming K T S k z := by
      cases k with
      | zero => rfl
      | succ k => simp only [incoming,e k (by omega)]
    rw [eq, e k hk] at a
    exact a


/-- Marginalize the unobserved suffix of the exogenous law, including for
paths on which the sampler has already finished. -/
def earlyLaw (k : ℕ) : (n : ℕ) → k ≤ n → (Hist X n → ℝ) → Hist X k → ℝ
  | 0, h, p => (Nat.eq_zero_of_le_zero h).symm ▸ p
  | n+1, h, p =>
    if e : k = n+1 then e.symm ▸ p else earlyLaw k n (by omega) (forget p)

theorem early_factor {p : Hist X n → ℝ} (r : Factor K p) (k : ℕ) (hk : k ≤ n) :
    Factor K (earlyLaw k n hk p) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact r
  | succ m ih =>
    rw [earlyLaw]
    split
    · next e => subst k; exact r
    · exact ih r.prefix _

theorem early_nn {p : Hist X n → ℝ} (hp : ∀ h, 0 ≤ p h) (k : ℕ) (hk : k ≤ n) :
    ∀ h, 0 ≤ earlyLaw k n hk p h := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact hp
  | succ m ih =>
    rw [earlyLaw]
    split
    · next e => subst k; exact hp
    · exact ih (forget_nn hp) _

theorem early_self (q : Hist X n → ℝ) : earlyLaw n n le_rfl q = q := by
  cases n with
  | zero => rfl
  | succ k => simp [earlyLaw]

theorem earlier_step (q : Hist X n → ℝ) (k : ℕ) (hk : k+1 ≤ n) :
    forget (earlyLaw (k+1) n hk q) = earlyLaw k n (by omega) q := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k = n
    · subst n
      rw [early_self]
      simp [earlyLaw, early_self]
    · simp only [earlyLaw, dif_neg (show k ≠ n+1 by omega),
        dif_neg (show k+1 ≠ n+1 by omega)]
      exact ih (forget q) (by omega)

variable {p : I → Hist X n → ℝ}

def Matches (T : Prefix.Tree V) (p : I → Hist X n → ℝ) (F : HistoryLaw X V)
    (S : Table X V) : Prop :=
  ∀ i k (hk : k ≤ n) v, Cond (earlyLaw k n hk (p i))
    (fun h => T.cut (F k h) v) (fun z => S k z v)

def Agrees (p : I → Hist X n → ℝ) (B S : Table X V) : Prop :=
  ∀ i k (hk : k ≤ n) z, 0 < mass (earlyLaw k n hk (p i)) z → B k z = S k z

theorem matches_iff {F : HistoryLaw X V} (hp : ∀ i h, 0 ≤ p i h)
    (tests : Probes K n p) :
    Matches T p F S ↔ Agrees p (summarize K T F) S := by
  have common : Matches T p F (summarize K T F) := by
    intro i k hk v x
    dsimp only
    rw [summarize_eq]
    exact (early_factor (tests_factor hp tests i) k hk).cond (fun h => T.cut (F k h) v) x
  constructor
  · intro m i k hk z hz
    funext v
    exact (common i k hk v).unique (m i k hk v) hz
  · intro a i k hk v z
    rw [common i k hk v z]
    rcases (mass_nn (early_nn (hp i) k hk) z).eq_or_lt with null | pos
    · rw [← null,zero_mul,zero_mul]
    · dsimp only
      rw [a i k hk z pos]

/-- Matching only positive-probability observations amounts to completing the
unused rows to a globally feasible table. One program serves every input. -/
theorem supported_iff (hp : ∀ i h, 0 ≤ p i h) (tests : Probes K n p) :
    (∃ P : Sampler X T, Matches T p (run P) S) ↔
    ∃ B, Feasible K T n B ∧ Agrees p B S := by
  constructor
  · rintro ⟨P,m⟩
    exact ⟨_,adapted_necessary K (run_adapted P n), (matches_iff hp tests).mp m⟩
  · rintro ⟨B,h,a⟩
    refine ⟨compile h,(matches_iff hp tests).mpr ?_⟩
    intro i k hk z hz
    rw [realize h k hk]
    exact a i k hk z hz

/-- Any adapted history law with the specified marginals can be replaced by a
local program. Only the prefix marginals are asserted to match. -/
theorem compress (hp : ∀ i h, 0 ≤ p i h) (tests : Probes K n p)
    {F : HistoryLaw X V} (a : Adapted T n F) (m : Matches T p F S) :
    ∃ P : Sampler X T, Matches T p (run P) S :=
  (supported_iff hp tests).mpr ⟨_,adapted_necessary K a,(matches_iff hp tests).mp m⟩


/-- The two local constraints are imposed only where some fixed input has
positive mass. There is no condition on the unused values of S. -/
def Visible (K : Kernel X) (T : Prefix.Tree V) (p : I → Hist X n → ℝ)
    (S : Table X V) : Prop :=
  ∀ i k (hk : k ≤ n) z, 0 < mass (earlyLaw k n hk (p i)) z →
    S k z T.root = 1 ∧ (∀ v, 0 ≤ T.stop (S k z) v) ∧
      ∀ v, incoming K T S k z v ≤ S k z v

theorem same_incoming {B : Table X V} (hp : ∀ i h, 0 ≤ p i h) (tests : Probes K n p)
    (i : I) (k : ℕ) (hk : k ≤ n) (z : X) (hz : 0 < mass (earlyLaw k n hk (p i)) z)
    (same : ∀ j (hj : j < k) x, 0 < mass (earlyLaw j n (le_trans (Nat.le_of_lt hj) hk) (p i)) x →
      B j x = S j x) :
    incoming K T B k z = incoming K T S k z := by
  cases k with
  | zero => rfl
  | succ j =>
    funext v
    change blend (K.a j z) (B j) v = blend (K.a j z) (S j) v
    apply sum_congr rfl
    intro x _
    rcases (K.nn j z x).eq_or_lt with zero | pos
    · simp [← zero]
    · have r := early_factor (tests_factor hp tests i) (j+1) hk
      have a := r.support (early_nn (hp i) _ hk) z x hz pos
      rw [earlier_step] at a
      rw [same j (by omega) x a]

/-- Use any harmless action on a row failing the local check. Such a row
cannot be used on the support of a visible-feasible table. -/
def dispatch (K : Kernel X) (T : Prefix.Tree V) (S : Table X V) : Sampler X T := by
  classical
  exact fun k z => if h : T.Legal (incoming K T S k z) (S k z) then h.policy else idle T

theorem dispatch_ok {k : ℕ} {z : X} (h : T.Legal (incoming K T S k z) (S k z)) :
    dispatch K T S k z = h.policy := by
  simp [dispatch,h]

/-- Direct version of the feasibility theorem with no completion hypothesis. -/
theorem visible_iff (hp : ∀ i h, 0 ≤ p i h) (tests : Probes K n p) :
    Visible K T p S ↔ ∃ P : Sampler X T, Matches T p (run P) S := by
  constructor
  · intro vis
    let P := dispatch K T S
    let B := summarize K T (run P)
    have F : Feasible K T n B := adapted_necessary K (run_adapted P n)
    refine ⟨P,(matches_iff hp tests).mpr ?_⟩
    intro i k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z hz
      have eq : incoming K T B k z = incoming K T S k z :=
        same_incoming hp tests i k hk z hz (fun j hj => ih j hj (by omega))
      have ok := F.local_step k hk z
      rw [eq] at ok
      obtain ⟨a,d,g⟩ := vis i k hk z hz
      have legal : T.Legal (incoming K T S k z) (S k z) :=
        ⟨ok.source,d,a.trans (((F k hk z).1).symm.trans ok.root),g⟩
      have step : P k z = legal.policy := dispatch_ok legal
      rw [rollout,eq,step,Legal.implements,cut_stop]
  · rintro ⟨P,m⟩ i k hk z hz
    have same := (matches_iff hp tests).mp m
    have eq : incoming K T (summarize K T (run P)) k z = incoming K T S k z :=
      same_incoming hp tests i k hk z hz (fun j _ => same i j _)
    have f := adapted_necessary K (run_adapted P n) k hk z
    rw [eq,same i k hk z hz] at f
    exact f

theorem stop_scale (T : Prefix.Tree V) (t : ℝ) (s : V → ℝ) :
    T.stop (fun v => t * s v) = fun v => t * T.stop s v := by
  funext v
  simp only [stop,kids,mul_sub,mul_sum]
  congr 1
  apply sum_congr rfl
  intro w _
  split
  · simp
  · split <;> simp

variable {F : HistoryLaw X V}

/-- The stop difference identifies the node law even on a null row, in
joint-mass form. -/
theorem Matches.nodes (m : Matches T p F S) (i : I) (k : ℕ) (hk : k ≤ n) (z : X) (v : V) :
    (∑ h, block (earlyLaw k n hk (p i)) z h * F k h v) =
    mass (earlyLaw k n hk (p i)) z * T.stop (S k z) v := by
  have eq : T.cut (blend (block (earlyLaw k n hk (p i)) z) (F k)) =
      fun u => mass (earlyLaw k n hk (p i)) z * S k z u := by
    rw [cut_blend]
    exact funext fun u => m i k hk u z
  have d := congrArg T.stop eq
  rw [stop_cut,stop_scale] at d
  exact congrFun d v

/-- One layer of the local cost identity. Setting leaf costs to zero excludes
the virtual reads after completion. -/
theorem Matches.cost (m : Matches T p F S) (i : I) (k : ℕ) (hk : k ≤ n)
    (c : X → V → ℝ) :
    (∑ h, earlyLaw k n hk (p i) h * ∑ v, c (tip h) v * F k h v) =
    ∑ z, mass (earlyLaw k n hk (p i)) z * ∑ v, c z v * T.stop (S k z) v := by
  let q := earlyLaw k n hk (p i)
  have cell (z : X) :
      mass q z * (∑ v, c z v * T.stop (S k z) v) =
      ∑ h, block q z h * ∑ v, c z v * F k h v := by
    simp only [mul_sum]
    rw [sum_comm (s := univ) (t := univ)]
    apply sum_congr rfl
    intro v _
    rw [mul_left_comm, ← m.nodes i k hk z v, mul_sum]
    apply sum_congr rfl
    intro h _
    exact mul_left_comm _ _ _
  change (∑ h, q h * ∑ v, c (tip h) v * F k h v) =
    ∑ z, mass q z * ∑ v, c z v * T.stop (S k z) v
  simp_rw [cell]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  simp [block,ite_mul]

/-- A terminal table prescribed as the subtree masses of a target node law
gives this law on each fixed input. It may be supported only on leaves. -/
theorem Matches.terminal (m : Matches T p F S) (i : I) (x : X)
    (last : ∀ z, mass (p i) z = if z = x then 1 else 0)
    (L : V → ℝ) (goal : S n x = T.cut L) (v : V) :
    ∑ h, p i h * F n h v = L v := by
  have eq := m.cost i n le_rfl (fun _ => atom v)
  rw [early_self (p i)] at eq
  simpa [last,ite_mul,goal,stop_cut,atom] using eq

#print axioms Prefix.Tree.indicator
#print axioms Prefix.Tree.cut_stop
#print axioms Prefix.Tree.stop_cut
#print axioms Prefix.Tree.Policy.gains
#print axioms Prefix.Tree.transport_iff
#print axioms adapted_necessary
#print axioms rollout
#print axioms program_iff
#print axioms supported_iff
#print axioms visible_iff
#print axioms compress
#print axioms Matches.nodes
#print axioms Matches.cost
#print axioms Matches.terminal

end Delivery
end
