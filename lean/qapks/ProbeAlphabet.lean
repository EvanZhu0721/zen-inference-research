import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete score construction from "No bounded probe alphabet realizes all exact prices",
§§3–5. A label i : Fin r stands for the paper's i+1. All values are exact reals. -/

noncomputable section
open Finset
open scoped Classical

namespace ProbeAlphabet
variable {r : ℕ}

/-! ## The separated indices -/

def M (r : ℕ) := 30 * r^2
def a (i : Fin r) := 2*r + (i.val + 1)
def k (i : Fin r) := 8*r^2 + 4*r*(i.val + 1)

def A (r : ℕ) := univ.image (@a r)
def K (r : ℕ) := univ.image (@k r)
def S (r : ℕ) := A r ∪ K r

theorem memA {l : ℕ} : l ∈ A r ↔ ∃ i : Fin r, a i = l := by simp [A]
theorem memK {l : ℕ} : l ∈ K r ↔ ∃ i : Fin r, k i = l := by simp [K]
theorem memS {l : ℕ} : l ∈ S r ↔ l ∈ A r ∨ l ∈ K r := mem_union
theorem a_mem (i : Fin r) : a i ∈ A r := memA.mpr ⟨i, rfl⟩
theorem k_mem (i : Fin r) : k i ∈ K r := memK.mpr ⟨i, rfl⟩
theorem aS (i : Fin r) : a i ∈ S r := memS.mpr (.inl (a_mem i))
theorem kS (i : Fin r) : k i ∈ S r := memS.mpr (.inr (k_mem i))

theorem a_band (i : Fin r) : 2*r < a i ∧ a i ≤ 3*r := by unfold a; omega

theorem k_band (i : Fin r) : 8*r^2 < k i ∧ k i ≤ 12*r^2 := by
  have h := Nat.mul_le_mul_left (4*r) (show i.val + 1 ≤ r by omega)
  have hi := i.isLt
  have hp : 0 < 4*r*(i.val + 1) := Nat.mul_pos (by omega) (by omega)
  unfold k
  constructor
  · omega
  · nlinarith only [h]

theorem r_sq (i : Fin r) : r ≤ r^2 := by
  have h : 1 ≤ r := Nat.zero_lt_of_lt i.isLt
  nlinarith only [Nat.mul_le_mul_left r h]

theorem a_lt_k (i j : Fin r) : a i < k j := by
  have := a_band i
  have := k_band j
  have := r_sq i
  omega

theorem a_not_K (i : Fin r) : a i ∉ K r := by
  intro h
  obtain ⟨j, hj⟩ := memK.mp h
  exact (a_lt_k i j).ne hj.symm

theorem k_not_A (i : Fin r) : k i ∉ A r := by
  intro h
  obtain ⟨j, hj⟩ := memA.mp h
  exact (a_lt_k j i).ne hj

theorem special_band {p : ℕ} (hp : p ∈ S r) : 0 < p ∧ p ≤ 12*r^2 := by
  rcases memS.mp hp with h | h
  · obtain ⟨i, rfl⟩ := memA.mp h
    have := a_band i
    have := r_sq i
    omega
  · obtain ⟨i, rfl⟩ := memK.mp h
    have := k_band i
    omega

theorem special_lt {p : ℕ} (hp : p ∈ S r) : p < M r := by
  have := special_band hp
  unfold M
  omega

theorem sum_lt {p t : ℕ} (hp : p ∈ S r) (ht : t ∈ S r) : p + t < M r := by
  have := special_band hp
  have := special_band ht
  unfold M
  omega

theorem k_gap {i j : Fin r} (h : i.val < j.val) : k i + 4*r ≤ k j := by
  have d := Nat.mul_le_mul_left (4*r) (show i.val + 1 + 1 ≤ j.val + 1 by omega)
  rw [Nat.mul_add, Nat.mul_one] at d
  unfold k
  omega

theorem cross_unique {i j u v : Fin r} (h : a i + k j = a u + k v) :
    i = u ∧ j = v := by
  have := a_band i
  have := a_band u
  have hj : j = v := by
    rcases lt_trichotomy j.val v.val with lt | eq | gt
    · have := k_gap lt
      omega
    · exact Fin.ext eq
    · have := k_gap gt
      omega
  subst v
  have he := Nat.add_right_cancel h
  unfold a at he
  exact ⟨Fin.ext (by omega), rfl⟩

theorem cross_out (i j : Fin r) : a i + k j ∉ S r := by
  have := a_band i
  have := k_band j
  have := r_sq i
  intro h
  rcases memS.mp h with h | h
  · obtain ⟨v, hv⟩ := memA.mp h
    have := a_band v
    omega
  · obtain ⟨v, hv⟩ := memK.mp h
    rcases lt_or_ge j.val v.val with lt | ge
    · have := k_gap lt
      omega
    · have d := Nat.mul_le_mul_left (4*r) (show v.val + 1 ≤ j.val + 1 by omega)
      unfold k at hv
      omega

theorem aa_out (i j : Fin r) : a i + a j ∉ S r := by
  have := a_band i
  have := a_band j
  have := r_sq i
  intro h
  rcases memS.mp h with h | h
  · obtain ⟨v, hv⟩ := memA.mp h
    have := a_band v
    omega
  · obtain ⟨v, hv⟩ := memK.mp h
    have := k_band v
    omega

theorem kk_out (i j : Fin r) : k i + k j ∉ S r := by
  have := k_band i
  have := k_band j
  intro h
  have := special_band h
  omega

theorem bands (i j u v s t : Fin r) :
    a i + a j < a u + k v ∧ a u + k v < k s + k t := by
  have := a_band i
  have := a_band j
  have := a_band u
  have := k_band v
  have := k_band s
  have := k_band t
  have := r_sq i
  omega

theorem sum_out {p t : ℕ} (hp : p ∈ S r) (ht : t ∈ S r) : p + t ∉ S r := by
  rcases memS.mp hp with h | h <;> rcases memS.mp ht with g | g
  · obtain ⟨i, rfl⟩ := memA.mp h
    obtain ⟨j, rfl⟩ := memA.mp g
    exact aa_out i j
  · obtain ⟨i, rfl⟩ := memA.mp h
    obtain ⟨j, rfl⟩ := memK.mp g
    exact cross_out i j
  · obtain ⟨i, rfl⟩ := memK.mp h
    obtain ⟨j, rfl⟩ := memA.mp g
    rw [Nat.add_comm]
    exact cross_out j i
  · obtain ⟨i, rfl⟩ := memK.mp h
    obtain ⟨j, rfl⟩ := memK.mp g
    exact kk_out i j

/-! ## Peaks and constants -/

def e : ℝ := 1 / 1000
def δ (r : ℕ) : ℝ := 1 / (4 * r)
def h (r : ℕ) : ℝ := 17 + δ r
def α (r : ℕ) : ℝ := e * δ r / M r
def q (r : ℕ) : ℝ := α r / (1 + α r)
def cap (r : ℕ) : ℝ := (M r : ℝ) + 3/2

theorem e_pos : 0 < e := by norm_num [e]

theorem M_pos (hr : 3 ≤ r) : (0 : ℝ) < M r := by
  have hr' : 0 < r := by omega
  exact Nat.cast_pos.mpr (Nat.mul_pos (by norm_num : 0 < 30) (pow_pos hr' 2))

theorem delta_bounds (hr : 3 ≤ r) : 0 < δ r ∧ δ r ≤ 1/12 := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0 : ℝ) < 4 * r := by linarith
  unfold δ
  exact ⟨one_div_pos.mpr hp, (div_le_iff hp).mpr (by linarith)⟩

theorem delta_scale (hr : 3 ≤ r) : (r : ℝ) * δ r = 1/4 := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold δ
  field_simp [hp.ne']
  ring

theorem alpha_pos (hr : 3 ≤ r) : 0 < α r :=
  div_pos (mul_pos e_pos (delta_bounds hr).1) (M_pos hr)

theorem q_bounds (hr : 3 ≤ r) : 0 < q r ∧ q r < 1 := by
  have ha := alpha_pos hr
  have hd : 0 < 1 + α r := by linarith
  exact ⟨div_pos ha hd, (div_lt_one hd).mpr (by linarith)⟩

theorem cancel_weight (hr : 3 ≤ r) : (1 - q r) * α r = q r := by
  have hd : 0 < 1 + α r := by linarith [alpha_pos hr]
  unfold q
  field_simp [hd.ne']

-- This seed removes the apparent recursion through H(a_i). H_a verifies it.
def seed (i : Fin r) : ℝ := (a i : ℝ) + e * 18
def peak (i : Fin r) : ℝ := 18 + h r + δ r * seed i / M r

def PeakAt (r l : ℕ) : Prop := ∃ i j : Fin r, i ≠ j ∧ a i + k j = l

def f (r l : ℕ) : ℝ :=
  if l ∈ A r then 18 else if l ∈ K r then 17 else
  if w : PeakAt r l then peak w.choose else 20

theorem fallback {l : ℕ} (hs : l ∉ S r) (hp : ¬ PeakAt r l) : f r l = 20 := by
  have ha : l ∉ A r := fun z => hs (memS.mpr (.inl z))
  have hk : l ∉ K r := fun z => hs (memS.mpr (.inr z))
  simp [f, ha, hk, hp]

theorem f_a (i : Fin r) : f r (a i) = 18 := by simp [f, a_mem]
theorem f_k (i : Fin r) : f r (k i) = 17 := by simp [f, k_mem, k_not_A]

theorem f_aa (i j : Fin r) : f r (a i + a j) = 20 := by
  apply fallback (aa_out i j)
  rintro ⟨u,v,_,he⟩
  exact (bands i j u v i j).1.ne he.symm

theorem f_kk (i j : Fin r) : f r (k i + k j) = 20 := by
  apply fallback (kk_out i j)
  rintro ⟨u,v,_,he⟩
  exact (bands i j u v i j).2.ne he

theorem f_diag (i : Fin r) : f r (a i + k i) = 20 := by
  apply fallback (cross_out i i)
  rintro ⟨u,v,huv,he⟩
  obtain ⟨rfl, rfl⟩ := cross_unique he
  exact huv rfl

theorem f_cross {i j : Fin r} (hne : i ≠ j) : f r (a i + k j) = peak i := by
  have hs := cross_out i j
  have ha : a i + k j ∉ A r := fun z => hs (memS.mpr (.inl z))
  have hk : a i + k j ∉ K r := fun z => hs (memS.mpr (.inr z))
  have w : PeakAt r (a i + k j) := ⟨i,j,hne,rfl⟩
  unfold f
  rw [if_neg ha, if_neg hk, dif_pos w]
  obtain ⟨_,_,he⟩ := w.choose_spec
  exact congrArg peak (cross_unique he).1

theorem seed_bounds (i : Fin r) : 0 < seed i ∧ seed i < M r := by
  have hM : (a i : ℝ) + 1 ≤ M r := by exact_mod_cast special_lt (aS i)
  have hn : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
  unfold seed e
  constructor <;> linarith only [hM, hn]

theorem peak_bounds (hr : 3 ≤ r) (i : Fin r) :
    35 + δ r < peak i ∧ peak i < 35 + 2 * δ r := by
  have hd := (delta_bounds hr).1
  have hm := M_pos hr
  have ht := div_pos (mul_pos hd (seed_bounds i).1) hm
  have hu := (div_lt_iff hm).mpr (mul_lt_mul_of_pos_left (seed_bounds i).2 hd)
  unfold peak h
  constructor <;> linarith

theorem f_bounds (hr : 3 ≤ r) (l : ℕ) :
    17 ≤ f r l ∧ f r l < 35 + 2 * δ r := by
  have hd := (delta_bounds hr).1
  unfold f
  split_ifs with _ _ w
  · constructor <;> linarith
  · constructor <;> linarith
  · exact ⟨by linarith [(peak_bounds hr w.choose).1], (peak_bounds hr w.choose).2⟩
  · constructor <;> linarith

theorem peak_iff (hr : 3 ≤ r) (l : ℕ) : 20 < f r l ↔ PeakAt r l := by
  constructor
  · intro he
    by_contra hn
    unfold f at he
    rw [dif_neg hn] at he
    split_ifs at he <;> norm_num at he
  · rintro ⟨i,j,hne,rfl⟩
    rw [f_cross hne]
    linarith [(peak_bounds hr i).1, (delta_bounds hr).1]

theorem ordinary_lower (hr : 3 ≤ r) {l : ℕ} (hs : l ∉ S r) : 20 ≤ f r l := by
  by_cases hp : PeakAt r l
  · exact ((peak_iff hr l).mpr hp).le
  · exact (fallback hs hp).ge

/-! ## Scores on the entire geometric sequence and at zero ratio

For n > N the remaining distance to the endpoint is multiplied by 2^(-(n-N)).
This is the value on the last straight segment in ratio coordinates. -/

structure Score where
  grid : ℕ → ℝ
  top : ℝ

def extend (N : ℕ) (b : ℕ → ℝ) (z : ℝ) (l : ℕ) : ℝ :=
  if l ≤ N then b l else z - (z - b N) / (2 : ℝ)^(l-N)

def base (r : ℕ) (b : ℕ → ℝ) : Score where
  grid := extend (M r) (fun l => if l = 0 then 0 else (l : ℝ) + e * b l) (cap r)
  top := cap r

def H (r : ℕ) := base r (f r)
def G (r : ℕ) := base r (fun _ => 16)

def bump (r p l : ℕ) : ℝ :=
  if l = 0 ∨ (p ∈ A r ∧ l ∈ K r) then 0 else e * δ r

def E (r p : ℕ) (l : ℕ) := extend (M r - p) (bump r p) 0 l

def D (l : ℕ) (V : Score) : Score where
  grid m := V.grid (l+m) - V.grid l
  top := V.top - V.grid l

def U (r p : ℕ) : Score where
  grid l := (D p (H r)).grid l + E r p l
  top := (D p (H r)).top

def family (r : ℕ) : Finset Score :=
  insert (H r) (insert (G r) ((S r).image (U r)))

theorem H_mem : H r ∈ family r := mem_insert_self _ _
theorem G_mem : G r ∈ family r := mem_insert_of_mem (mem_insert_self _ _)
theorem U_mem {p : ℕ} (hp : p ∈ S r) : U r p ∈ family r :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem (U r) hp))

theorem member {V : Score} :
    V ∈ family r ↔ V = H r ∨ V = G r ∨ ∃ p ∈ S r, U r p = V := by
  simp [family]

theorem base_grid {l : ℕ} (b : ℕ → ℝ) (hl : 0 < l) (hm : l ≤ M r) :
    (base r b).grid l = (l : ℝ) + e * b l := by
  simp [base, extend, hm, hl.ne']

theorem H_grid {l : ℕ} (hl : 0 < l) (hm : l ≤ M r) :
    (H r).grid l = (l : ℝ) + e * f r l := base_grid _ hl hm

theorem G_grid {l : ℕ} (hl : 0 < l) (hm : l ≤ M r) :
    (G r).grid l = (l : ℝ) + e * 16 := base_grid _ hl hm

theorem H_a (i : Fin r) : (H r).grid (a i) = seed i := by
  rw [H_grid (special_band (aS i)).1 (special_lt (aS i)).le, f_a]
  rfl

theorem H_k (i : Fin r) : (H r).grid (k i) = (k i : ℝ) + e * 17 := by
  rw [H_grid (special_band (kS i)).1 (special_lt (kS i)).le, f_k]

theorem H_sum {p t : ℕ} (hp : p ∈ S r) (ht : t ∈ S r) :
    (H r).grid (p+t) = (p : ℝ) + t + e * f r (p+t) := by
  have hpos := (special_band hp).1
  rw [H_grid (by omega) (sum_lt hp ht).le, Nat.cast_add]

theorem E_grid {p l : ℕ} (hl : 0 < l) (hm : p + l ≤ M r) :
    E r p l = if p ∈ A r ∧ l ∈ K r then 0 else e * δ r := by
  simp [E, extend, show l ≤ M r - p by omega, bump, hl.ne']

theorem E_at_cross (i j : Fin r) : E r (a i) (k j) = 0 := by
  rw [E_grid (special_band (kS j)).1 (sum_lt (aS i) (kS j)).le,
    if_pos ⟨a_mem i, k_mem j⟩]

theorem U_aa (i j : Fin r) :
    (U r (a i)).grid (a j) = (a j : ℝ) + e * (2 + δ r) := by
  unfold U D
  dsimp
  rw [H_sum (aS i) (aS j), f_aa, H_a,
    E_grid (special_band (aS j)).1 (sum_lt (aS i) (aS j)).le,
    if_neg (fun z => a_not_K j z.2)]
  unfold seed
  ring

theorem U_kk (i j : Fin r) :
    (U r (k i)).grid (k j) = (k j : ℝ) + e * (3 + δ r) := by
  unfold U D
  dsimp
  rw [H_sum (kS i) (kS j), f_kk, H_k,
    E_grid (special_band (kS j)).1 (sum_lt (kS i) (kS j)).le,
    if_neg (fun z => k_not_A i z.1)]
  ring

theorem U_ka (j i : Fin r) :
    (U r (k j)).grid (a i) = (a i : ℝ) + e * (f r (a i + k j) - 17 + δ r) := by
  unfold U D
  dsimp
  rw [H_sum (kS j) (aS i), Nat.add_comm (k j), H_k,
    E_grid (special_band (aS i)).1 (sum_lt (kS j) (aS i)).le,
    if_neg (fun z => k_not_A j z.1)]
  ring

/-! ## The actual maximum of the expected scores -/

def price (r : ℕ) (law : Score → ℝ) : ℝ :=
  (family r).sup' ⟨H r, H_mem⟩ law

theorem quote_le {V : Score} (hv : V ∈ family r) (law : Score → ℝ) :
    law V ≤ price r law := le_sup' law hv

theorem price_eq {law : Score → ℝ} {x : ℝ}
    (upper : ∀ V ∈ family r, law V ≤ x)
    (attained : ∃ V ∈ family r, law V = x) : price r law = x := by
  obtain ⟨V,hv,he⟩ := attained
  exact le_antisymm (sup'_le _ _ upper) (he ▸ quote_le hv law)

def I (r : ℕ) (V : Score) : ℝ := (∑ i : Fin r, V.grid (a i)) / r

def J (j : Fin r) (V : Score) : ℝ := (1 - q r) * V.grid (k j) + q r * V.top

def ask (j : Fin r) : ℝ := (1 - q r) * ((k j : ℝ) + e * h r) + q r * cap r

/-! ## A common two-column offer, with one strict exception -/

theorem cross_identity {i j : Fin r} (hne : i ≠ j) :
    (D (a i) (H r)).grid (k j) =
      (k j : ℝ) + e * h r + α r * (H r).grid (a i) := by
  change (H r).grid (a i + k j) - (H r).grid (a i) = _
  rw [H_sum (aS i) (kS j), f_cross hne, H_a]
  unfold peak seed α
  ring

theorem diag_identity (i : Fin r) :
    (D (a i) (H r)).grid (k i) = (k i : ℝ) + e * 2 := by
  change (H r).grid (a i + k i) - (H r).grid (a i) = _
  rw [H_sum (aS i) (kS i), f_diag, H_a]
  unfold seed
  ring

theorem J_Ua (i j : Fin r) : J j (U r (a i)) = J j (D (a i) (H r)) := by
  unfold J U
  dsimp
  rw [E_at_cross, add_zero]

theorem J_cross (hr : 3 ≤ r) {i j : Fin r} (hne : i ≠ j) :
    J j (D (a i) (H r)) = ask j := by
  unfold J ask
  rw [cross_identity hne]
  change _ + q r * (cap r - (H r).grid (a i)) = _
  have hc := congrArg (fun t => t * (H r).grid (a i)) (cancel_weight hr)
  dsimp at hc
  linarith only [hc]

theorem J_strict (hr : 3 ≤ r) {j : Fin r} {V : Score}
    (low : V.grid (k j) < (k j : ℝ) + e * h r) (ht : V.top ≤ cap r) :
    J j V < ask j := by
  obtain ⟨hq,hq'⟩ := q_bounds hr
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left low (sub_pos.mpr hq'))
    (mul_le_mul_of_nonneg_left ht hq.le)

theorem J_diag (hr : 3 ≤ r) (j : Fin r) : J j (D (a j) (H r)) < ask j := by
  apply J_strict hr
  · rw [diag_identity]
    unfold h e
    linarith [(delta_bounds hr).1]
  · change cap r - (H r).grid (a j) ≤ cap r
    rw [H_a]
    exact sub_le_self _ (seed_bounds j).1.le

theorem J_H (hr : 3 ≤ r) (j : Fin r) : J j (H r) < ask j := by
  refine J_strict hr ?_ le_rfl
  rw [H_k]
  unfold h e
  linarith [(delta_bounds hr).1]

theorem J_G (hr : 3 ≤ r) (j : Fin r) : J j (G r) < ask j := by
  refine J_strict hr ?_ le_rfl
  rw [G_grid (special_band (kS j)).1 (special_lt (kS j)).le]
  unfold h e
  linarith [(delta_bounds hr).1]

theorem J_Uk (hr : 3 ≤ r) (i j : Fin r) : J j (U r (k i)) < ask j := by
  apply J_strict hr
  · rw [U_kk]
    unfold h e
    linarith
  · change cap r - (H r).grid (k i) ≤ cap r
    rw [H_k]
    exact sub_le_self _ (add_nonneg (Nat.cast_nonneg _) (mul_nonneg e_pos.le (by norm_num)))

theorem other_label (hr : 3 ≤ r) (j : Fin r) : ∃ i : Fin r, i ≠ j := by
  by_cases hj : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun he => by have : 1 = j.val := congrArg Fin.val he; omega⟩
  · exact ⟨⟨0, by omega⟩, fun he => hj (congrArg Fin.val he.symm)⟩

theorem price_J (hr : 3 ≤ r) (j : Fin r) : price r (J j) = ask j := by
  apply price_eq
  · intro V hV
    rcases member.mp hV with rfl | rfl | ⟨p,hp,rfl⟩
    · exact (J_H hr j).le
    · exact (J_G hr j).le
    rcases memS.mp hp with ha | hk
    · obtain ⟨i,rfl⟩ := memA.mp ha
      rw [J_Ua]
      by_cases he : i = j
      · subst i
        exact (J_diag hr j).le
      · exact (J_cross hr he).le
    · obtain ⟨i,rfl⟩ := memK.mp hk
      exact (J_Uk hr i j).le
  · obtain ⟨i,hne⟩ := other_label hr j
    exact ⟨_, U_mem (aS i), (J_Ua i j).trans (J_cross hr hne)⟩

theorem J_gain_iff (hr : 3 ≤ r) (i j : Fin r) :
    J j (D (a i) (H r)) = price r (J j) ↔ i ≠ j := by
  rw [price_J hr]
  exact ⟨fun he hij => by subst i; exact (J_diag hr j).ne he, J_cross hr⟩

theorem J_gap (hr : 3 ≤ r) (j : Fin r) :
    price r (J j) - J j (D (a j) (H r)) =
      (1 - q r) * e * (15 + δ r) + q r * (H r).grid (a j) := by
  rw [price_J hr]
  unfold J ask h
  rw [diag_identity]
  change _ - (_ + q r * (cap r - (H r).grid (a j))) = _
  ring

theorem J_maximizers (hr : 3 ≤ r) (j : Fin r) (V : Score) :
    (V ∈ family r ∧ J j V = price r (J j)) ↔
      ∃ i : Fin r, i ≠ j ∧ V = U r (a i) := by
  constructor
  · rintro ⟨hV,he⟩
    rcases member.mp hV with rfl | rfl | ⟨p,hp,rfl⟩
    · exact ((J_H hr j).ne (he.trans (price_J hr j))).elim
    · exact ((J_G hr j).ne (he.trans (price_J hr j))).elim
    rcases memS.mp hp with ha | hk
    · obtain ⟨i,rfl⟩ := memA.mp ha
      rw [J_Ua] at he
      exact ⟨i, (J_gain_iff hr i j).mp he, rfl⟩
    · obtain ⟨i,rfl⟩ := memK.mp hk
      exact ((J_Uk hr i j).ne (he.trans (price_J hr j))).elim
  · rintro ⟨i,hne,rfl⟩
    exact ⟨U_mem (aS i), (J_Ua i j).trans ((J_gain_iff hr i j).mpr hne)⟩

/-! ## The uniform first purchase

The term at i=j is charged exactly once, before dividing by the size of the row. -/

theorem row_limit (hr : 3 ≤ r) :
    (((r : ℝ) - 1) * (18 + 2 * δ r) + 3) / r + δ r < 18 := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [← lt_sub_iff_add_lt, div_lt_iff hp]
  linarith only [delta_scale hr, (delta_bounds hr).1]

theorem row_sum_bound (hr : 3 ≤ r) (j : Fin r) :
    (∑ i : Fin r, (f r (a i + k j) - 17 + δ r)) ≤
      ((r : ℝ) - 1) * (18 + 2 * δ r) + 3 + r * δ r := by
  calc
    _ ≤ ∑ i : Fin r, (18 + 2 * δ r + δ r - if i = j then 15 + 2 * δ r else 0) := by
      apply sum_le_sum
      intro i _
      by_cases he : i = j
      · subst i
        rw [if_pos rfl, f_diag]
        linarith
      · rw [if_neg he, f_cross he]
        linarith only [(peak_bounds hr i).2]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, sum_ite_eq', if_pos (mem_univ j), card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring

theorem I_Uk (hr : 3 ≤ r) (j : Fin r) : I r (U r (k j)) < I r (H r) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have lim := row_limit hr
  rw [← lt_sub_iff_add_lt, div_lt_iff hp] at lim
  have hs : (∑ i : Fin r, (f r (a i + k j) - 17 + δ r)) < (r : ℝ) * 18 := by
    linarith only [row_sum_bound hr j, lim]
  unfold I
  apply (div_lt_div_right hp).mpr
  simp_rw [U_ka, H_a, seed, sum_add_distrib, ← mul_sum]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left hs e_pos]

theorem I_pointwise (hr : 3 ≤ r) {V : Score}
    (hV : ∀ i : Fin r, V.grid (a i) < (H r).grid (a i)) : I r V < I r (H r) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let i : Fin r := ⟨0, by omega⟩
  exact (div_lt_div_right hp).mpr
    (sum_lt_sum (fun t _ => (hV t).le) ⟨i,mem_univ _,hV i⟩)

theorem I_G (hr : 3 ≤ r) : I r (G r) < I r (H r) := by
  apply I_pointwise hr
  intro i
  rw [G_grid (special_band (aS i)).1 (special_lt (aS i)).le, H_a]
  unfold seed e
  linarith

theorem I_Ua (hr : 3 ≤ r) (j : Fin r) : I r (U r (a j)) < I r (H r) := by
  apply I_pointwise hr
  intro i
  rw [U_aa, H_a]
  unfold seed e
  linarith only [(delta_bounds hr).2]

theorem I_best (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) :
    V = H r ∨ I r V < I r (H r) := by
  rcases member.mp hv with h | rfl | ⟨p,hp,rfl⟩
  · exact .inl h
  · exact .inr (I_G hr)
  right
  rcases memS.mp hp with ha | hk
  · obtain ⟨i,rfl⟩ := memA.mp ha
    exact I_Ua hr i
  · obtain ⟨i,rfl⟩ := memK.mp hk
    exact I_Uk hr i

theorem price_I (hr : 3 ≤ r) : price r (I r) = I r (H r) := by
  refine price_eq ?_ ⟨_, H_mem, rfl⟩
  intro V hv
  rcases I_best hr hv with rfl | lt
  · exact le_rfl
  · exact lt.le

/-! ## Bounds at every index, including the open tail -/

theorem pow_two_lower (n : ℕ) : 1 ≤ (2 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; linarith

theorem tail_formula (N : ℕ) (b : ℕ → ℝ) (z : ℝ) {n : ℕ} (hn : N ≤ n) :
    z - extend N b z n = (z - extend N b z N) / (2 : ℝ)^(n-N) := by
  rcases hn.eq_or_lt with rfl | lt
  · simp
  · simp [extend, lt.not_le]

theorem E_tail {p n : ℕ} (hn : M r - p ≤ n) :
    E r p n = E r p (M r - p) / (2 : ℝ)^(n-(M r-p)) := by
  simpa [E, neg_div] using tail_formula (M r - p) (bump r p) 0 hn

theorem E_bounds (hr : 3 ≤ r) (p n : ℕ) :
    0 ≤ E r p n ∧ E r p n ≤ e * δ r := by
  have hd := (mul_pos e_pos (delta_bounds hr).1).le
  have inside : ∀ t, t ≤ M r - p → 0 ≤ E r p t ∧ E r p t ≤ e * δ r := by
    intro t ht
    unfold E extend
    rw [if_pos ht]
    unfold bump
    split <;> simp [hd]
  rcases le_total n (M r - p) with le | le
  · exact inside n le
  · rw [E_tail le]
    have hu := inside (M r - p) le_rfl
    have hp := pow_two_lower (n-(M r-p))
    exact ⟨div_nonneg hu.1 (by linarith), (div_le_iff (by linarith : 0 < (2 : ℝ)^(n-(M r-p)))).mpr
      (hu.2.trans (le_mul_of_one_le_right hd hp))⟩

theorem E_zero_iff (hr : 3 ≤ r) {p n : ℕ} (hp : p ∈ S r) (hn : 0 < n) :
    E r p n = 0 ↔ p ∈ A r ∧ n ∈ K r := by
  have hd := mul_pos e_pos (delta_bounds hr).1
  by_cases hm : p + n ≤ M r
  · rw [E_grid hn hm]
    by_cases he : p ∈ A r ∧ n ∈ K r
    · rw [if_pos he]
      exact iff_of_true rfl he
    · rw [if_neg he]
      exact iff_of_false hd.ne' he
  · have hpk : ∀ t, M r - p ≤ t → t ∉ K r := by
      intro t ht hk
      have := sum_lt hp (memS.mpr (.inr hk))
      omega
    have hlt := special_lt hp
    have ht : M r - p ≤ n := by omega
    rw [E_tail ht, E_grid (show 0 < M r - p by omega) (by omega),
      if_neg (fun z => hpk _ le_rfl z.2)]
    have he := div_pos hd (show 0 < (2 : ℝ)^(n-(M r-p)) by positivity)
    simp [he.ne', hpk n ht]

def Window (b : ℕ → ℝ) : Prop := ∀ n, 16 ≤ b n ∧ b n ≤ 36

theorem H_window (hr : 3 ≤ r) : Window (f r) := by
  intro n
  obtain ⟨hl,hh⟩ := f_bounds hr n
  constructor <;> linarith [(delta_bounds hr).2]

theorem G_window : Window (fun _ => 16) := fun _ => ⟨le_rfl, by norm_num⟩

theorem base_window {b : ℕ → ℝ} (hb : Window b) {l : ℕ} (hl : 0 < l) (hm : l ≤ M r) :
    (l : ℝ) + 16/1000 ≤ (base r b).grid l ∧ (base r b).grid l ≤ (l : ℝ) + 36/1000 := by
  rw [base_grid b hl hm]
  unfold e
  obtain ⟨hl',hu⟩ := hb l
  constructor <;> linarith

theorem base_last (hr : 3 ≤ r) {b : ℕ → ℝ} (hb : Window b) :
    1464/1000 ≤ cap r - (base r b).grid (M r) ∧ cap r - (base r b).grid (M r) ≤ 1484/1000 := by
  have hm : 0 < M r := by exact_mod_cast M_pos hr
  obtain ⟨hl,hu⟩ := base_window hb hm le_rfl
  unfold cap
  constructor <;> linarith

theorem base_tail {b : ℕ → ℝ} {n : ℕ} (hn : M r ≤ n) :
    cap r - (base r b).grid n = (cap r - (base r b).grid (M r)) / (2 : ℝ)^(n-M r) :=
  tail_formula (M r) (fun l => if l = 0 then 0 else (l : ℝ) + e * b l) (cap r) hn

theorem base_remaining (hr : 3 ≤ r) {b : ℕ → ℝ} (hb : Window b)
    {n : ℕ} (hn : M r < n) :
    0 < cap r - (base r b).grid n ∧ cap r - (base r b).grid n ≤ 75/100 := by
  rw [base_tail hn.le]
  have hp : 2 ≤ (2 : ℝ)^(n-M r) := by
    rw [show n - M r = (n - M r - 1) + 1 by omega, pow_succ]
    linarith only [pow_two_lower (n-M r-1)]
  obtain ⟨hl,hu⟩ := base_last hr hb
  have hpos : 0 < (2 : ℝ)^(n-M r) := by positivity
  exact ⟨div_pos (by linarith) hpos, (div_le_iff hpos).mpr (by linarith)⟩

theorem base_past (hr : 3 ≤ r) {b : ℕ → ℝ} (hb : Window b)
    {n : ℕ} (hn : M r < n) : (base r b).grid n < (n : ℝ) - 22/100 := by
  by_cases he : n = M r + 1
  · subst n
    have ht := base_tail (b := b) (n := M r + 1) (Nat.le_succ (M r))
    rw [Nat.add_sub_cancel_left, pow_one] at ht
    have hl := (base_last hr hb).1
    unfold cap at ht hl
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  · have hc := (base_remaining hr hb hn).1
    have hg : (M r : ℝ) + 2 ≤ n := by exact_mod_cast (show M r + 2 ≤ n by omega)
    unfold cap at hc
    linarith

theorem bump_size (hr : 3 ≤ r) : 0 < e * δ r ∧ e * δ r < 1/1000 := by
  have hd := delta_bounds hr
  unfold e
  constructor <;> linarith [hd.1, hd.2]

/-! ## Increments and the final segment

The finite mesh ends at N. The last interval has the same width as step N-1.
The predicates below concern the knots, including the tail at every integer. -/

structure Shape (V : Score) (N : ℕ) : Prop where
  nonempty : 0 < N
  neutral : V.grid 0 = 0
  step : ∀ l, l < N →
    97/100 < V.grid (l+1) - V.grid l ∧ V.grid (l+1) - V.grid l < 104/100
  last : 145/100 < V.top - V.grid N ∧ V.top - V.grid N ≤ 3/2
  tail : ∀ l, N ≤ l → V.top - V.grid l = (V.top - V.grid N) / (2 : ℝ)^(l-N)

theorem base_step {b : ℕ → ℝ} (hb : Window b) {l : ℕ} (hl : l < M r) :
    98/100 ≤ (base r b).grid (l+1) - (base r b).grid l ∧
    (base r b).grid (l+1) - (base r b).grid l ≤ 1036/1000 := by
  obtain ⟨lo,hi⟩ := base_window (l := l+1) hb (Nat.succ_pos l) hl
  rw [Nat.cast_add, Nat.cast_one] at lo hi
  by_cases he : l = 0
  · subst l
    have hz : (base r b).grid 0 = 0 := by simp [base, extend]
    rw [Nat.cast_zero] at lo hi
    constructor <;> linarith only [hz, lo, hi]
  · obtain ⟨lo',hi'⟩ := base_window hb (Nat.pos_of_ne_zero he) hl.le
    constructor <;> linarith only [lo, hi, lo', hi']

theorem base_shape (hr : 3 ≤ r) {b : ℕ → ℝ} (hb : Window b) : Shape (base r b) (M r) := by
  refine ⟨by exact_mod_cast M_pos hr, by simp [base, extend], ?_, ?_, fun _ hn => base_tail hn⟩
  · intro l hl
    obtain ⟨lo,hi⟩ := base_step hb hl
    constructor <;> linarith only [lo,hi]
  · change 145/100 < cap r - (base r b).grid (M r) ∧ cap r - (base r b).grid (M r) ≤ 3/2
    obtain ⟨lo,hi⟩ := base_last hr hb
    constructor <;> linarith only [lo,hi]

theorem U_remaining (r p l : ℕ) :
    (U r p).top - (U r p).grid l = cap r - (H r).grid (p+l) - E r p l := by
  change cap r - (H r).grid p - ((H r).grid (p+l) - (H r).grid p + E r p l) = _
  ring

theorem U_shape (hr : 3 ≤ r) {p : ℕ} (hp : p ∈ S r) : Shape (U r p) (M r - p) := by
  have hp' := special_lt hp
  have hn : p + (M r - p) = M r := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · simp [U, D, E, extend, bump]
  · intro l hl
    have hm : p + l < M r := by omega
    have st : 98/100 ≤ (H r).grid (p+l+1) - (H r).grid (p+l) ∧
        (H r).grid (p+l+1) - (H r).grid (p+l) ≤ 1036/1000 :=
      base_step (H_window hr) hm
    obtain ⟨lo,hi⟩ := E_bounds hr p l
    obtain ⟨lo',hi'⟩ := E_bounds hr p (l+1)
    unfold U D
    dsimp
    rw [← Nat.add_assoc]
    constructor <;> linarith only [st.1,st.2,lo,hi,lo',hi',(bump_size hr).2]
  · rw [U_remaining, hn]
    have last : 1464/1000 ≤ cap r - (H r).grid (M r) ∧
        cap r - (H r).grid (M r) ≤ 1484/1000 := base_last hr (H_window hr)
    obtain ⟨lo,hi⟩ := E_bounds hr p (M r - p)
    constructor <;> linarith only [last.1,last.2,lo,hi,(bump_size hr).2]
  · intro l hl
    have ht : cap r - (H r).grid (p+l) =
        (cap r - (H r).grid (M r)) / (2 : ℝ)^(p+l-M r) :=
      base_tail (b := f r) (by omega)
    rw [U_remaining, U_remaining, hn, ht, E_tail hl,
      show p + l - M r = l - (M r - p) by omega, ← sub_div]

theorem family_shape (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) :
    ∃ N ≤ M r, Shape V N := by
  rcases member.mp hv with rfl | rfl | ⟨p,hp,rfl⟩
  · exact ⟨_, le_rfl, base_shape hr (H_window hr)⟩
  · exact ⟨_, le_rfl, base_shape hr G_window⟩
  · exact ⟨_, Nat.sub_le _ _, U_shape hr hp⟩

theorem Shape.slope_order {V : Score} {N : ℕ} (sh : Shape V N) {l : ℕ} (hl : l + 1 < N) :
    V.grid (l+1) - V.grid l < 2 * (V.grid (l+2) - V.grid (l+1)) := by
  linarith only [(sh.step l (by omega)).2, (sh.step (l+1) hl).1]

theorem Shape.last_order {V : Score} {N : ℕ} (sh : Shape V N) :
    V.grid N - V.grid (N-1) < V.top - V.grid N := by
  have hN := sh.nonempty
  have hi := (sh.step (N-1) (by omega)).2
  rw [show N-1+1 = N by omega] at hi
  linarith only [hi,sh.last.1]

theorem Shape.inside {V : Score} {N : ℕ} (sh : Shape V N) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ N) : V.grid i ≤ V.grid j := by
  induction hij with
  | refl => exact le_rfl
  | @step n _ ih =>
    exact (ih (by omega)).trans (by linarith only [(sh.step n hj).1])

theorem Shape.below {V : Score} {N : ℕ} (sh : Shape V N) (l : ℕ) :
    V.grid l < V.top := by
  rcases le_total N l with h | h
  · apply sub_pos.mp
    rw [sh.tail l h]
    exact div_pos (by linarith only [sh.last.1]) (by positivity)
  · linarith only [sh.inside h le_rfl, sh.last.1]

theorem Shape.past {V : Score} {N l : ℕ} (sh : Shape V N) (hl : N < l) :
    V.top - V.grid l ≤ 3/4 := by
  rw [sh.tail l hl.le]
  have hp : 2 ≤ (2 : ℝ)^(l-N) := by
    rw [show l - N = (l - N - 1) + 1 by omega, pow_succ]
    linarith only [pow_two_lower (l-N-1)]
  exact (div_le_iff (by positivity : 0 < (2 : ℝ)^(l-N))).mpr (by linarith only [hp,sh.last.2])

theorem Shape.positive {V : Score} {N l : ℕ} (sh : Shape V N) (hl : 0 < l) :
    97/100 < V.grid l := by
  have hfirst : 97/100 < V.grid 1 := by
    have hs := (sh.step 0 sh.nonempty).1
    rw [sh.neutral, sub_zero] at hs
    exact hs
  rcases le_or_gt l N with hi | hi
  · exact hfirst.trans_le (sh.inside hl hi)
  · have hn := hfirst.trans_le (sh.inside (show 1 ≤ N from sh.nonempty) le_rfl)
    linarith only [hn, sh.last.1, sh.past hi]

/-! ## Column tests for an arbitrary nonneutral offer

none is the plus-only reply ω. The missing minus-only column has weight zero.
Each supported column has strictly positive mass. -/

def legal (r : ℕ) : Option ℕ → Prop
  | none => True
  | some m => 0 < m ∧ m ≤ M r

def Score.atCol (V : Score) : Option ℕ → ℝ
  | none => V.top
  | some m => V.grid m

structure Offer (r : ℕ) where
  supp : Finset (Option ℕ)
  mass : Option ℕ → ℝ
  valid : ∀ c ∈ supp, legal r c
  positive : ∀ c ∈ supp, 0 < mass c
  total : (∑ c ∈ supp, mass c) = 1

def pay (u : Offer r) (V : Score) := ∑ c ∈ u.supp, u.mass c * V.atCol c

theorem Offer.nonempty (u : Offer r) : u.supp.Nonempty := by
  by_contra hu
  have hz := u.total
  rw [not_nonempty_iff_eq_empty.mp hu, sum_empty] at hz
  exact zero_ne_one hz

theorem pay_le (u : Offer r) {X Y : Score}
    (le : ∀ c ∈ u.supp, X.atCol c ≤ Y.atCol c) : pay u X ≤ pay u Y :=
  sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (le c hc) (u.positive c hc).le

theorem pay_strict (u : Offer r) {X Y : Score}
    (le : ∀ c ∈ u.supp, X.atCol c ≤ Y.atCol c)
    {c : Option ℕ} (hc : c ∈ u.supp) (lt : X.atCol c < Y.atCol c) :
    pay u X < pay u Y :=
  sum_lt_sum (fun t ht => mul_le_mul_of_nonneg_left (le t ht) (u.positive t ht).le)
    ⟨c, hc, mul_lt_mul_of_pos_left lt (u.positive c hc)⟩

theorem pay_lt (u : Offer r) {X Y : Score}
    (lt : ∀ c ∈ u.supp, X.atCol c < Y.atCol c) : pay u X < pay u Y := by
  obtain ⟨c,hc⟩ := u.nonempty
  exact pay_strict u (fun t ht => (lt t ht).le) hc (lt c hc)

theorem pay_floor (hr : 3 ≤ r) (u : Offer r) {V : Score} (hv : V ∈ family r) :
    97/100 < pay u V := by
  obtain ⟨N,_,sh⟩ := family_shape hr hv
  have low : ∀ c ∈ u.supp, 97/100 < V.atCol c := by
    intro c hc
    cases c with
    | none => exact (sh.positive (show 0 < 1 by omega)).trans (sh.below 1)
    | some m => exact sh.positive (l := m) (show 0 < m ∧ m ≤ M r from u.valid _ hc).1
  have lt : ∀ c ∈ u.supp, u.mass c * (97/100) < u.mass c * V.atCol c :=
    fun c hc => mul_lt_mul_of_pos_left (low c hc) (u.positive c hc)
  obtain ⟨c,hc⟩ := u.nonempty
  have hsum := sum_lt_sum (fun t ht => (lt t ht).le) ⟨c,hc,lt c hc⟩
  rw [← sum_mul, u.total, one_mul] at hsum
  exact hsum

theorem offer_floor (hr : 3 ≤ r) (u : Offer r) : 1 < price r (pay u) := by
  have low : ∀ c ∈ u.supp, 1 < (G r).atCol c := by
    intro c hc
    cases c with
    | none =>
      change 1 < cap r
      unfold cap
      linarith only [M_pos hr]
    | some m =>
      obtain ⟨hm,hm'⟩ : 0 < m ∧ m ≤ M r := u.valid _ hc
      have hcast : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
      change 1 < (G r).grid m
      rw [G_grid hm hm']
      linarith only [e_pos, hcast]
  have lt : ∀ c ∈ u.supp, u.mass c < u.mass c * (G r).atCol c :=
    fun c hc => lt_mul_of_one_lt_right (u.positive c hc) (low c hc)
  obtain ⟨c,hc⟩ := u.nonempty
  have hsum := sum_lt_sum (fun t ht => (lt t ht).le) ⟨c,hc,lt c hc⟩
  rw [u.total] at hsum
  exact hsum.trans_le (quote_le G_mem (pay u))

/-- One test covers both ordinary H priors and every G prior.
The spare eδ absorbs the largest possible correction in a translate. -/
theorem strict_base (hr : 3 ≤ r) {b : ℕ → ℝ} (hb : Window b)
    {l : ℕ} (hl : 0 < l) (hl' : l ≤ M r)
    (dif : ∀ n, b n - b l ≤ 15 + 2 * δ r)
    {c : Option ℕ} (hc : legal r c) :
    (D l (base r b)).atCol c + e * δ r < (G r).atCol c := by
  have hlow := (base_window hb hl hl').1
  have hn : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  cases c with
  | none =>
    change cap r - (base r b).grid l + e * δ r < cap r
    linarith only [hlow, hn, (bump_size hr).2]
  | some m =>
    obtain ⟨hm,hm'⟩ : 0 < m ∧ m ≤ M r := hc
    change (base r b).grid (l+m) - (base r b).grid l + e * δ r < (G r).grid m
    rw [G_grid hm hm']
    rcases le_or_gt (l+m) (M r) with h | h
    · rw [base_grid b (by omega) h, base_grid b hl hl', Nat.cast_add]
      unfold e
      linarith only [dif (l+m), (delta_bounds hr).2]
    · have ht := base_past hr hb h
      rw [Nat.cast_add] at ht
      linarith only [ht, hlow, (bump_size hr).2, e_pos]

theorem strict_H (hr : 3 ≤ r) {l : ℕ} (hl : 0 < l) (hl' : l ≤ M r)
    (hs : l ∉ S r) {c : Option ℕ} (hc : legal r c) :
    (D l (H r)).atCol c + e * δ r < (G r).atCol c := by
  apply strict_base hr (H_window hr) hl hl' _ hc
  intro n
  linarith only [(f_bounds hr n).2, ordinary_lower hr hs]

theorem strict_G (hr : 3 ≤ r) {l : ℕ} (hl : 0 < l) (hl' : l ≤ M r)
    {c : Option ℕ} (hc : legal r c) : (D l (G r)).atCol c < (G r).atCol c := by
  have h := strict_base hr G_window hl hl' (fun _ => by linarith [(delta_bounds hr).1]) hc
  exact (lt_add_of_pos_right _ (bump_size hr).1).trans h

theorem strict_past (hr : 3 ≤ r) (u : Offer r) {V : Score} {N l : ℕ}
    (sh : Shape V N) (h : N < l) : pay u (D l V) < price r (pay u) := by
  have upper : ∀ c, (D l V).atCol c ≤ 3/4 := by
    intro c
    cases c with
    | none => exact sh.past h
    | some m =>
      change V.grid (l+m) - V.grid l ≤ 3/4
      exact (sub_le_sub_right (sh.below (l+m)).le _).trans (sh.past h)
  have hsum : pay u (D l V) ≤ ∑ c ∈ u.supp, u.mass c * (3/4) :=
    sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (upper c) (u.positive c hc).le
  rw [← sum_mul, u.total, one_mul] at hsum
  exact hsum.trans_lt (by linarith only [offer_floor hr u])

/-! ## Equality forces an A prior and a K or ω reply -/

def OnlyK (u : Offer r) : Prop := ∀ m, some m ∈ u.supp → m ∈ K r

def Checked (u : Offer r) (X : Score) (b : ℕ) : Prop :=
  pay u X ≤ price r (pay u) ∧
    (pay u X = price r (pay u) → b ∈ A r ∧ OnlyK u)

theorem checked_strict {u : Offer r} {X : Score} {b : ℕ}
    (lt : pay u X < price r (pay u)) : Checked u X b :=
  ⟨lt.le, fun he => (lt.ne he).elim⟩

theorem Checked.lower {u : Offer r} {X Y : Score} {b : ℕ}
    (ok : Checked u Y b) (le : pay u X ≤ pay u Y) : Checked u X b :=
  ⟨le.trans ok.1, fun he => ok.2 (le_antisymm ok.1 (he ▸ le))⟩

/-- At ω a translate has zero correction. An all-ω offer is still strictly
cheaper in gain than the unshifted score, so tightness needs a finite reply. -/
theorem tight_finite (hr : 3 ≤ r) (u : Offer r) {l : ℕ} (hl : 0 < l)
    (he : pay u (D l (H r)) = price r (pay u)) :
    ∃ m, some m ∈ u.supp := by
  by_contra hn
  have hp := (base_shape (r := r) hr (H_window hr)).positive hl
  have strict : pay u (D l (H r)) < pay u (H r) := by
    apply pay_lt
    intro c hc
    cases c with
    | some m => exact (hn ⟨m,hc⟩).elim
    | none =>
      change cap r - (H r).grid l < cap r
      exact sub_lt_self _ (lt_trans (by norm_num : (0 : ℝ) < 97/100) hp)
  exact (strict.trans_le (quote_le H_mem (pay u))).ne he

theorem check_special (hr : 3 ≤ r) (u : Offer r) {l : ℕ} (hs : l ∈ S r) :
    Checked u (D l (H r)) l := by
  have hu := quote_le (U_mem hs) (pay u)
  have le : ∀ c ∈ u.supp, (D l (H r)).atCol c ≤ (U r l).atCol c := by
    intro c _
    cases c with
    | none => exact le_rfl
    | some m => exact le_add_of_nonneg_right (E_bounds hr l m).1
  refine ⟨(pay_le u le).trans hu, ?_⟩
  intro he
  have all : ∀ m, some m ∈ u.supp → l ∈ A r ∧ m ∈ K r := by
    intro m hm
    have hm' : 0 < m ∧ m ≤ M r := u.valid _ hm
    apply (E_zero_iff hr hs hm'.1).mp
    by_contra hn
    have pos := lt_of_le_of_ne (E_bounds hr l m).1 (Ne.symm hn)
    have lt : (D l (H r)).atCol (some m) < (U r l).atCol (some m) :=
      lt_add_of_pos_right _ pos
    exact ((pay_strict u le hm lt).trans_le hu).ne he
  obtain ⟨m,hm⟩ := tight_finite hr u (special_band hs).1 he
  exact ⟨(all m hm).1, fun n hn => (all n hn).2⟩

theorem check_H (hr : 3 ≤ r) (u : Offer r) {l : ℕ} (hl : 0 < l) :
    Checked u (D l (H r)) l := by
  by_cases hm : l ≤ M r
  · by_cases hs : l ∈ S r
    · exact check_special hr u hs
    · apply checked_strict
      refine lt_of_lt_of_le ?_ (quote_le G_mem (pay u))
      apply pay_lt
      intro c hc
      exact (lt_add_of_pos_right _ (bump_size hr).1).trans
        (strict_H hr hl hm hs (u.valid c hc))
  · exact checked_strict (strict_past hr u (base_shape hr (H_window hr)) (lt_of_not_ge hm))

theorem check_G (hr : 3 ≤ r) (u : Offer r) {l : ℕ} (hl : 0 < l) :
    pay u (D l (G r)) < price r (pay u) := by
  rcases le_or_gt l (M r) with h | h
  · exact (pay_lt u (fun c hc => strict_G hr hl h (u.valid c hc))).trans_le
      (quote_le G_mem (pay u))
  · exact strict_past hr u (base_shape hr G_window) h

def nextCol (l : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some m => some (l+m)

def fee (r p : ℕ) : Option ℕ → ℝ
  | none => 0
  | some m => E r p m

theorem translate_gain (r p l : ℕ) (c : Option ℕ) :
    (D l (U r p)).atCol c =
      (D (p+l) (H r)).atCol c + fee r p (nextCol l c) - E r p l := by
  cases c <;> simp only [D, U, Score.atCol, fee, nextCol, Nat.add_assoc] <;> ring

theorem fee_upper (hr : 3 ≤ r) (p : ℕ) (c : Option ℕ) : fee r p c ≤ e * δ r := by
  cases c with
  | none => exact (bump_size hr).1.le
  | some m => exact (E_bounds hr p m).2

theorem check_U (hr : 3 ≤ r) (u : Offer r) {p l : ℕ} (hp : p ∈ S r) (hl : 0 < l) :
    Checked u (D l (U r p)) (p+l) := by
  rcases le_or_gt (p+l) (M r) with hm | hm
  · have hpos : 0 < p+l := by omega
    by_cases hz : p ∈ A r ∧ l ∈ K r
    · have hs := sum_out hp (memS.mpr (.inr hz.2))
      apply checked_strict
      refine lt_of_lt_of_le ?_ (quote_le G_mem (pay u))
      apply pay_lt
      intro c hc
      rw [translate_gain, (E_zero_iff hr hp hl).mpr hz, sub_zero]
      exact (add_le_add_left (fee_upper hr p (nextCol l c)) _).trans_lt
        (strict_H hr hpos hm hs (u.valid c hc))
    · apply (check_H hr u hpos).lower
      apply pay_le
      intro c _
      rw [translate_gain, E_grid hl hm, if_neg hz]
      linarith only [fee_upper hr p (nextCol l c)]
  · exact checked_strict (strict_past hr u (U_shape hr hp) (by omega))

/-! ## Paths with one fixed score

The offset is selected once, before quantifying over all offers and priors.
An index l is the sum of the finite replies observed so far. -/

theorem fixed_offset (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) :
    ∃ p, (p = 0 ∨ p ∈ S r) ∧ ∀ (u : Offer r) (l : ℕ), 0 < l → Checked u (D l V) (p+l) := by
  rcases member.mp hv with rfl | rfl | ⟨p,hp,rfl⟩
  · refine ⟨0,.inl rfl,?_⟩
    intro u l hl
    rw [zero_add]
    exact check_H hr u hl
  · exact ⟨0,.inl rfl,fun u _ hl => checked_strict (check_G hr u hl)⟩
  · exact ⟨p,.inr hp,fun u _ hl => check_U hr u hp hl⟩

theorem neutral_gain (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) : D 0 V = V := by
  obtain ⟨_,_,sh⟩ := family_shape hr hv
  have he := sh.neutral
  cases V
  dsimp at he
  simp [D, he]

theorem grid_bound (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) (u : Offer r) (l : ℕ) :
    pay u (D l V) ≤ price r (pay u) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [neutral_gain hr hv]
    exact quote_le hv _
  · obtain ⟨_,_,ok⟩ := fixed_offset hr hv
    exact (ok u l hl).1

theorem tight_support (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r)
    {u : Offer r} {l : ℕ} (hl : 0 < l) (tie : pay u (D l V) = price r (pay u)) : OnlyK u := by
  obtain ⟨_,_,ok⟩ := fixed_offset hr hv
  exact ((ok u l hl).2 tie).2

theorem after_K (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r)
    {l : ℕ} (hk : l ∈ K r) (u : Offer r) : pay u (D l V) < price r (pay u) := by
  obtain ⟨p,hp,ok⟩ := fixed_offset hr hv
  have hs := memS.mpr (Or.inr hk)
  have ck := ok u l (special_band hs).1
  apply lt_of_le_of_ne ck.1
  intro he
  have ha := (ck.2 he).1
  rcases hp with rfl | hp
  · rw [zero_add] at ha
    obtain ⟨i,rfl⟩ := memK.mp hk
    exact k_not_A i ha
  · exact sum_out hp hs (memS.mpr (.inl ha))

theorem no_repeat (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r)
    {u : Offer r} {l : ℕ} (reply : some l ∈ u.supp) :
    pay u (D l V) < price r (pay u) := by
  have hl : 0 < l ∧ l ≤ M r := u.valid _ reply
  apply lt_of_le_of_ne (grid_bound hr hv u l)
  intro he
  exact (after_K hr hv (tight_support hr hv hl.1 he l reply) u).ne he

theorem no_third (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r)
    {u : Offer r} {l m : ℕ} (hl : 0 < l) (tie : pay u (D l V) = price r (pay u))
    (reply : some m ∈ u.supp) (v : Offer r) :
    pay v (D (l+m) V) < price r (pay v) := by
  obtain ⟨p,_,ok⟩ := fixed_offset hr hv
  obtain ⟨ha,hk⟩ := (ok u l hl).2 tie
  have hs := sum_out (memS.mpr (.inl ha)) (memS.mpr (.inr (hk m reply)))
  rw [Nat.add_assoc] at hs
  have ck := ok v (l+m) (by omega)
  exact lt_of_le_of_ne ck.1 (fun he => hs (memS.mpr (.inl (ck.2 he).1)))

/-! ## The two designated offers really have the specified rows -/

theorem a_injective : Function.Injective (@a r) := by
  intro i j hij
  unfold a at hij
  exact Fin.ext (by omega)

theorem k_injective : Function.Injective (@k r) := by
  intro i j he
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · have := k_gap lt
    omega
  · exact Fin.ext eq
  · have := k_gap gt
    omega

theorem card_special (r : ℕ) : (S r).card = 2 * r := by
  have hd : Disjoint (A r) (K r) := by
    apply disjoint_left.mpr
    intro l ha hk
    obtain ⟨i,rfl⟩ := memA.mp ha
    exact a_not_K i hk
  unfold S
  rw [card_union_of_disjoint hd]
  unfold A K
  rw [card_image_of_injective _ a_injective, card_image_of_injective _ k_injective,
    card_univ, Fintype.card_fin, two_mul]

def firstCol (i : Fin r) := some (a i)

theorem first_inj : Function.Injective (@firstCol r) :=
  fun _ _ h => a_injective (Option.some.inj h)

def offerI (r : ℕ) (hr : 3 ≤ r) : Offer r where
  supp := univ.image (@firstCol r)
  mass := fun _ => 1 / (r : ℝ)
  valid := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact ⟨(special_band (aS i)).1, (special_lt (aS i)).le⟩
  positive := by
    intro _ _
    exact one_div_pos.mpr (by exact_mod_cast (show 0 < r by omega))
  total := by
    have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    rw [sum_const, card_image_of_injective _ first_inj, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']

theorem pay_I (hr : 3 ≤ r) : pay (offerI r hr) = I r := by
  funext V
  unfold pay offerI I
  dsimp
  rw [sum_image first_inj.injOn, sum_div]
  apply sum_congr rfl
  intro i _
  change 1 / (r : ℝ) * V.grid (a i) = _
  ring

def offerJ (hr : 3 ≤ r) (j : Fin r) : Offer r where
  supp := {some (k j), none}
  mass := fun c => if c = none then q r else 1 - q r
  valid := by
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact ⟨(special_band (kS j)).1, (special_lt (kS j)).le⟩
    · trivial
  positive := by
    intro c _
    dsimp
    split
    · exact (q_bounds hr).1
    · exact sub_pos.mpr (q_bounds hr).2
  total := by simp

theorem pay_J (hr : 3 ≤ r) (j : Fin r) : pay (offerJ hr j) = J j := by
  funext V
  simp [pay, offerJ, J, Score.atCol]

/-- End-to-end ties for the two legal offers. The second equality fails precisely
at the matching label. The first purchase starts from the neutral ratio. -/
theorem offer_ties (hr : 3 ≤ r) (i j : Fin r) :
    pay (offerI r hr) (D 0 (H r)) = price r (pay (offerI r hr)) ∧
    price r (pay (offerJ hr j)) = ask j ∧
    (pay (offerJ hr j) (D (a i) (H r)) = price r (pay (offerJ hr j)) ↔ i ≠ j) := by
  rw [pay_I, pay_J, neutral_gain hr H_mem]
  exact ⟨(price_I hr).symm, price_J hr j, J_gain_iff hr i j⟩

/-! ## From indices to likelihood ratios

A line of index i < N joins consecutive knots. The line of index N joins
the last knot to zero ratio. Their finite maximum with zero will recover
the actual interpolant. This also gives a direct chord inequality. -/

def L (n : ℕ) : ℝ := 1 / 2^n

theorem L_pos (n : ℕ) : 0 < L n := by unfold L; positivity
theorem L_zero : L 0 = 1 := by simp [L]
theorem L_step (i : ℕ) : L i = 2 * L (i+1) := by
  unfold L
  rw [pow_succ]
  field_simp

theorem L_mul (i j : ℕ) : L i * L j = L (i+j) := by
  unfold L
  rw [pow_add, div_mul_div_comm, one_mul]

theorem L_anti {i j : ℕ} (hij : i ≤ j) : L j ≤ L i := by
  induction hij with
  | refl => exact le_rfl
  | @step n _ ih =>
    exact le_trans (show L (n+1) ≤ L n by linarith only [L_pos (n+1), L_step n]) ih

def slope (V : Score) (N i : ℕ) :=
  if i < N then (V.grid (i+1) - V.grid i) / L (i+1)
  else (V.top - V.grid N) / L N

def line (V : Score) (N i : ℕ) (x : ℝ) := V.grid i + slope V N i * (L i - x)

def curve (V : Score) (N : ℕ) (x : ℝ) : ℝ :=
  max 0 ((range (N+1)).sup' ⟨0,mem_range.mpr (Nat.succ_pos N)⟩
    (fun i => line V N i x))

section Interpolation
variable {V : Score} {N : ℕ}

theorem line_left (V : Score) (N i : ℕ) : line V N i (L i) = V.grid i := by
  simp [line]

theorem line_right {i : ℕ} (hi : i < N) : line V N i (L (i+1)) = V.grid (i+1) := by
  unfold line slope
  rw [if_pos hi, L_step i, show 2 * L (i+1) - L (i+1) = L (i+1) by ring,
    div_mul_cancel₀ _ (L_pos (i+1)).ne']
  ring

theorem line_tail (V : Score) (N : ℕ) (x : ℝ) :
    line V N N x = V.top - (V.top - V.grid N) / L N * x := by
  unfold line slope
  rw [if_neg (lt_irrefl N), mul_sub, div_mul_cancel₀ _ (L_pos N).ne']
  ring

theorem Shape.slope_pos (sh : Shape V N) (i : ℕ) : 0 < slope V N i := by
  unfold slope
  split
  · rename_i hi
    exact div_pos (by linarith only [(sh.step i hi).1]) (L_pos _)
  · exact div_pos (by linarith only [sh.last.1]) (L_pos _)

theorem Shape.slope_lt (sh : Shape V N) {i : ℕ} (hi : i < N) : slope V N i < slope V N (i+1) := by
  unfold slope
  rw [if_pos hi]
  split
  · rename_i h
    rw [L_step (i+1), div_lt_div_iff (mul_pos (by norm_num : (0 : ℝ) < 2) (L_pos (i+2))) (L_pos _)]
    have d := mul_lt_mul_of_pos_right (sh.slope_order h) (L_pos (i+2))
    linarith only [d]
  · rename_i h
    have he : i+1 = N := by omega
    rw [he, div_lt_div_right (L_pos N)]
    have hs := sh.last_order
    rw [show N-1 = i by omega] at hs
    exact hs

theorem cross_lines {i : ℕ} (hi : i < N) (x : ℝ) :
    line V N (i+1) x - line V N i x =
      (slope V N (i+1) - slope V N i) * (L (i+1) - x) := by
  have he : line V N i (L (i+1)) = V.grid (i+1) := line_right hi
  unfold line at he ⊢
  linarith only [he]

theorem line_le_curve {i : ℕ} (hi : i ≤ N) (x : ℝ) : line V N i x ≤ curve V N x := by
  unfold curve
  exact le_trans (le_sup' (fun j => line V N j x) (mem_range.mpr (Nat.lt_succ_of_le hi)))
    (le_max_right _ _)

theorem curve_nonneg (V : Score) (N : ℕ) (x : ℝ) : 0 ≤ curve V N x := le_max_left _ _

theorem curve_le {x y : ℝ} (hy : 0 ≤ y) (h : ∀ i ≤ N, line V N i x ≤ y) :
    curve V N x ≤ y := by
  refine max_le hy (sup'_le _ _ ?_)
  intro i hi
  exact h i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem Shape.curve_anti (sh : Shape V N) {x y : ℝ} (hxy : x ≤ y) : curve V N y ≤ curve V N x := by
  apply curve_le (curve_nonneg _ _ _)
  intro i hi
  refine le_trans ?_ (line_le_curve hi x)
  unfold line
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy _) (sh.slope_pos i).le) _

theorem Shape.active (sh : Shape V N) {x : ℝ} {i : ℕ} (hi : i ≤ N)
    (high : x ≤ L i) (low : i < N → L (i+1) ≤ x) :
    curve V N x = line V N i x := by
  apply le_antisymm _ (line_le_curve hi x)
  apply curve_le
  · unfold line
    apply add_nonneg _ (mul_nonneg (sh.slope_pos _).le (sub_nonneg.mpr high))
    rw [← sh.neutral]
    exact sh.inside (Nat.zero_le _) hi
  intro j hj
  rcases le_total j i with h | h
  · have chain : ∀ k, j ≤ k → k ≤ i → line V N j x ≤ line V N k x := by
      intro k hjk
      induction hjk with
      | refl => intro; exact le_rfl
      | @step k _ ih =>
        intro hk
        have hkn : k < N := by omega
        apply le_trans (ih (by omega))
        apply sub_nonneg.mp
        rw [cross_lines hkn]
        exact mul_nonneg (sub_nonneg.mpr (sh.slope_lt hkn).le)
          (sub_nonneg.mpr (high.trans (L_anti hk)))
    exact chain i h le_rfl
  · induction h with
    | refl => exact le_rfl
    | @step k hik ih =>
      have hk : k < N := by omega
      apply le_trans _ (ih hk.le)
      apply sub_nonpos.mp
      rw [cross_lines hk]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (sh.slope_lt hk).le)
        (sub_nonpos.mpr ((L_anti (Nat.succ_le_succ hik)).trans (low (lt_of_le_of_lt hik hk))))

theorem Shape.at_zero (sh : Shape V N) : curve V N 0 = V.top := by
  rw [sh.active (i := N) le_rfl (L_pos N).le (fun h => (lt_irrefl _ h).elim), line_tail, mul_zero, sub_zero]

theorem Shape.at_grid (sh : Shape V N) (i : ℕ) : curve V N (L i) = V.grid i := by
  rcases le_total i N with hi | hi
  · rw [sh.active hi le_rfl (fun _ => L_anti (Nat.le_succ i)), line_left]
  · rw [sh.active (i := N) le_rfl (L_anti hi) (fun h => (lt_irrefl _ h).elim), line_tail]
    have hx : L i = L N * L (i-N) := by rw [L_mul, Nat.add_sub_of_le hi]
    rw [hx, ← mul_assoc, div_mul_cancel₀ _ (L_pos N).ne']
    have ht := sh.tail i hi
    unfold L
    rw [← mul_div_assoc, mul_one]
    linarith only [ht]

theorem Shape.above_one (sh : Shape V N) {x : ℝ} (hx : 1 ≤ x) : curve V N x = 0 := by
  have h := sh.curve_anti hx
  have hz := sh.at_grid 0
  rw [L_zero, sh.neutral] at hz
  exact le_antisymm (h.trans hz.le) (curve_nonneg _ _ _)

def mix (t x y : ℝ) := (1-t) * x + t * y

def Chord (F : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ 1 → ∀ x y, F (mix t x y) ≤ mix t (F x) (F y)

theorem mix_le {t x y a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : x ≤ a) (hy : y ≤ b) :
    mix t x y ≤ mix t a b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left hy ht)

theorem mix_line (V : Score) (N i : ℕ) (t x y : ℝ) :
    line V N i (mix t x y) = mix t (line V N i x) (line V N i y) := by
  unfold line mix
  ring

theorem curve_chord (V : Score) (N : ℕ) : Chord (curve V N) := by
  intro t ht ht' x y
  apply curve_le
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (curve_nonneg _ _ _))
      (mul_nonneg ht (curve_nonneg _ _ _))
  intro i hi
  rw [mix_line]
  exact mix_le ht ht' (line_le_curve hi x) (line_le_curve hi y)

theorem cover {x : ℝ} (hx : x ≤ 1) (N : ℕ) :
    ∃ i ≤ N, x ≤ L i ∧ (i < N → L (i+1) ≤ x) := by
  induction N with
  | zero => exact ⟨0, le_rfl, L_zero.symm ▸ hx, by omega⟩
  | succ n ih =>
    rcases le_total x (L (n+1)) with h | h
    · exact ⟨n+1,le_rfl,h,by omega⟩
    obtain ⟨i,hi,hx,hlo⟩ := ih
    refine ⟨i, by omega, hx, ?_⟩
    intro _
    rcases hi.eq_or_lt with rfl | lt
    · exact h
    · exact hlo lt

theorem mix_exists {x a b : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t a b := by
  have hd := sub_pos.mpr hab
  refine ⟨(x-a)/(b-a), div_nonneg (sub_nonneg.mpr ha) hd.le,
    (div_le_one hd).mpr (by linarith), ?_⟩
  unfold mix
  linarith only [div_mul_cancel₀ (x-a) hd.ne']

end Interpolation

/-! ## Equation (1) on the full real domain -/

def ratio : Option ℕ → ℝ
  | none => 0
  | some m => L m

def future (u : Offer r) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ c ∈ u.supp, u.mass c * g (x * ratio c)

theorem future_zero (u : Offer r) (g : ℝ → ℝ) : future u g 0 = g 0 := by
  unfold future
  simp only [zero_mul, ← sum_mul, u.total, one_mul]

theorem future_chord (u : Offer r) {g : ℝ → ℝ} (hc : Chord g) : Chord (future u g) := by
  intro t ht ht' x y
  unfold future mix
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro c h
  have d := hc t ht ht' (x * ratio c) (y * ratio c)
  have m := mul_le_mul_of_nonneg_left d (u.positive c h).le
  unfold mix at m
  rw [add_mul, mul_assoc, mul_assoc t]
  linarith only [m]

theorem future_anti (u : Offer r) {V : Score} {N : ℕ} (sh : Shape V N)
    {x y : ℝ} (h : x ≤ y) : future u (curve V N) y ≤ future u (curve V N) x := by
  apply sum_le_sum
  intro c hc
  have hr' : 0 ≤ ratio c := by
    cases c with
    | none => exact le_rfl
    | some m => exact (L_pos m).le
  exact mul_le_mul_of_nonneg_left (sh.curve_anti (mul_le_mul_of_nonneg_right h hr'))
    (u.positive c hc).le

theorem gain_at_grid (u : Offer r) {V : Score} {N : ℕ} (sh : Shape V N) (l : ℕ) :
    future u (curve V N) (L l) - curve V N (L l) = pay u (D l V) := by
  have he : (∑ c ∈ u.supp, u.mass c * V.grid l) = V.grid l := by
    rw [← sum_mul, u.total, one_mul]
  unfold future pay
  rw [sh.at_grid, ← he, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [← mul_sub]
  cases c with
  | none => simp [ratio, sh.at_zero, Score.atCol, D]
  | some m => simp [ratio, L_mul, sh.at_grid, Score.atCol, D]

theorem line_bound {F : ℝ → ℝ} (hc : Chord F) {V : Score} {N i : ℕ}
    {x a b P : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b)
    (left : F a - line V N i a ≤ P) (right : F b - line V N i b ≤ P) :
    F x - line V N i x ≤ P := by
  obtain ⟨t,ht,ht',rfl⟩ := mix_exists hab ha hb
  rw [mix_line]
  have first := hc t ht ht' a b
  have rest := mix_le ht ht' left right
  unfold mix at first rest ⊢
  linarith only [first,rest]

/-- For any representation of a family member by its verified knots,
the inequality holds at every nonnegative real prior. -/
theorem real_bound (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) {N : ℕ} (sh : Shape V N)
    (u : Offer r) {x : ℝ} (hx : 0 ≤ x) :
    future u (curve V N) x - curve V N x ≤ price r (pay u) := by
  have knot : ∀ i, future u (curve V N) (L i) - V.grid i ≤ price r (pay u) := by
    intro i
    have hg := gain_at_grid u sh i
    rw [sh.at_grid] at hg
    rw [hg]
    exact grid_bound hr hv u i
  rcases le_or_gt x 1 with h | h
  · obtain ⟨i,hi,high,low⟩ := cover h N
    rw [sh.active hi high low]
    have hc := future_chord u (curve_chord V N)
    have right := knot i
    rw [← line_left V N i] at right
    rcases hi.eq_or_lt with rfl | lt
    · refine line_bound hc (L_pos _) hx high ?_ right
      rw [future_zero, sh.at_zero, line_tail, mul_zero, sub_zero, sub_self]
      linarith only [offer_floor hr u]
    · have left := knot (i+1)
      rw [← line_right (V := V) lt] at left
      have hab : L (i+1) < L i := by linarith only [L_step i, L_pos (i+1)]
      exact line_bound hc hab (low lt) high left right
  · have hz := knot 0
    rw [L_zero, sh.neutral, sub_zero] at hz
    rw [sh.above_one h.le, sub_zero]
    exact (future_anti u sh h.le).trans hz

theorem family_real_bound (hr : 3 ≤ r) {V : Score} (hv : V ∈ family r) :
    ∃ N ≤ M r, Shape V N ∧ Chord (curve V N) ∧
      (∀ l, curve V N (L l) = V.grid l) ∧ curve V N 0 = V.top ∧
      (∀ x : ℝ, 1 ≤ x → curve V N x = 0) ∧
      ∀ (u : Offer r) (x : ℝ), 0 ≤ x →
        future u (curve V N) x - curve V N x ≤ price r (pay u) := by
  obtain ⟨N,hN,sh⟩ := family_shape hr hv
  exact ⟨N,hN,sh,curve_chord V N,sh.at_grid,sh.at_zero,
    fun _ hx => sh.above_one hx,fun u _ hx => real_bound hr hv sh u hx⟩

/-! ## Checking the translated score between knots

The two endpoint ratios of each U segment become endpoints of one H
segment after multiplication by L p. The interpolation weight is unchanged. -/

def rightRatio (N i : ℕ) := if i < N then L (i+1) else 0
def rightValue (V : Score) (N i : ℕ) := if i < N then V.grid (i+1) else V.top

theorem Shape.segment {V : Score} {N i : ℕ} (sh : Shape V N) (hi : i ≤ N)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    curve V N (mix t (L i) (rightRatio N i)) =
      mix t (V.grid i) (rightValue V N i) := by
  have hle : rightRatio N i ≤ L i := by
    unfold rightRatio
    split
    · exact L_anti (Nat.le_succ _)
    · exact (L_pos _).le
  have high : mix t (L i) (rightRatio N i) ≤ L i := by
    unfold mix
    linarith only [mul_le_mul_of_nonneg_left hle ht]
  have low : i < N → L (i+1) ≤ mix t (L i) (rightRatio N i) := by
    intro h
    have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr ht')
    unfold mix
    unfold rightRatio at hm ⊢
    rw [if_pos h] at hm ⊢
    linarith only [hm]
  rw [sh.active hi high low, mix_line, line_left]
  rcases hi.eq_or_lt with rfl | lt
  · simp [rightRatio, rightValue, line_tail]
  · simp [rightRatio, rightValue, lt, line_right (V := V) lt]

def correctionEnd (r p i : ℕ) := if i < M r - p then E r p (i+1) else 0

theorem translate_segment (hr : 3 ≤ r) {p i : ℕ} (hp : p ∈ S r) (hi : i ≤ M r - p)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let x := mix t (L i) (rightRatio (M r - p) i)
    curve (U r p) (M r - p) x =
      curve (H r) (M r) (L p * x) - (H r).grid p +
      mix t (E r p i) (correctionEnd r p i) := by
  have hp' := special_lt hp
  have hh : Shape (H r) (M r) := base_shape hr (H_window hr)
  have hpi : p + i ≤ M r := by omega
  have hs : L p * rightRatio (M r - p) i = rightRatio (M r) (p+i) := by
    unfold rightRatio
    by_cases h : i < M r - p
    · rw [if_pos h, if_pos (show p+i < M r by omega), L_mul, Nat.add_assoc]
    · rw [if_neg h, if_neg (show ¬ p+i < M r by omega), mul_zero]
  have hm : L p * mix t (L i) (rightRatio (M r - p) i) =
      mix t (L (p+i)) (rightRatio (M r) (p+i)) := by
    rw [← L_mul, ← hs]
    unfold mix
    ring
  dsimp only
  rw [(U_shape hr hp).segment hi ht ht', hm, hh.segment hpi ht ht']
  unfold rightValue correctionEnd
  by_cases h : i < M r - p
  · rw [if_pos h, if_pos (show p+i < M r by omega), if_pos h]
    simp only [mix, U, D, Nat.add_assoc]
    ring
  · rw [if_neg h, if_neg (show ¬ p+i < M r by omega), if_neg h]
    simp only [mix, U, D]
    ring

/-! ## Global maxima of the perturbation and exact family size -/

theorem peak_strict (hr : 3 ≤ r) {i j : Fin r} (hij : i.val < j.val) :
    peak i < peak j := by
  have hnat : a i < a j := by unfold a; omega
  have hcast : (a i : ℝ) < a j := by exact_mod_cast hnat
  have hseed : seed i < seed j := by unfold seed; linarith only [hcast]
  have hterm := (div_lt_div_right (M_pos hr)).mpr
    (mul_lt_mul_of_pos_left hseed (delta_bounds hr).1)
  unfold peak
  linarith only [hterm]

theorem largest_peak (hr : 3 ≤ r) (z : Fin r) (hz : z.val + 1 = r) (l : ℕ) :
    f r l ≤ peak z ∧
    (f r l = peak z ↔ ∃ j : Fin r, z ≠ j ∧ a z + k j = l) := by
  have hbig : 20 < peak z := by linarith only [(peak_bounds hr z).1, (delta_bounds hr).1]
  have back : (∃ j : Fin r, z ≠ j ∧ a z + k j = l) → f r l = peak z := by
    rintro ⟨j,hne,rfl⟩
    exact f_cross hne
  by_cases w : PeakAt r l
  · obtain ⟨i,j,hne,rfl⟩ := w
    rw [f_cross hne]
    by_cases he : i = z
    · subst i
      exact ⟨le_rfl, iff_of_true rfl ⟨j,hne,rfl⟩⟩
    · have lt := peak_strict hr (show i.val < z.val by omega)
      exact ⟨lt.le, ⟨fun eq => (lt.ne eq).elim, fun hx => (f_cross hne).symm.trans (back hx)⟩⟩
  · have lt := (le_of_not_gt (mt (peak_iff hr l).mp w)).trans_lt hbig
    exact ⟨lt.le, ⟨fun he => (lt.ne he).elim, back⟩⟩

theorem U_injective (hr : 3 ≤ r) :
    Set.InjOn (U r) (S r : Set ℕ) := by
  intro p hp t ht he
  have sh : Shape (H r) (M r) := base_shape hr (H_window hr)
  have same := congrArg Score.top he
  change cap r - (H r).grid p = cap r - (H r).grid t at same
  have lt : ∀ i j, i < j → j ∈ S r → (H r).grid i < (H r).grid j := by
    intro i j hij hj
    have h := special_lt hj
    have step := (sh.step i (by omega)).1
    have sub := sh.inside (i := i+1) (j := j) hij h.le
    linarith only [step,sub]
  rcases lt_trichotomy p t with h | h | h
  · linarith only [lt p t h ht,same]
  · exact h
  · linarith only [lt t p h hp,same]

theorem family_card (hr : 3 ≤ r) : (family r).card = 2*r+2 := by
  have hu : ∀ V ∈ (S r).image (U r), V.top < cap r := by
    intro V hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    have sh : Shape (H r) (M r) := base_shape hr (H_window hr)
    change cap r - (H r).grid p < cap r
    linarith only [sh.positive (special_band hp).1]
  have hg : G r ∉ (S r).image (U r) := fun h => (lt_irrefl (cap r)) (hu _ h)
  have hh : H r ∉ insert (G r) ((S r).image (U r)) := by
    intro h
    rcases mem_insert.mp h with eq | mem
    · exact (I_G hr).ne (congrArg (I r) eq.symm)
    · exact (lt_irrefl (cap r)) (hu _ mem)
  unfold family
  rw [card_insert_of_not_mem hh, card_insert_of_not_mem hg, card_image_of_injOn (U_injective hr),
    card_special]

/- Kernel dependency audit for the principal results. -/
#print axioms cross_unique
#print axioms bands
#print axioms sum_out
#print axioms sum_lt
#print axioms peak_iff
#print axioms largest_peak
#print axioms f_bounds
#print axioms family_card
#print axioms q_bounds
#print axioms family_shape
#print axioms translate_segment
#print axioms family_real_bound
#print axioms offer_floor
#print axioms fixed_offset
#print axioms tight_support
#print axioms after_K
#print axioms no_repeat
#print axioms no_third
#print axioms price_I
#print axioms price_J
#print axioms J_maximizers
#print axioms J_gain_iff
#print axioms J_gap
#print axioms offer_ties

end ProbeAlphabet
end
