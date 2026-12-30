import GateHeight
import GateLaw
import PriceLift

/-!
# Leaf addresses and the support of iterated gates

When each nonzero child mass determines its label, at most one row
contributes to a lifted point mass, even for signed laws.
For ternary majority we evaluate that row and all its child factors.
-/

namespace Unread

theorem card_addr (n h : ℕ) : Fintype.card (Addr n h) = n^h := by
  induction h with
  | zero =>
    change Fintype.card Unit = n^0
    simp
  | succ h ih =>
    change Fintype.card (Fin n × Addr n h) = n^(h+1)
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

theorem iter_prob {n : ℕ} {w : Law (Fin n)} (hw : Probability w) (h : ℕ) :
    Probability (iterLaw w h) := by
  induction h with
  | zero => exact bit_prob
  | succ h ih => exact prob_lift hw ih

theorem iter_support {n : ℕ} {w : Law (Fin n)} {g : Bits (Fin n) → Bool}
    (hs : ∀ b y, w b y ≠ 0 → g y = b) (h : ℕ) (b : Bool) (x : Bits (Addr n h))
    (hx : iterLaw w h b x ≠ 0) : root g h x = b := by
  induction h generalizing b with
  | zero =>
    change x () = b
    exact of_not_not fun he => hx (if_neg he)
  | succ h ih => exact support_lift hs ih b x hx

/-- No sign or normalization assumption is needed to eliminate all other rows. -/
theorem liftLaw_eq_row {I Q : Type} [Fintype I] [DecidableEq I]
    {w : Law I} {μ : Law Q} {g : Bits Q → Bool}
    (hg : ∀ a z, μ a z ≠ 0 → g z = a) (b : Bool) (x : Bits (I × Q)) :
    liftLaw w μ b x = w b (fun i => g (fun q => x (i,q))) *
      ∏ i, μ (g (fun q => x (i,q))) (fun q => x (i,q)) := by
  unfold liftLaw
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) ?_
  intro y _ hy
  by_contra h
  have hp := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h)
  exact hy (funext fun i => (hg _ _ (hp i (Finset.mem_univ i))).symm)

/-- The only finite truth table used in the mass calculation is for one gate. -/
theorem w3_row_mass (b : Bool) (y : Bits (Fin 3)) :
    w3 b y = if (∃ j, ∀ i, y i = if i = j then !b else b) then (1/3 : ℝ) else 0 := by
  have eq (z : Bits (Fin 3)) : y = z ↔ ∀ i, y i = z i := ⟨congrFun, funext⟩
  simp [w3, atom, eq, Fin.exists_fin_succ, Fin.forall_fin_succ]
  cases b <;> cases y 0 <;> cases y 1 <;> cases y 2 <;> simp

/-- One root and three subtrees, counting only the internal vertices. -/
private theorem ternary_step (h : ℕ) :
    (3^(h+1)-1)/2 = 1 + (3^h-1)/2 * 3 := by
  have odd : (3:ℕ)^h % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [pow_succ (3:ℕ) h]
  generalize (3:ℕ)^h = m at *
  omega

open scoped Classical in
/-- Each internal vertex of a hard input contributes exactly one factor of a third. -/
theorem iter_w3_at_root (h : ℕ) (x : Bits (Addr 3 h)) :
    iterLaw w3 h (root truth3 h x) x =
      if Color.good h x then (1/3 : ℝ)^((3^h-1)/2 : ℕ) else 0 := by
  induction h with
  | zero =>
    rw [if_pos (show Color.good 0 x from True.intro)]
    change bitLaw (x ()) x = (1/3 : ℝ)^((3^0-1)/2 : ℕ)
    simp [bitLaw]
  | succ h ih =>
    change Bits (Color.J × Addr 3 h) at x
    change liftLaw w3 (iterLaw w3 h) (Color.gate (root truth3 h) x) x =
      if Color.Hard (Color.good h) (root truth3 h) x then
        (1/3 : ℝ)^((3^(h+1)-1)/2 : ℕ) else 0
    rw [liftLaw_eq_row (iter_support support3 h), w3_row_mass, ternary_step h]
    simp only [Color.Hard, Color.labels, ih]
    delta Color.block
    by_cases hc : ∀ i : Fin 3, Color.good h (fun q => x (i,q))
    · simp only [hc, if_true, implies_true, true_and, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, pow_add, pow_one, pow_mul, ite_mul, zero_mul]
    · simp only [hc, false_and, if_false]
      obtain ⟨i, hi⟩ := not_forall.mp hc
      refine mul_eq_zero.mpr (Or.inr ?_)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

open scoped Classical in
/-- Pointwise formula on the full cube, including every zero-mass input. -/
theorem iter_w3_mass (h : ℕ) (b : Bool) (x : Bits (Addr 3 h)) :
    iterLaw w3 h b x =
      if Color.good h x ∧ root truth3 h x = b then (1/3 : ℝ)^((3^h-1)/2 : ℕ) else 0 := by
  by_cases hb : root truth3 h x = b
  · subst b
    simp only [iter_w3_at_root, and_true]
  · have hz : iterLaw w3 h b x = 0 :=
      of_not_not fun hx => hb (iter_support support3 h b x hx)
    simp only [hz, hb, and_false, if_false]

theorem iter_w3_pos_iff (h : ℕ) (b : Bool) (x : Bits (Addr 3 h)) :
    0 < iterLaw w3 h b x ↔ Color.good h x ∧ root truth3 h x = b := by
  rw [iter_w3_mass]
  split
  · exact iff_of_true (by positivity) ‹_›
  · exact iff_of_false (lt_irrefl _) ‹_›

theorem iter_w3_ne_zero_iff (h : ℕ) (b : Bool) (x : Bits (Addr 3 h)) :
    iterLaw w3 h b x ≠ 0 ↔ Color.good h x ∧ root truth3 h x = b := by
  rw [← iter_w3_pos_iff]
  exact ne_comm.trans ((iter_prob w3_prob h).nn b x).lt_iff_ne.symm

theorem iter_good (h : ℕ) (b : Bool) (x : Bits (Addr 3 h))
    (hx : iterLaw w3 h b x ≠ 0) : Color.good h x :=
  ((iter_w3_ne_zero_iff h b x).mp hx).1

theorem good_iff_exists_pos (h : ℕ) (x : Bits (Addr 3 h)) :
    Color.good h x ↔ ∃ b, 0 < iterLaw w3 h b x := by
  constructor
  · intro hx
    exact ⟨_, (iter_w3_pos_iff h _ x).mpr ⟨hx, rfl⟩⟩
  · rintro ⟨b, hb⟩
    exact iter_good h b x hb.ne'

/-- A unanimous row determines the majority but cannot occur on either hard side. -/
theorem iter_w3_unanimous (h : ℕ) (x : Bits (Addr 3 (h+1))) (a : Bool)
    (ha : ∀ i, Color.labels (root truth3 h) x i = a) :
    root truth3 (h+1) x = a ∧ ∀ b, iterLaw w3 (h+1) b x = 0 := by
  have gate : Color.gate (root truth3 h) x = a := by
    simp [Color.gate, truth3, ha]
  refine ⟨gate, fun b => ?_⟩
  by_contra hx
  have hard : Color.Hard (Color.good h) (root truth3 h) x := iter_good _ _ _ hx
  obtain ⟨j, hj⟩ := hard.2
  have opposite := hj j
  rw [ha j, if_pos rfl, gate] at opposite
  cases a <;> contradiction

/-- Even an allowed root row can occur at a zero-mass input. Fill each
child block with its own label, so its top gate is unanimous. -/
theorem w3_top_row_insufficient (h : ℕ) (b : Bool) (y : Bits (Fin 3)) (hy : w3 b y ≠ 0) :
    ∃ x : Bits (Addr 3 (h+2)), Color.labels (root truth3 (h+1)) x = y ∧
      root truth3 (h+2) x = b ∧ iterLaw w3 (h+2) b x = 0 := by
  have constant (k : ℕ) (a : Bool) : root truth3 k (fun _ => a) = a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change truth3 (fun _ => root truth3 k (fun _ => a)) = a
      simp [truth3, ih]
  let x : Bits (Fin 3 × Addr 3 (h+1)) := fun p => y p.1
  have row : Color.labels (root truth3 (h+1)) x = y :=
    funext fun i => constant (h+1) (y i)
  refine ⟨x, row, (congrArg truth3 row).trans (support3 b y hy), ?_⟩
  have zero := (iter_w3_unanimous h (Color.block x 0) (y 0)
    (fun _ => constant h (y 0))).2
  by_contra hx
  have hard : Color.Hard (Color.good (h+1)) (root truth3 (h+1)) x := iter_good _ _ _ hx
  obtain ⟨c, hc⟩ := (good_iff_exists_pos _ _).mp (hard.1 0)
  exact hc.ne' (zero c)

end Unread

#print axioms Unread.card_addr
#print axioms Unread.iter_prob
#print axioms Unread.iter_support
#print axioms Unread.liftLaw_eq_row
#print axioms Unread.w3_row_mass
#print axioms Unread.iter_w3_at_root
#print axioms Unread.iter_w3_mass
#print axioms Unread.iter_w3_pos_iff
#print axioms Unread.iter_w3_ne_zero_iff
#print axioms Unread.iter_good
#print axioms Unread.good_iff_exists_pos
#print axioms Unread.iter_w3_unanimous
#print axioms Unread.w3_top_row_insufficient
