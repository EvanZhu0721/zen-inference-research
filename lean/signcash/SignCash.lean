import Mathlib.Data.Real.Archimedean
import Mathlib.Data.List.Range
import Mathlib.Data.Multiset.Range
import Mathlib.Algebra.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Bind
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-row partitions of a finite ticket supply

Rows are colours. The multiplicity of a colour in a group is its number of
tickets in that group. The multiplicity of a group counts distinct labels.
All scores and all comparisons are over the reals.
-/

set_option autoImplicit false

namespace SignCash

open Multiset

variable {α : Type*}

/-- Total score, with multiplicity. -/
noncomputable def total (f : α → ℝ) (s : Multiset α) : ℝ := (s.map f).sum

@[simp] theorem total_zero (f : α → ℝ) : total f 0 = 0 := by simp [total]

@[simp] theorem total_cons (f : α → ℝ) (a : α) (s : Multiset α) :
    total f (a ::ₘ s) = f a + total f s := by simp [total]

theorem total_add (f : α → ℝ) (s t : Multiset α) :
    total f (s + t) = total f s + total f t := by simp [total]

theorem total_replicate (f : α → ℝ) (n : ℕ) (i : α) :
    total f (replicate n i) = (n : ℝ) * f i := by simp [total, nsmul_eq_mul]

/-- A nonempty label, its support bound and its unnormalized posterior test. -/
def Good (f : α → ℝ) (g : Multiset α) : Prop :=
  0 < card g ∧ (∃ i j : α, ∀ a ∈ g, a = i ∨ a = j) ∧ total f g ≤ card g

/-- Joining the groups must recover exactly the prescribed supply of tickets. -/
def Packable (f : α → ℝ) (supply : Multiset α) : Prop :=
  ∃ groups : Multiset (Multiset α), groups.join = supply ∧ ∀ g ∈ groups, Good f g

variable {f : α → ℝ} {B η : ℝ} {D : ℕ}

theorem Packable.empty : Packable f 0 := ⟨0, by simp⟩

theorem Packable.add {s t : Multiset α} (hs : Packable f s) (ht : Packable f t) :
    Packable f (s + t) := by
  obtain ⟨S, rfl, hS⟩ := hs
  obtain ⟨T, rfl, hT⟩ := ht
  exact ⟨S + T, join_add _ _, fun g hg =>
    (mem_add.mp hg).elim (hS g) (hT g)⟩

theorem Packable.pair {i j : α} {m n : ℕ} (hne : 0 < m + n)
    (h : (m : ℝ) * (f i - 1) ≤ (n : ℝ) * (1 - f j)) :
    Packable f (replicate m i + replicate n j) := by
  refine ⟨{replicate m i + replicate n j}, by simp, ?_⟩
  intro g hg
  obtain rfl := mem_singleton.mp hg
  refine ⟨by simpa only [card_add, card_replicate] using hne, ⟨i, j, ?_⟩, ?_⟩
  · intro a ha
    exact (mem_add.mp ha).imp (fun hi => (mem_replicate.mp hi).2)
      (fun hj => (mem_replicate.mp hj).2)
  · rw [total_add, total_replicate, total_replicate, card_add, card_replicate,
      card_replicate, Nat.cast_add]
    linarith

/-- The first positive integer multiple reaching a positive target wastes
less than one unit. The available supply is a bound on the index. -/
private theorem cut {t u : ℝ} {n : ℕ} (ht : 0 < t)
    (h : t ≤ (n : ℝ) * u) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ t ≤ (k : ℝ) * u ∧ (k : ℝ) * u < t + u := by
  induction n with
  | zero => simp at h; exact (ht.not_le h).elim
  | succ n ih =>
    by_cases reach : t ≤ (n : ℝ) * u
    · obtain ⟨k, hk, hkn, hkt⟩ := ih reach
      exact ⟨k, hk, Nat.le_succ_of_le hkn, hkt⟩
    · refine ⟨n + 1, Nat.succ_pos _, le_rfl, h, ?_⟩
      rw [Nat.cast_succ]
      linarith

/-! ## Partially used rows

A block (i,n) holds n unused tickets of i. Charge each remaining block a
reserve B in addition to its signed excess. Nonpositive total debt guarantees
a paying partner whenever a high row is still present.
-/

private def tickets (p : α × ℕ) : Multiset α := replicate p.2 p.1

private noncomputable def debt (f : α → ℝ) (B : ℝ) (p : α × ℕ) : ℝ :=
  B + (p.2 : ℝ) * (f p.1 - 1)

private def Valid (f : α → ℝ) (B : ℝ) (p : α × ℕ) : Prop :=
  0 < p.2 ∧ 0 ≤ f p.1 ∧ f p.1 ≤ 1 + B ∧ (1 ≤ B ∨ p.2 = 1)

/-- Retire at least one of the two rows. The sum of the remaining debts
does not increase. The returned paid tickets are already grouped. -/
private theorem trim {i j : α} {m n : ℕ} (hB : 1 / 2 ≤ B)
    (hi : Valid f B (i, m)) (hj : Valid f B (j, n))
    (high : 1 < f i) (funded : debt f B (j, n) ≤ 0) :
    ∃ (r : Multiset (α × ℕ)) (paid : Multiset α),
      card r ≤ 1 ∧ (∀ p ∈ r, Valid f B p) ∧
      total (debt f B) r ≤ debt f B (i, m) + debt f B (j, n) ∧
      Packable f paid ∧ paid + r.bind tickets = replicate m i + replicate n j := by
  simp only [Valid, debt] at hi hj funded
  obtain ⟨hm, hi0, himax, hmi⟩ := hi
  obtain ⟨hn, hj0, hjmax, hnj⟩ := hj
  have highTotal : 0 < (m : ℝ) * (f i - 1) :=
    mul_pos (by exact_mod_cast hm) (sub_pos.mpr high)
  by_cases enough : (m : ℝ) * (f i - 1) ≤ (n : ℝ) * (1 - f j)
  · -- Use the fewest low tickets that settle the whole high row.
    obtain ⟨k, hk, hkn, cover, waste⟩ := cut highTotal enough
    have pack : Packable f (replicate m i + replicate k j) :=
      Packable.pair (by omega) cover
    by_cases full : k = n
    · -- This includes the one-ticket case. Two reserves cover the rounding loss.
      subst k
      refine ⟨0, _, by simp, by simp, ?_, pack, by simp⟩
      simp only [total_zero, debt]
      linarith
    · have h1 : 1 ≤ B := hnj.resolve_right (by omega)
      refine ⟨{(j, n - k)}, _, by simp, ?_, ?_, pack, ?_⟩
      · intro p hp
        obtain rfl := mem_singleton.mp hp
        exact ⟨show 0 < n - k by omega, hj0, hjmax, Or.inl h1⟩
      · simp only [total, map_singleton, sum_singleton, debt, Nat.cast_sub hkn]
        linarith
      · rw [singleton_bind, add_assoc]
        change _ + (replicate k j + replicate (n - k) j) = _
        rw [← replicate_add, Nat.add_sub_of_le hkn]
  · -- Spend the entire low row. Keep the smallest high remainder whose
    -- excess covers the shortfall, so the paid part is affordable.
    have short : 0 < (m : ℝ) * (f i - 1) - (n : ℝ) * (1 - f j) := by linarith
    have bound : (m : ℝ) * (f i - 1) - (n : ℝ) * (1 - f j) ≤
        (m : ℝ) * (f i - 1) := by linarith
    obtain ⟨k, hk, hkm, cover, waste⟩ := cut short bound
    have pack : Packable f (replicate (m - k) i + replicate n j) := by
      apply Packable.pair (by omega)
      rw [Nat.cast_sub hkm]
      linarith
    refine ⟨{(i, k)}, _, by simp, ?_, ?_, pack, ?_⟩
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      exact ⟨hk, hi0, himax, hmi.imp_right (fun h => by change k = 1; omega)⟩
    · simp only [total, map_singleton, sum_singleton, debt]
      linarith
    · rw [singleton_bind, add_right_comm]
      change replicate (m - k) i + replicate k i + _ = _
      rw [← replicate_add, Nat.sub_add_cancel hkm]

private theorem total_nonneg {s : Multiset α} (h : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ total f s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [total_cons]
    exact add_nonneg (h a (mem_cons_self _ _))
      (ih fun i hi => h i (mem_cons_of_mem hi))

/-- Rows with no excess can be released separately. This includes zero
slack (score exactly one), even when no paying row remains. -/
private theorem finish (s : Multiset (α × ℕ)) (pos : ∀ p ∈ s, 0 < p.2)
    (low : ∀ p ∈ s, f p.1 ≤ 1) : Packable f (s.bind tickets) := by
  induction s using Multiset.induction_on with
  | empty => simpa using (Packable.empty (f := f))
  | cons p t ih =>
    rw [cons_bind]
    apply Packable.add _ (ih (fun a ha => pos a (mem_cons_of_mem ha))
      (fun a ha => low a (mem_cons_of_mem ha)))
    have hle := low p (mem_cons_self _ _)
    have hpos := pos p (mem_cons_self _ _)
    have h : (p.2 : ℝ) * (f p.1 - 1) ≤ ((0 : ℕ) : ℝ) * (1 - f p.1) := by
      rw [Nat.cast_zero, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hle)
    simpa [tickets] using Packable.pair (by simpa using hpos) h

/-- Strong induction on the number of live rows. Each recursive call needs
valid blocks and nonpositive total debt. -/
private theorem settle (hB : 1 / 2 ≤ B) (s : Multiset (α × ℕ))
    (valid : ∀ p ∈ s, Valid f B p) (account : total (debt f B) s ≤ 0) :
    Packable f (s.bind tickets) := by
  induction s using (measure (fun t : Multiset (α × ℕ) => card t)).wf.induction with
  | h s ih =>
    by_cases low : ∀ p ∈ s, f p.1 ≤ 1
    · exact finish s (fun p hp => (valid p hp).1) low
    push_neg at low
    obtain ⟨⟨i, m⟩, hi, high⟩ := low
    have vi := valid _ hi
    obtain ⟨t, rfl⟩ := exists_cons_of_mem hi
    rw [total_cons] at account
    have vt : ∀ p ∈ t, Valid f B p := fun p hp => valid p (mem_cons_of_mem hp)
    have owing : 0 < debt f B (i, m) :=
      add_pos_of_pos_of_nonneg (by linarith only [hB])
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr high.le))
    have existsPayer : ∃ p ∈ t, debt f B p ≤ 0 := by
      by_contra! bad
      have hnonneg := total_nonneg (s := t) (f := debt f B) (fun p hp => (bad p hp).le)
      linarith only [account, owing, hnonneg]
    obtain ⟨⟨j, n⟩, hj, funded⟩ := existsPayer
    have vj := vt _ hj
    obtain ⟨tail, rfl⟩ := exists_cons_of_mem hj
    rw [total_cons] at account
    obtain ⟨r, paid, size, vr, decrease, pack, cover⟩ := trim hB vi vj high funded
    have smaller : card (r + tail) < card ((i, m) ::ₘ (j, n) ::ₘ tail) := by
      rw [card_add, card_cons, card_cons]
      omega
    have vrest : ∀ p ∈ r + tail, Valid f B p :=
      fun p hp => (mem_add.mp hp).elim (vr p) (fun h => vt p (mem_cons_of_mem h))
    have arest : total (debt f B) (r + tail) ≤ 0 := by
      rw [total_add]
      linarith only [account, decrease]
    have result := pack.add (ih (r + tail) smaller vrest arest)
    rw [add_bind, ← add_assoc, cover] at result
    rw [cons_bind, cons_bind, ← add_assoc]
    exact result

private theorem initial_supply (D : ℕ) (s : Multiset α) :
    (s.map (fun i => (i, D))).bind tickets = D • s := by
  induction s using Multiset.induction_on with
  | empty => simp [nsmul_zero]
  | cons i t ih =>
    rw [map_cons, cons_bind, ih, ← singleton_add, nsmul_add, nsmul_singleton]
    rfl

private theorem initial_debt (f : α → ℝ) (D : ℕ) (η : ℝ) (s : Multiset α) :
    total (debt f (D * (1 - η))) (s.map (fun i => (i, D))) =
      D * (total f s - (card s : ℝ) * η) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i t ih =>
    rw [map_cons, total_cons, ih, total_cons, card_cons, Nat.cast_add, Nat.cast_one]
    simp only [debt]
    ring

/-- The reserve pays for the rounding loss of either type of ticket.
The single-ticket case can pay with two reserves instead. -/
theorem pack_of_reserve (s : Multiset α) (hD : 1 ≤ D)
    (half : 1 / 2 ≤ (D : ℝ) * (1 - η))
    (unit : 1 ≤ (D : ℝ) * (1 - η) ∨ D = 1)
    (bounds : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 + D * (1 - η))
    (mean : total f s ≤ (card s : ℝ) * η) :
    Packable f (D • s) := by
  rw [← initial_supply]
  apply settle half
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
    exact ⟨hD, (bounds i hi).1, (bounds i hi).2, unit⟩
  · rw [initial_debt]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr mean)

/-- Section 2, bounded scores. The stronger range η ≤ 1/2 suffices. The
empty input is included because the mean condition is cross-multiplied. -/
theorem pack_bounded (s : Multiset α) (hD : 1 ≤ D) (hη : η ≤ 1 / 2)
    (bounds : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 + D * (1 - η))
    (mean : total f s ≤ (card s : ℝ) * η) :
    Packable f (D • s) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h : (D : ℝ) * (1 / 2) ≤ D * (1 - η) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  apply pack_of_reserve s hD (by linarith) _ bounds mean
  by_cases one : D = 1
  · exact Or.inr one
  · have two : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
    exact Or.inl (by linarith)

/-- The list formulation uses positions as colours, even at tied scores.
Every position occurs exactly D times across all labels. -/
theorem pack_list (scores : List ℝ) (hD : 1 ≤ D) (hη : η ≤ 1 / 3)
    (bounds : ∀ x ∈ scores, 0 ≤ x ∧ x ≤ 1 + D * (1 - η))
    (mean : scores.sum ≤ (scores.length : ℝ) * η) :
    ∃ groups : Multiset (Multiset (Fin scores.length)),
      (∀ i, count i groups.join = D) ∧ ∀ g ∈ groups, Good scores.get g := by
  let rows : Multiset (Fin scores.length) := List.finRange scores.length
  have hb : ∀ i ∈ rows, 0 ≤ scores.get i ∧ scores.get i ≤ 1 + D * (1 - η) :=
    fun i _ => bounds _ (scores.get_mem i.val i.isLt)
  have hm : total scores.get rows ≤ (card rows : ℝ) * η := by
    simpa only [total, rows, map_coe, List.finRange_map_get, sum_coe, coe_card,
      List.length_finRange] using mean
  obtain ⟨G, hG, hg⟩ := pack_bounded rows hD (by linarith : η ≤ 1 / 2) hb hm
  refine ⟨G, ?_, hg⟩
  intro i
  have distinct : rows.Nodup := coe_nodup.mpr (List.nodup_finRange _)
  have hi : i ∈ rows := mem_coe.mpr (List.mem_finRange i)
  rw [hG, count_nsmul, count_eq_one_of_mem distinct hi, mul_one]

/-! ## Hard rows

The selection argument only uses cardinalities. A hard row never serves
as a partner. Candidate sets can otherwise overlap arbitrarily.
-/

/-- Every hard row has at least D times the current number of hard rows
as eligible partners, counted in the current supply of rows. -/
def Enough (D : ℕ) (hard : α → Prop) (eligible : α → α → Prop)
    [DecidablePred hard] [∀ i, DecidablePred (eligible i)] (s : Multiset α) : Prop :=
  ∀ i ∈ s, hard i → D * card (s.filter hard) ≤ card (s.filter (eligible i))

private theorem select_rows {p : α → Prop} [DecidablePred p] {s : Multiset α}
    (h : D ≤ card (s.filter p)) :
    ∃ P R : Multiset α, s = P + R ∧ card P = D ∧ ∀ j ∈ P, p j := by
  induction D generalizing s with
  | zero => exact ⟨0, s, by simp⟩
  | succ d ih =>
    obtain ⟨j, hj⟩ := card_pos_iff_exists_mem.mp (lt_of_lt_of_le (Nat.succ_pos d) h)
    obtain ⟨hj, hp⟩ := mem_filter.mp hj
    obtain ⟨t, rfl⟩ := exists_cons_of_mem hj
    rw [filter_cons_of_pos _ hp, card_cons] at h
    obtain ⟨P, R, rfl, size, ok⟩ := ih (Nat.le_of_succ_le_succ h)
    refine ⟨j ::ₘ P, R, (cons_add _ _ _).symm, by rw [card_cons, size], ?_⟩
    intro a ha
    rcases mem_cons.mp ha with rfl | ha
    · exact hp
    · exact ok a ha

/-- Reserve D partners and preserve the same counting hypothesis on the
remaining rows. Removing P costs any other candidate list at most D. -/
theorem reserve_step {hard : α → Prop} {eligible : α → α → Prop}
    [DecidablePred hard] [∀ i, DecidablePred (eligible i)] {i : α} {s : Multiset α}
    (separate : ∀ a b, hard a → eligible a b → ¬hard b)
    (hi : hard i) (choices : Enough D hard eligible (i ::ₘ s)) :
    ∃ P R : Multiset α, s = P + R ∧ card P = D ∧
      (∀ j ∈ P, eligible i j) ∧ Enough D hard eligible R := by
  have h := choices i (mem_cons_self _ _) hi
  have no : ¬eligible i i := fun e => separate i i hi e hi
  rw [filter_cons_of_pos _ hi, card_cons, Nat.mul_succ, filter_cons_of_neg _ no] at h
  obtain ⟨P, R, rfl, size, ok⟩ :=
    select_rows (le_trans (Nat.le_add_left _ _) h)
  refine ⟨P, R, rfl, size, ok, ?_⟩
  intro a ha hard_a
  have old := choices a (mem_cons_of_mem (mem_add.mpr (Or.inr ha))) hard_a
  have noP : P.filter hard = 0 :=
    filter_eq_nil.mpr (fun j hj => separate i j hi (ok j hj))
  have noI : ¬eligible a i := fun e => separate a i hard_a e hi
  rw [filter_cons_of_pos _ hi, filter_add, noP, zero_add, card_cons, Nat.mul_succ,
    filter_cons_of_neg _ noI, filter_add, card_add] at old
  have loss := card_le_card (filter_le (eligible a) P)
  omega

private theorem reserved_supply (D : ℕ) (i : α) (P : Multiset α) :
    (P.map (fun j => i ::ₘ replicate D j)).join = replicate (card P) i + D • P := by
  induction P using Multiset.induction_on with
  | empty => simp [nsmul_zero]
  | cons j t ih =>
    rw [map_cons, join_cons, ih, card_cons, replicate_succ,
      ← singleton_add j t, nsmul_add, nsmul_singleton, cons_add, cons_add, add_left_comm]

/-- The actual D labels for a hard row. Each consists of one of its tickets
and all D tickets of a partner. -/
theorem reserved_labels (i : α) (P : Multiset α) (size : card P = D)
    (ok : ∀ j ∈ P, f i + (D : ℝ) * f j ≤ D + 1) :
    let labels := P.map (fun j => i ::ₘ replicate D j)
    labels.join = replicate D i + D • P ∧ ∀ g ∈ labels, Good f g := by
  refine ⟨by rw [reserved_supply, size], ?_⟩
  intro g hg
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hg
  refine ⟨by rw [card_cons]; exact Nat.succ_pos _, ⟨i, j, ?_⟩, ?_⟩
  · intro a ha
    exact (mem_cons.mp ha).imp_right (fun h => (mem_replicate.mp h).2)
  · rw [total_cons, total_replicate, card_cons, card_replicate, Nat.cast_add, Nat.cast_one]
    exact ok j hj

/-- At a hard row the eligibility test implies strict separation, even
at equality in the label test. No positive lower bound on β is needed. -/
theorem partner_below {i j : α} (hi : 1 + D * (1 - η) < f i)
    (ok : f i + (D : ℝ) * f j ≤ D + 1) : f j < η := by
  by_contra! h
  have hmul := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D)
  linarith

private theorem residual_mean {i : α} {P R : Multiset α} (hη : η ≤ 1 / 2)
    (hard_i : 1 + D * (1 - η) < f i) (size : card P = D)
    (pos : ∀ j ∈ P, 0 ≤ f j)
    (mean : total f (i ::ₘ (P + R)) ≤ (card (i ::ₘ (P + R)) : ℝ) * η) :
    total f R ≤ (card R : ℝ) * η := by
  have hmul := mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg D)
  have hz : ((D : ℝ) + 1) * η ≤ 1 + D * (1 - η) := by linarith
  rw [total_cons, total_add, card_cons, card_add, size, Nat.cast_add, Nat.cast_add,
    Nat.cast_one] at mean
  linarith only [mean, total_nonneg pos, hard_i, hz]

/-- Section 2, reduction to partner counts. No upper bound on the scores
is required separately. Each hard row must pass the stated count test. -/
theorem pack_with_partners (s : Multiset α) (hD : 1 ≤ D) (hη : η ≤ 1 / 2)
    (nonneg : ∀ i ∈ s, 0 ≤ f i)
    (mean : total f s ≤ (card s : ℝ) * η)
    (choices : Enough D (fun i => 1 + D * (1 - η) < f i)
      (fun i j => f i + (D : ℝ) * f j ≤ D + 1) s) :
    Packable f (D • s) := by
  have hz : η ≤ 1 + (D : ℝ) * (1 - η) := by
    have := mul_nonneg (Nat.cast_nonneg D) (show 0 ≤ 1 - η by linarith)
    linarith
  induction s using Multiset.strongInductionOn with
  | _ s ih =>
    by_cases bounded : ∀ i ∈ s, f i ≤ 1 + D * (1 - η)
    · exact pack_bounded s hD hη (fun i hi => ⟨nonneg i hi, bounded i hi⟩) mean
    push_neg at bounded
    obtain ⟨i, hi, hard_i⟩ := bounded
    obtain ⟨t, rfl⟩ := exists_cons_of_mem hi
    obtain ⟨P, R, rfl, size, ok, rest⟩ := reserve_step
      (fun _ _ ha e => not_lt.mpr (le_trans (partner_below ha e).le hz))
      hard_i choices
    have posP : ∀ j ∈ P, 0 ≤ f j :=
      fun j hj => nonneg j (mem_cons_of_mem (mem_add.mpr (Or.inl hj)))
    have posR : ∀ j ∈ R, 0 ≤ f j :=
      fun j hj => nonneg j (mem_cons_of_mem (mem_add.mpr (Or.inr hj)))
    have smaller := lt_of_le_of_lt (Multiset.le_add_left R P) (lt_cons_self _ i)
    have residual := ih R smaller posR (residual_mean hη hard_i size posP mean) rest
    have paid : Packable f (replicate D i + D • P) :=
      ⟨_, reserved_labels i P size ok⟩
    rw [← singleton_add, nsmul_add, nsmul_singleton, nsmul_add, ← add_assoc]
    exact paid.add residual

/-! ## Necessary conditions

These arguments start from an arbitrary partition. They do not assume
that it was produced by the construction above.
-/

/-- In a label that contains a high ticket, a second row must be present
and must have strictly positive slack. -/
private theorem split_high {g : Multiset α} {i : α}
    (hg : Good f g) (hi : i ∈ g) (high : 1 < f i) :
    ∃ (j : α) (m n : ℕ), 0 < m ∧ 0 < n ∧ f j < 1 ∧
      g = replicate m i + replicate n j ∧
      (m : ℝ) * (f i - 1) ≤ (n : ℝ) * (1 - f j) := by
  classical
  obtain ⟨_, ⟨a, b, support⟩, test⟩ := hg
  have other : ∃ j, ∀ k ∈ g, k ≠ i → k = j := by
    rcases support i hi with rfl | rfl
    · exact ⟨b, fun k hk hki => (support k hk).resolve_left hki⟩
    · exact ⟨a, fun k hk hki => (support k hk).resolve_right hki⟩
  obtain ⟨j, other⟩ := other
  let rest := g.filter (fun k => k ≠ i)
  have same : rest = replicate (card rest) j :=
    eq_replicate_card.mpr fun k hk =>
      other k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  have split : g = replicate (count i g) i + replicate (card rest) j := by
    rw [← same, ← filter_eq']
    exact (filter_add_not (fun k => k = i) g).symm
  have hm := count_pos.mpr hi
  have pay : (count i g : ℝ) * (f i - 1) ≤ (card rest : ℝ) * (1 - f j) := by
    have test' := test
    conv at test' =>
      lhs
      rw [split, total_add, total_replicate, total_replicate]
    conv at test' =>
      rhs
      rw [split, card_add, card_replicate, card_replicate, Nat.cast_add]
    linarith only [test']
  have pos := lt_of_lt_of_le (mul_pos (by exact_mod_cast hm : (0 : ℝ) < count i g)
    (sub_pos.mpr high)) pay
  have hj : f j < 1 := sub_pos.mp (pos_of_mul_pos_right pos (Nat.cast_nonneg _))
  have hn : 0 < card rest := by
    exact_mod_cast pos_of_mul_pos_left pos (sub_nonneg.mpr hj.le)
  exact ⟨j, count i g, card rest, hm, hn, hj, split, pay⟩

/-- Section 1, the local obstruction. One partner, even supplying its
entire row, must be able to absorb a single ticket of any high row. -/
theorem necessary_partner {s : Multiset α} {i : α} (distinct : s.Nodup)
    (hD : 1 ≤ D) (pack : Packable f (D • s)) (hi : i ∈ s) (high : 1 < f i) :
    ∃ j ∈ s, f j < 1 ∧ f i + (D : ℝ) * f j ≤ D + 1 := by
  classical
  obtain ⟨G, cover, good⟩ := pack
  have mem : i ∈ G.join := cover.symm ▸ mem_nsmul.mpr ⟨by omega, hi⟩
  obtain ⟨g, hg, hgi⟩ := mem_join.mp mem
  obtain ⟨j, m, n, hm, hn, low, split, pay⟩ := split_high (good g hg) hgi high
  have gj : j ∈ g := split.symm ▸ mem_add.mpr (Or.inr (mem_replicate.mpr ⟨hn.ne', rfl⟩))
  have hj : j ∈ s := (mem_nsmul.mp (cover ▸ mem_join.mpr ⟨g, hg, gj⟩)).2
  obtain ⟨tail, rfl⟩ := exists_cons_of_mem hg
  have supply := congrArg (count j) cover
  rw [join_cons, split, count_add, count_add, count_replicate_self, count_nsmul,
    count_eq_one_of_mem distinct hj, mul_one] at supply
  have nD : (n : ℝ) ≤ D := by exact_mod_cast (show n ≤ D by omega)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨j, hj, low, ?_⟩
  have lower := mul_le_mul_of_nonneg_right m1 (sub_nonneg.mpr high.le)
  have upper := mul_le_mul_of_nonneg_right nD (sub_nonneg.mpr low.le)
  linarith only [lower, pay, upper]

/-- A linear comparison of two label counts passes to their disjoint sum.
The local test may use the fact that each group is part of the supply. -/
private theorem compare_counts {s : Multiset α} (pack : Packable f s)
    (a b : ℕ) (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (test : ∀ g ≤ s, Good f g → a * card (g.filter p) ≤ b * card (g.filter q)) :
    a * card (s.filter p) ≤ b * card (s.filter q) := by
  obtain ⟨G, rfl, good⟩ := pack
  induction G using Multiset.induction_on with
  | empty => simp
  | cons g G ih =>
    rw [join_cons] at test ⊢
    have h := test g (Multiset.le_add_right _ _) (good g (mem_cons_self _ _))
    have tail := ih (fun t ht => good t (mem_cons_of_mem ht))
      (fun t ht => test t (le_trans ht (Multiset.le_add_left _ _)))
    rw [filter_add, filter_add, card_add, card_add, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add h tail

/-- At the ceiling score D+1 all inequalities in the local obstruction
must be tight. The label consumes one high ticket and a full zero row. -/
theorem ceiling_label [DecidableEq α] {g : Multiset α} {i : α} (hD : 1 ≤ D)
    (good : Good f g) (nonneg : ∀ j ∈ g, 0 ≤ f j)
    (cap : ∀ j, count j g ≤ D) (hi : i ∈ g) (eq : f i = (D : ℝ) + 1) :
    ∃ j, f j = 0 ∧ g = i ::ₘ replicate D j := by
  have d : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨j, m, n, hm, hn, _, split, pay⟩ := split_high good hi (by linarith)
  have gj : j ∈ g := split.symm ▸ mem_add.mpr (Or.inr (mem_replicate.mpr ⟨hn.ne', rfl⟩))
  have bound := cap j
  rw [split, count_add, count_replicate_self] at bound
  have nD : (n : ℝ) ≤ D := by exact_mod_cast (show n ≤ D by omega)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have lower := mul_le_mul_of_nonneg_right m1 d.le
  have cost := mul_nonneg (Nat.cast_nonneg n) (nonneg j gj)
  rw [eq] at pay
  have ne : (n : ℝ) = D := by linarith only [pay, nD, lower, cost]
  have me : ((m : ℝ) - 1) * D = 0 := by linarith only [pay, ne, lower, cost]
  have zero : (n : ℝ) * f j = 0 := by linarith only [pay, ne, lower, cost]
  have hm' : m = 1 := by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp me).resolve_right d.ne')
  have hn' : n = D := by exact_mod_cast ne
  refine ⟨j, (mul_eq_zero.mp zero).resolve_left (ne.symm ▸ d.ne'), ?_⟩
  rw [split, hm', hn', replicate_one, singleton_add]

/-- Every row at D+1 requires D distinct zero rows globally. -/
theorem ceiling_necessary {s : Multiset α} (distinct : s.Nodup) (hD : 1 ≤ D)
    (nonneg : ∀ i ∈ s, 0 ≤ f i) (pack : Packable f (D • s)) :
    D * card (s.filter (fun i => f i = (D : ℝ) + 1)) ≤
      card (s.filter (fun i => f i = 0)) := by
  classical
  have h := compare_counts pack D 1 (fun i => f i = (D : ℝ) + 1) (fun i => f i = 0)
  rw [filter_nsmul, filter_nsmul, card_nsmul, card_nsmul, one_mul] at h
  apply Nat.le_of_mul_le_mul_left _ hD
  apply h
  intro g hg good
  have pos : ∀ j ∈ g, 0 ≤ f j :=
    fun j hj => nonneg j (mem_nsmul.mp (mem_of_le hg hj)).2
  have cap : ∀ j, count j g ≤ D := by
    intro j
    apply le_trans (count_le_of_le j hg)
    rw [count_nsmul]
    simpa using Nat.mul_le_mul_left D (nodup_iff_count_le_one.mp distinct j)
  by_cases top : ∃ i ∈ g, f i = (D : ℝ) + 1
  · obtain ⟨i, hi, eq⟩ := top
    obtain ⟨j, zero, shape⟩ := ceiling_label hD good pos cap hi eq
    have allZero : (replicate D j).filter (fun a => f a = 0) = replicate D j :=
      filter_eq_self.mpr (fun a ha => (mem_replicate.mp ha).2.symm ▸ zero)
    have positive : (0 : ℝ) < D + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D]
    have noTop : (replicate D j).filter (fun a => f a = (D : ℝ) + 1) = 0 := by
      refine filter_eq_nil.mpr (fun a ha => ?_)
      rw [(mem_replicate.mp ha).2, zero]
      exact positive.ne
    have nz : f i ≠ 0 := by linarith
    rw [shape, filter_cons_of_pos (p := fun a => f a = (D : ℝ) + 1) _ eq, noTop,
      filter_cons_of_neg (p := fun a => f a = 0) _ nz, allZero,
      card_cons, card_zero, card_replicate, one_mul, zero_add, mul_one]
  · push_neg at top
    rw [filter_eq_nil.mpr top, card_zero, mul_zero]
    exact Nat.zero_le _

/-- When every hard row is at the ceiling, the global count is exact.
No independence or disjointness assumptions on candidate lists are used. -/
theorem pack_ceiling_iff {s : Multiset α} (distinct : s.Nodup)
    (hD : 1 ≤ D) (hη : η ≤ 1 / 2) (nonneg : ∀ i ∈ s, 0 ≤ f i)
    (mean : total f s ≤ (card s : ℝ) * η)
    (extreme : ∀ i ∈ s, 1 + D * (1 - η) < f i → f i = (D : ℝ) + 1) :
    Packable f (D • s) ↔ D * card (s.filter (fun i => f i = (D : ℝ) + 1)) ≤
      card (s.filter (fun i => f i = 0)) := by
  refine ⟨ceiling_necessary distinct hD nonneg, fun enough => ?_⟩
  apply pack_with_partners s hD hη nonneg mean
  intro i hi hard
  have top : s.filter (fun a => 1 + D * (1 - η) < f a) ≤
      s.filter (fun a => f a = (D : ℝ) + 1) := by
    apply (le_iff_subset (nodup_of_le (filter_le _ _) distinct)).mpr
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, extreme a ha h⟩
  have zeros : s.filter (fun a => f a = 0) ≤
      s.filter (fun a => f i + (D : ℝ) * f a ≤ D + 1) := by
    apply (le_iff_subset (nodup_of_le (filter_le _ _) distinct)).mpr
    intro a ha
    obtain ⟨ha, h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, by rw [extreme i hi hard, h, mul_zero, add_zero]⟩
  exact le_trans (Nat.mul_le_mul_left D (card_le_card top))
    (le_trans enough (card_le_card zeros))

private theorem group_capacity [DecidableEq α] {g : Multiset α} (hg : Good f g)
    (cap : ∀ i, count i g ≤ D) :
    (D + 1) * card (g.filter (fun i => 1 < f i)) ≤ D * card g := by
  by_cases h : ∃ i ∈ g, 1 < f i
  · obtain ⟨i, hi, high⟩ := h
    obtain ⟨j, m, n, _, hn, low, split, _⟩ := split_high hg hi high
    have bound := cap i
    rw [split, count_add, count_replicate_self] at bound
    have mD : m ≤ D := by omega
    have mDn := le_trans mD (Nat.le_mul_of_pos_right D hn)
    have keep : (replicate m i).filter (fun a => 1 < f a) = replicate m i := by
      apply filter_eq_self.mpr
      intro a ha
      exact (mem_replicate.mp ha).2.symm ▸ high
    have drop : (replicate n j).filter (fun a => 1 < f a) = 0 := by
      apply filter_eq_nil.mpr
      intro a ha
      exact (mem_replicate.mp ha).2.symm ▸ low.le.not_lt
    rw [split, filter_add, keep, drop, add_zero, card_replicate, card_add,
      card_replicate, card_replicate, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    exact Nat.add_le_add (le_refl _) mDn
  · push_neg at h
    rw [filter_eq_nil.mpr (fun i hi => (h i hi).not_lt)]
    simp

/-- With at most D tickets of any colour, each non-high ticket can
accompany at most D high tickets. This is necessary for every partition. -/
theorem high_capacity [DecidableEq α] {s : Multiset α} (pack : Packable f s)
    (cap : ∀ i, count i s ≤ D) :
    (D + 1) * card (s.filter (fun i => 1 < f i)) ≤ D * card s := by
  have h := compare_counts pack (D + 1) D (fun i => 1 < f i) (fun _ => True)
  have all (t : Multiset α) : t.filter (fun _ => True) = t :=
    filter_eq_self.mpr (fun _ _ => trivial)
  simp only [all] at h
  exact h (fun _ hg good => group_capacity good
    (fun i => le_trans (count_le_of_le i hg) (cap i)))

private theorem total_constant {s : Multiset α} {c : ℝ} (hc : ∀ i ∈ s, f i = c) :
    total f s = (card s : ℝ) * c := by
  have e : s.map f = s.map (fun _ => c) := map_congr rfl hc
  rw [total, e, map_const', sum_replicate, nsmul_eq_mul]

/-- The constant 1/2 cannot be increased uniformly in D. For each larger
η below 1, take n+1 equal high scores and n zeros, one ticket per row. -/
theorem half_sharp (hη : 1 / 2 < η) (lt : η < 1) :
    ∃ (s : Multiset ℕ) (f : ℕ → ℝ), s.Nodup ∧
      (∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 + (1 - η)) ∧
      total f s ≤ (card s : ℝ) * η ∧ ¬Packable f s := by
  let x := min (1 - η) (η - 1 / 2)
  have xpos : 0 < x := lt_min (sub_pos.mpr lt) (sub_pos.mpr hη)
  have xmax : x ≤ 1 - η := min_le_left _ _
  have gap : 0 < 2 * η - 1 - x := by
    have : x ≤ η - 1 / 2 := min_le_right _ _
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + x - η) / (2 * η - 1 - x))
  have margin := (div_lt_iff gap).mp hn
  let H := Multiset.range (n + 1)
  let L := (Multiset.range n).map (fun k => n + 1 + k)
  let f : ℕ → ℝ := fun i => if i < n + 1 then 1 + x else 0
  have distinct : (H + L).Nodup := by
    rw [show H + L = Multiset.range (n + 1 + n) from (range_add _ _).symm]
    exact nodup_range _
  have hH : ∀ i ∈ H, f i = 1 + x := fun _ hi => if_pos (mem_range.mp hi)
  have hL : ∀ i ∈ L, f i = 0 := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_map.mp hi
    exact if_neg (by omega)
  have ch : card H = n + 1 := card_range _
  have cl : card L = n := by simp [L]
  refine ⟨H + L, f, distinct, ?_, ?_, ?_⟩
  · intro i hi
    rcases mem_add.mp hi with hi | hi
    · rw [hH i hi]
      constructor <;> linarith
    · rw [hL i hi]
      constructor <;> linarith
  · rw [total_add, total_constant hH, total_constant hL, card_add, ch, cl]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith only [margin]
  · intro pack
    have cap := high_capacity pack (nodup_iff_count_le_one.mp distinct)
    have keep : H.filter (fun i => 1 < f i) = H := by
      apply filter_eq_self.mpr
      intro i hi
      rw [hH i hi]
      linarith
    have drop : L.filter (fun i => 1 < f i) = 0 := by
      apply filter_eq_nil.mpr
      intro i hi
      rw [hL i hi]
      linarith
    rw [filter_add, keep, drop, add_zero, card_add, ch, cl] at cap
    omega

/-! ## Dependency audit -/

#print axioms pack_of_reserve
#print axioms pack_bounded
#print axioms pack_list
#print axioms reserve_step
#print axioms reserved_labels
#print axioms partner_below
#print axioms pack_with_partners
#print axioms necessary_partner
#print axioms ceiling_label
#print axioms ceiling_necessary
#print axioms pack_ceiling_iff
#print axioms high_capacity
#print axioms half_sharp

end SignCash
