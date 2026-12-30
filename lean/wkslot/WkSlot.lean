import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A pointwise simulation from a marked table. The input is fixed throughout.
The only probabilistic interface to a legal table is the law of one uniform
address. Each new address is drawn independently with replacement.
-/

noncomputable section

namespace WkSlot

/-- The parameter domain of the requested noisy observation. -/
structure Request (a r : ℝ) : Prop where
  a_pos : 0 < a
  a_le : a ≤ r ^ 2
  r_pos : 0 < r
  r_le : r ≤ 1

def target (a r : ℝ) : ℝ := a / r ^ 2

theorem target_range {a r : ℝ} (h : Request a r) :
    0 < target a r ∧ target a r ≤ 1 :=
  ⟨div_pos h.a_pos (pow_pos h.r_pos 2),
    (div_le_one (pow_pos h.r_pos 2)).2 h.a_le⟩

/-! ## Size, address budget and dyadic rounding -/

def slots (w : ℕ) : ℕ := 1024 * 2 ^ Nat.clog 2 w

def draws (N : ℕ) (a : ℝ) : ℕ := ⌈2 * (N : ℝ) * a⌉₊

theorem slots_bounds {w : ℕ} (hw : 0 < w) :
    1024 * w ≤ slots w ∧ slots w ≤ 2048 * w := by
  have hu : 2 ^ Nat.clog 2 w ≤ 2 * w := by
    by_cases h : 1 < w
    · have hp := Nat.clog_pos (b := 2) (by decide) h
      have hl := Nat.pow_pred_clog_lt_self (b := 2) (by decide) h
      calc
        _ = 2 * 2 ^ (Nat.clog 2 w).pred := by
          rw [mul_comm, ← pow_succ, ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos hp]
        _ ≤ _ := Nat.mul_le_mul_left 2 hl.le
    · have he : w = 1 := by omega
      simp [he]
  unfold slots
  constructor
  · exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) w)
  · omega

theorem draws_le {w : ℕ} (hw : 0 < w) {a : ℝ} (ha : 0 ≤ a) :
    draws (slots w) a ≤ ⌈4096 * (w : ℝ) * a⌉₊ := by
  have hs : (slots w : ℝ) ≤ 2048 * (w : ℝ) := by exact_mod_cast (slots_bounds hw).2
  exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) ha)

def dyadic (i : ℕ) : ℝ := 1 / (2 : ℝ) ^ i

theorem dyadic_pos (i : ℕ) : 0 < dyadic i := by
  unfold dyadic
  positivity

theorem dyadic_anti : Antitone dyadic := by
  intro i j hij
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right (by norm_num) hij)

theorem dyadic_succ (i : ℕ) : dyadic (i + 1) = dyadic i / 2 := by
  rw [dyadic, dyadic, pow_succ, div_div]

/-- The integer test is exactly the squared lower endpoint for the table. -/
theorem dyadic_available (N i : ℕ) :
    2 ^ (2 * i) ≤ N ↔ 1 ≤ (N : ℝ) * dyadic i ^ 2 := by
  rw [dyadic, div_pow, one_pow, ← pow_mul, Nat.mul_comm i, ← div_eq_mul_one_div,
    le_div_iff (by positivity), one_mul]
  norm_cast

/-- Search the levels of the fixed representation from finest to coarsest. -/
def level (N : ℕ) (r : ℝ) : ℕ :=
  Nat.findGreatest (fun i => 2 ^ (2 * i) ≤ N ∧ min (2 * r) 1 ≤ dyadic i)
    (Nat.log 2 N / 2)

theorem level_spec {N : ℕ} (hN : 0 < N) (r : ℝ) :
    2 ^ (2 * level N r) ≤ N ∧ min (2 * r) 1 ≤ dyadic (level N r) := by
  unfold level
  refine Nat.findGreatest_spec (P := fun i => 2 ^ (2 * i) ≤ N ∧ min (2 * r) 1 ≤ dyadic i)
    (Nat.zero_le (Nat.log 2 N / 2)) ?_
  simpa [dyadic] using And.intro (show 1 ≤ N from hN) (min_le_right (2 * r) 1)

theorem level_max {N i : ℕ} {r : ℝ} (hN : 1 ≤ (N : ℝ) * dyadic i ^ 2)
    (hr : min (2 * r) 1 ≤ dyadic i) : i ≤ level N r := by
  have hi := (dyadic_available N i).mpr hN
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  exact Nat.le_findGreatest (P := fun j => 2 ^ (2 * j) ≤ N ∧ min (2 * r) 1 ≤ dyadic j)
    (by omega) ⟨hi, hr⟩

def reliability (N : ℕ) (r : ℝ) : ℝ := dyadic (level N r)

theorem reliability_range {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r ≤ reliability N r ∧ reliability N r ≤ 1 := by
  refine ⟨(le_min (by linarith) hr').trans (level_spec hN r).2, ?_⟩
  simpa [reliability, dyadic] using dyadic_anti (Nat.zero_le (level N r))

/-- An unsaturated table has an available next finer level. Its failure
to meet the requested threshold is the only reason to round up. -/
theorem rounding {N : ℕ} (hN : 0 < N) {r : ℝ}
    (hu : 4 < (N : ℝ) * reliability N r ^ 2) :
    min (2 * r) 1 ≤ reliability N r ∧ reliability N r < 2 * min (2 * r) 1 := by
  refine ⟨(level_spec hN r).2, ?_⟩
  by_contra! h
  unfold reliability at hu h
  have hnext : level N r + 1 ≤ level N r := by
    apply level_max
    · rw [dyadic_succ]
      linarith
    · rw [dyadic_succ]
      linarith
  omega

/-! ## From repeated draws to enough signed mass -/

def mark (N : ℕ) (u : ℝ) : ℝ := min 1 (4 / ((N : ℝ) * u ^ 2))

def hit (q : ℕ) (v : ℝ) : ℝ := 1 - (1 - v) ^ q

theorem mark_range (N : ℕ) (u : ℝ) : 0 ≤ mark N u ∧ mark N u ≤ 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem hit_range (q : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ hit q v ∧ hit q v ≤ 1 := by
  have hn := sub_nonneg.mpr hv'
  exact ⟨sub_nonneg.mpr (pow_le_one q hn (by linarith)), sub_le_self _ (pow_nonneg hn q)⟩

/-- A division-free form of the lower bound on the hit probability. -/
theorem hit_odds (q : ℕ) {v : ℝ} (hv' : v ≤ 1) :
    (1 - hit q v) * ((q : ℝ) * v) ≤ hit q v := by
  have aux (n : ℕ) : (1 - v) ^ n * (1 + (n : ℝ) * v) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ, mul_assoc]
      apply le_trans _ ih
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hv') _)
      linarith only [show 0 ≤ ((n : ℝ) + 1) * v ^ 2 by positivity]
  unfold hit
  linarith only [aux q]

theorem hit_lower (q : ℕ) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (q : ℝ) * v / (1 + (q : ℝ) * v) ≤ hit q v := by
  apply (div_le_iff (by positivity)).mpr
  linarith only [hit_odds q hv']

/-- A single polynomial test for the two unsaturated cases. -/
theorem signal_of_bounds {a r u v : ℝ} {q : ℕ} (hr : 0 < r)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hdraw : 8 * a ≤ (q : ℝ) * v * u ^ 2)
    (hround : u ^ 2 + 8 * a ≤ 8 * r * u) :
    target a r * r ≤ hit q v * u := by
  obtain ⟨hp, hp'⟩ := hit_range q hv hv'
  have h : (1 - hit q v) * (8 * a) ≤ hit q v * u ^ 2 := by
    calc
      _ ≤ (1 - hit q v) * ((q : ℝ) * v * u ^ 2) :=
        mul_le_mul_of_nonneg_left hdraw (sub_nonneg.mpr hp')
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hit_odds q hv') (sq_nonneg _)
  have ha : a ≤ hit q v * u * r := by
    linarith only [h, mul_le_mul_of_nonneg_left hround hp]
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc (target a r), ← sq, target, div_mul_cancel₀ _ (pow_pos hr 2).ne']
  exact ha

theorem rounding_bound {a r u : ℝ} (h : Request a r) (ha : 8 * a ≤ 1)
    (hu : u ≤ 1) (hl : min (2 * r) 1 ≤ u) (hh : u ≤ 2 * min (2 * r) 1) :
    u ^ 2 + 8 * a ≤ 8 * r * u := by
  by_cases hsmall : 2 * r ≤ 1
  · rw [min_eq_left hsmall] at hl hh
    have hu0 : 0 ≤ u := by linarith [h.r_pos]
    have h₁ := mul_le_mul_of_nonneg_right hh hu0
    have h₂ := mul_le_mul_of_nonneg_left hl h.r_pos.le
    linarith only [h₁, h₂, h.a_le]
  · rw [min_eq_right (le_of_not_ge hsmall)] at hl
    rw [le_antisymm hu hl]
    linarith

/-- The table branch only needs four times the address budget to fit in N. -/
theorem table_signal {N q : ℕ} {a r : ℝ} (h : Request a r) (hN : 0 < N)
    (hq : 2 * (N : ℝ) * a ≤ (q : ℝ)) (hcap : 4 * q ≤ N) :
    target a r * r ≤ hit q (mark N (reliability N r)) * reliability N r := by
  let u := reliability N r
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hq' : 0 < (q : ℝ) := lt_of_lt_of_le (mul_pos (by positivity) h.a_pos) hq
  obtain ⟨hr, hu⟩ := reliability_range hN h.r_pos h.r_le
  have hu0 : 0 < u := h.r_pos.trans_le hr
  have hd : 0 < (N : ℝ) * u ^ 2 := by positivity
  change target a r * r ≤ hit q (mark N u) * u
  by_cases hs : (N : ℝ) * u ^ 2 ≤ 4
  · have hm : mark N u = 1 :=
      min_eq_left ((le_div_iff hd).mpr (by simpa using hs))
    have hq0 : q ≠ 0 := (Nat.cast_pos.mp hq').ne'
    rw [hm, hit, sub_self, zero_pow hq0, sub_zero, one_mul]
    exact (mul_le_of_le_one_left h.r_pos.le (target_range h).2).trans hr
  · have hs' := lt_of_not_ge hs
    have hm : mark N u = 4 / ((N : ℝ) * u ^ 2) :=
      min_eq_right ((div_le_one hd).mpr hs'.le)
    have hcap' : 4 * (q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcap
    have ha : 8 * a ≤ 1 := by
      apply le_of_mul_le_mul_left _ hN'
      linarith only [hcap', hq]
    obtain ⟨hl, hh⟩ := rounding hN hs'
    obtain ⟨hv, hv'⟩ := mark_range N u
    apply signal_of_bounds h.r_pos hv hv' _ (rounding_bound h ha hu hl hh.le)
    rw [hm]
    apply le_of_mul_le_mul_right _ hN'
    calc
      _ ≤ (q : ℝ) * 4 := by linarith only [hq]
      _ = _ := by
        rw [mul_assoc _ (u ^ 2), mul_comm (u ^ 2), mul_assoc, div_mul_cancel₀ _ hd.ne']

/-! ## Laws on positive sign, negative sign and flagged failure -/

@[ext] structure Law where
  plus : ℝ
  minus : ℝ
  fail : ℝ

def Law.Valid (L : Law) : Prop :=
  0 ≤ L.plus ∧ 0 ≤ L.minus ∧ 0 ≤ L.fail ∧ L.plus + L.minus + L.fail = 1

def Law.success (L : Law) : ℝ := L.plus + L.minus

def Law.signed (L : Law) : ℝ := L.plus - L.minus

/-- The sign has conditional mean m on the event of mass t. -/
def channel (t m : ℝ) : Law :=
  ⟨t * ((1 + m) / 2), t * ((1 - m) / 2), 1 - t⟩

theorem channel_masses (t m : ℝ) :
    (channel t m).success = t ∧ (channel t m).signed = t * m := by
  unfold Law.success Law.signed channel
  constructor <;> dsimp <;> ring

theorem sign_bounds {b Y : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hY : Y = 1 ∨ Y = -1) :
    -1 ≤ b * Y ∧ b * Y ≤ 1 := by
  rcases hY with rfl | rfl <;> constructor <;> linarith

theorem channel_valid {t m : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : -1 ≤ m ∧ m ≤ 1) :
    (channel t m).Valid := by
  refine ⟨mul_nonneg ht (by linarith [hm.1]), mul_nonneg ht (by linarith [hm.2]),
    sub_nonneg.mpr ht', ?_⟩
  change (channel t m).success + (1 - t) = 1
  rw [(channel_masses t m).1]
  ring

/-- A miss restarts on a fresh independent address. A hit returns immediately. -/
def firstHit (single : Law) : ℕ → Law
  | 0 => ⟨0, 0, 1⟩
  | n + 1 =>
    let tail := firstHit single n
    ⟨single.plus + single.fail * tail.plus,
      single.minus + single.fail * tail.minus, single.fail * tail.fail⟩

theorem firstHit_channel (v m : ℝ) (q : ℕ) :
    firstHit (channel v m) q = channel (hit q v) m := by
  induction q with
  | zero => simp [firstHit, channel, hit]
  | succ n ih =>
    rw [firstHit, ih]
    ext <;> simp only [channel, hit, pow_succ] <;> ring

/-! ## Keeping hits, randomizing their signs and filling misses -/

/-- The multiplier equals +1 with probability (1 + bias) / 2.
A filled miss always gets an independent fair sign. -/
structure Coins where
  keep : ℝ
  bias : ℝ
  fill : ℝ

def Coins.Valid (c : Coins) : Prop :=
  (0 ≤ c.keep ∧ c.keep ≤ 1) ∧ (0 ≤ c.bias ∧ c.bias ≤ 1) ∧
    (0 ≤ c.fill ∧ c.fill ≤ 1)

theorem multiplier_valid {c : Coins} (h : c.Valid) :
    0 ≤ (1 + c.bias) / 2 ∧ (1 + c.bias) / 2 ≤ 1 ∧
    0 ≤ (1 - c.bias) / 2 ∧ (1 + c.bias) / 2 + (1 - c.bias) / 2 = 1 := by
  obtain ⟨h₁, h₂⟩ := h.2.1
  constructor
  · linarith
  refine ⟨by linarith, by linarith, by ring⟩

def Coins.apply (c : Coins) (L : Law) : Law :=
  let same := (1 + c.bias) / 2
  let flip := (1 - c.bias) / 2
  ⟨c.keep * (L.plus * same + L.minus * flip) + L.fail * c.fill / 2,
    c.keep * (L.minus * same + L.plus * flip) + L.fail * c.fill / 2,
    (L.plus + L.minus) * (1 - c.keep) + L.fail * (1 - c.fill)⟩

theorem apply_masses (c : Coins) (L : Law) :
    (c.apply L).success = c.keep * L.success + L.fail * c.fill ∧
    (c.apply L).signed = c.keep * c.bias * L.signed ∧
    (c.apply L).fail = L.success * (1 - c.keep) + L.fail * (1 - c.fill) := by
  unfold Law.success Law.signed Coins.apply
  dsimp
  exact ⟨by ring, by ring, rfl⟩

def simulate (p u t r : ℝ) : Coins :=
  if t ≤ p then ⟨t / p, r / u, 0⟩ else ⟨1, t * r / (p * u), (t - p) / (1 - p)⟩

/-- Every division in the selected branch has a positive denominator.
The two equalities separately control flag probability and signed mass. -/
theorem simulate_spec {p u t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hr : 0 < r) (hu : r ≤ u) (hs : t * r ≤ p * u) :
    let c := simulate p u t r
    c.Valid ∧ p * c.keep + (1 - p) * c.fill = t ∧ p * c.keep * c.bias * u = t * r := by
  have hu0 := hr.trans_le hu
  have hpu := (mul_pos ht hr).trans_le hs
  have hp0 := (mul_pos_iff_of_pos_right hu0).mp hpu
  unfold simulate
  split
  next h =>
    have hk := mul_div_cancel₀ t hp0.ne'
    refine ⟨⟨⟨(div_pos ht hp0).le, (div_le_one hp0).mpr h⟩,
      ⟨(div_pos hr hu0).le, (div_le_one hu0).mpr hu⟩, le_rfl, zero_le_one⟩, ?_, ?_⟩
    · dsimp
      rw [hk, mul_zero, add_zero]
    · dsimp
      rw [hk, mul_assoc, div_mul_cancel₀ _ hu0.ne']
  next h =>
    have hpt := lt_of_not_ge h
    have hf := sub_pos.mpr (hpt.trans_le ht')
    refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨(div_pos (mul_pos ht hr) hpu).le,
      (div_le_one hpu).mpr hs⟩, (div_pos (sub_pos.mpr hpt) hf).le,
      (div_le_one hf).mpr (by linarith)⟩, ?_, ?_⟩
    · dsimp
      rw [mul_div_cancel₀ _ hf.ne']
      ring
    · dsimp
      rw [mul_one, mul_right_comm, mul_div_cancel₀ _ hpu.ne']

/-- Exact equality of all three masses. The same coins work for both labels. -/
theorem simulate_channel {p u t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hr : 0 < r) (hu : r ≤ u) (hs : t * r ≤ p * u) (Y : ℝ) :
    (simulate p u t r).apply (channel p (u * Y)) = channel t (r * Y) := by
  let c := simulate p u t r
  let L := channel p (u * Y)
  obtain ⟨_, hk, hb⟩ := simulate_spec ht ht' hr hu hs
  obtain ⟨h₁, h₂, h₃⟩ := apply_masses c L
  obtain ⟨h₄, h₅⟩ := channel_masses p (u * Y)
  have h₆ : L.fail = 1 - p := rfl
  have h₇ := congrArg (fun z => z * Y) hb
  change p * c.keep + (1 - p) * c.fill = t at hk
  change p * c.keep * c.bias * u * Y = t * r * Y at h₇
  change L.success = p at h₄
  change L.signed = p * (u * Y) at h₅
  rw [h₄, h₆] at h₁ h₃
  rw [h₅] at h₂
  unfold Law.success at h₁
  unfold Law.signed at h₂
  change c.apply L = channel t (r * Y)
  ext <;> simp only [channel] <;> linarith only [hk, h₇, h₁, h₂, h₃]

/-! ## A fixed input, with no distribution on layouts -/

/-- A marked slot carries its actual sign. An unmarked slot has no visible sign. -/
abbrev Table (N : ℕ) := Fin N → Option Bool

def label (y : Bool) : ℝ := if y then 1 else -1

theorem label_sign (y : Bool) : label y = 1 ∨ label y = -1 := by
  cases y <;> simp [label]

def count {N : ℕ} (T : Table N) (x : Option Bool) : ℝ :=
  ((Finset.univ.filter (fun i => T i = x)).card : ℝ)

theorem count_partition {N : ℕ} (T : Table N) :
    count T (some true) + count T (some false) + count T none = (N : ℝ) := by
  let s (x : Option Bool) := Finset.univ.filter (fun i => T i = x)
  have hsep : Disjoint (s (some true)) (s (some false)) := by
    apply Finset.disjoint_filter.mpr
    intro i _ hi
    simp [hi]
  have hpart : s (some true) ∪ s (some false) =
      Finset.univ.filter (fun i => ¬ T i = none) := by
    ext i
    simp only [s, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases T i with
    | none => simp
    | some b => cases b <;> simp
  change (s (some true)).card + ((s (some false)).card : ℝ) + (s none).card = (N : ℝ)
  rw [← Nat.cast_add, ← Nat.cast_add, ← Finset.card_union_of_disjoint hsep,
    hpart, Nat.add_comm]
  dsimp only [s]
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg _ _ _),
    Finset.filter_union_filter_neg_eq, Finset.card_univ, Fintype.card_fin]

/-- The two promise counts for this level, without any permutation assumption. -/
def Legal {N : ℕ} (T : Table N) (u : ℝ) (y : Bool) : Prop :=
  count T (some true) + count T (some false) = (N : ℝ) * mark N u ∧
  count T (some y) = (N : ℝ) * mark N u * ((1 + u) / 2)

def uniform {N : ℕ} (T : Table N) : Law :=
  ⟨count T (some true) / N, count T (some false) / N, count T none / N⟩

theorem uniform_channel {N : ℕ} {T : Table N} {u : ℝ} {y : Bool}
    (hN : 0 < N) (h : Legal T u y) :
    uniform T = channel (mark N u) (u * label y) := by
  have hN' := (Nat.cast_pos (α := ℝ)).mpr hN
  have hsum := count_partition T
  obtain ⟨ht, hy⟩ := h
  cases y <;> ext <;> simp only [uniform, channel, label, Bool.false_eq_true,
    if_false, if_true, div_eq_iff hN'.ne'] <;> linarith only [ht, hy, hsum]

theorem replacement {N : ℕ} {T : Table N} {u : ℝ} {y : Bool}
    (hN : 0 < N) (h : Legal T u y) (q : ℕ) :
    firstHit (uniform T) q = channel (hit q (mark N u)) (u * label y) := by
  rw [uniform_channel hN h, firstHit_channel]

/-! ## The fixed block and the pathwise bit count -/

theorem slots_pos (w : ℕ) : 0 < slots w := by
  unfold slots
  positivity

/-- One input supplies parity bits and one table at each available level. -/
structure Block (w : ℕ) where
  bits : Fin w → Bool
  table : ∀ i : ℕ, 2 ^ (2 * i) ≤ slots w → Table (slots w)

/-- Odd parity denotes +1. -/
def Block.truth {w : ℕ} (B : Block w) : Bool :=
  decide ((Finset.univ.filter (fun i => B.bits i = true)).card % 2 = 1)

def Block.Promised {w : ℕ} (B : Block w) : Prop :=
  ∀ i hi, Legal (B.table i hi) (dyadic i) B.truth

def certain (y : Bool) : Law :=
  if y then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩

theorem certain_channel (y : Bool) : certain y = channel 1 (1 * label y) := by
  cases y <;> norm_num [certain, channel, label]

/-- The two branches use the same test as the bit accounting below. -/
def observe {w : ℕ} (B : Block w) (a r : ℝ) : Law :=
  let N := slots w
  let q := draws N a
  if q < w then
    firstHit (uniform (B.table (level N r) (level_spec (slots_pos w) r).1)) q
  else certain B.truth

/-- The private coin parameters are determined without seeing the block. -/
def coins (w : ℕ) (a r : ℝ) : Coins :=
  let N := slots w
  let q := draws N a
  if q < w then
    let u := reliability N r
    simulate (hit q (mark N u)) u (target a r) r
  else simulate 1 1 (target a r) r

def output {w : ℕ} (B : Block w) (a r : ℝ) : Law :=
  (coins w a r).apply (observe B a r)

/-- A trace lists mark flags in draw order. Charge one bit per flag and
one more bit for the sign of the first hit. The unused suffix is arbitrary. -/
def inspect : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n + 1, flags => if flags 0 then 2 else 1 + inspect n (fun i => flags (i + 1))

theorem inspect_bounds (q : ℕ) (flags : ℕ → Bool) :
    inspect q flags ≤ 2 * q ∧ inspect q flags ≤ q + 1 := by
  induction q generalizing flags with
  | zero => simp [inspect]
  | succ n ih =>
    rw [inspect]
    have := ih (fun i => flags (i + 1))
    split <;> omega

def probes (w : ℕ) (a : ℝ) (flags : ℕ → Bool) : ℕ :=
  let q := draws (slots w) a
  if q < w then inspect q flags else w

theorem probe_cap {w : ℕ} (hw : 0 < w) {a : ℝ} (ha : 0 ≤ a) (flags : ℕ → Bool) :
    let q := draws (slots w) a
    probes w a flags ≤ 2 * q ∧ 2 * q ≤ 2 * ⌈4096 * (w : ℝ) * a⌉₊ ∧
    probes w a flags ≤ q + 1 ∧ probes w a flags ≤ w := by
  have hd := draws_le hw ha
  have hi := inspect_bounds (draws (slots w) a) flags
  dsimp only [probes]
  split <;> omega

/-! ## Pointwise theorem -/

theorem use_channel {a r p u : ℝ} (h : Request a r)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : r ≤ u) (hu' : u ≤ 1)
    (hs : target a r * r ≤ p * u) (y : Bool) :
    (channel p (u * label y)).Valid ∧ (simulate p u (target a r) r).Valid ∧
    (simulate p u (target a r) r).apply (channel p (u * label y)) =
      channel (target a r) (r * label y) := by
  obtain ⟨ht, ht'⟩ := target_range h
  exact ⟨channel_valid hp hp' (sign_bounds (h.r_pos.le.trans hu) hu' (label_sign y)),
    (simulate_spec ht ht' h.r_pos hu hs).1, simulate_channel ht ht' h.r_pos hu hs _⟩

theorem block_spec {w : ℕ} {B : Block w} (hB : B.Promised) {a r : ℝ} (h : Request a r) :
    (observe B a r).Valid ∧ (coins w a r).Valid ∧
    output B a r = channel (target a r) (r * label B.truth) := by
  dsimp only [output, observe, coins]
  by_cases hq : draws (slots w) a < w
  · have hN := slots_pos w
    have hc : 4 * draws (slots w) a ≤ slots w := by
      have := (slots_bounds (show 0 < w by omega)).1
      omega
    have hs := table_signal h hN (Nat.le_ceil _) hc
    obtain ⟨hl, hh⟩ := reliability_range hN h.r_pos h.r_le
    obtain ⟨hv, hv'⟩ := mark_range (slots w) (reliability (slots w) r)
    obtain ⟨hp, hp'⟩ := hit_range (draws (slots w) a) hv hv'
    rw [if_pos hq, if_pos hq, replacement hN (hB _ _)]
    exact use_channel h hp hp' hl hh hs B.truth
  · rw [if_neg hq, if_neg hq, certain_channel]
    have hs := mul_le_mul (target_range h).2 h.r_le h.r_pos.le zero_le_one
    exact use_channel h zero_le_one le_rfl h.r_le le_rfl hs B.truth

/-- For any fixed promised block, every allowed request has the specified
three-outcome law and satisfies the bit cap on every path. -/
theorem using_table {w : ℕ} (hw : 0 < w) {B : Block w} (hB : B.Promised)
    {a r : ℝ} (h : Request a r) :
    (coins w a r).Valid ∧ (output B a r).Valid ∧
    output B a r = channel (target a r) (r * label B.truth) ∧
    (output B a r).success = target a r ∧
    (output B a r).signed = target a r * r * label B.truth ∧
    (∀ flags, probes w a flags ≤ 2 * ⌈4096 * (w : ℝ) * a⌉₊) := by
  obtain ⟨_, hc, he⟩ := block_spec hB h
  obtain ⟨ht, ht'⟩ := target_range h
  refine ⟨hc, ?_, he, ?_, ?_, ?_⟩
  · rw [he]
    exact channel_valid ht.le ht' (sign_bounds h.r_pos.le h.r_le (label_sign B.truth))
  · rw [he, (channel_masses _ _).1]
  · rw [he, (channel_masses _ _).2, mul_assoc]
  · intro flags
    have hb := probe_cap hw h.a_pos.le flags
    exact hb.1.trans hb.2.1

/-! ## Why a finite table search alone cannot serve the perfect request -/

/-- Keeping and attenuating can only decrease nonnegative signed mass.
The filled misses contribute zero. -/
theorem signed_ceiling {c : Coins} (hc : c.Valid) {L : Law} (h : 0 ≤ L.signed) :
    (c.apply L).signed ≤ L.signed := by
  rw [(apply_masses c L).2.1]
  have hkb : c.keep * c.bias ≤ 1 :=
    (mul_le_of_le_one_right hc.1.1 hc.2.1.2).trans hc.1.2
  exact mul_le_of_le_one_left h hkb

/-- At a = r = 1 and Y = +1, the selected level is perfect on a hit
but a finite number of independent draws always has a positive miss chance.
This obstruction concerns only the keep/flip/fill rule. -/
theorem perfect_obstruction {w : ℕ} (hw : 0 < w) (q : ℕ)
    {c : Coins} (hc : c.Valid) :
    let u := reliability (slots w) 1
    (c.apply (firstHit (channel (mark (slots w) u) u) q)).signed < target 1 1 * 1 := by
  obtain ⟨hl, hh⟩ := reliability_range (slots_pos w) zero_lt_one le_rfl
  have hlarge : 4 < (slots w : ℝ) := by
    have := (slots_bounds hw).1
    exact_mod_cast (show 4 < slots w by omega)
  have hv : mark (slots w) 1 < 1 := by
    apply lt_of_le_of_lt (min_le_right _ _)
    rw [one_pow, mul_one]
    exact (div_lt_one (by linarith)).mpr hlarge
  let p := hit q (mark (slots w) 1)
  have hp : p < 1 := sub_lt_self _ (pow_pos (sub_pos.mpr hv) q)
  have hp0 : 0 ≤ p := (hit_range q (mark_range _ _).1 hv.le).1
  dsimp only
  rw [le_antisymm hh hl, firstHit_channel]
  have hmass : (channel p 1).signed = p := by rw [(channel_masses _ _).2, mul_one]
  apply lt_of_le_of_lt (signed_ceiling hc (L := channel p 1) (hmass.symm ▸ hp0))
  rw [hmass]
  simpa [target] using hp

/-! ## Realizability of the promise at every available level -/

theorem dyadic_cancel (i : ℕ) : ((2 ^ i : ℕ) : ℝ) * dyadic i = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, dyadic, mul_one_div_cancel (by positivity)]

theorem marked_count {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (N : ℝ) * mark N (dyadic i) = ((min N (4 * (2 ^ i) ^ 2) : ℕ) : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hu := dyadic_pos i
  rw [mark, mul_min_of_nonneg _ _ hN'.le, mul_one, Nat.cast_min,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  congr 1
  rw [← mul_div_assoc, div_eq_iff (by positivity)]
  calc
    _ = (N : ℝ) * 4 * (((2 ^ i : ℕ) : ℝ) * dyadic i) ^ 2 := by
      rw [dyadic_cancel, one_pow, mul_one]
    _ = _ := by ring

theorem legal_counts {w i : ℕ} (hi : 2 ^ (2 * i) ≤ slots w) :
    ∃ M A : ℕ, A ≤ M ∧ M ≤ slots w ∧
      (M : ℝ) = (slots w : ℝ) * mark (slots w) (dyadic i) ∧
      (A : ℝ) = (M : ℝ) * ((1 + dyadic i) / 2) := by
  let d := 2 ^ i
  let M := min (slots w) (4 * d ^ 2)
  have hn : slots w = 2 ^ (10 + Nat.clog 2 w) := by rw [pow_add]; rfl
  have hi' := Nat.le_log_of_pow_le (by decide : 1 < 2) hi
  rw [hn, Nat.log_pow (by decide : 1 < 2)] at hi'
  have hdiv : 2 * d ∣ slots w := by
    rw [hn, mul_comm, ← pow_succ]
    exact pow_dvd_pow _ (by omega)
  have hm : 2 * d ∣ M := by
    dsimp only [M]
    rcases min_choice (slots w) (4 * d ^ 2) with h | h <;> rw [h]
    · exact hdiv
    · exact ⟨2 * d, by ring⟩
  obtain ⟨k, hk⟩ := hm
  refine ⟨M, (d + 1) * k, ?_, min_le_left _ _, (marked_count (slots_pos w) i).symm, ?_⟩
  · have hd : 0 < d := by
      change 0 < (2 : ℕ) ^ i
      positivity
    rw [hk]
    exact Nat.mul_le_mul_right k (by omega)
  · rw [hk, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    have hd : (d : ℝ) * dyadic i = 1 := dyadic_cancel i
    linarith only [congrArg (fun z : ℝ => z * (k : ℝ)) hd]

theorem initial_count {N m : ℕ} (h : m ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < m)).card = m := by
  let f : Fin m ↪ Fin N :=
    ⟨fun j => ⟨j.val, j.isLt.trans_le h⟩,
      fun _ _ he => Fin.ext (congrArg (@Fin.val N) he)⟩
  have he : Finset.univ.filter (fun j : Fin N => j.val < m) = Finset.univ.map f := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact k.isLt
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Place agreeing marks first, then disagreeing marks, then blanks. -/
def arranged (N M A : ℕ) (y : Bool) : Table N := fun j =>
  if j.val < M then some (if j.val < A then y else !y) else none

theorem arranged_counts {N M A : ℕ} (ha : A ≤ M) (hm : M ≤ N) (y : Bool) :
    count (arranged N M A y) (some y) = (A : ℝ) ∧
    count (arranged N M A y) none + (M : ℝ) = (N : ℝ) := by
  have hy (j : Fin N) : arranged N M A y j = some y ↔ j.val < A := by
    by_cases hj : j.val < A
    · simp [arranged, hj, hj.trans_le ha]
    · by_cases hj' : j.val < M <;> cases y <;> simp [arranged, hj, hj']
  have hf (j : Fin N) : arranged N M A y j = none ↔ ¬ j.val < M := by
    by_cases hj : j.val < M <;> simp [arranged, hj]
  unfold count
  constructor
  · simp_rw [hy]
    rw [initial_count (ha.trans hm)]
  · simp_rw [hf]
    have hp : (Finset.univ.filter (fun j : Fin N => ¬ j.val < M)).card + M = N := by
      conv_lhs => rhs; rw [← initial_count hm]
      rw [Nat.add_comm, ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter_neg _ _ _), Finset.filter_union_filter_neg_eq,
        Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hp

theorem legal_exists {w i : ℕ} (hi : 2 ^ (2 * i) ≤ slots w) (y : Bool) :
    ∃ T : Table (slots w), Legal T (dyadic i) y := by
  obtain ⟨M, A, ha, hm, he, he'⟩ := legal_counts hi
  obtain ⟨hy, hf⟩ := arranged_counts ha hm y
  refine ⟨arranged (slots w) M A y, ?_, ?_⟩
  · linarith only [count_partition (arranged (slots w) M A y), hf, he]
  · rw [hy, he', he]

/-- Every parity string extends to a block supporting all the requests. -/
theorem promised_exists {w : ℕ} (bits : Fin w → Bool) :
    ∃ B : Block w, B.bits = bits ∧ B.Promised := by
  let y := decide ((Finset.univ.filter (fun i => bits i = true)).card % 2 = 1)
  exact ⟨⟨bits, fun _ hi => (legal_exists hi y).choose⟩, rfl,
    fun _ hi => (legal_exists hi y).choose_spec⟩

#print axioms WkSlot.replacement
#print axioms WkSlot.hit_lower
#print axioms WkSlot.table_signal
#print axioms WkSlot.multiplier_valid
#print axioms WkSlot.simulate_channel
#print axioms WkSlot.probe_cap
#print axioms WkSlot.perfect_obstruction
#print axioms WkSlot.promised_exists
#print axioms WkSlot.using_table

end WkSlot
