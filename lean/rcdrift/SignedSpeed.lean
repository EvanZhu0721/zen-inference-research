import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

open scoped BigOperators

/-!
# Signed speed for stopped adaptive queries

One input is fixed throughout. A leaf is a complete real execution. A paid
visit is a leaf paired with one index in its list of requests. We sum over
visits in two ways, by leaf and by the information available just before a
reply. No bound on the number of distinct stopping times is imposed.
-/

noncomputable section
namespace SignedSpeed

/-- A discrete law on terminal branches. The support may be countably infinite. -/
structure Law (Ω : Type*) where
  mass : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ mass ω
  total : HasSum mass 1

/-- Private choices since the preceding request can be recorded in `info`. -/
structure Request (I H : Type*) where
  info : H
  site : I
  reply : Bool

/-- All prior requests and the current pre-reply data. -/
structure History (I H : Type*) where
  past : List (Request I H)
  info : H
  site : I

def sign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sign_abs (b : Bool) : |sign b| = 1 := by
  cases b <;> simp [sign]

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

variable {Ω I H : Type*} (P : Law Ω) (r : Ω → List (Request I H))

def E (X : Ω → ℝ) : ℝ := ∑' ω, P.mass ω * X ω

def duration (ω : Ω) : ℝ := (r ω).length

/-- Finiteness is a summability hypothesis, never a comparison with a real tsum. -/
def FiniteMean : Prop := Summable fun ω => P.mass ω * duration r ω

theorem finiteMean_of_bounded (n : ℕ) (bound : ∀ ω, (r ω).length ≤ n) :
    FiniteMean P r := by
  apply Summable.of_nonneg_of_le _ _ (P.total.summable.mul_right (n : ℝ))
  · exact fun ω => mul_nonneg (P.nonneg ω) (Nat.cast_nonneg _)
  · exact fun ω => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bound ω)) (P.nonneg ω)

theorem finiteMean_of_finite [Finite Ω] : FiniteMean P r := Summable.of_finite

abbrev Visit := (ω : Ω) × Fin (r ω).length

def step (v : Visit r) : Request I H := (r v.1).get v.2

def before (v : Visit r) : History I H :=
  ⟨(r v.1).take v.2.val, (step r v).info, (step r v).site⟩

/-- A prefix selects at most one paid index of any given leaf. -/
theorem before_length (v : Visit r) : (before r v).past.length = v.2.val :=
  (List.length_take _ _).trans (min_eq_left v.2.isLt.le)

theorem before_injective (ω : Ω) :
    Function.Injective (fun t : Fin (r ω).length => before r ⟨ω, t⟩) := by
  intro t u eq
  apply Fin.ext
  exact (before_length r ⟨ω, t⟩).symm.trans
    ((congrArg (fun h : History I H => h.past.length) eq).trans (before_length r ⟨ω, u⟩))

def weight (v : Visit r) : ℝ := P.mass v.1

def positive (v : Visit r) : ℝ := if (step r v).reply then weight P r v else 0

def prob (A : Set Ω) : ℝ := ∑' ω : ↥A, P.mass ω.val

def reaches (h : History I H) : Set Ω :=
  {ω | ∃ t, before r ⟨ω, t⟩ = h}

def plusAt (h : History I H) : Set Ω :=
  {ω | ∃ t, before r ⟨ω, t⟩ = h ∧ (step r ⟨ω, t⟩).reply = true}

/-- Conditional probability on ordinary events of the leaf space.
Multiplication by the prefix probability also handles unreachable histories. -/
def Fresh (μ : I → ℝ) : Prop :=
  ∀ h, prob P (plusAt r h) = ((1 + μ h.site) / 2) * prob P (reaches r h)

/-- Forgetting the time index preserves probability inside one prefix.
This uses uniqueness of the index and needs no finite-mean assumption. -/
theorem prefix_mass (h : History I H) (A : Set (Visit r)) (ha : A ⊆ before r ⁻¹' {h}) :
    (∑' v : ↥A, weight P r v.val) = prob P {ω | ∃ t, (⟨ω, t⟩ : Visit r) ∈ A} := by
  let project : ↥A → ↥{ω | ∃ t, (⟨ω, t⟩ : Visit r) ∈ A} :=
    fun v => ⟨v.val.1, v.val.2, v.property⟩
  have bij : Function.Bijective project := by
    constructor
    · rintro ⟨⟨ω, t⟩, ht⟩ ⟨⟨ω', u⟩, hu⟩ eq
      have same : ω = ω' := congrArg Subtype.val eq
      subst ω'
      have et : before r ⟨ω, t⟩ = h := ha ht
      have eu : before r ⟨ω, u⟩ = h := ha hu
      have e := before_injective r ω (et.trans eu.symm)
      subst u
      rfl
    · rintro ⟨ω, t, ht⟩
      exact ⟨⟨⟨ω, t⟩, ht⟩, rfl⟩
  exact (Equiv.ofBijective project bij).tsum_eq (fun ω => P.mass ω.val)

theorem fresh_iff_visits (μ : I → ℝ) :
    Fresh P r μ ↔ ∀ h : History I H,
      (∑' v : ↥(before r ⁻¹' {h}), positive P r v.val) =
        ((1 + μ h.site) / 2) * ∑' v : ↥(before r ⁻¹' {h}), weight P r v.val := by
  classical
  apply forall_congr'
  intro h
  have reach : (∑' v : ↥(before r ⁻¹' {h}), weight P r v.val) = prob P (reaches r h) :=
    prefix_mass P r h _ (Set.Subset.rfl)
  have plus : (∑' v : ↥(before r ⁻¹' {h}), positive P r v.val) = prob P (plusAt r h) := by
    let A := {v : Visit r | before r v = h ∧ (step r v).reply = true}
    change _ = prob P {ω | ∃ t, (⟨ω, t⟩ : Visit r) ∈ A}
    rw [← prefix_mass P r h A (fun _ hv => hv.1), tsum_subtype, tsum_subtype]
    apply tsum_congr
    intro v
    by_cases eq : before r v = h <;> simp [Set.indicator_apply, A, positive, eq]
  rw [plus, reach]

/-- Tonelli for nonnegative visit masses, with the inner sum evaluated exactly. -/
theorem visits_summable_iff : Summable (weight P r) ↔ FiniteMean P r := by
  rw [summable_sigma_of_nonneg (f := weight P r) (fun v => P.nonneg v.1)]
  have row (ω : Ω) :
      (∑' t : Fin (r ω).length, weight P r ⟨ω, t⟩) = P.mass ω * duration r ω := by
    rw [tsum_fintype]
    simp [weight, duration, nsmul_eq_mul, mul_comm]
  simp only [row, FiniteMean]
  exact and_iff_right (fun _ => Summable.of_finite)

theorem positive_summable (hm : FiniteMean P r) : Summable (positive P r) := by
  apply Summable.of_nonneg_of_le _ _ ((visits_summable_iff P r).mpr hm)
  · intro v
    unfold positive
    split
    · exact P.nonneg v.1
    · exact le_rfl
  · intro v
    unfold positive
    split
    · exact le_rfl
    · exact P.nonneg v.1

/-- Sum of actual increments, with no operation for restarting a stage. -/
def terminal (f : Request I H → ℝ) (ω : Ω) : ℝ :=
  ∑ t : Fin (r ω).length, f (step r ⟨ω, t⟩)

def weighted (f : Request I H → ℝ) (v : Visit r) : ℝ :=
  weight P r v * f (step r v)

/-- Regroup a summable visit observable by leaf. -/
theorem terminal_hasSum (f : Request I H → ℝ) (hs : Summable (weighted P r f)) :
    HasSum (fun ω => P.mass ω * terminal r f ω) (∑' v, weighted P r f v) := by
  apply hs.hasSum.sigma
  intro ω
  unfold terminal
  rw [Finset.mul_sum]
  exact hasSum_fintype _

variable [DecidableEq I]

def charge (i : I) (x : Request I H) : ℝ := if x.site = i then 1 else 0

def delta (i : I) (x : Request I H) : ℝ := if x.site = i then sign x.reply else 0

def calls (i : I) : Ω → ℝ := terminal r (charge i)

def S (i : I) : Ω → ℝ := terminal r (delta i)

theorem charge_summable (hm : FiniteMean P r) (i : I) :
    Summable (weighted P r (charge i)) := by
  apply Summable.of_nonneg_of_le _ _ ((visits_summable_iff P r).mpr hm)
  · intro v
    have hw : 0 ≤ weight P r v := P.nonneg v.1
    unfold weighted charge
    split <;> simp [hw]
  · intro v
    have hw : 0 ≤ weight P r v := P.nonneg v.1
    unfold weighted charge
    split <;> simp [hw]

/-- The absolute signed increment costs exactly one on visits to this site. -/
theorem delta_abs (i : I) (v : Visit r) :
    |weighted P r (delta i) v| = weighted P r (charge i) v := by
  have hw : 0 ≤ weight P r v := P.nonneg v.1
  unfold weighted delta charge
  rw [abs_mul, abs_of_nonneg hw]
  split <;> simp

theorem delta_abs_summable (hm : FiniteMean P r) (i : I) :
    Summable (fun v => |weighted P r (delta i) v|) := by
  simp only [delta_abs]
  exact charge_summable P r hm i

theorem calls_summable (hm : FiniteMean P r) (i : I) :
    Summable fun ω => P.mass ω * calls r i ω :=
  (terminal_hasSum P r _ (charge_summable P r hm i)).summable

theorem signed_summable (hm : FiniteMean P r) (i : I) :
    Summable fun ω => P.mass ω * S r i ω :=
  (terminal_hasSum P r _ (delta_abs_summable P r hm i).of_abs).summable

variable {μ : I → ℝ}

/-- Convert a conditional probability into signed drift in a single history. -/
theorem history_drift (hm : FiniteMean P r) (hf : Fresh P r μ) (i : I) (h : History I H) :
    (∑' v : ↥(before r ⁻¹' {h}), weighted P r (delta i) v.val) =
      μ i * ∑' v : ↥(before r ⁻¹' {h}), weighted P r (charge i) v.val := by
  have site (v : ↥(before r ⁻¹' {h})) : (step r v.val).site = h.site :=
    congrArg History.site (show before r v.val = h from v.property)
  by_cases eq : h.site = i
  · subst i
    have hp : Summable (fun v : ↥(before r ⁻¹' {h}) => positive P r v.val) :=
      (positive_summable P r hm).subtype _
    have hw : Summable (fun v : ↥(before r ⁻¹' {h}) => weight P r v.val) :=
      ((visits_summable_iff P r).mpr hm).subtype _
    have decomp (v : ↥(before r ⁻¹' {h})) :
        weighted P r (delta h.site) v.val = 2 * positive P r v.val - weight P r v.val := by
      cases e : (step r v.val).reply <;> simp [weighted, delta, site, positive, sign, e]
      ring
    simp only [decomp]
    simp only [weighted, charge, site, if_true, mul_one]
    rw [tsum_sub (hp.mul_left 2) hw, tsum_mul_left, (fresh_iff_visits P r μ).mp hf h]
    ring
  · simp [weighted, delta, charge, site, eq]

/-- Wald's identity at an arbitrary site, without finiteness of the site set.
The count on the right includes *every* request to this site. -/
theorem site_drift (hm : FiniteMean P r) (hf : Fresh P r μ) (i : I) :
    E P (S r i) = μ i * E P (calls r i) := by
  have hd := (delta_abs_summable P r hm i).of_abs
  have hc := charge_summable P r hm i
  unfold E S calls
  rw [(terminal_hasSum P r _ hd).tsum_eq, (terminal_hasSum P r _ hc).tsum_eq]
  rw [← (hd.hasSum.tsum_fiberwise (before r)).tsum_eq,
      ← (hc.hasSum.tsum_fiberwise (before r)).tsum_eq, ← tsum_mul_left]
  exact tsum_congr (history_drift P r hm hf i)

theorem site_drift_bounded (n : ℕ) (bound : ∀ ω, (r ω).length ≤ n)
    (hf : Fresh P r μ) (i : I) : E P (S r i) = μ i * E P (calls r i) :=
  site_drift P r (finiteMean_of_bounded P r n bound) hf i

section FiniteSites
variable [Fintype I]

/-- Pathwise counting, prior to using any probabilistic assumption. -/
theorem partition_calls (ω : Ω) : ∑ i, calls r i ω = duration r ω := by
  unfold calls terminal charge
  rw [Finset.sum_comm]
  simp [duration]

/-- A finite sum may cross the expectation when each term is summable. -/
theorem E_sum (X : I → Ω → ℝ)
    (hs : ∀ i, Summable (fun ω => P.mass ω * X i ω)) :
    E P (fun ω => ∑ i, X i ω) = ∑ i, E P (X i) := by
  unfold E
  simp only [Finset.mul_sum]
  exact tsum_sum (f := fun i ω => P.mass ω * X i ω) (fun i _ => hs i)

variable (a : I → Bool) (rate : I → ℝ)

def signedCost (ω : Ω) : ℝ := ∑ i, sign (a i) * S r i ω / rate i

theorem scaled_summable (hm : FiniteMean P r) (i : I) :
    Summable fun ω => P.mass ω * (sign (a i) * S r i ω / rate i) := by
  apply (((signed_summable P r hm i).mul_left (sign (a i))).div_const (rate i)).congr
  intro ω
  ring

/-- The first equality of (8), obtained by cancelling the nonzero site drifts. -/
theorem signed_speed (hm : FiniteMean P r)
    (hf : Fresh P r (fun i => rate i * sign (a i))) (hr : ∀ i, 0 < rate i) :
    E P (duration r) = E P (signedCost r a rate) := by
  have per (i : I) :
      E P (fun ω => sign (a i) * S r i ω / rate i) = E P (calls r i) := by
    calc
      _ = sign (a i) * E P (S r i) / rate i := by
        unfold E
        rw [← tsum_mul_left, ← tsum_div_const]
        apply tsum_congr
        intro ω
        ring
      _ = E P (calls r i) := by
        rw [site_drift P r hm hf i]
        calc
          _ = E P (calls r i) * (sign (a i) * sign (a i)) * rate i / rate i := by ring
          _ = _ := by rw [sign_sq, mul_one, mul_div_cancel_right₀ _ (hr i).ne']
  unfold signedCost
  rw [E_sum P (fun i ω => sign (a i) * S r i ω / rate i) (scaled_summable P r a rate hm)]
  simp only [per]
  rw [← E_sum P (calls r) (calls_summable P r hm)]
  exact congrArg (E P) (funext (partition_calls r)).symm

end FiniteSites

section Columns
variable {C : Type*} (out : Ω → C) (M : C → ℝ)

/-- The claimed column masses are the pushforward of the real execution law. -/
def ColumnLaw : Prop :=
  ∀ c, (∑' ω : ↥(out ⁻¹' {c}), P.mass ω.val) = M c

theorem column_hasSum [Fintype C] (ho : ColumnLaw P out M) (T : C → ℝ) :
    HasSum (fun ω => P.mass ω * T (out ω)) (∑ c, M c * T c) := by
  classical
  have each (c : C) :
      HasSum (fun ω => (out ⁻¹' {c}).indicator P.mass ω * T c) (M c * T c) := by
    apply HasSum.mul_right
    apply hasSum_subtype_iff_indicator.mp
    rw [← ho c]
    exact (P.total.summable.subtype _).hasSum
  have all := hasSum_sum (s := Finset.univ)
    (f := fun c ω => (out ⁻¹' {c}).indicator P.mass ω * T c) (fun c _ => each c)
  simpa [Set.indicator_apply, ite_mul] using all

variable [Fintype I] (a : I → Bool) (rate : I → ℝ) (k : C → I → ℕ) (h : Ω → I → ℕ)

/-- The representation cost of one column. -/
def goalCost (c : C) : ℝ := ∑ i, (k c i : ℝ) / rate i

def B [Fintype C] : ℝ := ∑ c, M c * goalCost rate k c

/-- Here h ω i is the threshold at the start of the winning reservation. -/
def excess (ω : Ω) : ℝ :=
  ∑ i, max ((h ω i : ℝ) - (k (out ω) i : ℝ)) 0 / rate i

def absCost (ω : Ω) : ℝ := ∑ i, |S r i ω| / rate i

/-- Count after the first n paid requests across all sites. -/
def prefixCount (ω : Ω) (n : ℕ) (i : I) : ℝ :=
  ∑ t : Fin (r ω).length, if t.val < n then delta i (step r ⟨ω, t⟩) else 0

def noLater (ω : Ω) (n : ℕ) (i : I) : Prop :=
  ∀ t : Fin (r ω).length, n ≤ t.val → (step r ⟨ω, t⟩).site ≠ i

theorem count_stays (ω : Ω) (n : ℕ) (i : I) (stop : noLater r ω n i) :
    S r i ω = prefixCount r ω n i := by
  unfold S terminal prefixCount
  apply Finset.sum_congr rfl
  intro t _
  by_cases early : t.val < n
  · rw [if_pos early]
  · rw [if_neg early]
    exact if_neg (stop t (not_lt.mp early))

/-- Witnesses on the *real* trace of the winning reservation. Every site
begins at its threshold magnitude. Finished sites are left alone. Each
unfinished site reaches its goal magnitude and is then left alone. -/
def Freezing : Prop :=
  ∀ ω, 0 < P.mass ω → ∃ start : ℕ, start ≤ (r ω).length ∧ ∀ i,
    |prefixCount r ω start i| = (h ω i : ℝ) ∧
    (k (out ω) i ≤ h ω i → noLater r ω start i) ∧
    (h ω i < k (out ω) i → ∃ finish : ℕ, start < finish ∧ finish ≤ (r ω).length ∧
      |prefixCount r ω finish i| = (k (out ω) i : ℝ) ∧ noLater r ω finish i)

def TerminalMagnitudes : Prop :=
  ∀ ω, 0 < P.mass ω → ∀ i, |S r i ω| = max (h ω i : ℝ) (k (out ω) i : ℝ)

theorem terminal_magnitudes (fr : Freezing P r out k h) : TerminalMagnitudes P r out k h := by
  intro ω hw i
  obtain ⟨start, _, atStart⟩ := fr ω hw
  obtain ⟨height, done, active⟩ := atStart i
  rcases le_or_gt (k (out ω) i) (h ω i) with reached | more
  · rw [count_stays r ω start i (done reached), height, max_eq_left (Nat.cast_le.mpr reached)]
  · obtain ⟨finish, _, _, goal, stop⟩ := active more
    rw [count_stays r ω finish i stop, goal, max_eq_right (Nat.cast_le.mpr more.le)]

theorem signedCost_summable (hm : FiniteMean P r) :
    Summable (fun ω => P.mass ω * signedCost r a rate ω) := by
  simp only [signedCost, Finset.mul_sum]
  exact summable_sum (f := fun i ω => P.mass ω * (sign (a i) * S r i ω / rate i))
    (fun i _ => scaled_summable P r a rate hm i)

theorem absCost_summable (hm : FiniteMean P r) :
    Summable (fun ω => P.mass ω * absCost r rate ω) := by
  simp only [absCost, Finset.mul_sum]
  apply summable_sum (f := fun i ω => P.mass ω * (|S r i ω| / rate i))
  intro i _
  apply ((signed_summable P r hm i).abs.div_const (rate i)).congr
  intro ω
  rw [abs_mul, abs_of_nonneg (P.nonneg ω), mul_div_assoc]

theorem signed_le_abs (hr : ∀ i, 0 < rate i) (ω : Ω) :
    signedCost r a rate ω ≤ absCost r rate ω := by
  apply Finset.sum_le_sum
  intro i _
  apply div_le_div_of_nonneg_right _ (hr i).le
  simpa only [abs_mul, sign_abs, one_mul] using le_abs_self (sign (a i) * S r i ω)

theorem frozen_split (fr : TerminalMagnitudes P r out k h) (ω : Ω) (hw : 0 < P.mass ω) :
    absCost r rate ω = goalCost rate k (out ω) + excess out rate k h ω := by
  unfold absCost goalCost excess
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fr ω hw i, ← add_div]
  have splitMax (x y : ℝ) : max x y = y + max (x - y) 0 := by
    have eq : max (x - y) 0 = max x y - y := by
      simpa only [sub_self] using max_sub_sub_right x y y
    rw [eq, add_sub_cancel]
  rw [splitMax]

/-- Absolute convergence of the excess follows from finite mean and freezing.
There is no separate boundedness or integrability premise on h. -/
theorem excess_hasSum [Fintype C] (hm : FiniteMean P r)
    (ho : ColumnLaw P out M) (fr : TerminalMagnitudes P r out k h) :
    HasSum (fun ω => P.mass ω * excess out rate k h ω)
      (E P (absCost r rate) - B M rate k) := by
  have hs := (absCost_summable P r rate hm).hasSum.sub
    (column_hasSum P out M ho (goalCost rate k))
  have eq : (fun ω => P.mass ω * absCost r rate ω - P.mass ω * goalCost rate k (out ω)) =
      (fun ω => P.mass ω * excess out rate k h ω) := by
    funext ω
    rcases (P.nonneg ω).eq_or_lt with z | hw
    · simp [← z]
    · rw [frozen_split P r out rate k h fr ω hw, mul_add, add_sub_cancel_left]
  rw [eq] at hs
  exact hs

/-- The upper bound in (8) is the *exact* expected absolute terminal cost. -/
theorem absCost_eq [Fintype C] (hm : FiniteMean P r)
    (ho : ColumnLaw P out M) (fr : TerminalMagnitudes P r out k h) :
    E P (absCost r rate) = B M rate k + E P (excess out rate k h) := by
  have eq : E P (excess out rate k h) = E P (absCost r rate) - B M rate k :=
    (excess_hasSum P r out M rate k h hm ho fr).tsum_eq
  rw [eq, add_sub_cancel]

/-- Equation (8). The two algorithm-specific hypotheses are the output law
and the terminal magnitudes. Neither premise assigns a cost to any stage. -/
theorem equation_8_of_terminal [Fintype C] (hm : FiniteMean P r)
    (hf : Fresh P r (fun i => rate i * sign (a i))) (hr : ∀ i, 0 < rate i)
    (ho : ColumnLaw P out M) (fr : TerminalMagnitudes P r out k h) :
    E P (duration r) = E P (signedCost r a rate) ∧
    E P (signedCost r a rate) ≤ B M rate k + E P (excess out rate k h) := by
  refine ⟨signed_speed P r a rate hm hf hr, ?_⟩
  rw [← absCost_eq P r out M rate k h hm ho fr]
  exact tsum_le_tsum
    (fun ω => mul_le_mul_of_nonneg_left (signed_le_abs r a rate hr ω) (P.nonneg ω))
    (signedCost_summable P r a rate hm) (absCost_summable P r rate hm)

/-- Equation (8) with the terminal magnitudes derived from the freeze rule. -/
theorem equation_8 [Fintype C] (hm : FiniteMean P r)
    (hf : Fresh P r (fun i => rate i * sign (a i))) (hr : ∀ i, 0 < rate i)
    (ho : ColumnLaw P out M) (fr : Freezing P r out k h) :
    E P (duration r) = E P (signedCost r a rate) ∧
    E P (signedCost r a rate) ≤ B M rate k + E P (excess out rate k h) :=
  equation_8_of_terminal P r out M a rate k h hm hf hr ho
    (terminal_magnitudes P r out k h fr)

end Columns

/-! ## A failed request cannot simply be erased

Stop on a positive first reply. After a negative first reply, try once
more and stop. Each fresh reply is positive with probability 3/4.
-/
namespace Reset

def ask (b : Bool) : Request Unit Unit := ⟨(), (), b⟩

def path : Option Bool → List (Request Unit Unit)
  | none => [ask true]
  | some b => [ask false, ask b]

def mass : Option Bool → ℝ
  | none => 3 / 4
  | some true => 3 / 16
  | some false => 1 / 16

def law : Law (Option Bool) where
  mass := mass
  nonneg := by
    rintro (_ | (_ | _)) <;> norm_num [mass]
  total := by
    have one : ∑ ω, mass ω = 1 := by
      norm_num [Fintype.sum_option, Fintype.sum_bool, mass]
    rw [← one]
    exact hasSum_fintype _

theorem fresh : Fresh law path (fun _ => 1 / 2) := by
  classical
  intro h
  have first (p : Fin (path none).length → Prop) :
      (∃ t, p t) ↔ p ⟨0, by simp [path]⟩ := @Fin.exists_fin_one p
  have retry (b : Bool) (p : Fin (path (some b)).length → Prop) :
      (∃ t, p t) ↔ p ⟨0, by simp [path]⟩ ∨ p ⟨1, by simp [path]⟩ :=
    @Fin.exists_fin_two p
  unfold prob
  rw [tsum_subtype, tsum_subtype, tsum_fintype, tsum_fintype]
  simp only [Fintype.sum_option, Fintype.sum_bool, Set.indicator_apply,
    plusAt, reaches, Set.mem_setOf_eq, first, retry]
  by_cases start : (⟨[], (), ()⟩ : History Unit Unit) = h
  · subst h
    norm_num [before, step, path, law, mass, ask]
  · by_cases again : (⟨[ask false], (), ()⟩ : History Unit Unit) = h
    · subst h
      norm_num [before, step, path, law, mass, ask]
    · unfold ask at again
      simp [before, step, path, law, mass, start, again, ask]

/-- Only the last reply is retained. This drops the first minus on retries. -/
def lastOnly (ω : Option Bool) : ℝ := sign (ω.getD true)

theorem reset_counterexample :
    Fresh law path (fun _ => 1 / 2) ∧ FiniteMean law path ∧
    E law (duration path) = 5 / 4 ∧
    E law (S path ()) / (1 / 2) = 5 / 4 ∧
    E law lastOnly / (1 / 2) = 7 / 4 ∧
    E law (duration path) ≠ E law lastOnly / (1 / 2) := by
  refine ⟨fresh, finiteMean_of_finite law path, ?_⟩
  have first : S path () none = 1 := by
    change (∑ t : Fin 1, delta () (step path ⟨none, t⟩)) = _
    rw [Fintype.sum_unique]
    rfl
  have retry (b : Bool) : S path () (some b) = -1 + sign b := by
    change (∑ t : Fin 2, delta () (step path ⟨some b, t⟩)) = _
    rw [Fin.sum_univ_two]
    rfl
  norm_num [E, tsum_fintype, Fintype.sum_option, Fintype.sum_bool, law, mass,
    duration, path, first, retry, lastOnly, sign]

end Reset

end SignedSpeed

#print axioms SignedSpeed.fresh_iff_visits
#print axioms SignedSpeed.visits_summable_iff
#print axioms SignedSpeed.site_drift
#print axioms SignedSpeed.site_drift_bounded
#print axioms SignedSpeed.signed_speed
#print axioms SignedSpeed.terminal_magnitudes
#print axioms SignedSpeed.excess_hasSum
#print axioms SignedSpeed.absCost_eq
#print axioms SignedSpeed.equation_8_of_terminal
#print axioms SignedSpeed.equation_8
#print axioms SignedSpeed.Reset.reset_counterexample
