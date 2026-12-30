import Mathlib.Analysis.Asymptotics.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A budgeted two-bit witness

The price of an executed tree is the sum of the queries on its actual path.
The input law is used only in pricing. The answer must be right on every row.
See witness.md §3 and the scope of the comparison in report.md.
-/

namespace TwoMatch

inductive Probe where
  | x | z | a | b
  deriving DecidableEq

abbrev Row := Probe → Bool
abbrev Fees := Probe → ℝ

def row (x z a b : Bool) : Row
  | .x => x
  | .z => z
  | .a => a
  | .b => b

def fees (c h N w : ℝ) : Fees
  | .x => c
  | .z => h
  | .a => N
  | .b => w

def target (x a b : Bool) : Bool := a && !(x && b)

inductive Tree where
  | stop (value : Bool)
  | ask (query : Probe) (low high : Tree)

open Tree

def answer (u : Row) : Tree → Bool
  | .stop v => v
  | .ask q l r => if u q then answer u r else answer u l

def bill (f : Fees) (u : Row) : Tree → ℝ
  | .stop _ => 0
  | .ask q l r => f q + if u q then bill f u r else bill f u l

def direct : Tree → Prop
  | .stop _ => True
  | .ask q l r => q ≠ .z ∧ direct l ∧ direct r

def correct (t : Tree) : Prop :=
  ∀ x z a b, answer (row x z a b) t = target x a b

def readA := ask .a (stop false) (stop true)
def startA := ask .a (stop false) (ask .x (stop true) (ask .b (stop true) (stop false)))
def startB := ask .b readA (ask .x readA (stop false))
def physical := ask .z startA startB

theorem physical_correct : correct physical := by
  intro x z a b
  cases z <;> cases a <;> cases x <;> cases b <;> rfl

theorem startB_direct : direct startB := by
  simp [direct, startB, readA]

theorem startB_correct : correct startB := by
  intro x z a b
  cases x <;> cases a <;> cases b <;> rfl

noncomputable section

/-- Bernoulli expectation with parameter p. -/
def avg (p : ℝ) (v : Bool → ℝ) : ℝ := (1 - p) * v false + p * v true

/-- Probability of a true hint given x. -/
def noise (δ : ℝ) (x : Bool) : ℝ :=
  if x then (1 + δ) / 2 else (1 - δ) / 2

/-- Independent A and B with biases α and β, independent of the block. -/
def aux (α β : ℝ) (f : Fees) (t : Tree) (x z : Bool) : ℝ :=
  avg β fun b => avg α fun a => bill f (row x z a b) t

def mean (δ α β : ℝ) (f : Fees) (t : Tree) : ℝ :=
  avg (1/2) fun x => avg (noise δ x) fun z => aux α β f t x z

/-- Exchange X and Z in the joint law, without conditioning on a null event. -/
theorem reverse_noise (δ : ℝ) (v : Bool → Bool → ℝ) :
    (avg (1/2) fun x => avg (noise δ x) fun z => v x z) =
    (avg (1/2) fun z => avg (noise δ z) fun x => v x z) := by
  simp [avg, noise]
  ring

/-- The Z=0 branch pays for B only on A=X=1. -/
theorem low_bill (δ α β c h N w : ℝ) :
    (avg (noise δ false) fun x => aux α β (fees c h N w) physical x false) =
      h + N + α * (c + (1 - δ) / 2 * w) := by
  simp [aux, avg, noise, physical, startA, bill, row, fees]
  ring

theorem high_bill (δ α β c h N w : ℝ) :
    (avg (noise δ true) fun x => aux α β (fees c h N w) physical x true) =
      h + w + (1 - β) * N + β * (c + (1 - δ) / 2 * N) := by
  simp [aux, avg, noise, physical, startB, readA, bill, row, fees]
  ring

theorem physical_bill (δ α β c h N w : ℝ) :
    mean δ α β (fees c h N w) physical =
      h + (N + α * (c + (1 - δ) / 2 * w) +
        (w + (1 - β) * N + β * (c + (1 - δ) / 2 * N))) / 2 := by
  unfold mean
  rw [reverse_noise δ (aux α β (fees c h N w) physical)]
  change (1 - 1/2) * _ + 1/2 * _ = _
  dsimp only
  rw [low_bill, high_bill]
  ring

/-- The direct order with the same continuation as the high branch. -/
theorem startB_bill (δ α β c h N w : ℝ) :
    mean δ α β (fees c h N w) startB =
      w + (1 - β) * N + β * (c + N / 2) := by
  simp [mean, aux, avg, noise, startB, readA, bill, row, fees]
  ring


section DirectLower

def Bias (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1

theorem avg_mono {p : ℝ} (hp : Bias p) {v v' : Bool → ℝ}
    (h : ∀ i, v i ≤ v' i) : avg p v ≤ avg p v' :=
  add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (h true) hp.1)

theorem avg_lower {p : ℝ} (hp : Bias p) {v : Bool → ℝ} {k : ℝ}
    (h : ∀ i, k ≤ v i) : k ≤ avg p v := by
  calc
    k = avg p (fun _ => k) := by unfold avg; ring
    _ ≤ _ := avg_mono hp h

theorem avg_add (p k : ℝ) (v : Bool → ℝ) :
    (avg p fun i => k + v i) = k + avg p v := by unfold avg; ring

theorem avg_swap (p s : ℝ) (v : Bool → Bool → ℝ) :
    (avg p fun i => avg s fun j => v i j) =
    (avg s fun j => avg p fun i => v i j) := by unfold avg; ring

variable {f : Fees}

theorem bill_nonneg (hf : ∀ q, 0 ≤ f q) (t : Tree) (u : Row) :
    0 ≤ bill f u t := by
  induction t with
  | stop => exact le_refl _
  | ask q l r il ir =>
    simp only [bill]
    exact add_nonneg (hf q) (by split <;> assumption)

theorem first_charge (hf : ∀ q, 0 ≤ f q) (q : Probe) (l r : Tree) (u : Row) :
    f q ≤ bill f u (ask q l r) := by
  simp only [bill]
  exact le_add_of_nonneg_right (by split <;> apply bill_nonneg hf)

/-- Sensitivity at two rows differing only at d forces a read of d. -/
theorem force_read (hf : ∀ q, 0 ≤ f q) {u v : Row} (d : Probe)
    (hrows : ∀ q, q ≠ d → u q = v q) (t : Tree) (h : answer u t ≠ answer v t) :
    f d ≤ bill f u t := by
  induction t with
  | stop => exact (h rfl).elim
  | ask q l r il ir =>
    by_cases eq : q = d
    · subst q
      exact first_charge hf _ _ _ _
    simp only [answer, ← hrows q eq] at h
    simp only [bill]
    refine le_trans ?_ (le_add_of_nonneg_left (hf q))
    cases hu : u q <;> simp [hu] at h ⊢
    · exact il h
    · exact ir h

def mass (p : ℝ) (i : Bool) := if i then p else 1 - p

/-- On a two-variable restriction, sensitivity to d on slice i₀ forces
either paying for d first, or paying at least K before reaching that slice.
Repeated reads and constant probes are allowed. -/
theorem pair_lower {K p s : ℝ} (hf : ∀ q, 0 ≤ f q) (hp : Bias p) (hs : Bias s)
    (d : Probe) (i₀ : Bool) (u : Bool → Bool → Row)
    (shape : ∀ q, q ≠ d →
      (K ≤ f q ∧ ∀ i a, u i a q = i) ∨ ∃ v, ∀ i a, u i a q = v)
    (cheap : K + mass p i₀ * f d ≤ f d) (t : Tree)
    (ok : answer (u i₀ false) t ≠ answer (u i₀ true) t) :
    K + mass p i₀ * f d ≤ avg p (fun i => avg s fun a => bill f (u i a) t) := by
  induction t with
  | stop => exact (ok rfl).elim
  | ask q l r il ir =>
    by_cases eq : q = d
    · subst q
      exact cheap.trans (avg_lower hp fun _ => avg_lower hs fun _ => first_charge hf _ _ _ _)
    rcases shape q eq with ⟨hk, hi⟩ | ⟨v, hv⟩
    · have forced (a : Bool) : f d ≤ bill f (u i₀ a) (if i₀ then r else l) := by
        apply force_read hf d (v := u i₀ (!a))
        · intro j hj
          rcases shape j hj with ⟨_, hj'⟩ | ⟨_, hj'⟩ <;> rw [hj', hj']
        · cases i₀ <;> cases a <;> simp [answer, hi] at ok ⊢ <;>
            first | exact ok | exact Ne.symm ok
      calc
        _ = avg p (fun i => if i = i₀ then K + f d else K) := by
          cases i₀ <;> simp [avg, mass] <;> ring
        _ ≤ _ := by
          apply avg_mono hp
          intro i
          apply avg_lower hs
          intro a
          split
          · subst i
            cases i₀ <;> simpa [bill, hi] using add_le_add hk (forced a)
          · exact hk.trans (first_charge hf _ _ _ _)
    · cases v
      · apply (il (by simpa [answer, hv] using ok)).trans
        exact avg_mono hp fun i => avg_mono hs fun a => by simp [bill, hv, hf q]
      · apply (ir (by simpa [answer, hv] using ok)).trans
        exact avg_mono hp fun i => avg_mono hs fun a => by simp [bill, hv, hf q]


theorem fixed_hint (t : Tree) (ht : direct t) (x z a b : Bool) :
    bill f (row x z a b) t = bill f (row x false a b) t := by
  induction t with
  | stop => rfl
  | ask q l r il ir =>
    obtain ⟨hn, hl, hr⟩ := ht
    simp only [bill, il hl, ir hr]
    cases q <;> first | rfl | contradiction

theorem direct_mean (δ α β : ℝ) (t : Tree) (ht : direct t) :
    mean δ α β f t =
      (avg (1/2) fun x => avg β fun b => avg α fun a => bill f (row x false a b) t) := by
  have he (x z : Bool) : aux α β f t x z = aux α β f t x false := by
    unfold aux
    congr 1
    funext b
    congr 1
    funext a
    exact fixed_hint t ht x z a b
  unfold mean
  congr 1
  funext x
  change (1 - noise δ x) * aux α β f t x false + noise δ x * aux α β f t x true =
    aux α β f t x false
  rw [he x true]
  ring

theorem need_A (hf : ∀ q, 0 ≤ f q) {x z b : Bool} {t : Tree}
    (ok : ∀ a, answer (row x z a b) t = a) (a : Bool) :
    f .a ≤ bill f (row x z a b) t := by
  apply force_read hf .a (v := row x z (!a) b)
  · intro j hj
    cases j <;> first | rfl | contradiction
  · rw [ok, ok]
    cases a <;> decide

/-- Lower bounds by first query at a fixed hint. The z entry is unused. -/
def rootBound (p α β c N w : ℝ) : Probe → ℝ
  | .a => N + α * min w (c + p*w)
  | .b => w + (1-β)*N + β*(c + (1-p)*N)
  | .x => c + (1-p)*N + p*(w + (1-β)*N)
  | .z => 0

def atHint (p α β : ℝ) (f : Fees) (t : Tree) (z : Bool) :=
  avg p fun x => aux α β f t x z

theorem root_lower {p α β c h N w : ℝ} (hp : Bias p) (ha : Bias α) (hb : Bias β)
    (hf : ∀ q, 0 ≤ fees c h N w q)
    (hx : c + (1-p)*N ≤ N) (hw : w + (1-β)*N ≤ N)
    (z : Bool) {q : Probe} (hq : q ≠ .z) (l r : Tree)
    (ok : ∀ x a b, answer (row x z a b) (ask q l r) = target x a b) :
    rootBound p α β c N w q ≤ atHint p α β (fees c h N w) (ask q l r) z := by
  unfold atHint aux
  cases q with
  | z => contradiction
  | a =>
    have right : min w (c+p*w) ≤
        avg p (fun x => avg β fun b => bill (fees c h N w) (row x z true b) r) := by
      let K := min w (c+p*w) - p*w
      have hk : K ≤ c := by dsimp only [K]; linarith only [min_le_right w (c+p*w)]
      rw [show min w (c+p*w) = K + mass p true * w by
        change _ = K + p*w
        exact (sub_add_cancel _ _).symm]
      apply pair_lower hf hp hb .b true (fun x b => row x z true b)
      · intro j hj
        cases j <;> first | contradiction | simp [row, fees, hk]
      · change K + p*w ≤ w
        dsimp only [K]
        rw [sub_add_cancel]
        exact min_le_left _ _
      · have e (b : Bool) : answer (row true z true b) r = !b := by
          simpa [answer, row, target] using ok true true b
        rw [e, e]
        decide
    have swap (x : Bool) := avg_swap β α (fun b a =>
      bill (fees c h N w) (row x z a b) (ask .a l r))
    simp_rw [swap]
    rw [avg_swap p α (fun x a => avg β fun b =>
      bill (fees c h N w) (row x z a b) (ask .a l r))]
    calc
      _ = avg α (fun a => if a then N + min w (c+p*w) else N) := by
        simp [avg, rootBound]
        ring
      _ ≤ _ := by
        apply avg_mono ha
        intro a
        cases a
        · exact avg_lower hp fun _ => avg_lower hb fun _ => first_charge hf .a _ _ _
        · simp only [bill, row, fees, if_true, avg_add]
          exact add_le_add_left right N
  | b =>
    rw [avg_swap p β (fun x b => avg α fun a =>
      bill (fees c h N w) (row x z a b) (ask .b l r))]
    have left (x a : Bool) : N ≤ bill (fees c h N w) (row x z a false) l := by
      apply need_A hf
      intro a'
      simpa [answer, row, target] using ok x a' false
    have right : c + (1 - p) * N ≤
        avg p (fun x => avg α fun a => bill (fees c h N w) (row x z a true) r) := by
      apply pair_lower hf hp ha .a false (fun x a => row x z a true)
      · intro j hj
        cases j <;> first | contradiction | simp [row, fees]
      · exact hx
      · have e (a : Bool) : answer (row false z a true) r = a := by
          simpa [answer, row, target] using ok false a true
        rw [e, e]
        decide
    calc
      _ = avg β (fun b => if b then w + (c + (1 - p)*N) else w + N) := by
        simp [avg, rootBound]
        ring
      _ ≤ _ := by
        apply avg_mono hb
        intro b
        cases b
        · exact avg_lower hp fun x => avg_lower ha fun a =>
            by simpa [bill, row, fees] using add_le_add_left (left x a) w
        · simp only [bill, row, fees, if_true, avg_add]
          exact add_le_add_left right w
  | x =>
    have left (b a : Bool) : N ≤ bill (fees c h N w) (row false z a b) l := by
      apply need_A hf
      intro a'
      simpa [answer, row, target] using ok false a' b
    have right : w + (1 - β) * N ≤
        avg β (fun b => avg α fun a => bill (fees c h N w) (row true z a b) r) := by
      apply pair_lower hf hb ha .a false (fun b a => row true z a b)
      · intro j hj
        cases j <;> first | contradiction | simp [row, fees]
      · exact hw
      · have e (a : Bool) : answer (row true z a false) r = a := by
          simpa [answer, row, target] using ok true a false
        rw [e, e]
        decide
    calc
      _ = avg p (fun x => if x then c + (w + (1-β)*N) else c + N) := by
        simp [avg, rootBound]
        ring
      _ ≤ _ := by
        apply avg_mono hp
        intro x
        cases x
        · exact avg_lower hb fun b => avg_lower ha fun a =>
            by simpa [bill, row, fees] using add_le_add_left (left b a) c
        · simp only [bill, row, fees, if_true, avg_add]
          exact add_le_add_left right c

theorem direct_lower {δ α β c h N w : ℝ} (ha : Bias α) (hb : Bias β)
    (hf : ∀ q, 0 ≤ fees c h N w q)
    (hx : c + N / 2 ≤ N) (hw : w + (1 - β) * N ≤ N)
    (hB : N ≤ w + (1 - β) * N + β * (c + N / 2))
    (hX : N ≤ c + (N + (w + (1 - β) * N)) / 2)
    (t : Tree) (ht : direct t) (ok : correct t) :
    N ≤ mean δ α β (fees c h N w) t := by
  rw [direct_mean δ α β t ht]
  have half : Bias (1/2) := by unfold Bias; constructor <;> norm_num
  cases t with
  | stop v =>
    have h0 := ok false false false false
    have h1 := ok false false true false
    cases v <;> contradiction
  | ask q l r =>
    refine le_trans ?_ (root_lower half ha hb hf (by linarith only [hx]) hw
      false ht.1 l r (fun x => ok x false))
    cases q with
    | z => exact (ht.1 rfl).elim
    | a =>
      have hc : 0 ≤ c := hf .x
      have hw' : 0 ≤ w := hf .b
      exact le_add_of_nonneg_right (mul_nonneg ha.1 (le_min hw' (by positivity)))
    | b => simp only [rootBound]; linarith only [hB]
    | x => simp only [rootBound]; linarith only [hX]


end DirectLower


/-! ## Setting the budget -/

structure Block (c h δ : ℝ) : Prop where
  price : 0 < c
  hint : 0 < h
  pos : 0 < δ
  lt : δ < 1
  useful : h < c * δ

structure Bits where
  α : ℝ
  β : ℝ
  N : ℝ
  w : ℝ

def Bits.fits (s : Bits) (W : ℝ) : Prop :=
  (0 < s.α ∧ s.α < 1) ∧ (0 < s.β ∧ s.β < 1) ∧
  0 < s.N ∧ 0 < s.w ∧ s.N + s.w ≤ W

def Bits.cost (s : Bits) (c h δ : ℝ) (t : Tree) : ℝ :=
  mean δ s.α s.β (fees c h s.N s.w) t

def Bits.directOpt (s : Bits) (c h δ L : ℝ) : Prop :=
  IsLeast {v | ∃ t, direct t ∧ correct t ∧ s.cost c h δ t = v} L

def eps (c W : ℝ) : ℝ := 4 * c / W

def design (c W : ℝ) : Bits :=
  ⟨eps c W ^ 2, eps c W, W - 2*c, 2*c*(1 - eps c W)⟩

def deficit (c h δ : ℝ) : ℝ := c*δ - h

def leading (c δ : ℝ) : ℝ := 2*c^2*δ

def line (c h δ W : ℝ) : ℝ := deficit c h δ - leading c δ / W

def upper (c h δ W : ℝ) : ℝ := max 0 (deficit c h δ - leading c δ / (W + 2*c))

def gain (c h δ W : ℝ) : ℝ :=
  (design c W).N - (design c W).cost c h δ physical

section Budget

variable {c h δ W : ℝ}

theorem eps_range (hc : 0 < c) (hw : 4*c < W) : 0 < eps c W ∧ eps c W < 1 := by
  have hW : 0 < W := by linarith
  unfold eps
  exact ⟨by positivity, (div_lt_iff hW).mpr (by linarith)⟩

theorem price_formula (hc : 0 < c) (W : ℝ) :
    (design c W).N = 4*c / eps c W - 2*c := by
  simp only [design, eps]
  field_simp

theorem total_price (c W : ℝ) :
    (design c W).N + (design c W).w = W - 2*c*eps c W := by
  simp only [design]
  ring

theorem fits_budget (hc : 0 < c) (hw : 4*c < W) : (design c W).fits W := by
  obtain ⟨hp, hl⟩ := eps_range hc hw
  refine ⟨⟨pow_pos hp _, ?_⟩, ⟨hp, hl⟩, ?_, ?_, ?_⟩
  · exact (sq_lt_one_iff_abs_lt_one _).2 (by rwa [abs_of_pos hp])
  · change 0 < W - 2*c
    linarith
  · exact mul_pos (by positivity : 0 < 2*c) (sub_pos.mpr hl)
  · rw [total_price]
    exact sub_le_self _ (by positivity)

theorem ties (hc : 0 < c) (hw : 4*c < W) :
    let s := design c W
    s.w + (1 - s.β) * s.N = s.N - 2*c ∧
    s.w + (1 - s.β) * s.N + s.β * (c + s.N / 2) = s.N := by
  have hW : W ≠ 0 := by linarith
  simp only [design, eps]
  constructor <;> field_simp <;> ring

/-- Attainment as well as the lower bound, for trees of arbitrary finite depth. -/
theorem direct_optimal (H : Block c h δ) (hw : 4*c < W) :
    (design c W).directOpt c h δ (design c W).N := by
  obtain ⟨hX, hB⟩ := ties H.price hw
  obtain ⟨ha, hb, hn, hsmall, _⟩ := fits_budget H.price hw
  constructor
  · exact ⟨startB, startB_direct, startB_correct, (startB_bill ..).trans hB⟩
  · rintro _ ⟨t, ht, ok, rfl⟩
    apply direct_lower ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ _ _ _ hB.ge _ t ht ok
    · intro q
      cases q
      · exact H.price.le
      · exact H.hint.le
      · exact hn.le
      · exact hsmall.le
    · change c + (W - 2*c) / 2 ≤ W - 2*c
      linarith only [hw]
    · rw [hX]
      linarith only [H.price]
    · rw [hX]
      linarith

/-- The exact gain uses the price of the executed tree, with no completion bound. -/
theorem gain_exact (hc : 0 < c) (hw : 4*c < W) :
    gain c h δ W = line c h δ W -
      eps c W ^ 2 * (c + (1 - δ) / 2 * (design c W).w) / 2 := by
  have hW : W ≠ 0 := by linarith
  unfold gain Bits.cost
  rw [physical_bill]
  simp only [design, line, deficit, leading, eps]
  field_simp
  ring

theorem gain_lower (H : Block c h δ) (hw : 4*c < W) :
    line c h δ W - eps c W ^ 2 * (c + (design c W).w) / 2 ≤ gain c h δ W := by
  rw [gain_exact H.price hw]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply add_le_add_left
  exact mul_le_of_le_one_left (fits_budget H.price hw).2.2.2.1.le (by linarith [H.pos])

end Budget


/-! ## A stronger check for this design

For sufficiently large budgets even the best physical tree for these two
biases and prices cannot improve the leading coefficient. We solve that
physical optimization separately from the comparison with larger classes.
-/

def continuation (s : Bits) (c δ : ℝ) (z : Bool) : ℝ :=
  if z then s.w + (1-s.β)*s.N + s.β*(c + (1-δ)/2*s.N)
  else s.N + s.α*(c + (1-δ)/2*s.w)

section PhysicalOpt

variable {c h δ W p α β N w k : ℝ}

theorem given_hint_lower (hp : Bias p) (ha : Bias α) (hb : Bias β)
    (hf : ∀ q, 0 ≤ fees c h N w q)
    (hx : c + (1-p)*N ≤ N) (hw : w + (1-β)*N ≤ N)
    (bounds : ∀ q, q ≠ .z → k ≤ rootBound p α β c N w q)
    (z : Bool) (t : Tree) (ok : ∀ x a b, answer (row x z a b) t = target x a b) :
    k ≤ atHint p α β (fees c h N w) t z := by
  induction t with
  | stop v =>
    have h0 := ok false false false
    have h1 := ok false true false
    cases v <;> contradiction
  | ask q l r il ir =>
    by_cases he : q = .z
    · subst q
      cases z
      · apply (il (by simpa [answer, row] using ok)).trans
        exact avg_mono hp fun _ => avg_mono hb fun _ => avg_mono ha fun _ =>
          by simp [bill, row, hf .z]
      · apply (ir (by simpa [answer, row] using ok)).trans
        exact avg_mono hp fun _ => avg_mono hb fun _ => avg_mono ha fun _ =>
          by simp [bill, row, hf .z]
    · exact (bounds q he).trans (root_lower hp ha hb hf hx hw z he l r ok)

/-- If the first query is not Z, a conditional lower bound must be
averaged for the *same* root on both sides. -/
theorem physical_min_lower (H : Block c h δ) {s : Bits} (fit : s.fits W)
    (large : c ≤ (1-δ)/2*s.N) (hw : s.w + (1-s.β)*s.N ≤ s.N)
    (conditional : ∀ z q, q ≠ .z → continuation s c δ z ≤
      rootBound (noise δ z) s.α s.β c s.N s.w q)
    (fixed : ∀ q, q ≠ .z → s.N ≤
      avg (1/2) (fun z => rootBound (noise δ z) s.α s.β c s.N s.w q))
    (t : Tree) (ok : correct t) :
    min s.N (s.cost c h δ physical) ≤ s.cost c h δ t := by
  obtain ⟨ha', hb', hn, hw', _⟩ := fit
  have ha : Bias s.α := ⟨ha'.1.le, ha'.2.le⟩
  have hb : Bias s.β := ⟨hb'.1.le, hb'.2.le⟩
  have hf : ∀ q, 0 ≤ fees c h s.N s.w q := by
    intro q
    cases q
    · exact H.price.le
    · exact H.hint.le
    · exact hn.le
    · exact hw'.le
  have hp (z : Bool) : Bias (noise δ z) := by
    cases z <;> simp [noise, Bias] <;> constructor <;> linarith [H.pos, H.lt]
  have hx (z : Bool) : c + (1-noise δ z)*s.N ≤ s.N := by
    cases z <;> simp only [noise, Bool.false_eq_true, if_false, if_true] <;>
      linarith only [large, mul_pos H.pos hn]
  have half : Bias (1/2) := by unfold Bias; constructor <;> norm_num
  unfold Bits.cost
  rw [physical_bill]
  unfold mean
  rw [reverse_noise δ (aux s.α s.β (fees c h s.N s.w) t)]
  cases t with
  | stop v =>
    have h0 := ok false false false false
    have h1 := ok false false true false
    cases v <;> contradiction
  | ask q l r =>
    by_cases he : q = .z
    · subst q
      refine le_trans (min_le_right _ _) ?_
      have hl := given_hint_lower (hp false) ha hb hf (hx false) hw
        (conditional false) false l (fun x a b => by
          simpa [answer, row] using ok x false a b)
      have hr := given_hint_lower (hp true) ha hb hf (hx true) hw
        (conditional true) true r (fun x a b => by
          simpa [answer, row] using ok x true a b)
      calc
        _ = avg (1/2) (fun z => h + continuation s c δ z) := by
          simp [avg, continuation]
          ring
        _ ≤ _ := by
          apply avg_mono half
          intro z
          cases z
          · simp only [aux, bill, row, fees, Bool.false_eq_true, if_false, avg_add]
            exact add_le_add_left hl h
          · simp only [aux, bill, row, fees, if_true, avg_add]
            exact add_le_add_left hr h
    · refine le_trans (min_le_left _ _) ((fixed q he).trans ?_)
      exact avg_mono half fun z => root_lower (hp z) ha hb hf (hx z) hw z he l r
        (fun x => ok x z)

theorem root_identities (hc : 0 < c) (hw : 4*c < W) (p : ℝ) :
    let s := design c W
    rootBound p s.α s.β c s.N s.w .b = s.N + (1/2-p)*s.β*s.N ∧
    rootBound p s.α s.β c s.N s.w .x = s.N + (1-2*p)*c := by
  obtain ⟨hx, hb⟩ := ties hc hw
  simp only [rootBound]
  constructor
  · linarith only [hb]
  · rw [hx]
    ring

theorem fixed_root (H : Block c h δ) (hw : 4*c < W) (q : Probe) (hq : q ≠ .z) :
    let s := design c W
    s.N ≤ avg (1/2) (fun z => rootBound (noise δ z) s.α s.β c s.N s.w q) := by
  obtain ⟨ha, _, _, hsmall, _⟩ := fits_budget H.price hw
  cases q with
  | z => contradiction
  | a =>
    have half : Bias (1/2) := by unfold Bias; constructor <;> norm_num
    apply avg_lower half
    intro z
    have hp : 0 ≤ noise δ z := by cases z <;> simp [noise] <;> linarith [H.pos, H.lt]
    exact le_add_of_nonneg_right (mul_nonneg ha.1.le
      (le_min hsmall.le (add_nonneg H.price.le (mul_nonneg hp hsmall.le))))
  | b =>
    simp only [avg, (root_identities H.price hw _).1, noise,
      Bool.false_eq_true, if_false, if_true]
    exact le_of_eq (by ring)
  | x =>
    simp only [avg, (root_identities H.price hw _).2, noise,
      Bool.false_eq_true, if_false, if_true]
    exact le_of_eq (by ring)


theorem conditional_root (H : Block c h δ) (hw : 4*c < W)
    (small : eps c W ≤ δ/4) (z : Bool) (q : Probe) (hq : q ≠ .z) :
    let s := design c W
    continuation s c δ z ≤ rootBound (noise δ z) s.α s.β c s.N s.w q := by
  let s := design c W
  change continuation s c δ z ≤ rootBound (noise δ z) s.α s.β c s.N s.w q
  have fit : s.fits W := fits_budget H.price hw
  obtain ⟨ha, hb, _, hsmall, _⟩ := fit
  have hratio : 2*c ≤ s.β*s.N := by
    have eq : s.w + (1-s.β)*s.N = s.N - 2*c := (ties H.price hw).1
    linarith only [eq, hsmall]
  have diff : c*δ ≤ δ/2*s.β*s.N := by
    linarith only [mul_le_mul_of_nonneg_left hratio H.pos.le]
  have hcδ := mul_pos H.price H.pos
  have rb (p : ℝ) : rootBound p s.α s.β c s.N s.w .b = s.N + (1/2-p)*s.β*s.N :=
    (root_identities H.price hw p).1
  have rx (p : ℝ) : rootBound p s.α s.β c s.N s.w .x = s.N + (1-2*p)*c :=
    (root_identities H.price hw p).2
  cases z with
  | false =>
    have hβ : s.β ≤ δ/4 := small
    have hw' : s.w = 2*c*(1-s.β) := rfl
    have hmin : c + (1-δ)/2*s.w ≤ s.w := by
      have hh : (1+δ)*s.β ≤ δ := by
        linarith only [hβ, H.pos, mul_le_mul_of_nonneg_right H.lt.le hb.1.le]
      rw [hw']
      linarith only [mul_le_mul_of_nonneg_left hh H.price.le]
    have ha' : s.α ≤ δ/4 := by
      change s.β^2 ≤ δ/4
      linarith only [hβ, mul_le_mul_of_nonneg_left hb.2.le hb.1.le]
    have hw2 : s.w ≤ 2*c := by
      rw [hw']
      linarith only [mul_pos H.price hb.1]
    have rare : s.α*(c+(1-δ)/2*s.w) ≤ c*δ := by
      exact (mul_le_mul_of_nonneg_left (hmin.trans hw2) ha.1.le).trans
        (by linarith only [mul_le_mul_of_nonneg_left ha' H.price.le, hcδ])
    simp only [continuation, noise, Bool.false_eq_true, if_false]
    cases q with
    | z => contradiction
    | a => simp only [rootBound, min_eq_right hmin, le_refl]
    | b => rw [rb]; linarith only [diff, rare]
    | x => rw [rx]; linarith only [rare]
  | true =>
    have high : continuation s c δ true = s.N - δ/2*s.β*s.N := by
      have he := rb ((1+δ)/2)
      simp only [continuation, if_true, rootBound] at he ⊢
      linarith only [he]
    rw [high]
    simp only [noise, if_true]
    cases q with
    | z => contradiction
    | a =>
      have hk : 0 ≤ c + (1+δ)/2*s.w := add_nonneg H.price.le
        (mul_nonneg (by linarith only [H.pos]) hsmall.le)
      exact (sub_le_self _ (by linarith only [hcδ, diff])).trans
        (le_add_of_nonneg_right (mul_nonneg ha.1.le (le_min hsmall.le hk)))
    | b => rw [rb]; linarith
    | x => rw [rx]; linarith only [diff]

/-- Exact optimum for the fixed truth table and design under explicit
finite size conditions. The direct tree wins if the hint still costs too much. -/
theorem physical_optimal (H : Block c h δ) (hw : 4*c < W)
    (small : eps c W ≤ δ/4) (large : c ≤ (1-δ)/2*(design c W).N) :
    let s := design c W
    IsLeast {v | ∃ t, correct t ∧ s.cost c h δ t = v}
      (min s.N (s.cost c h δ physical)) := by
  let s := design c W
  constructor
  · rcases le_total s.N (s.cost c h δ physical) with he | he
    · rw [min_eq_left he]
      exact ⟨startB, startB_correct, (startB_bill ..).trans (ties H.price hw).2⟩
    · rw [min_eq_right he]
      exact ⟨physical, physical_correct, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    refine physical_min_lower H (fits_budget H.price hw) large ?_
      (conditional_root H hw small) (fixed_root H hw) t ht
    rw [(ties H.price hw).1]
    linarith only [H.price]

end PhysicalOpt


/-! ## Comparison with the envelope of §3 -/

section Comparison

open Filter Topology Asymptotics

variable {c h δ W : ℝ}

/-- Eliminate q and r from the two separate simulation inequalities.
No independence or probabilistic interpretation of these two numbers is needed. -/
theorem combine_bounds (H : Block c h δ) (hW : 0 ≤ W) {q r g : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (online : g ≤ q*deficit c h δ - c*δ*r)
    (fake : g ≤ -h*q + δ*W/2*r) :
    g ≤ upper c h δ W := by
  have hc := H.price
  have hd : 0 < W + 2*c := by positivity
  have e : g ≤ q*(deficit c h δ - leading c δ / (W+2*c)) := by
    rw [mul_sub, ← mul_div_assoc, le_sub_comm, div_le_iff hd]
    unfold deficit leading at *
    linarith only [mul_le_mul_of_nonneg_left online hW, mul_le_mul_of_nonneg_left fake hc.le]
  apply e.trans
  unfold upper
  rcases le_total (deficit c h δ - leading c δ / (W+2*c)) 0 with hneg | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos hq hneg).trans (le_max_left _ _)
  · exact (mul_le_of_le_one_left hpos hq').trans (le_max_right _ _)

theorem upper_strict (H : Block c h δ) (hW : 0 ≤ W) :
    upper c h δ W < deficit c h δ := by
  have hc := H.price
  have hδ := H.pos
  exact max_lt (sub_pos.mpr H.useful) (sub_lt_self _ (by unfold leading; positivity))

theorem gain_bounds (H : Block c h δ) (hw : 4*c < W) :
    line c h δ W - 16*c^3/W^2 ≤ gain c h δ W ∧ gain c h δ W ≤ line c h δ W := by
  obtain ⟨he, _⟩ := eps_range H.price hw
  have hc := H.price
  have hW : 0 < W := by linarith
  have hw' : 0 < (design c W).w := (fits_budget H.price hw).2.2.2.1
  have hw2 : (design c W).w ≤ 2*c := by
    change 2*c*(1 - eps c W) ≤ 2*c
    linarith only [mul_pos hc he]
  have hk : (1-δ)/2 * (design c W).w ≤ c := by
    linarith only [hw2, mul_pos H.pos hw']
  rw [gain_exact hc hw]
  constructor
  · apply sub_le_sub_left
    calc
      _ ≤ eps c W ^ 2 * (2*c) / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [hk]) (sq_nonneg _)) (by norm_num)
      _ = 16*c^3/W^2 := by unfold eps; field_simp; ring
  · have : 0 < 1-δ := sub_pos.mpr H.lt
    exact sub_le_self _ (by positivity)

/-- For any feasible W one can price the hint so that the deficit is
positive but buying it is worse than starting with B. Here h varies with W.
This is a finite-budget test of the maximum in the upper envelope. -/
theorem clipping_example (hc : 0 < c) (hδ : 0 < δ) (hd : δ < 1) (hw : 4*c < W) :
    let h := c*δ - c^2*δ/W
    Block c h δ ∧ line c h δ W < 0 ∧ upper c h δ W = 0 ∧
      (design c W).cost c h δ startB < (design c W).cost c h δ physical := by
  let h := c*δ - c^2*δ/W
  have hW : 0 < W := by linarith
  have H : Block c h δ := by
    refine ⟨hc, sub_pos.mpr ((div_lt_iff hW).2 ?_), hδ, hd, sub_lt_self _ (by positivity)⟩
    linarith only [mul_lt_mul_of_pos_right (show c < W by linarith) (mul_pos hc hδ)]
  have eq : deficit c h δ = c^2*δ/W := sub_sub_cancel _ _
  have hl : line c h δ W < 0 := by
    rw [line, eq, leading, sub_neg]
    apply (div_lt_div_iff hW hW).2
    linarith only [show 0 < c^2*δ*W by positivity]
  refine ⟨H, hl, ?_, ?_⟩
  · change upper c h δ W = 0
    rw [upper, eq, leading, max_eq_left_iff, sub_nonpos]
    apply (div_le_div_iff hW (by positivity : 0 < W+2*c)).2
    linarith only [mul_lt_mul_of_pos_right (show 2*c < W by linarith)
      (show 0 < c^2*δ by positivity)]
  · have hg := lt_of_le_of_lt (gain_bounds H hw).2 hl
    have hb : (design c W).cost c h δ startB = (design c W).N :=
      (startB_bill ..).trans (ties hc hw).2
    exact hb.trans_lt (sub_neg.mp hg)

/-- Keep the maximum until the leading approximation is nonnegative. -/
theorem upper_bounds (H : Block c h δ) (hW : 0 < W) (hl : 0 ≤ line c h δ W) :
    line c h δ W ≤ upper c h δ W ∧
    upper c h δ W ≤ line c h δ W + 4*c^3/W^2 := by
  have hc := H.price
  have hδ := H.pos
  have lo : line c h δ W ≤ deficit c h δ - leading c δ / (W + 2*c) :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by unfold leading; positivity) hW
      (by linarith)) _
  unfold upper
  rw [max_eq_right (hl.trans lo)]
  refine ⟨lo, ?_⟩
  have diff : deficit c h δ - leading c δ / (W + 2*c) =
      line c h δ W + 4*c^3*δ / (W*(W+2*c)) := by
    unfold line leading
    field_simp
    ring
  rw [diff]
  apply add_le_add_left
  calc
    _ ≤ 4*c^3*δ/W^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith only [mul_pos hc hW])
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) H.lt.le) (sq_nonneg _)

theorem sandwich_error (H : Block c h δ) (hw : 4*c < W) (hl : 0 ≤ line c h δ W)
    {g : ℝ} (lo : gain c h δ W ≤ g) (hi : g ≤ upper c h δ W) :
    |g - line c h δ W| ≤ 16*c^3/W^2 := by
  have hW : 0 < W := by linarith [H.price]
  rw [abs_le]
  constructor
  · linarith only [(gain_bounds H hw).1, lo]
  · have h := hi.trans (upper_bounds H hW hl).2
    have h' : 4*c^3/W^2 ≤ 16*c^3/W^2 := div_le_div_of_nonneg_right
      (by linarith only [pow_pos H.price 3]) (sq_nonneg _)
    linarith only [h, h']

theorem line_eventually (H : Block c h δ) : ∀ᶠ W in atTop, 0 ≤ line c h δ W := by
  have hd : 0 < deficit c h δ := sub_pos.mpr H.useful
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (leading c δ / deficit c h δ)] with W hW ht
  exact sub_nonneg.mpr ((div_le_iff hW).2 (by
    rw [mul_comm]
    exact (div_le_iff hd).1 ht))

theorem squeeze {G : ℝ → ℝ} (H : Block c h δ)
    (bounds : ∀ᶠ W in atTop, gain c h δ W ≤ G W ∧ G W ≤ upper c h δ W) :
    ((fun W => G W - line c h δ W) =O[atTop] (fun W => 1 / W^2)) ∧
    Tendsto (fun W => W * (deficit c h δ - G W)) atTop (𝓝 (leading c δ)) := by
  have he : ∀ᶠ W in atTop, |G W - line c h δ W| ≤ 16*c^3/W^2 := by
    filter_upwards [eventually_gt_atTop (4*c), line_eventually H, bounds] with W hw hl b
    exact sandwich_error H hw hl b.1 b.2
  constructor
  · apply IsBigO.of_bound (16*c^3)
    filter_upwards [he] with W hw
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / W^2)]
    exact hw.trans_eq (by ring)
  · have hlim : Tendsto (fun W : ℝ => 16*c^3/W) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have b : ∀ᶠ W in atTop,
        leading c δ - 16*c^3/W ≤ W * (deficit c h δ - G W) ∧
        W * (deficit c h δ - G W) ≤ leading c δ + 16*c^3/W := by
      filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with W hw hW
      have key : W * (deficit c h δ - G W) =
          leading c δ - W * (G W - line c h δ W) := by
        unfold line
        field_simp
        ring
      have eq : W * (16*c^3/W^2) = 16*c^3/W := by field_simp; ring
      have l := mul_le_mul_of_nonneg_left (abs_le.mp hw).1 hW.le
      have u := mul_le_mul_of_nonneg_left (abs_le.mp hw).2 hW.le
      rw [key]
      constructor <;> linarith only [eq, l, u]
    have ha : Tendsto (fun _ : ℝ => leading c δ) atTop (𝓝 (leading c δ)) := tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using ha.sub hlim)
      (by simpa only [add_zero] using ha.add hlim)
      (b.mono fun _ h => h.1) (b.mono fun _ h => h.2)


/-- The physical infimum ranges over *all* correct finite trees. -/
def physicalValue (s : Bits) (c h δ : ℝ) : ℝ :=
  sInf {v | ∃ t, correct t ∧ s.cost c h δ t = v}

def designGap (c h δ W : ℝ) : ℝ :=
  (design c W).N - physicalValue (design c W) c h δ

def twoBitGaps (c h δ W : ℝ) : Set ℝ :=
  {g | ∃ s : Bits, ∃ L, s.fits W ∧ s.directOpt c h δ L ∧ g = L - physicalValue s c h δ}

theorem value_bounds (H : Block c h δ) {s : Bits} (hf : s.fits W) :
    0 ≤ physicalValue s c h δ ∧ physicalValue s c h δ ≤ s.cost c h δ physical := by
  have costs : ∀ v ∈ {v | ∃ t, correct t ∧ s.cost c h δ t = v}, (0:ℝ) ≤ v := by
    rintro _ ⟨t, _, rfl⟩
    obtain ⟨ha, hb, hn, hw, _⟩ := hf
    have half : Bias (1/2) := by unfold Bias; constructor <;> norm_num
    have hp (x : Bool) : Bias (noise δ x) := by
      cases x <;> simp [noise, Bias] <;> constructor <;> linarith [H.pos, H.lt]
    refine avg_lower half fun x => avg_lower (hp x) fun z =>
      avg_lower ⟨hb.1.le, hb.2.le⟩ fun b => avg_lower ⟨ha.1.le, ha.2.le⟩ fun a =>
        bill_nonneg (f := fees c h s.N s.w) ?_ t (row x z a b)
    intro q
    cases q
    · exact H.price.le
    · exact H.hint.le
    · exact hn.le
    · exact hw.le
  have mem : s.cost c h δ physical ∈ {v | ∃ t, correct t ∧ s.cost c h δ t = v} :=
    ⟨physical, physical_correct, rfl⟩
  exact ⟨le_csInf ⟨_, mem⟩ costs, csInf_le ⟨0, costs⟩ mem⟩

theorem witness_gap (H : Block c h δ) (hw : 4*c < W) :
    designGap c h δ W ∈ twoBitGaps c h δ W ∧ gain c h δ W ≤ designGap c h δ W :=
  ⟨⟨design c W, _, fits_budget H.price hw, direct_optimal H hw, rfl⟩,
    sub_le_sub_left (value_bounds H (fits_budget H.price hw)).2 _⟩

theorem finite_lower (H : Block c h δ) (hw : 4*c < W) :
    line c h δ W - eps c W ^ 2 * (c + (design c W).w) / 2 ≤
      sSup (twoBitGaps c h δ W) := by
  have upperBound : BddAbove (twoBitGaps c h δ W) := by
    refine ⟨W+c, ?_⟩
    rintro _ ⟨s, L, fit, opt, rfl⟩
    have hd : L ≤ s.cost c h δ startB := opt.2 ⟨startB, startB_direct, startB_correct, rfl⟩
    have hv := (value_bounds H fit).1
    unfold Bits.cost at hd
    rw [startB_bill] at hd
    obtain ⟨_, hb, hn, _, total⟩ := fit
    linarith only [total, hv, hd, mul_pos hb.1 hn, mul_lt_mul_of_pos_right hb.2 H.price]
  exact (gain_lower H hw).trans ((witness_gap H hw).2.trans
    (le_csSup upperBound (witness_gap H hw).1))

theorem eventually_exact (H : Block c h δ) :
    ∀ᶠ W in atTop, designGap c h δ W = max 0 (gain c h δ W) := by
  have hd : 0 < 1-δ := sub_pos.mpr H.lt
  have hp : 0 < δ/4 := by linarith [H.pos]
  filter_upwards [eventually_gt_atTop (4*c), eventually_ge_atTop (4*c / (δ/4)),
    eventually_ge_atTop (2*c + 2*c/(1-δ))] with W hw he hn
  have hW : 0 < W := by linarith [H.price]
  have small : eps c W ≤ δ/4 := (div_le_iff hW).2 (by
    rw [mul_comm (δ/4)]
    exact (div_le_iff hp).1 he)
  have large : c ≤ (1-δ)/2*(design c W).N := by
    have hN : 2*c/(1-δ) ≤ W-2*c := by linarith only [hn]
    change c ≤ (1-δ)/2*(W-2*c)
    linarith only [(div_le_iff hd).1 hN]
  unfold designGap physicalValue gain
  rw [(physical_optimal H hw small large).csInf_eq]
  rcases le_total (design c W).N ((design c W).cost c h δ physical) with hle | hle
  · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle), sub_self]
  · rw [min_eq_right hle, max_eq_right (sub_nonneg.mpr hle)]

/-- Unconditional first order for the actual direct and physical optima
at the given design, independent of the two simulation bounds. -/
theorem design_first_order (H : Block c h δ) :
    ((fun W => designGap c h δ W - line c h δ W) =O[atTop] (fun W => 1 / W^2)) ∧
    Tendsto (fun W => W * (deficit c h δ - designGap c h δ W)) atTop
      (𝓝 (leading c δ)) := by
  apply squeeze H
  filter_upwards [eventually_gt_atTop (4*c), eventually_exact H, line_eventually H]
    with W hw he hl
  have hW : 0 < W := by linarith [H.price]
  rw [he]
  exact ⟨le_max_right _ _, (max_le hl (gain_bounds H hw).2).trans (upper_bounds H hW hl).1⟩

/-- Interface to larger classes. Each member has the *same* q and r for
the online and fake-hint bounds. No maximizer is assumed to exist. -/
def Compared (c h δ W : ℝ) (S : Set ℝ) : Prop :=
  twoBitGaps c h δ W ⊆ S ∧ ∀ g ∈ S, ∃ q r : ℝ, 0 ≤ q ∧ q ≤ 1 ∧
    g ≤ q*deficit c h δ - c*δ*r ∧ g ≤ -h*q + δ*W/2*r

theorem supremum_bounds (H : Block c h δ) (hw : 4*c < W)
    {S : Set ℝ} (hs : Compared c h δ W S) :
    gain c h δ W ≤ sSup S ∧ sSup S ≤ upper c h δ W := by
  have ub (g : ℝ) (hg : g ∈ S) : g ≤ upper c h δ W := by
    obtain ⟨q, r, hq, hq', ho, hf⟩ := hs.2 g hg
    exact combine_bounds H (by linarith [H.price]) hq hq' ho hf
  have hm := hs.1 (witness_gap H hw).1
  exact ⟨(witness_gap H hw).2.trans (le_csSup ⟨_, ub⟩ hm), csSup_le ⟨_, hm⟩ ub⟩

theorem supremum_first_order (H : Block c h δ) {S : ℝ → Set ℝ}
    (hs : ∀ W, 4*c < W → Compared c h δ W (S W)) :
    ((fun W => sSup (S W) - line c h δ W) =O[atTop] (fun W => 1 / W^2)) ∧
    Tendsto (fun W => W * (deficit c h δ - sSup (S W))) atTop
      (𝓝 (leading c δ)) := by
  apply squeeze H
  filter_upwards [eventually_gt_atTop (4*c)] with W hw
  exact supremum_bounds H hw (hs W hw)

end Comparison
end

#print axioms physical_correct
#print axioms physical_bill
#print axioms price_formula
#print axioms fits_budget
#print axioms direct_optimal
#print axioms gain_exact
#print axioms gain_lower
#print axioms physical_optimal
#print axioms combine_bounds
#print axioms upper_strict
#print axioms clipping_example
#print axioms sandwich_error
#print axioms finite_lower
#print axioms squeeze
#print axioms design_first_order
#print axioms supremum_first_order

end TwoMatch
