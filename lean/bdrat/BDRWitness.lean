import BDRCopies

/-!
A simultaneous realization of the marginal laws and independence assumptions.
All spaces can be finite. Extra coordinates exist only in the proof of existence.
-/
noncomputable section
open FCSum
namespace BDRat

variable {Γ D Ω Λ : Type} [Fintype Γ] [Fintype D] [Fintype Ω] [Fintype Λ]

theorem past_walk (u : ℕ → Γ → D) (t : Tape Γ)
    (hu : ∀ i, Past u (2*i+2) (t.up i)) (hg : ∀ i, Past u (2*i+1) (t.gate i))
    (j : ℕ) : Past u (2*j) (t.live j) ∧ Past u (2*j) (t.success j) := by
  induction j with
  | zero => exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | succ j ih =>
    constructor <;> intro x y h
    · have pre := ih.1 x y (fun k hk => h k (by omega))
      rw [Tape.live, Tape.live, pre, hu j x y (fun k hk => h k (by omega)),
        hg j x y (fun k hk => h k (by omega))]
    · have pre := ih.1 x y (fun k hk => h k (by omega))
      have prev := ih.2 x y (fun k hk => h k (by omega))
      rw [Tape.success, Tape.success, prev, Tape.wins, Tape.wins, pre,
        hg j x y (fun k hk => h k (by omega))]

namespace Witness

def gateLaw (j : ℕ) : Law Bool where
  mass := bit (Tape.rate j)
  nonneg := bit_nonneg (Tape.rate_range j)
  total := bit_sum _

abbrev Slot (Ω Λ : Type) := (Ω × Bool) × Bool × Λ

def marginal (S : Law (Ω × Bool)) (F : Law Λ) (i : ℕ) : Law (Slot Ω Λ) :=
  pair S (pair (gateLaw (i/2)) F)

/-- The first step and the gate use separate projections of slot 2j.
The second step uses slot 2j+1, so the gate can be tested before reading it.
The last slot supplies separate projections for Y and the fallback. -/
def realize (u : ℕ → Γ → Slot Ω Λ) (N : ℕ) (Z : Λ → ℝ × ℝ) : Sources Γ Ω where
  first j w := (u (2*j) w).1
  second j w := (u (2*j+1) w).1
  gate j w := (u (2*j) w).2.1
  sample w := (u (2*N) w).1.1
  rescue w := Z (u (2*N) w).2.2

variable {u : ℕ → Γ → Slot Ω Λ} {N : ℕ} {Z : Λ → ℝ × ℝ}

theorem past_a (u : ℕ → Γ → Slot Ω Λ) (N : ℕ) (Z : Λ → ℝ × ℝ) (j : ℕ) :
    Past u (2*j) ((realize u N Z).a.live j) := by
  refine (past_walk u _ ?_ ?_ j).1
  · exact fun i _ _ h => congrArg (fun t => t.1.2) (h (2*i) (by omega))
  · exact fun _ _ _ _ => rfl

theorem past_b (u : ℕ → Γ → Slot Ω Λ) (N : ℕ) (Z : Λ → ℝ × ℝ) (j : ℕ) :
    Past u (2*j) ((realize u N Z).b.live j) ∧
    Past u (2*j) ((realize u N Z).b.success j) := by
  apply past_walk
  · exact fun i _ _ h => congrArg (fun t => t.1.2) (h (2*i+1) (by omega))
  · exact fun i _ _ h => congrArg (fun t => t.2.1) (h (2*i) (by omega))

variable {P : Law Γ} {Q : Law Ω} {F : Law Λ} {n K : ℕ}
  {X : Scores Ω} {hn : 0 < n}

theorem valid_stream
    (h : Stream P (marginal (flipLaw Q (countRate X n) (count_coin Q X hn).1) F)
      u (2*(2*K+1)+1)) (Z : Λ → ℝ × ℝ) :
    (realize u (2*K+1) Z).Draws P Q X hn K ∧
    Copy P F (fun w => (u (2*(2*K+1)) w).2.2) := by
  let S := flipLaw Q (countRate X n) (count_coin Q X hn).1
  let N := 2*K+1
  let s := realize u N Z
  have fst (i : ℕ) (hi : i < 2*N+1) (g : Ω × Bool → ℝ) :
      P.E (fun w => g (u i w).1) = S.E g :=
    (h.copy hi (fun t => g t.1)).trans (copy_fst S _ g)
  have snd (i : ℕ) (hi : i < 2*N+1) (g : Bool × Λ → ℝ) :
      P.E (fun w => g (u i w).2) = (pair (gateLaw (i/2)) F).E g :=
    (h.copy hi (fun t => g t.2)).trans (copy_snd S _ g)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun j hj => fst (2*j) (by omega)
  · exact fun j hj => fst (2*j+1) (by omega)
  · intro j hj
    have e := (snd (2*j) (by omega) (fun t => ind t.1)).trans
      (copy_fst (gateLaw (2*j/2)) F ind)
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at e
    exact e.trans (by simp [Law.E, gateLaw, Fintype.sum_bool, ind, bit])
  · intro g
    exact (fst (2*N) (by omega) (fun t => g t.1)).trans (flip_lift Q _ g)
  · intro j hj
    have e : Past u (2*j) (s.a.post j) :=
      fun x y t => congrArg (Tape.pass false) (past_a u N Z j x y t)
    exact h.independent (by omega : 2*j < 2*N+1) e Prod.fst
  · intro j hj
    have e : Past u (2*j+1) (s.b.post j) := by
      intro x y ht
      have l : s.b.live j x = s.b.live j y :=
        (past_b u N Z j).1 x y (fun k hk => ht k (by omega))
      have g : s.b.gate j x = s.b.gate j y := congrArg (fun t => t.2.1) (ht (2*j) (by omega))
      rw [Tape.post, Tape.post, l, g]
    exact h.independent (by omega : 2*j+1 < 2*N+1) e Prod.fst
  · intro j hj
    exact h.independent (by omega : 2*j < 2*N+1) (past_b u N Z j).1 (fun t => t.2.1)
  · exact h.independent (by omega : 2*N < 2*N+1) (past_b u N Z N).2 (fun t => t.1.1)
  · have e : Past u (2*N) (s.a.survives N) :=
      fun x y t => congrArg Option.isSome (past_a u N Z N x y t)
    exact h.independent (by omega : 2*N < 2*N+1) e (fun t => Z t.2.2)
  · intro g
    exact (snd (2*N) (by omega) (fun t => g t.2)).trans (copy_snd _ F g)

theorem draws_exist (Q : Law Ω) (X : Scores Ω) (hn : 0 < n) (K : ℕ)
    (F : Law Λ) (Z : Λ → ℝ × ℝ) :
    ∃ (Γ : Type) (_ : Fintype Γ) (P : Law Γ) (s : Sources Γ Ω) (f : Γ → Λ),
      s.Draws P Q X hn K ∧ Copy P F f ∧ ∀ w, s.rescue w = Z (f w) := by
  obtain ⟨Γ, inst, P, u, h⟩ := stream_exists
    (marginal (flipLaw Q (countRate X n) (count_coin Q X hn).1) F) (2*(2*K+1)+1)
  have v := valid_stream (hn := hn) h Z
  exact ⟨Γ, inst, P, realize u (2*K+1) Z, _, v.1, v.2, fun _ => rfl⟩

#print axioms valid_stream
#print axioms draws_exist
end Witness
end BDRat
