import ThreeXors.Statements.PostQuantum
import ThreeXors.PostQuantum.ChosenCiphertexts.IdealView
import Shared.Quantum.Interactive.Challenger

/-! # In the real view, no small quantum attacker wins

A view holds all that the challenger needs. So the attacker and the challenger together are one quantum circuit that
reads a view, and this circuit cannot tell the real view from the ideal one, in which the attacker loses. -/

noncomputable section
namespace ThreeXors.PostQuantum
open Complexity Cryptography Shared.Quantum Shared.Quantum.Interactive

variable {Q : Set QGate} {advice : Advice} {p k c S w : ℕ}

/-- A public key, a punctured key, and a ciphertext for each message. -/
abbrev View (p k c : ℕ) : Type := (Str p × Str k) × (F2 → Str c)

theorem len_view : len (View p k c) = p + k + 2 * c := by simp [ZMod.card]

/-- The probability of the output 1 when the challenger is played from the view v. -/
def playView (A : CCAAttacker Q p c) (dec : Str k → Str c → Option F2) (b : F2) (v : View p k c) : ℝ :=
  A.playWith b v.1.1 v.2 (decryptWith v.2 (dec v.1.2))

variable (hQ : IsUniversal Q) (A : CCAAttacker Q p c) (size : A.size ≤ S) (hS : 0 < S) (allowed : advice.Allows A.start)
  {dec : Str k → Str c → Option F2} (circuit : HasCirc (fun x : Str k × Str c => dec x.1 x.2) w) (short : p + k + c < w)
include hQ size hS allowed circuit short

/-- The whole game is one quantum distinguisher. -/
theorem game_is_distinguisher (b : F2) :
    ∃ D : View p k c → Law F2, HasQCirc Q advice D (128 * S ^ 2 * (13 * w)) ∧
      ∀ v, (D v).pr (· = 1) = playView A dec b v := by
  -- To encrypt, the challenger selects one of the two ciphertexts.
  have ciphertext (m : F2) : IsProj fun v : View p k c => v.2 m := (IsProj.apply m).comp IsProj.id.snd
  have select := ((IsProj.id (α := View p k c × F2)).snd.hasCirc (s := 0)).ite
    (((ciphertext 1).comp IsProj.id.fst).hasCirc (s := 0)) (((ciphertext 0).comp IsProj.id.fst).hasCirc (s := 0))
  have encrypt : HasCirc (fun x : View p k c × F2 => x.1.2 x.2) (13 * w) := by
    refine (select.congr fun x => ?_).mono ?_
    · rcases F2.eq_zero_or_one x.2 with h | h <;> simp [h]
    · simp only [len_fun, len_F2, Fintype.card_fin]
      omega
  -- To decrypt, it compares with both, and otherwise uses the punctured key.
  have others := hasCirc_override (dec := fun v : View p k c => dec v.1.2) (ciphertext 1) (some 1)
    (circuit.comp_proj (f := fun x : View p k c × Str c => (x.1.1.2, x.2)) (by fun_prop))
  have decrypt := hasCirc_override (dec := fun (v : View p k c) y => if y = v.2 1 then some 1 else dec v.1.2 y)
    (ciphertext 0) (some 0) others
  exact A.exists_distinguisher (V := View p k c) (pk := fun v => v.1.1) (ct := fun v => v.2)
    (dec := fun v => decryptWith v.2 (dec v.1.2)) hQ.isUnitary hQ.contains size hS allowed b
    IsProj.id.fst.fst.hasCirc encrypt (decrypt.mono (by omega)) (by rw [len_view]; omega)

/-- **The real game is secure** if the real view looks like an ideal one. -/
theorem real_view_is_secure {real ideal : Law (View p k c)} {ε η : ℝ}
    (close : QIndist Q advice (128 * S ^ 2 * (13 * w)) ε real ideal)
    (interchangeable : (ideal.map fun v => (v.1, fun m => v.2 (m + 1))) = ideal)
    (unguessable : ∀ guess : (Str p × Str k) × Str c → Str c, (ideal.pr fun v => guess (v.1, v.2 0) = v.2 1) ≤ η) :
    |real.ex (playView A dec 0) - real.ex (playView A dec 1)| ≤ 2 * ε + 12 * (S * η) := by
  -- In each of the two games, switch to the ideal view, where they are close.
  have switch (b : F2) : |real.ex (playView A dec b) - ideal.ex (playView A dec b)| ≤ ε := by
    obtain ⟨D, small, plays⟩ := game_is_distinguisher hQ A size hS allowed circuit short b
    simpa only [advantage, Law.pr_bind, plays] using close D small
  have secure : |ideal.ex (playView A dec 0) - ideal.ex (playView A dec 1)| ≤ 12 * (S * η) :=
    ideal_view_is_secure A hQ.isUnitary (isState_of_allows allowed) size (fun keys : Str p × Str k => keys.1)
      (fun keys => dec keys.2) ideal interchangeable unguessable
  obtain ⟨_, _⟩ := abs_le.1 (switch 0)
  obtain ⟨_, _⟩ := abs_le.1 (switch 1)
  obtain ⟨_, _⟩ := abs_le.1 secure
  exact abs_le.2 ⟨by linarith, by linarith⟩

end ThreeXors.PostQuantum
