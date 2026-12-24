import DecodingToLWE.Attackers.Basic
import DecodingToLWE.Attackers.Compile

/-! # One proof for classical and quantum attackers (Section 13)

The reductions are programs, and the statements are about Boolean or quantum circuits. Let the programs call such circuits as
subroutines. Then the two notions of hardness agree up to a fixed polynomial: a circuit is a program with one call, and a program
compiles to a mixture of circuits, the best of which does at least as well. The reductions never look inside a subroutine, so
Proposition 13.2 needs no second pass through the lemmas.

* `QuantumCircuits`, `Model`: attackers of either kind can run Boolean circuits, and can be composed.
* `Mixtures`, `Calls`: so a circuit that has random advice and calls attackers is a mixture of attackers (Lemma 13.3).
* `UnarySize`, `Cells`, `Steps`, `Compile`: a program is such a circuit.
* `Basic`, `Hybrids`: the rules of indistinguishability, for the last steps of the proof, which work directly with circuits.
* `ChosenPlaintexts`, `QuantumChosenPlaintexts`: the game for encryption, which is interactive and is treated separately. -/

noncomputable section
namespace DecodingToLWE
open Complexity Cryptography
variable {𝒜 : Attackers} {X Y : Type} [Layout X] [Bits X] [Layout Y] [Bits Y] {s t K S L : ℕ}

/-- The problem of finding `y` from `x`, for `(x, y)` drawn from `μ`. -/
def finding {X Y : Type} (μ : Law (X × Y)) : Search X Y Y := ⟨μ, fun _ y answer => answer = y⟩

namespace Attackers

/-- An attacker is a program. -/
theorem Computes.prog {f : X → Law Y} (h : 𝒜.Computes f S) (input : UnarySize X s) (output : UnarySize Y t)
    (size : s + t + S + 1 ≤ L) : Prog (@attackOps 𝒜.subroutines L) f L :=
  .prim (.inr ⟨_, _, s, t, S, input, output, h, size⟩)

private theorem smaller (two : 2 ≤ K) : ((K ^ 100 : ℕ) : ℝ)⁻¹ ≤ (K : ℝ)⁻¹ := inv_le_inv_nat (by omega) (by poly)

/-- From programs to circuits, for a decision problem. The number `K` bounds the size of an instance. -/
theorem indist_of_programHard {P : Decision X} (input : UnarySize X s) (two : 2 ≤ K) (size : s ≤ K)
    (h : letI := 𝒜.subroutines; ProgramHard P.adv (K ^ 100)) : 𝒜.Indist P.real P.random K (1 / K) := by
  refine indist_iff.2 fun D hD => ?_
  have asBool : IsProj fun b : F2 => decide (b = 1) := fun _ =>
    .inl ⟨(), funext (by decide : ∀ b : F2, b = if decide (b = 1) then 1 else 0)⟩
  have bound := (h _ ((hD.comp (.of_circ (asBool.hasCirc (s := 0)))).prog input .bool
    (by rw [len_F2, len_bool]; poly))).trans (smaller two)
  simpa [Decision.adv, advantage, Law.bind_pure_comp] using bound

/-- From circuits to programs, for a decision problem. -/
theorem programHard_of_indist {P : Decision X} (input : UnarySize X s) (two : 2 ≤ K) (size : s ≤ K)
    (h : 𝒜.Indist P.real P.random (K ^ 100) (1 / (K ^ 100 : ℕ))) : letI := 𝒜.subroutines; ProgramHard P.adv K := by
  intro D hD
  obtain ⟨ρ, law⟩ := hD.mixture input .bool two size two
  have each (A : {A : X → Law Bool // 𝒜.Computes A (K ^ 70)}) : P.adv A.1 ≤ (K : ℝ)⁻¹ := by
    have asBit : IsProj fun b : Bool => if b then (1 : F2) else 0 := fun _ => .inl ⟨(), rfl⟩
    have bound := indist_iff.1 h _ ((A.2.comp (.of_circ (asBit.hasCirc (s := 0)))).mono (by rw [len_F2, len_bool]; poly))
    rw [one_div] at bound
    simpa [Decision.adv, advantage, Law.bind_pure_comp] using bound.trans (smaller two)
  have average (μ : Law X) : (μ >>= D).pr (· = true) = ρ.ex fun A => (μ >>= A.1).pr (· = true) := by
    rw [funext law]; exact Law.ex_comm _ _ _
  rw [Decision.adv, average, average]
  exact ρ.abs_ex_sub_le_const each

/-- From circuits to programs, for a search problem. -/
theorem programHard_of_unpredictable {μ : Law (X × Y)} (input : UnarySize X s) (output : UnarySize Y t) (two : 2 ≤ K) (hs : s ≤ K)
    (ht : t ≤ K) (h : 𝒜.Unpredictable μ (K ^ 100) (1 / (K ^ 100 : ℕ))) :
    letI := 𝒜.subroutines; ProgramHard (finding μ).adv K := by
  intro D hD
  obtain ⟨ρ, law⟩ := hD.mixture input output two hs ht
  have average : (finding μ).adv D = ρ.ex fun A => (finding μ).adv A.1 := by rw [funext law]; exact Law.ex_comm _ _ _
  rw [one_div] at h
  exact average.trans_le (ρ.ex_le_const fun A => (h.success_le (A.2.mono (by poly))).trans (smaller two))

end Attackers
end DecodingToLWE
