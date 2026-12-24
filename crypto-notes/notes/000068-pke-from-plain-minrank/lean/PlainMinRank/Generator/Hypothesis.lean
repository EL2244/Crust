import PlainMinRank.Generator.Program
import PlainMinRank.SingleMatrices.Hypothesis

/-! # The hypothesis of Theorem 24.1, against circuits and against tests -/

noncomputable section
namespace PlainMinRank.Circuits
open Complexity Cryptography

variable {𝒞 : Circuits} {ε ε' : ℝ} {c B t S S' dmin L d : ℕ}

theorem HasProgramGenerator.mono (h : 𝒞.HasProgramGenerator dmin L d S ε) (hS : S' ≤ S) (hε : ε ≤ ε') :
    𝒞.HasProgramGenerator dmin L d S' ε' :=
  let ⟨fits, m, Q, read, P, hm, one, hQ, h⟩ := h
  ⟨fits, m, Q, read, P, hm, one, hQ, h.mono hS hε⟩

/-- The table of the program has at most `t⁴` entries. -/
theorem HasProgramGenerator.programGenerator (h : 𝒞.HasProgramGenerator dmin L d (t ^ 5 * S) ε) (hε : 0 ≤ ε) (large : 42 ≤ t)
    (hd : 2 ^ d ≤ t) : (𝒞.tests S).ProgramGenerator ε dmin L d := by
  obtain ⟨fits, m, Q, read, P, hm, one, hQ, h⟩ := h
  refine ⟨fits, m, Q, read, P, hm, one, hQ, h.near hε (Nat.mul_le_mul_right _ ?_)⟩
  have table := Nat.mul_le_mul (hQ.trans hd) (Nat.mul_le_mul hd (Nat.mul_le_mul hd hd))
  have : len ((Fin Q → Str d → Mat (2 ^ d) (2 ^ d)) × Str (2 ^ dmin)) ≤ t * (t * (t * t)) + t := by
    simpa using Nat.add_le_add table (fits.trans hd)
  linarith [Nat.mul_le_mul_right (t ^ 4) large, Nat.le_self_pow (n := 4) (by omega) t]

/-- There are pads on single matrices, hinting circuits, and a generator whose parameters are small enough for the size `t`. -/
def HasPadsHintsAndGenerator (𝒞 : Circuits) (c B t S : ℕ) (ε : ℝ) : Prop :=
  ∃ ξ dmin M L d, 2 ≤ ξ ∧ 3 ≤ L ∧ B * (ξ ^ 48 * L ^ 4 * d) ≤ Nat.log 2 t ∧
    𝒞.HasPadsAndHints ξ c (Nat.log 2 t) dmin M S ε ∧ 𝒞.HasProgramGenerator dmin L d S ε

namespace HasPadsHintsAndGenerator

theorem mono (h : 𝒞.HasPadsHintsAndGenerator c B t S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : 𝒞.HasPadsHintsAndGenerator c B t S' ε' := by
  obtain ⟨ξ, dmin, M, L, d, hξ, hL, le, h, generator⟩ := h
  exact ⟨ξ, dmin, M, L, d, hξ, hL, le, ⟨h.divisible, h.large, h.fewInputs,
    fun l a low high gain le => (h.pads l a low high gain le).mono hS hε, h.hints.mono hS hε⟩, generator.mono hS hε⟩

theorem symbol_le {ξ N B₀ : ℕ} (hξ : 2 ≤ ξ) (hL : 3 ≤ L) (h : B * (ξ ^ 48 * L ^ 4 * d) ≤ N) (pos : 0 < B₀) (le : B₀ ≤ B) :
    d ≤ N / B₀ :=
  (Nat.le_div_iff_mul_le pos).2 (mul_comm B₀ d ▸ (Nat.mul_le_mul le (Nat.le_mul_of_pos_left d (by positivity))).trans h)

/-- The hinting circuits have few inputs. -/
theorem hints {B₀ : ℕ} (h : 𝒞.HasPadsHintsAndGenerator c B t S ε) (pos : 0 < B₀) (le : B₀ ≤ B) :
    ∃ M ≤ 2 ^ (Nat.log 2 t / B₀), 𝒞.HasHintingCircuits c M (Nat.log 2 t) S ε := by
  obtain ⟨ξ, dmin, M, L, d, hξ, hL, short, h, fits, -⟩ := h
  refine ⟨M, ?_, h.hints⟩
  calc M ≤ _ := (Nat.le_mul_of_pos_left M two_pos).trans h.fewInputs
    _ ≤ 2 ^ dmin := Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)
    _ ≤ _ := fits.trans (Nat.pow_le_pow_right two_pos (symbol_le hξ hL short pos le))

/-- What fools polynomially larger circuits fools the tests. -/
theorem for_tests (h : 𝒞.HasPadsHintsAndGenerator c B t (t ^ (4 * c + 1) * S) ε) (hc : 2 ≤ c) (hB : 0 < B) (pos : 0 < S ∧ 0 < ε)
    (large : 400 ≤ t) : ∃ ξ ρ lam q₀ M L d, 3 ≤ L ∧ B * (ξ ^ 48 * L ^ 4 * d) ≤ Nat.log 2 t ∧
      (𝒞.tests S).PadsAndHints ε ξ c ρ lam (Nat.log 2 t) q₀ M ∧ (𝒞.tests S).ProgramGenerator ε (4 * ρ * q₀) L d := by
  obtain ⟨ξ, dmin, M, L, d, hξ, hL, short, pads, generator⟩ := h
  obtain ⟨q₀, rfl⟩ := pads.divisible
  have hd := (symbol_le hξ hL short hB le_rfl).trans (Nat.div_le_self _ _)
  have ht := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
  exact ⟨ξ, _, _, q₀, M, L, d, hL, short,
    pads.padsAndHints pos.2.le pos.1 hξ hc (((Nat.pow_le_pow_iff_right one_lt_two).1 generator.1).trans hd) ht large,
    (generator.mono (S' := t ^ 5 * S) (Nat.mul_le_mul_right S (Nat.pow_le_pow_right (by omega) (by omega)))
      le_rfl).programGenerator pos.2.le (by omega) ((Nat.pow_le_pow_right two_pos hd).trans ht)⟩

end HasPadsHintsAndGenerator
end PlainMinRank.Circuits
