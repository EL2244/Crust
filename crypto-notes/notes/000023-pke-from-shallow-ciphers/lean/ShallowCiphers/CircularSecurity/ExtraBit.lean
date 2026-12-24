import ShallowCiphers.CircularSecurity.GeneralizedHints

/-! # A key and one more hidden bit

The familiar forms of circular security are generalized hint problems (Lemma 9.17). In each case the hidden bits are
one bit b followed by a uniform key, and an instance looks the same for both values of b. So no solver finds b.

The paper's lemma goes on to the universal problem. That step is not needed here, since the scheme starts from the
generalized one. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter

/-- If a random parameter and a random key make the instance look like D, whatever the extra bit is, then a solver has no
more advantage than a distinguisher. -/
theorem HintSolved.advantage_le {R Ω : Type} [Bits R] {k L Z : ℕ} {ε η : ℝ} {ψ : R × Str (k + 1) → Fin (k + 1) → Str L}
    (h : HintSolved ψ 0 Z η) (coins : Law Ω) (parameter : Ω → R) (key : Ω → Str k) (D : Law _)
    (close : ∀ b, (coins.bind fun ω =>
      (planted (ψ (parameter ω, Fin.cons b (key ω))) (Fin.cons b (key ω))).map fun Y => (parameter ω, Y)) ≈[Z, ε] D) :
    η ≤ ε :=
  sub_nonpos.1 <| Solved.advantage_nonpos <|
    Solved.of_mixture h (fun _ => coins) (fun b ω => (parameter ω, Fin.cons b (key ω))) (fun _ _ => rfl) close

/-- Maps of polynomial size that hide the extra bit at the exponent γ make the generalized hint problem hard at every
smaller exponent. -/
theorem generalized_of_extra_bit {γ γ' : ℝ} {c : ℕ} (one_lt : 1 < γ') (gap : γ' < γ)
    (hides : ∀ᶠ m : ℕ in atTop, ∃ r ≤ m ^ c, ∃ ψ : Str r × Str (m + 1) → Fin (m + 1) → Str m,
      HasCirc ψ (m ^ c) ∧ ∀ η, HintSolved ψ 0 (expSize γ m.log2) η → η ≤ 1 / expSize γ m.log2) :
    GeneralizedHintProblemIsHard γ' := by
  refine ⟨c + 2, ?_⟩
  have room : ∀ᶠ m : ℕ in atTop, m + 1 ≤ m ^ (c + 2) ∧ expSize γ' m.log2 < expSize γ m.log2 := by growth
  filter_upwards [hides, room, eventually_ge_atTop 1] with m ⟨r, short, ψ, size, hides⟩ ⟨few, smaller⟩ pos
  have poly : m ^ c ≤ m ^ (c + 2) := Nat.pow_le_pow_right pos (by omega)
  exact ⟨r, m + 1, ψ, 0, by omega, short.trans poly, few, size.mono poly, fun solved =>
    (hides _ (solved.mono smaller.le le_rfl)).not_gt <|
      one_div_lt_one_div_of_lt (Nat.cast_pos.2 (expSize_pos ..)) (Nat.cast_lt.2 smaller)⟩

end ShallowCiphers
