import UnconditionalEncryption.Degree.Bias

/-!
# From the pad to one parity of the pad

A uniform pad would hide the message perfectly. Expand the adversary's answer in the characters of the pad: the constant term
is what she would achieve against a uniform pad, so her advantage comes from one of the others.
-/

noncomputable section
namespace UnconditionalEncryption
open Finset Cube

/-- Let `g β r ω` be the answer when message `β` is masked with `r`. If the answer under the true pad is correlated with `β`,
then the answer under some fixed pad is correlated with a parity of the true one. -/
theorem exists_parity_of_pad {Ω : Type} {ℓ : ℕ} (μ : Law Ω) (pad : Ω → Fin ℓ → ZMod 2) (g : ZMod 2 → (Fin ℓ → ZMod 2) → Ω → ℝ)
    (hides : ∀ ω, ((unif _).ex fun r => g 0 r ω) = (unif _).ex fun r => g 1 r ω) {δ : ℝ} (pos : 0 < δ)
    (breaks : δ ≤ (unif (ZMod 2)).ex fun β => μ.ex fun ω => g β (pad ω) ω * bitSign β) :
    ∃ a ≠ 0, ∃ β r, δ / 2 ^ ℓ ≤ |μ.ex fun ω => g β r ω * bitSign (a ⬝ᵥ pad ω)| := by
  let term (a : Fin ℓ → ZMod 2) : ℝ :=
    (unif (ZMod 2)).ex fun β => μ.ex fun ω => coeffAt (fun r => g β r ω) a * bitSign (a ⬝ᵥ pad ω) * bitSign β
  have expansion : δ ≤ ∑ a, term a := by
    simpa only [term, ← Law.ex_sum, ← sum_mul, sum_coeffAt_mul_bitSign] using breaks
  have constant : term 0 = 0 := by simp [term, ex_unif_F2, coeffAt_zero, hides, Law.ex_neg]
  obtain ⟨a, -, large⟩ : ∃ a ∈ univ, δ / 2 ^ ℓ ≤ term a :=
    exists_le_of_sum_le univ_nonempty (le_trans (le_of_eq (by simp; field_simp)) expansion)
  have nonzero : a ≠ 0 := by
    rintro rfl
    exact absurd (large.trans_eq constant) (not_le.2 (by positivity))
  let correlation (β r) : ℝ := μ.ex fun ω => g β r ω * bitSign (a ⬝ᵥ pad ω)
  have average : term a = (unif (ZMod 2 × (Fin ℓ → ZMod 2))).ex fun p => correlation p.1 p.2 * bitSign (a ⬝ᵥ p.2 + p.1) := by
    rw [ex_unif_pair]
    refine Law.ex_congr _ fun β => ?_
    simp only [correlation, coeffAt, ← Law.ex_mul_const]
    rw [Law.ex_comm]
    exact Law.ex_congr _ fun r => Law.ex_congr _ fun ω => by rw [bitSign_add]; ring
  obtain ⟨⟨β, r⟩, best⟩ := (unif (ZMod 2 × (Fin ℓ → ZMod 2))).exists_ex_le fun p =>
    correlation p.1 p.2 * bitSign (a ⬝ᵥ p.2 + p.1)
  exact ⟨a, nonzero, β, r, large.trans ((average.trans_le best).trans ((le_abs_self _).trans_eq (abs_mul_bitSign _ _)))⟩

end UnconditionalEncryption
