import OneHardCode.Hinting.Threshold
import OneHardCode.Hinting.Powers
import OneHardCode.Rules.Circuits
import Shared.Cryptography.OneWay.GoldreichLevin

/-! # From a key that is hard to find to a hidden bit

The circuit gets one more output, a public bit plus a public inner product with the key. Goldreich and Levin's theorem hides it. -/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Cryptography Fintype

variable {M k S size gates : ℕ} {ε : ℝ}

/-- The theorem of Goldreich and Levin, for circuits that are measured by their AND gates. -/
theorem near_innerProduct {Y : Type} [AddCommGroup Y] [Module F2 Y] [Finite Y] {μ : Law (Y × Str M)}
    (hard : ∀ n finder, Ands finder n → (μ.pr fun p => finder p.1 = p.2) ≤ (n + 1) * ε) (two : 2 ≤ S) (hY : dim Y ≤ S) (hM : M ≤ S)
    (small : (S ^ 40 : ℕ) * ε ≤ 1) :
    (μ.bind fun p => law fun r : Str M => ((p.1, r), r ⬝ᵥ p.2)) ∼[1 / S]
      μ.bind fun p => (unif (Str M)).bind fun r => law fun b : F2 => ((p.1, r), b) := by
  let _ : Bits Y := Bits.comap (coords Y)
  have : LinearBits Y :=
    { inj := fun _ _ h => (coords Y).injective (Faithful.inj h)
      bit_add := fun i x y => (congrArg (bit (α := Fin (dim Y) → F2) i) (map_add (coords Y) x y)).trans (LinearBits.bit_add ..)
      surj := fun v => (LinearBits.surj (α := Fin (dim Y) → F2)).comp (coords Y).surjective v }
  have hε : 0 ≤ ε := by simpa using (μ.pr_nonneg _).trans (hard 0 _ (.of_affine (.const 0)))
  have unpredictable (s) : Unpredictable μ s ((s + 1) * ε) := fun finder h => hard s finder (.of_hasCirc h)
  have length : len Y ≤ S := finrank_eq_len.symm.trans_le hY
  refine Near.of_indist ((unpredictable _).innerProduct (s := 2 * S * (S + S + 1 + S)) (M := 2 * S) (by omega)) (by omega)
    (Nat.mul_le_mul_left _ (by simp; omega)) ?_
  have bound : 2 * S * (2 * (M * (2 * S) ^ 2 + 1) * (glSize M (2 * S * (S + S + 1 + S)) (2 * S) + 1)) ≤ S ^ 40 := by
    unfold glSize
    powers two
  have := (mul_le_mul_of_nonneg_right (Nat.cast_le.2 bound) hε).trans small
  have pos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have half : 1 / (2 * S : ℝ) * S = 1 / 2 := by field_simp
  rw [glError, card_fin, le_div_iff₀ pos]
  push_cast at this ⊢
  linarith

/-- **A hinting circuit.** A public circuit computes a bit and the active labels from a hidden key. The bit stays hidden from
someone who sees the circuit and the table of all labels. -/
inductive HintingCircuit (M k gates : ℕ) (ε : ℝ) : Prop
  | intro (P : Type) [AddCommGroup P] (hidden : P × Str M → F2) (out : P × Str M → Fin M × Fin k → F2) (μ : F2 → Law (P × Str M))
    (ands : Ands (fun p => (hidden p, out p)) gates) (correct : ∀ τ, ∀ p ∈ (μ τ).support, hidden p = τ)
    (hides : ((μ 0).bind (withTable out)).map Prod.fst ∼[ε] ((μ 1).bind (withTable out)).map Prod.fst)

/-- Publish a uniform `r` and the bit `r ⬝ᵥ key + τ`. -/
theorem OneWayHints.hintingCircuit {δ : ℝ} (h : OneWayHints M k size ε) (two : 2 ≤ S) (large : size + M * k * 2 ≤ S) (hM : M ≤ S)
    (small : (S ^ 40 : ℕ) * ε ≤ 1) (cost : M + size ≤ gates) (error : 1 / S + 1 / S ≤ δ) : HintingCircuit M k gates δ := by
  obtain ⟨P, out, ρ, short, ands, hard⟩ := h
  have near (τ : F2) := (near_innerProduct hard two (by simp; omega) hM small).map fun q => ((q.1.1.1, q.1.2, q.2 + τ), q.1.1.2)
  refine ⟨P × Str M × F2, fun p => p.1.2.1 ⬝ᵥ p.2 + p.1.2.2, fun p => out (p.1.1, p.2),
    fun τ => ρ.bind fun p => law fun r : Str M => ((p.1, r, r ⬝ᵥ p.2 + τ), p.2), ?_,
    fun τ => always_bind fun p _ => always_map fun r _ => add_add_cancel_left _ _,
    ((((near 0).congr rfl ?_).trans (near 1).symm).congr ?_ ?_).mono error⟩
  · exact (((Ands.sum Finset.univ fun i => (Ands.affine fun p : (P × Str M × F2) × Str M => p.1.2.1 i).mul
      (.affine fun p => p.2 i)).add (.affine fun p => p.1.2.2)).pair (ands.pre fun p => (p.1.1, p.2))).mono (by simpa using cost)
  · simp only [Law.bind_map _ _ (fun q : ((P × _) × Str M) × F2 => _), law_map, add_zero]
    exact Law.bind_congr _ fun p => Law.bind_congr _ fun r => (law_shift 1 fun b : F2 => ((p.1.1, r, b), p.1.2)).symm
  all_goals unfold withTable; rearrange

end OneHardCode.Hinting
