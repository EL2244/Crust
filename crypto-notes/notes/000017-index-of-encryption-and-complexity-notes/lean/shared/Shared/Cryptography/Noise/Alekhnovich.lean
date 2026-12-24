import Shared.Cryptography.Noise.Reductions
import Shared.Probability.Concentration.Binomial
import Shared.Probability.Fourier.Bias

/-!
# Alekhnovich's encryption scheme at one length

The public key is `(A, b = A s + e)`. The sender publishes a noisy combination of the rows of `(A | b)` and adds the message
to its last bit. All secrets and errors are sparse. The matrix cancels in decryption, and what is left on the message is
a sum of inner products of sparse vectors, which is 0 more often than not.
-/

noncomputable section
namespace Cryptography
open Complexity Matrix Noise NoisyEquations

/-- The scheme with an `n × n` matrix and the noise rate `η`. -/
def alekhnovich (n : ℕ) (η : ℝ) : Encryption (Matrix (Fin n) (Fin n) F2 × Str n) (Str n) F2 (Str n × F2) where
  gen := (unif (Matrix (Fin n) (Fin n) F2)).bind fun A => (bernoulliBits (Fin n) η).bind fun s =>
    (bernoulliBits (Fin n) η).map fun e => ((A, A *ᵥ s + e), s)
  enc pk m := (bernoulliBits (Fin n) η).bind fun z => (bernoulliBits (Fin n) η).bind fun e => (bernoulliBit η).map fun d =>
    (pk.1ᵀ *ᵥ z + e, pk.2 ⬝ᵥ z + d + m)
  dec s c := some (c.2 + s ⬝ᵥ c.1)

namespace Alekhnovich
variable {n S T : ℕ} {η ε : ℝ}

/-! ## Correctness -/

theorem dec_eq (A : Matrix (Fin n) (Fin n) F2) (s e z e' : Str n) (d m : F2) :
    (A *ᵥ s + e) ⬝ᵥ z + d + m + s ⬝ᵥ (Aᵀ *ᵥ z + e') = m + (e ⬝ᵥ z + (s ⬝ᵥ e' + d)) := by
  rw [add_dotProduct, dotProduct_add, dotProduct_mulVec s, vecMul_transpose]
  linear_combination LinearBits.add_self ((A *ᵥ s) ⬝ᵥ z)

/-- The bias of the inner product of two sparse vectors. -/
theorem bias_innerProduct (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    ((bernoulliBits (Fin n) η).ex fun x => (bernoulliBits (Fin n) η).ex fun y => bitSign (x ⬝ᵥ y)) = (1 - 2 * η ^ 2) ^ n :=
  calc _ = ((bernoulliBits (Fin n) η).map hammingNorm).ex fun w => (1 - 2 * η) ^ w :=
        (bernoulliBits (Fin n) η).ex_congr (bias_bernoulli h0 h1)
    _ = _ := by
      rw [bernoulli_map_hammingNorm h0 h1, ex_binomial_pow h0 h1, Fintype.card_fin]
      exact congrArg (· ^ n) (by ring)

theorem correct (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (alekhnovich n η).Correct (1 / 2 - (1 - 2 * η ^ 2) ^ (2 * n) * (1 - 2 * η) / 2) := fun m => by
  have wrong (x : F2) : (if some (m + x) ≠ some m then 1 else 0 : ℝ) = 1 / 2 - bitSign x / 2 := by
    rcases F2.eq_zero_or_one x with rfl | rfl <;> norm_num
  simp only [Encryption.error, Law.pr_eq]
  simp only [alekhnovich, Law.ex_bind, Law.ex_map, dec_eq, wrong, bitSign_add, Law.ex_sub, Law.ex_const, Law.ex_div_const,
    Law.ex_const_mul, Law.ex_mul_const, bias_innerProduct h0 h1, ex_bernoulliBit_bitSign h0 h1]
  rw [two_mul n, pow_add, mul_assoc]

/-! ## Security

The assumption is LPN with `n + 1` equations and a sparse secret of `n` bits. -/

variable (h : DecisionHard ⟨unif _, bernoulliBits (Fin n) η, bernoulliBits (Fin (n + 1)) η⟩ T ε)
include h

/-- The public key looks uniform. -/
theorem key_indist : (alekhnovich n η).gen.map Prod.fst ≈[T, ε] unif _ := by
  have key := h.restrict (Fin.castSucc_injective n)
  have noise : (bernoulliBits (Fin (n + 1)) η).map (· ∘ Fin.castSucc) = bernoulliBits (Fin n) η :=
    Law.pi_map_comp (fun _ => bernoulliBit η) (Fin.castSucc_injective n)
  simp only [restrict, noise, unif_map, law_submatrix (Fin.castSucc_injective n) Function.injective_id] at key
  rw [← unif_prod_unif]
  exact key

/-- Under a uniform key, a ciphertext is an LPN instance whose matrix is the transposed key. -/
theorem ciphertext_indist (m : F2) :
    ((unif _).bind fun pk => ((alekhnovich n η).enc pk m).map fun c => (pk, c)) ≈[T, ε] unif _ := by
  let key (B : Matrix (Fin (n + 1)) (Fin n) F2) := (of fun i (j : Fin n) => B j.castSucc i, fun i => B (.last n) i)
  have uniformKey : law key = unif _ :=
    law_additive (fun _ _ => rfl) fun p => ⟨of (Fin.snoc (fun j i => p.1 i j) p.2), by ext <;> simp [key]⟩
  have uniformText : (law fun y : Str (n + 1) => (fun j : Fin n => y j.castSucc, y (.last n) + m)) = unif _ :=
    law_bijective (Function.bijective_iff_has_inverse.2 ⟨fun c => Fin.snoc c.1 (c.2 - m),
      fun y => by simp only [add_sub_cancel_right]; exact Fin.snoc_init_self y, fun c => by simp⟩)
  have free : IsProj key := .prodMk (isProj_matrix fun _ _ => isProj_entry .id _ _) (.pi fun _ => isProj_entry .id _ _)
  refine (congrArg₂ (Indist T ε) ?_ ?_).mp (Indist.map_shift h
    (f := fun p => (key p.1, fun j : Fin n => p.2 j.castSucc, p.2 (.last n) + m))
    (.prodMk (free.comp IsProj.id.fst).isShift (by fun_prop)))
  · rw [← uniformKey]
    simp only [sample_eq, bernoulliBits, Law.iid, Law.pi_finSnoc (n := n), Law.bind_map, Law.map_map, Pi.add_apply,
      Fin.snoc_castSucc, Fin.snoc_last]
    rfl
  · rw [← unif_prod_unif, ← uniformKey, ← uniformText]
    rfl

theorem view_indist (size : S + 2 * (n + 1) ^ 2 ≤ T) (m : F2) : ((alekhnovich n η).view fun _ => m) ≈[S, ε + ε] unif _ := by
  let coins := (bernoulliBits (Fin n) η).prod ((bernoulliBits (Fin n) η).prod (bernoulliBit η))
  let enc (c : Str n × Str n × F2) (pk : Matrix (Fin n) (Fin n) F2 × Str n) :=
    (pk, pk.1ᵀ *ᵥ c.1 + c.2.1, pk.2 ⬝ᵥ c.1 + c.2.2 + m)
  have circ (c) : HasCirc (enc c) (2 * (n + 1) ^ 2) := by
    have p := IsProj.id (α := Matrix (Fin n) (Fin n) F2 × Str n)
    have const {Y : Type} [Bits Y] (y : Y) := (IsProj.const (α := Matrix (Fin n) (Fin n) F2 × Str n) y).hasCirc (s := 0)
    have transposed : IsProj fun pk : Matrix (Fin n) (Fin n) F2 × Str n => pk.1ᵀ :=
      isProj_matrix fun i j => isProj_entry p.fst j i
    have first := ringCirc_F2.addVec (ringCirc_F2.mulVec (transposed.hasCirc (s := 0)) (const c.1)) (const c.2.1)
    have last := ((ringCirc_F2.dotProduct (p.snd.hasCirc (s := 0)) (const c.1)).add (const c.2.2)).add (const m)
    have all := (p.hasCirc (s := 0)).prodMk (first.prodMk last)
    exact all.mono (by simp only [Fintype.card_fin, len_F2]; linarith [n.zero_le])
  have swap (μ : Law _) : (coins.bind fun c => μ.map (enc c)) = μ.bind fun pk => ((alekhnovich n η).enc pk m).map (pk, ·) :=
    coins.bind_comm μ fun c pk => .pure (enc c pk)
  have newKey := Indist.bind coins fun c => (key_indist h).map (circ c) size
  rw [swap, swap] at newKey
  exact newKey.trans ((ciphertext_indist h m).mono (by omega) le_rfl)

theorem hides (size : S + 2 * (n + 1) ^ 2 ≤ T) : (alekhnovich n η).Hides S (4 * ε) := fun m m' =>
  ((view_indist h size m).trans (view_indist h size m').symm).mono le_rfl (by linarith)

end Alekhnovich
end Cryptography
