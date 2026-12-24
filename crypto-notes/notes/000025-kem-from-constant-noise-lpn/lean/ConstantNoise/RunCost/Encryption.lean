import ConstantNoise.RunCost.Compress
import ConstantNoise.RunCost.Programs
import ConstantNoise.Simulation.Simulator

/-! # The cost of keys, noisy parities and encryptions

The product M S, by the method of the four Russians, is the larger part of the 2^36 that a challenge costs. A true
encryption costs about 2^40.5, because it has to compress where a challenge only runs Sim. -/

noncomputable section
namespace ConstantNoise
open Complexity Parameters

theorem len_keyMatrix : len KeyMatrix = 1392640 * 4032 := by count_bits; rw [L_eq, n_eq, k_eq]

/-- The product M S, with the rows of S cut into 252 groups of 16. -/
theorem computes_parities : Computes (fun p : KeyMatrix × Secrets => parities p.1 p.2) (44 * 10 ^ 9) := by
  obtain ⟨row⟩ : Nonempty (Fin 252 × Fin 16 ≃ Fin k) := ⟨Fintype.equivOfCardEq (by simp [k_eq])⟩
  refine .of_program (program% (M, S) =>
    let product ← Computes.combinations (V := Str 64) (ι := Fin (n + L)) 252 16 (by omega)
      at (fun g j r => S r (row (g, j)), fun i g j => M i (row (g, j)))
    return product) ?_ fun p => funext₂ fun i r => ?_
  · count_bits
    rw [L_eq, n_eq]
    norm_num
  · simp only [parities, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← row.sum_comp, Fintype.sum_prod_type]

theorem computes_symbols : Computes symbols 900 := by
  have upperPart (g : Fin 6) := Computes.table (reedSolomon · g) 30 10 (by count_bits; omega)
  exact .of_program (program% (lower, values) =>
    let last ← computes_total at lower
    let upper ← Computes.pi upperPart at values
    return fun g => reread ((Fin.snoc lower last : Fin 6 → Str 20) g, upper g)) (by count_bits; omega)

theorem computes_messageInput : Computes (fun p : Str 256 × Salt × Message => messageInput p.1 p.2.1 p.2.2) 900 :=
  .of_program (program% (h, salt, m) =>
    let v ← computes_symbols at m
    return reread (h, salt, fun g => (reread (v g) : Str 32))) le_rfl

theorem computes_addCodeword : Computes (fun p : Body × InnerCode × Message => p.1 + codeword p.2.1 p.2.2) (2 * 10 ^ 8) := by
  have entry (j : Fin L) (r : Fin 64) : Computes (fun p : InnerCode × (Fin 6 → Symbol) => p.1 j r ⬝ᵥ p.2 j.divNat) (2 * 30) :=
    (Binary.hasCirc_dot (by fun_prop) (by fun_prop)).computes
  refine .of_program (program% (Z, ℓ, m) =>
    let v ← computes_symbols at m
    let rows ← Computes.pi fun j => Computes.pi (entry j) at (ℓ, v)
    let sum ← computes_plus at (Z, Fin.append 0 rows)
    return sum) ?_
  rw [len_body, Fintype.card_fin, Fintype.card_fin, L_eq]
  norm_num

/-- Step 3 of Enc. -/
theorem computes_compressedBody :
    Computes (fun p : KeyMatrix × Message × Randomness => compressedBody p.1 p.2.1 p.2.2) (1582 * 10 ^ 9) :=
  .of_program (program% (M, m, ℓ, S, ω, coins) =>
    let product ← computes_parities at (M, S)
    let Z ← computes_addCodeword at (product, ℓ, m)
    let y ← computes_compress at (ω, coins, Z)
    return y) (by norm_num)

theorem samples_noisyParities : Samples noisyParities (45 * 10 ^ 9) := by
  refine .of_program (program% M =>
    let S ← Samples.uniform Secrets at ()
    let E ← Samples.pi fun _ : Fin (n + L) => Samples.noise (α := Unit) (Fin 64) at ()
    let product ← computes_parities at (M, S)
    let Z ← computes_plus at (product, E)
    return Z) ?_
  count_bits
  rw [L_eq, n_eq, k_eq]
  norm_num

/-- A secret set is drawn as the first `w` values of a uniform permutation. -/
theorem samples_honestKey : Samples (fun _ : Unit => honestKey) (21 * 10 ^ 9) := by
  have : NeZero w := ⟨by rw [w_eq]; omega⟩
  have small : n ≤ 2 ^ 21 := by rw [n_eq]; omega
  have first := Fin.castLE_injective w_le_n
  refine .of_program (program% _ =>
    let A ← Samples.uniform (Fin n → Str k) at ()
    let x ← Samples.pi fun _ : Fin L => Samples.permutation (α := Unit) small first at ()
    let syndromes ← Computes.sums w at (A, x)
    return Fin.append A syndromes) ?_ fun _ => Law.bind_congr _ fun A => ?_
  · have short := len_fin_le small
    generalize len (Fin n) = bits at short
    count_bits
    rw [L_eq, n_eq, k_eq, w_eq]
    omega
  · rw [uniformSets, uniformSet_eq_image first, Law.iid, Law.pi_map, Law.map_map]
    refine Law.map_congr_support _ fun rows mem => congrArg (Fin.append A) (funext fun j => ?_)
    obtain ⟨π, e⟩ := mem_support_law.1 (Law.mem_support_pi.1 mem j)
    exact Finset.sum_image (e ▸ (π.injective.comp first).injOn)

end ConstantNoise
