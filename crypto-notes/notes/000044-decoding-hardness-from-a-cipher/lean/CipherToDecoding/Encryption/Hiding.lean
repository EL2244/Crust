import CipherToDecoding.Definitions
import CipherToDecoding.Encryption.Codewords
import Shared.Cryptography.Noise.Blocks

/-!
# Alekhnovich's scheme hides the message

Decoding is used twice. The public key is a noisy codeword, so it can be replaced by a uniform matrix. An encryption of
0 is then a noisy word of the code that has this matrix as its parity checks, so it looks uniform too.
-/

noncomputable section
namespace CipherToDecoding.Alekhnovich
open Complexity Cryptography Matrix Noise

variable {n w S T : ℕ} {ε : ℝ}

abbrev PublicKey (n : ℕ) : Type := Matrix (Fin (2 * n)) (Fin n) F2 × Str (2 * n)

/-- The `n + 1` columns of a public key, as parity checks. -/
def checks : PublicKey n ≃ Matrix (Option (Fin n)) (Fin (2 * n)) F2 where
  toFun key := of fun j i => j.elim (key.2 i) (key.1 i)
  invFun H := (of fun i j => H (some j) i, H none)
  left_inv _ := rfl
  right_inv H := by ext (_ | j) i <;> rfl

theorem enc_zero (key : PublicKey n) :
    (alekhnovichScheme n w).enc key 0 = noisyCodeword (checks key) (fixedWeight (2 * n) w) := by
  have dual (y) : checks key *ᵥ y = 0 ↔ y ᵥ* key.1 = 0 ∧ y ⬝ᵥ key.2 = 0 := by
    rw [funext_iff, Option.forall, and_comm, ← mulVec_transpose, funext_iff, dotProduct_comm]
    rfl
  simp only [alekhnovichScheme, ite_true, noisyCodeword, dual]

/-- A public key drawn from `keys`, with an encryption of `m`. -/
def viewUnder (w : ℕ) (keys : Law (PublicKey n)) (m : F2) : Law (PublicKey n × Str (2 * n)) :=
  keys.bind fun key => ((alekhnovichScheme n w).enc key m).map (key, ·)

/-- A circuit can encrypt, so indistinguishable keys give indistinguishable views. -/
theorem indist_viewUnder {keys keys' : Law (PublicKey n)} (h : keys ≈[T, ε] keys') (pos : 0 < n)
    (size : S + 28 * (2 * n) ^ 5 ≤ T) : viewUnder w keys 0 ≈[S, ε] viewUnder w keys' 0 := by
  have view (keys : Law (PublicKey n)) : viewUnder w keys 0 = (unif _).bind fun u =>
      (fixedWeight (2 * n) w).bind fun e => keys.map fun key => (key, solve (checks key) 0 u + e) :=
    Law.ext' fun φ => by
      simp only [viewUnder, enc_zero, noisyCodeword, ← law_solve_zero, Law.ex_bind, Law.ex_map, ex_law,
        Law.ex_comm _ keys]
  have wiring : IsProj (checks : PublicKey n → _) := isProj_matrix fun j i => by
    cases j
    exacts [(IsProj.apply i).comp IsProj.id.snd, isProj_entry IsProj.id.fst _ _]
  rw [view, view]
  refine .bind _ fun u => .bind _ fun e => ?_
  have codeword := (hasCirc_solve (R := Option (Fin n)) (N := 2 * n) (by simp; omega) (by simp) u).comp_proj
    (wiring.prodMk (.const 0))
  refine h.map ((IsProj.id.hasCirc (s := 0)).prodMk
    (ringCirc_F2.addVec codeword ((IsProj.const e).hasCirc (s := 0)))) ?_
  have := Nat.le_self_pow (n := 5) nofun (2 * n)
  rw [Fintype.card_fin]
  omega

/-- Under a uniform key, an encryption of 0 looks uniform. -/
theorem viewUnder_unif (h : (syndromeDecoding (n + 1) (fixedWeight (2 * n) w)).map Prod.fst ≈[T, ε] unif _)
    (pos : 0 < n) (size : S + 27 * (2 * n) ^ 5 ≤ T) :
    viewUnder w (unif (PublicKey n)) 0 ≈[S, ε + 2 / 2 ^ n] unif _ := by
  rw [syndromeDecoding_map_fst] at h
  have fewer : noisySample (fixedWeight (2 * n) w) id (fun _ => (0 : Option (Fin n) → F2)) ≈[T, ε] unif _ :=
    indist_reindex h (finSuccEquiv n).symm.injective (.refl _)
  have wiring : IsProj (checks.symm : _ → PublicKey n) :=
    .prodMk (isProj_matrix fun _ _ => isProj_entry .id _ _) (.pi fun _ => isProj_entry .id _ _)
  have words := (indist_noisyCodeword fewer (by simp; omega) (by simp) size).map_proj
    ((wiring.comp IsProj.id.fst).prodMk IsProj.id.snd)
  refine ((congrArg₂ (Indist S _) (Law.ext' fun φ => ?_)
    (law_bijective (checks.symm.prodCongr (.refl _)).bijective)).mp words).mono le_rfl (le_of_eq ?_)
  · simp only [viewUnder, enc_zero, Law.ex_bind, Law.ex_map]
    rw [← ex_unif_equiv checks]
    simp only [Equiv.symm_apply_apply]
  · rw [Fintype.card_option, Fintype.card_fin, Fintype.card_fin, two_mul, pow_succ, pow_add,
      mul_div_mul_left _ _ (by positivity)]

/-- The scheme is secure if noisy codewords and syndromes look uniform. -/
theorem hides (codewords : (decoding (2 * n) n w).DecisionHard T ε)
    (syndromes : (syndromeDecoding (n + 1) (fixedWeight (2 * n) w)).map Prod.fst ≈[T, ε] unif _) (pos : 0 < n)
    (size : S + 28 * (2 * n) ^ 5 ≤ T) : (alekhnovichScheme n w).Hides S (4 * (ε + 1 / 2 ^ n)) := by
  have key : (alekhnovichScheme n w).gen.map Prod.fst ≈[T, ε] unif _ := by
    simpa only [NoisyEquations.DecisionHard, NoisyEquations.sample_eq, decoding, unif_prod_unif, alekhnovichScheme,
      Law.bind_map, Law.map_map] using codewords
  have uniform (m) : viewUnder w ((alekhnovichScheme n w).gen.map Prod.fst) m ≈[S, ε + (ε + 2 / 2 ^ n)] unif _ := by
    rcases F2.eq_zero_or_one m with rfl | rfl
    · exact (indist_viewUnder key pos size).trans (viewUnder_unif syndromes pos (by omega))
    · rw [← unif_prod_unif]
      exact (key.prod (.refl _)).mono (by omega) (add_le_add le_rfl (add_nonneg key.nonneg (by positivity)))
  exact fun m m' => ((uniform m).trans (uniform m').symm).mono le_rfl (le_of_eq (by ring))

end CipherToDecoding.Alekhnovich
