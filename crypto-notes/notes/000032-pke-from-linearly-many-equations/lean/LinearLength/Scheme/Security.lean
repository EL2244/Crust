import LinearLength.Background.Field
import LinearLength.Scheme.Security.OneBlock
import LinearLength.Statements.Sections

/-!
# Security before amplification (Proposition 4.3)

Uniform right-hand sides are noisy ones at the noise rate `1`. So we give the key and the ciphertext a noise rate each,
and go from an encryption of `0` to an encryption of `1` in three steps:

    (η, η)  ≈  (1, η)  ≈  (1, 1)  ≈  (η, 1).

The first and the last step use the assumption on `Hkey`. In between, the key is uniform, so the equations of the
ciphertext have random coefficients and the assumption on `Hct` applies.
-/

noncomputable section

namespace LinearLength
open Complexity Cryptography

variable {F K : Type} [Field F] [Field K] [Finite K] {H : Hypergraph 15} {η ε : ℝ} {S c : ℕ}

variable (K H) in
/-- A public key with the noise rate `η₁` and an encryption of `0` with the noise rate `η₂`, block by block. -/
def hybrid (η₁ η₂ : ℝ) : Law (H.Edge → BlockView K) := do
  let A ← unif (H.Unknown → K)
  let x ← unif (H.Unknown → K)
  Law.pi fun e => (blockEquations cornerTriple η₁ (A ∘ H.unknown e)).bind (withCiphertext η₂ (x ∘ H.unknown e))

variable [Bits K]

/-- An eavesdropper sees one of the hybrids. -/
theorem view_eq_hybrid (T : LinearCode F H.Edge) (message : F2) :
    (scheme K η H T).view (fun _ => message) =
      (hybrid K H η (if message = 0 then η else 1)).map fun seen => (fun e => (seen e).1, fun e => (seen e).2) := by
  simp only [hybrid, Law.pi_bind, ← key_eq_blockEquations, withCiphertext, Law.pi_map, ← encryptBlock_eq]
  -- The sender's secret is independent of the key, so it can be drawn first.
  exact Law.ext' fun φ => (unif (H.Unknown → K)).ex_congr fun A => Law.ex_comm (Law.pi _) (unif _) _

variable [Faithful K]

/-- By the assumption on `Hkey`, all the `b` of the key look uniform. -/
theorem key_looks_uniform (hard : LooksRandom (Hkey H) (nonzero K) η (S + c * H.M) ε)
    (enough : tableSize (Fin 6 → Equation K) (BlockView K) ≤ c) (η₂ : ℝ) :
    hybrid K H η η₂ ≈[S, ε] hybrid K H 1 η₂ :=
  .bind_unif fun x => hard.blockwise enough fun e => withCiphertext η₂ (x ∘ H.unknown e)

/-- By the assumption on `Hct`, the two encryptions look alike under a uniform key. -/
theorem ciphertext_looks_uniform (hard : LooksRandom (Hct H) (nonzero K) η (S + c * H.M) ε)
    (enough : tableSize (Line → Equation K) (BlockView K) ≤ c) : hybrid K H 1 η ≈[S, ε] hybrid K H 1 1 := by
  simp only [hybrid, blockEquations_one, ← simulate_blockEquations]
  exact .bind _ fun _ => hard.blockwise enough fun _ => simulate

/-- **Proposition 4.3, security.** -/
theorem weak_security : WeakSecurity := by
  intro n
  let cost (ι : Type) [Finite ι] := tableSize (ι → Equation (GF n)) (BlockView (GF n))
  refine ⟨max (cost (Fin 6)) (cost Line), fun F _ H T η S ε hard_key hard_ciphertext m m' => ?_⟩
  have key := key_looks_uniform hard_key (le_max_left ..)
  have ciphertext := ciphertext_looks_uniform hard_ciphertext (le_max_right ..)
  have alike : hybrid (GF n) H η η ≈[S, 3 * ε] hybrid (GF n) H η 1 :=
    (((key η).trans ciphertext).trans (key 1).symm).mono le_rfl (by linarith)
  rw [view_eq_hybrid, view_eq_hybrid]
  refine .map_proj ?_ (by fun_prop)
  split_ifs
  exacts [(Indist.refl _).mono le_rfl alike.nonneg, alike, alike.symm, (Indist.refl _).mono le_rfl alike.nonneg]

end LinearLength
