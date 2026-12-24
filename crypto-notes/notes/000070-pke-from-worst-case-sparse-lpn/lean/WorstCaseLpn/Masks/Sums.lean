import WorstCaseLpn.Masks.Chain

/-! # Finishing with sums (Section 3.2)

Every bit of the last seed of the chain will cost votes, while sums of these bits are free. So the chain stops early, and
from there on a recipe only names a sum of bits of the last seed. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography

/-- Masks from a seed of `n₀` bits. One program of the given size decrypts each of `n` public strings with the seed, and a
mask is, up to rare errors, a public sum of the `n` results. -/
def HasMasks (n₀ n size : ℕ) (J : Type) [Fintype J] (β : ℝ) (S : ℕ) (ε δ : ℝ) : Prop :=
  ∃ (D : Type) (_ : Bits D) (decrypt : D × Str n₀ → F2), HasProgram decrypt size ∧
    Generates (fun (χ : Fin n → D) (w : Str n₀) (sum : Str n) => sum ⬝ᵥ fun s => decrypt (χ s, w)) J β S ε δ

variable {J : Type} [Fintype J] {k m n₀ n size S S' : ℕ} {β ε ε' δ δ' : ℝ}

theorem HasMasks.mono (masks : HasMasks n₀ n size J β S ε δ) (weaker : ε ≤ ε') (more : δ ≤ δ') : HasMasks n₀ n size J β S ε' δ' :=
  let ⟨D, _, decrypt, program, generates⟩ := masks
  ⟨D, inferInstance, decrypt, program, generates.mono weaker more⟩

/-- The bits of the last seed are sums with one term. -/
theorem HasChain.masks (chain : HasChain n₀ n size S ε δ) : HasMasks n₀ n size (Fin n) 1 S ε δ := by
  obtain ⟨D, _, decrypt, -, program, generates⟩ := chain
  exact ⟨D, inferInstance, decrypt, program, generates.translate (cost := 0) (fun p => (p.2, fun j => Pi.single j 1))
    (IsProj.id.snd.prodMk (.const _)).hasCirc fun p w j => single_one_dotProduct j _⟩

/-- The right sides under a secret of sums are sums again. -/
theorem HasMasks.rightSides (masks : HasMasks n₀ n size (Fin m) 1 S' ε δ) (hard : HardMatrix k m J β S' ε')
    (paid : S + (Fintype.card J * (k * n) + lookupCost k m (Fintype.card J) n) ≤ S') :
    HasMasks n₀ n size J β S (ε + ε') (k * δ) := by
  obtain ⟨D, _, decrypt, program, generates⟩ := masks
  refine ⟨D, inferInstance, decrypt, program,
    (generates.rightSides hard (by simp) ((add_assoc ..).trans_le paid)).translate (fun p => (p.1, fun j => ∑ t, p.2 j t)) ?_
      fun p w j => sum_dotProduct ..⟩
  exact ((IsProj.id.fst.hasCirc (s := 0)).prodMk <| .pi_const fun j =>
    .sum Finset.univ fun t _ => IsProj.hasCirc (s := 0) (by fun_prop)).mono (by simp)

theorem HasMasks.absorb (masks : HasMasks n₀ n size J β S ε δ) (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    HasMasks n₀ n size J 1 S ε (δ + (1 - β) / 2) :=
  let ⟨D, _, decrypt, program, generates⟩ := masks
  ⟨D, inferInstance, decrypt, program, generates.absorb β0 β1⟩

end WorstCaseLpn
