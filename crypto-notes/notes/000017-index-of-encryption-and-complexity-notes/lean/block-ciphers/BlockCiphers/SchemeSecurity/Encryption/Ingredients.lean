import Mathlib
import BlockCiphers.Definitions.SchemeSecurity
import BlockCiphers.SchemeSecurity.PseudorandomTables.ExistenceOfShortKeys
import BlockCiphers.SchemeSecurity.PseudorandomTables.SizeOfProperties
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.EliminatingOneSum
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.GarblingWithHiddenConstants
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.HintsFromSumsAndTables
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.IteratingSummationStages
import BlockCiphers.ShortWitnesses.KeysWithoutSampler.SumsFromIteratedSteps

/-! Two things that the section modules use: the natural properties of the definitions agree with those of the proofs,
and the five parts of the reduction from sums to the hint problem are collected in one structure. -/

open scoped Classical

section
noncomputable section
namespace NaturalProperties
open ThreeXors ThreeXors.Bridge ThreeXors.Split Pke Pke.WeakPrfs Pke.Kdm

theorem natural_iff {n D S : ℕ} : ExistsAt n D S ↔ ThreeXors.Natural (n := n) (IsFormula D) S :=
  ⟨fun ⟨A, c, d, r⟩ => ⟨A, c, d, fun T ⟨φ, deep, eq⟩ => by
      have := r φ deep
      rwa [show (fun j => φ.val (bits n)[j]) = truth T from funext fun j => (eq _).symm] at this⟩,
    fun ⟨A, c, d, r⟩ => ⟨A, c, d, fun φ deep => r φ.val ⟨φ, deep, fun _ => rfl⟩⟩⟩

theorem noNatural (h : ¬ExistAgainstNC1) : NoPropertyAgainstFormulas 1 1 := by
  by_contra no
  refine h fun d N => ?_
  by_contra all
  refine no ⟨d, N, fun n hn k hk nat => all ⟨n, hn, natural_iff.2
    (ThreeXors.Nat'.natural_mono nat (Nat.pow_le_pow_right two_pos (by simpa using hk)) fun _ h => h)⟩⟩

theorem not_natural (h : NoPropertyAgainstFormulas 1 1) : ¬ExistAgainstNC1 := fun nat =>
  let ⟨d, N, h⟩ := h
  let ⟨n, hn, nat⟩ := nat d N
  h n hn n (by simp) (natural_iff.1 nat)

end NaturalProperties
end
end

open Pke.Kdm

theorem NaturalProperties.parts : PartsH := ⟨labelH, releaseH garbleH, stepsH garbleH, solveH, coreH⟩
