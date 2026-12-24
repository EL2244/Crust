import Vrf.Symmetric.Keys.Main
import Vrf.Symmetric.Keys.Witness.OneCall
/-! # The bounds on keys, read with their numbers -/
noncomputable section
namespace Vrf.Symmetric.Keys.Witness
open Classical Common Vrf.Core Qrom Fintype Matrix
open Vrf.Math (F2 Bits)
set_option exponentiation.threshold 600

/-- Rows (b) and (c) on one named commitment: W/2^129 and W/(2^128 − 1) against quantum queries, and at most 2^-55 for a classical owner
of row (c) with 2^100 calls. -/
theorem rows_read (Ω Z' : Type) (V' : Z' → Type) (τ : PMF Ω) (tab : Ω → Table V') :
    (∀ (K Y Pos : Type) [Fintype K] [Fintype Y] [Nonempty Y] [Fintype Pos], card K = 2 ^ 128 → card Y = 2 ^ 256 →
      ∀ p j q d h, Counted all Sum.isLeft j q d h p → wins (pair (unif (Pos × K → Y)) τ) (tabs (V := fun _ => Y) id tab) p
        (fun u (y : Pos × K) => ∃ c ∈ ({y} : Finset _), ∃ k, k ≠ c.2 ∧ u.1 (c.1, k) = u.1 c) ≤ work (j * q) d (h + 2 * 1 : ℕ) * (1 / 2 ^ 129)) ∧
    ∀ b : Ω → Bits 127 → Fin 2 → Bits 128,
      let amb E w (c : Bits 127 × (Fin 2 → Bits 128)) := modeKey E (fun i => Fin.snoc (α := fun _ => F2) c.1 (i : F2)) (b w c.1) c.2
      (∀ p j q d h, Counted all Sum.isLeft j q d h p → wins (pair (ciphers _ _) τ) (tabs cipher tab) p
        (fun u y => ∃ c ∈ ({y} : Finset _), amb u.1 u.2 c) ≤ work (j * q) d (h + 3 * 1 : ℕ) * (1 / (2 ^ 128 - 1))) ∧
      ∀ p, Law.Calls Sum.isLeft p (2 ^ 100) → wins (pair (ciphers _ _) τ) (tabs cipher tab) p (fun u y => amb u.1 u.2 y) ≤ 1 / 2 ^ 55 := by
  refine ⟨fun K Y Pos _ _ _ _ a b p j q d h c => ?_, fun b => ⟨fun p j q d h c => ?_, fun p c => ?_⟩⟩
  · have := (Top.rowB Ω K Y Pos τ).2 a b Z' _ V' tab (fun _ y => {y}) 1 fun _ y => (Finset.card_singleton y).le
    exact this.1 p j q d h c
  · have := (Top.rowC Ω τ b).1 Z' _ V' tab (fun _ y => {y}) 1 fun _ y => (Finset.card_singleton y).le
    exact this.1 p j q d h c
  have := (Top.rowC Ω τ b).2 Z' _ V' tab (fun _ y => y) p (2 ^ 100) (by norm_num) c
  refine this.trans ?_
  norm_num
/-- The stacked matrices and exactness at zero, with their numbers. -/
theorem stages_read : mass (unif (Matrix (Fin 320) (Fin 200) F2)) {M | ¬ Function.Injective M.mulVec} ≤ 1 / 2 ^ 120 ∧
    ∀ (F : Type) [Field F] [Fintype F], card F = 256 → ∀ s : F, (∀ t, s ^ 2 * t = s ∧ s * t ^ 2 = t ↔ t = s ^ 254) ∧
      (∀ ν, s ^ 2 * (ν * s ^ 16) = s → ν * s ^ 16 = s ^ 254) ∧ ∃ ν, ν ^ 16 = ν ∧ s ^ 2 * (ν * s ^ 16) = s :=
  ⟨Top.stacked, Top.exactAtZero⟩
/-- With secrets of 400 bits and 2^12 evaluations at inputs of 256 bits, the attack on a complete scheme wins with chance at least 0.89.
It makes the calls of one evaluation, and what it names as another value has a valid witness. -/
theorem twoCalls_read (Z : Type) (V : Z → Type) (S : OneCall V) (c : S.Complete) :
    (card S.Sec = 2 ^ 400 → ∀ g σ y χ, Spread χ (1 / 2 ^ 256) → 0.89 ≤ S.breaks g σ y χ 4096) ∧
    (∀ e, (∀ σ x, Law.Calls all (S.eval σ x) e) → ∀ p (seen : Fin 4096 → _) x, Law.Calls all (S.attack p seen x) e) ∧
    ∀ g σ x y r, S.Keeps g σ → S.Other σ x y r → S.Valid g (S.pk σ) x r := by
  obtain ⟨a, b, w⟩ := Top.twoCalls Z V S c 4096
  refine ⟨fun n g σ y χ s => le_trans ?_ (w g σ y χ (1 / 10) _ (by norm_num) (by norm_num) s), a, b⟩
  rw [n, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  exact stagesClaim.2.2.2.2.2.2
end Vrf.Symmetric.Keys.Witness
