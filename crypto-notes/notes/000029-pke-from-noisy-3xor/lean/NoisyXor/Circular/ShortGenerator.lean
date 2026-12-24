import NoisyXor.Circular.Reading
import NoisyXor.Circular.Stretching
import NoisyXor.Generator.Favorites
import NoisyXor.Generator.FromParities
import NoisyXor.Generator.SumOfCopies

/-! # A generator without noise

Tilt the coins until probably no error is left, output the favorites, and add up independent copies. There are more parity
samples than bits in all the secrets together, so the result is longer than its seed. -/

noncomputable section
namespace NoisyXor.Circular
open Complexity Cryptography

/-- The bits of a seed: `ν` copies of `h` secrets, each with one more bit for the mask. -/
abbrev Seed (ν h κ u : ℕ) : Type := Fin ν × Fin h × Option (Fin κ × Str u)

variable {G : GateSet} {ν h κ u N E M : ℕ} {μ ε : ℝ}

def Seed.copies : (Seed ν h κ u → F2) ≃ (Fin ν → Str h × (Fin h → Key (Fin κ) u)) where
  toFun σ m := (fun t => σ (m, t, none), fun t b v => σ (m, t, some (b, v)))
  invFun x i := i.2.2.elim ((x i.1).1 i.2.1) fun p => (x i.1).2 i.2.1 p.1 p.2
  left_inv σ := funext fun ⟨m, t, o⟩ => by cases o <;> rfl
  right_inv _ := rfl

theorem hasGenerator_of_parities (h0 : 0 ≤ μ) (h1 : μ ≤ 1)
    (hard : paritySamples (Fin κ) μ u (2 ^ N) ≈[G; 2 ^ (E + 20 * (ν + 1)) + 2 ^ N * M ^ 4, ε] unif _)
    (longer : Fintype.card (Seed ν h κ u) < 2 ^ N) (secrets : 4 + 8 * (N + 3 : ℕ) ≤ (1 - 2 * μ) ^ 2 * h)
    (advantage : h * ε ≤ 1 / 8) (copies : E + N + 3 ≤ ν)
    (fits : Fits (Fin κ) u M) (hN : 2 ^ N ≤ M) (hh : 2 ^ h ≤ M) (hν : ν ≤ M) :
    HasGenerator G (Seed ν h κ u) (Option (Seed ν h κ u)) (M ^ 12) (2 ^ E) (1 / 2 ^ E) := by
  have few : Fintype.card (Option (Seed ν h κ u)) ≤ 2 ^ N := Fintype.card_option.trans_le longer
  have ⟨two, blocks, _, _, _⟩ := fits
  have table : tableSize (Sample (Fin κ) u) F2 ≤ M ^ 4 := by
    rw [tableSize, ← Nat.card_eq_fintype_card, len_F2]
    monomial_bound two
  have errors : Fintype.card (Option (Seed ν h κ u)) * (1 / 2 ^ (N + 3) : ℝ) ≤ 1 / 8 :=
    calc _ ≤ (2 ^ N * (1 / 2 ^ (N + 3)) : ℝ) := by gcongr; exact_mod_cast few
      _ = _ := by field_simp; ring
  obtain ⟨dec, favorites⟩ := exists_noiseless_generator (s := 2 ^ (E + 20 * (ν + 1))) h0 h1 secrets
    ((parities_look_uniform hard few).mono (Nat.add_le_add_left (Nat.mul_le_mul few table) _) le_rfl)
  have sum := (favorites.mono le_rfl (δ := 1 / 4) (by linarith)).sum_of_copies few copies le_rfl
  have := few.trans hN
  refine ⟨Fin ν → Option (Seed ν h κ u) → Fin κ → Str u, inferInstance, _,
    fun p i => ∑ m, dec fun t => residue ((Seed.copies p.2 m).2 t) (p.1 m i, (Seed.copies p.2 m).1 t), ?_, ?_,
    sum.congr fun w => ?_⟩
  · have := fits.address
    simp only [len_fun, len_F2, Fintype.card_fin] at blocks ⊢
    monomial_bound two
  · refine (HasCirc.pi_const fun i => .sum Finset.univ fun m _ => (HasCirc.table dec).comp <| .pi_const fun t =>
      (hasCirc_residue fits).comp_proj (f := fun p : (Fin ν → Option (Seed ν h κ u) → _) × (Seed ν h κ u → F2) =>
        (fun b v => p.2 (m, t, some (b, v)), p.1 m i, p.2 (m, t, none))) (by fun_prop)).mono ?_
    have := Nat.lt_two_pow_self.le.trans hh
    simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, len_fun, len_F2]
    monomial_bound two
  · rw [← law_pi_eq_pi fun m (seed : Str h × (Fin h → Key (Fin κ) u)) i =>
      dec fun t => seed.1 t + parityValue (w m i) (seed.2 t), ← law_equiv Seed.copies, law_map]
    exact law_congr fun seed => funext fun i => by rw [Finset.sum_apply]; rfl

end NoisyXor.Circular
