import NodeHiding.HidingDefinitions
/-! an instance of Setup at |K| = 2^64, |F| = 2^192 -/
open Finset Classical Module Polynomial
noncomputable section
namespace NodeHiding
abbrev K64 := GaloisField 2 64
abbrev F192 := GaloisField 2 192
theorem card64 : Nat.card K64 = 2 ^ 64 := GaloisField.card 2 64 (by norm_num)
theorem card192 : Nat.card F192 = 2 ^ 192 := GaloisField.card 2 192 (by norm_num)
instance algKF : Algebra K64 F192 := (Classical.choice (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2)
  (K := K64) (L := F192) (by
    rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num))).toRingHom.toAlgebra

theorem rank3 : finrank K64 F192 = 3 := by
  have := Module.natCard_eq_pow_finrank (K := K64) (V := F192)
  rw [card64, card192, ← pow_mul] at this
  have := Nat.pow_right_injective le_rfl this
  omega

theorem setup_exists : Nonempty (Setup K64 F192) := by
  let pb := Field.powerBasisOfFiniteOfSeparable (ZMod 2) K64
  have hd : pb.dim = 64 := pb.finrank.symm.trans (GaloisField.finrank 2 (by norm_num))
  let b : Basis (Fin 64) (ZMod 2) K64 := pb.basis.reindex (finCongr hd)
  have hb : ∀ i : Fin 64, b i = pb.gen ^ (i : ℕ) := fun i => by simp [b]
  have := Fintype.ofFinite K64
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n0) (β := K64)
    (by rw [← Nat.card_eq_fintype_card (α := K64), card64, Fintype.card_fin]; norm_num)
  obtain ⟨col⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (R := K64) (M := (Fin 52 → K64) × F192)
    (M' := Fin 55 → K64) (by simp [rank3])
  refine ⟨⟨pb.gen, b.equivFun.toAddEquiv, fun w => ?_, fun e => b.ne_zero 1 (by rw [hb, e]; simp),
    fun e => absurd (b.injective (a₁ := 0) (a₂ := 1) (by rw [hb, hb, e]; simp)) (by decide), nat p,
    fun s hs t ht e => ?_, fun n => X ^ n, fun n => degree_X_pow n, pow_zero _, col.toAddEquiv⟩⟩
  · conv_lhs => rw [← b.sum_equivFun w]
    refine sum_congr rfl fun i _ => ?_
    show _ = if b.equivFun w i = 1 then _ else _
    generalize b.equivFun w i = a
    rw [hb]
    have : a = 0 ∨ a = 1 := by revert a; decide
    rcases this with rfl | rfl <;> simp
  · simpa [nat, hs, ht] using e
end NodeHiding
