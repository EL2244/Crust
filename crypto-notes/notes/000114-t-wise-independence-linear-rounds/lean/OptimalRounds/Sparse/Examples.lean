import AESIndependence.AES.Design
import AESIndependence.Word
import OptimalRounds.Sparse.Examples.MDS
import OptimalRounds.Statements

/-!
# The hypotheses of Theorem 11.2 can be met

That inversion in a field satisfies (Generation) is proved with the paper on AES (note 000113). Here it is carried over to words of
bits.
-/

noncomputable section
namespace OptimalRounds
open Equiv Function AESIndependence Sparse

/-- (Generation) does not depend on how the words are written. -/
theorem generation_relabel {W W' : Type} [AddCommGroup W] [Fintype W] [DecidableEq W] [AddCommGroup W'] [Fintype W']
    [DecidableEq W'] (B : W ≃+ W') {S : Perm W} (h : Generation S) : Generation (B.toEquiv.permCongr S) := by
  let φ : Perm W →* Perm W' := B.toEquiv.permCongrHom
  have key (u : W) : φ (addKey u) = addKey (B u) := Equiv.ext fun x => by
    show B (B.symm x + u) = x + B u
    simp
  have even : (alternatingGroup W).map φ = alternatingGroup W' := by
    simp [φ, Subgroup.ext_iff, Subgroup.map_equiv_eq_comap_symm]
  show Generation (φ S)
  rw [Generation, ← even, ← h, MonoidHom.map_closure, Set.image_union, ← Set.range_comp, ← Set.range_comp,
    ← B.surjective.range_comp addKey, ← B.surjective.range_comp fun u => (φ S)⁻¹ * addKey u * φ S]
  simp only [comp_def, map_mul, map_inv, key]

theorem inversion_qualifies : InversionQualifies := by
  classical
  intro F _ b A B c S hb inverts
  let _ := Fintype.ofEquiv _ B.toEquiv.symm
  have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero <| B.injective <| by
    rw [show (2 : F) = 1 + 1 by norm_num, map_add, map_zero]
    exact funext fun _ => CharTwo.add_self_eq_zero _
  have large : 8 ≤ Fintype.card F := by
    simpa [Fintype.card_congr B.toEquiv] using Nat.pow_le_pow_right two_pos hb
  rw [← B.toEquiv.permCongr.apply_symm_apply S]
  refine generation_relabel B (generation_of_inversion large ⟨A.trans B.symm, .refl F, B.symm c, 0, fun x => ?_⟩)
  show B.symm (S (B x)) = B.symm (A (x + 0)⁻¹) + B.symm c
  rw [inverts, map_add, add_zero]

theorem sparse_ciphers_exist : SparseCiphersExist := by
  refine ⟨fun _ _ => exists_mds, fun b hb => ?_, ?_⟩
  · have B := fieldWords (b := b) (by omega)
    refine ⟨B.toEquiv.permCongr (.inv _), inversion_qualifies _ b B B 0 _ hb fun x => ?_⟩
    show B (B.symm (B x))⁻¹ = B x⁻¹ + 0
    rw [B.symm_apply_apply, add_zero]
  · intro bits
    have injective : Injective bits := fun x y same => BitVec.eq_of_getElem_eq fun i hi =>
      (by decide : ∀ p q : Bool, (if p then 1 else 0 : ZMod 2) = (if q then 1 else 0) → p = q) _ _
        (congrFun same ⟨i, hi⟩)
    have additive (x y : AES.Byte) : bits (x ^^^ y) = bits x + bits y := funext fun i => by
      simp only [bits, Fin.getElem_fin, BitVec.getElem_xor, Pi.add_apply]
      exact (by decide : ∀ p q : Bool,
        (if p ^^ q then 1 else 0 : ZMod 2) = (if p then 1 else 0) + if q then 1 else 0) _ _
    let B : AES.GF256 ≃+ Word 8 := ⟨.ofBijective (α := AES.GF256) bits
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨injective, by simp [AES.card_GF256]⟩), additive⟩
    have maps (x) : B.toEquiv.permCongr AES.sboxPerm (B x) = B (AES.sboxPerm x) :=
      congrArg (fun y => B (AES.sboxPerm y)) (B.symm_apply_apply x)
    obtain ⟨A, c, inverts⟩ := AES.sbox_isInversionThenAffine
    exact ⟨_, fun x => (maps (AES.byte x)).trans (congrArg B (AES.sbox_eq x).symm),
      inversion_qualifies _ 8 (A.trans B) B (B c) _ (by omega) fun x => by rw [maps, inverts, map_add]; rfl⟩

end OptimalRounds
