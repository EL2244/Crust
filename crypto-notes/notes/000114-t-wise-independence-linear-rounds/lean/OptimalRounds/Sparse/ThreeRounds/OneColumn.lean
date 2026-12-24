import AESIndependence.AnySBox
import AESIndependence.Blocks.Binary
import AESIndependence.Rounds.Layers
import AESIndependence.Rounds.MDS
import OptimalRounds.Sparse.ThreeRounds.Conjugation

/-!
# One column

The even permutations of the single words before a round, and those after it, generate all even permutations of a
column. For the matrix alone this is proved in the paper on AES (note 000113), where the words form a field. Here we put a field
structure on the words, and observe that the S-boxes make no difference.
-/

noncomputable section
namespace OptimalRounds.Sparse
open Equiv AESIndependence

/-- An additive group that is isomorphic to that of a field becomes a field, with the addition that it has. -/
theorem exists_field_of_addEquiv {W F : Type} [group : AddCommGroup W] [Field F] (e : W ≃+ F) :
    ∃ field : Field W, field.toAddCommGroup = group :=
  ⟨e.toEquiv.field, AddCommGroup.ext (funext₂ fun x y => show e.symm (e x + e y) = x + y by simp)⟩

theorem words_generate {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W] {a : ℕ} (ha : 2 ≤ a)
    (eight : 8 ≤ Fintype.card W) {M : (Fin a → W) ≃+ (Fin a → W)} (mds : IsMDS M) (S : Perm W) :
    each (Fin a) (alternatingGroup W) ⊔ after (M.toEquiv * layer fun _ => S) (each (Fin a) (alternatingGroup W)) =
      alternatingGroup (Fin a → W) := by
  have matrix : each (Fin a) (alternatingGroup W) ⊔ after M.toEquiv (each (Fin a) (alternatingGroup W)) =
      alternatingGroup (Fin a → W) := by
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    have binary := ZModModule.add_self (G := W)
    obtain ⟨F, _, _, ⟨e⟩⟩ := Binary.exists_field (V := W)
    obtain ⟨_, rfl⟩ := exists_field_of_addEquiv e
    have : CharP W 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (one_add_one_eq_two.symm.trans (binary 1))
    exact words_generate_column ha eight (mds.invertibleBlocks (by omega))
  have moved := congrArg (after (layer fun _ => S)) matrix
  rwa [after_sup, after_after, after_eq_self (layer_normalizes _), after_eq_self (X := alternatingGroup _)
    ((Subgroup.normalizer_eq_top _).ge trivial)] at moved

end OptimalRounds.Sparse
