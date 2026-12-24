import ThreeXors.AnyPredicate.NoisyParities.ClosurePropertiesOfHiding
import ThreeXors.Background.Translation.EnumeratingLists
import ThreeXors.Background.Translation.SumsAndAffineForms
import ThreeXors.GeneralTheorem.ExplicitTree.ConstructionAtOneScale
import ThreeXors.Pads.TwoPartDecomposition.ComposingMerges

/-! # Pads from a lookup matrix

This is Theorem 18.27: a two-part decomposition shows that a lookup matrix satisfies the identity of Proposition 18.26.
The file also has the inequalities of Lemma 29.4(c). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.GeneralProof
open Finset Function Pke.Keys Pke.WeakPrfs.Lin ThreeXors.Split

/-- The inequalities of Lemma 29.4(c). The bound on U is 24 ℓ ≤ n at the scale z = 1. -/
theorem settingsHaveRoom_of_fits (Fi : TreeFitsCoordinates) : Generic.SettingsHaveRoom := fun κ _ _ j h s =>
  ⟨setting_fits_tree h s,
    by simpa only [mul_one, sq] using (Fi κ j 1 _ one_pos h.1 (setting_fits_tree h s) le_rfl).short⟩

/-- **Theorem 18.27.** Apply the decomposition to each term m of the matrix and each value μ of its label. The functions
e select the label by an indicator, and both index sets are filled up with zero functions. -/
theorem twoPartsGivePads_of_identity (Pi : PadsIff) (Ro : TwoPartIdentityGivesPads) : Generic.TwoPartsGivePads := by
  classical
  intro κ j z n T τ B K b b' L L' room hb hL ⟨r, ν, ptr, lab, S, Φ, hν, prf⟩ sc
  have pw {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  replace prf := (pseudorandom_iff (ι := V n × V n × V n) _ _ _).1 prf
  refine (Pi _ _ _ _ _ _ (Nat.two_pow_pos j) room.2.2.1).2 ?_
  rw [inv_cast] at prf ⊢
  -- Check the identity of Proposition 18.26, for a block length f, a key k and a placement p.
  refine (Ro κ j z n T τ (B + b') b _ _ room (by omega) fun f lo hi =>
    ⟨_, inferInstance, inferInstance, _, prf, fun k p _ a => ?_⟩).mono
    (pw (by omega)) (NoisyTools.mul_err_le le_rfl (by omega))
  obtain ⟨e, sc⟩ := sc f lo hi
  -- The first sum runs over a term m, a value μ of its label and an index of the decomposition, and the second sum over
  -- a term and an index.
  obtain ⟨ι⟩ : Nonempty (Fin ν × V b × Fin (2 ^ (τ * f)) ↪ Fin (2 ^ (τ * f + 2 ^ j * z))) :=
      Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
    exact (Nat.mul_le_mul_right _ hν).trans (by rw [← pow_add, ← pow_add]; exact pw (by omega)))
  obtain ⟨ι'⟩ : Nonempty (Fin ν × Fin (2 ^ B) ↪ Fin (2 ^ (B + b'))) := Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hν).trans (by rw [← pow_add]; exact pw (by omega)))
  -- Fill the pointers up with zeros. The functions e select the label, and do not depend on o.
  let pt (m : Fin ν) (x : V n) (c : Fin K) : V f := resize b f (ptr k m x c)
  let E (x : V n) (y : Fin T → V f) (q : Fin ν × V b × Fin (2 ^ (τ * f))) : F2 :=
    if lab k q.1 x = q.2.1 then e q.2.2 (pt q.1 x) y else 0
  refine ⟨fun c x y => extend ι (E x y) 0 c, fun o => ?_⟩
  -- Given o, decompose the lookups of each term for each value of its label.
  choose W h blind eq using fun (m : Fin ν) (μ : V b) =>
    sc (Φ μ) fun p' y => S k m a (Generic.place p o y) (resize f b p')
  let W' (y : Fin T → V f) (q : Fin ν × V b × Fin (2 ^ (τ * f))) : F2 := W q.1 q.2.1 q.2.2 y
  let H (i : Fin T) (x : V n) (y : Fin T → V f) (q : Fin ν × Fin (2 ^ B)) : F2 := h q.1 (lab k q.1 x) q.2 i (pt q.1 x) y
  refine ⟨fun c y => extend ι (W' y) 0 c, fun c i x y => extend ι' (H i x y) 0 c,
    fun c i x y y' same => congrArg (fun g => extend ι' g 0 c) (funext fun q => blind _ _ _ _ _ _ _ same),
    fun x y => ?_⟩
  -- Drop the zero functions, and compare the two sides term by term.
  have second : ∑ q, ∏ i, H i x y q = ∑ c, ∏ i, extend ι' (H i x y) 0 c :=
    Fintype.sum_of_injective ι' ι'.injective _ _
      (fun c hc => prod_eq_zero (mem_univ ⟨0, room.2.2.2.2.1⟩) (extend_apply' _ _ _ hc))
      fun q => prod_congr rfl fun i _ => (ι'.injective.extend_apply ..).symm
  rw [← LookupMatrices.sum_ext ι.injective, ← second, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_add_distrib]
  refine (sum_eq _ _).trans (sum_congr rfl fun m _ => ?_)
  have one := (congrArg (Φ (lab k m x)) (funext fun c => congrArg (S k m a (Generic.place p o y))
    (resize_resize lo (ptr k m x c)).symm)).trans (eq m (lab k m x) (pt m x) y)
  refine one.trans (congrArg₂ (fun u v : F2 => u + v) ((sum_eq _ _).trans ?_)
    ((sum_eq _ _).trans (sum_congr rfl fun c _ => prod_eq _ _)))
  -- Only the true value of the label contributes.
  rw [Fintype.sum_prod_type]
  refine ((sum_eq_single (lab k m x) (fun μ _ ne => sum_eq_zero fun c _ => ?_) fun h => absurd (mem_univ _) h).trans
    (sum_congr rfl fun c _ => ?_)).symm
  · exact (congrArg (· * _) (ite_eq_right ne.symm)).trans (zero_mul _)
  · exact congrArg (· * _) (ite_eq_left rfl)

end Pke.GeneralProof
