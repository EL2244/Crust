import BlockCiphers.Standard.Translation.Foundations
import ManyRounds.Cipher.LookUniform
import ManyRounds.Cipher.Strings
import Shared.Cryptography.Indist
import Shared.Probability.Birthday
import Shared.Probability.Part

/-! # Known pairs look uniform

A random permutation on few random inputs can't be told from a random function, by the birthday bound. This gives
relation (8.1) of the paper. -/

noncomputable section
namespace ManyRounds
open Function Complexity Cryptography

variable {Key X : Type} [Finite Key] [Nonempty Key] [Fintype X] [Nonempty X] {E : Key → X → X} {q q' Z Z' : ℕ}

theorem knownPairs_eq (E : Key → X → X) : knownPairs E q = law fun (ω : Key × (Fin q → X)) i => (ω.2 i, E ω.1 (ω.2 i)) :=
  (law_prod fun (ω : Key × (Fin q → X)) i => (ω.2 i, E ω.1 (ω.2 i))).symm

/-- Fewer pairs, under any names. -/
theorem knownPairs_map {ι : Type} [Finite ι] {e : ι → Fin q} (inj : Injective e) (E : Key → X → X) :
    (knownPairs E q).map (fun z i => z (e i)) = law fun (ω : Key × (ι → X)) i => (ω.2 i, E ω.1 (ω.2 i)) := by
  rw [knownPairs_eq, law_map]
  exact law_comp_snd (e := fun (_ : Key) (p : Fin q → X) i => p (e i)) (fun _ => law_restrict inj)
    fun (ω : Key × (ι → X)) i => (ω.2 i, E ω.1 (ω.2 i))

theorem permutation_close_to_uniform (ι : Type) [Fintype ι] :
    Close (Fintype.card ι ^ 2 / Fintype.card X)
      (law fun (ω : Equiv.Perm X × (ι → X)) i => (ω.2 i, ω.1 (ω.2 i))) (unif (ι → X × X)) := by
  rw [law_prod', ← law_bijective (Equiv.arrowProdEquivProdArrow ι (fun _ => X) fun _ => X).symm.bijective, law_prod]
  -- The plaintexts are usually distinct, and then their ciphertexts are nearly uniform.
  refine (Close.bind_of_bad _ (bad := fun p : ι → X => ¬Injective p) (by positivity) fun p distinct =>
    (close_perm_comp (not_not.1 distinct)).map fun y i => (p i, y i)).mono ?_
  grw [pr_not_injective_le_choose, ← add_div, Nat.cast_choose_two]
  gcongr
  linarith [(Fintype.card ι).cast_nonneg (α := ℝ)]

variable [Bits X]

theorem KPA.mono (h : KPA E q Z) (hq : q' ≤ q) (hZ : Z' ≤ Z) : KPA E q' Z' := by
  have := Indist.map_proj h (f := fun (z : Fin q → X × X) (i : Fin q') => z (i.castLE hq)) (by fun_prop)
  rw [knownPairs_map (Fin.castLE_injective hq), knownPairs_map (Fin.castLE_injective hq)] at this
  rw [KPA, knownPairs_eq, knownPairs_eq]
  exact this.mono hZ le_rfl

/-- Renaming the keys and the bits of a block changes nothing. -/
theorem KPA.rename {Key' X' : Type} [Finite Key'] [Nonempty Key'] [Fintype X'] [Nonempty X'] [Bits X'] {E' : Key' → X' → X'}
    (h : KPA E q Z) (keys : Key ≃ Key') (blocks : X ≃ X') (free : IsProj blocks)
    (same : ∀ k x, E' (keys k) (blocks x) = blocks (E k x)) : KPA E' q Z := by
  have renamed {A A' : Type} [Finite A] [Nonempty A] [Finite A'] [Nonempty A'] {F : A → X → X} {F' : A' → X' → X'}
      (keys : A ≃ A') (same : ∀ k x, F' (keys k) (blocks x) = blocks (F k x)) :
      (knownPairs F q).map (fun z i => (blocks (z i).1, blocks (z i).2)) = knownPairs F' q := by
    rw [knownPairs_eq, knownPairs_eq, law_map, ← law_equiv (keys.prodCongr (.piCongrRight fun _ : Fin q => blocks))]
    exact law_congr fun ω => funext fun i => Prod.ext rfl (same ω.1 (ω.2 i)).symm
  rw [KPA, ← renamed keys same, ← renamed (F := fun π x => π x) (F' := fun π x => π x) blocks.permCongr (by simp)]
  exact Indist.map_proj h (by fun_prop)

open BlockCiphers.Standard in
/-- Relation (8.1). -/
theorem KPA.lookUniform [Pke.Bits X] [SameBits X] (h : KPA E q Z) : PairsLookUniform E q Z := by
  refine ⟨fun ι _ enough birthday => ?_⟩
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin q) := Embedding.nonempty_of_card_le (by simpa using enough)
  have fewer := Indist.map_proj h (f := fun (z : Fin q → X × X) (i : ι) => z (e i)) (by fun_prop)
  rw [knownPairs_map e.injective, knownPairs_map e.injective] at fewer
  have small : (Fintype.card ι : ℝ) ^ 2 / Fintype.card X ≤ 1 / 200 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast birthday
  simpa using indist_iff.2 ((fewer.trans (permutation_close_to_uniform ι).indist).mono (δ := 7 / 20) le_rfl (by linarith))

end ManyRounds
