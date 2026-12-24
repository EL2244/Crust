import ConstantDepthEncryption.Definitions.SparseKeys
import Shared.Cryptography.Noise.FixedWeight
import Shared.LinearAlgebra.Logb
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# The sampler's key is uniform given its weight, and its weight is seldom small

This is Step 1 of Lemma 13.3. The sampler treats all the coordinates alike, so only the weight of its key matters. That weight is
small only if every list has a repeated entry, or if most entries of some list are out of range. We bound the second event by
Hoeffding's inequality.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Finset Function Real

variable {ℓ κ : ℕ}

/-- A permutation of the coordinates can be applied to the entries of the lists instead. -/
theorem sparseVector_symmetric (σ : Equiv.Perm (Fin ℓ)) : (sparseVector ℓ κ).map (· ∘ σ) = sparseVector ℓ κ := by
  have le : ℓ ≤ 2 ^ Nat.clog 2 ℓ := Nat.le_pow_clog one_lt_two ℓ
  obtain ⟨τ, extension⟩ :=
    Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective le) ((Fin.castLE_injective le).comp σ.injective)
  have entry (x) (i : Fin ℓ) : (τ x).val = (σ i).val ↔ x.val = i.val := by
    simpa only [extension, Fin.ext_iff, comp_apply, Fin.val_castLE] using τ.injective.eq_iff (a := x) (b := i.castLE le)
  rw [sparseVector, law_map, ← law_equiv (.piCongrRight fun _ => .piCongrRight fun _ => τ)]
  refine law_congr fun lists => ?_
  have mapped : List.ofFn (Equiv.piCongrRight (fun _ => .piCongrRight fun _ => τ) lists) = (List.ofFn lists).map (τ ∘ ·) :=
    (List.map_ofFn (f := lists) (g := (τ ∘ ·))).symm
  simp only [mapped, List.find?_map, comp_def (g := (τ ∘ ·)), τ.injective.of_comp_iff]
  cases (List.ofFn lists).find? _ with
  | none => rfl
  | some list => exact funext fun i => by simp only [Option.map_some, comp_apply, entry]

/-- Given its weight, the key is uniform. -/
theorem sparseVector_eq_bind : sparseVector ℓ κ = (sparseVector ℓ κ).bind fun k => fixedWeight ℓ (hammingNorm k) :=
  calc _ = (unif (Equiv.Perm (Fin ℓ))).bind fun σ => (sparseVector ℓ κ).map (· ∘ σ) := by
        simp only [sparseVector_symmetric, Law.bind_const]
    _ = _ := (Law.bind_comm ..).trans (Law.bind_congr _ law_perm_eq_fixedWeight)

/-- At least half of the indices are in range. So it is rare that only a quarter of the entries of a list are. -/
theorem few_entries_in_range (pos : 0 < ℓ) :
    ((unif (Fin κ → Fin (2 ^ Nat.clog 2 ℓ))).pr fun list => 4 * #{j | (list j).val < ℓ} ≤ κ) ≤ exp (-κ / 8) := by
  have le : ℓ ≤ 2 ^ Nat.clog 2 ℓ := Nat.le_pow_clog one_lt_two ℓ
  have half : 1 / 2 ≤ (unif (Fin (2 ^ Nat.clog 2 ℓ))).pr (·.val < ℓ) := by
    have := Nat.pow_clog_lt_mul one_lt_two pos
    rw [pr_unif, div_le_div_iff₀ two_pos (by simp), Fintype.card_fin, Fin.card_filter_val_lt]
    norm_cast
    omega
  rw [unif_fun]
  refine le_trans (Law.pr_mono _ fun list few => ?_)
    ((Law.hoeffding_count_lower _ univ (fun _ x => x.val < ℓ) (fun _ _ => half) (ε := 1 / 4) (by norm_num)).trans_eq ?_)
  · have few : (4 * #{j | (list j).val < ℓ} : ℝ) ≤ κ := by exact_mod_cast few
    rw [card_univ, Fintype.card_fin]
    linarith
  · rw [card_univ, Fintype.card_fin]
    ring_nf

/-- The weight of the key is seldom below `κ / 4`. -/
theorem sparseVector_seldom_light (pos : 0 < ℓ) (room : 2 * κ ^ 2 ≤ ℓ) :
    ((sparseVector ℓ κ).pr fun k => 4 * hammingNorm k ≤ κ) ≤ (1 / 2) ^ κ + κ * exp (-κ / 8) := by
  let Lists := Fin κ → Fin κ → Fin (2 ^ Nat.clog 2 ℓ)
  have repeated : ((unif (Fin κ → Fin (2 ^ Nat.clog 2 ℓ))).pr fun list => ¬Injective list) ≤ 1 / 2 := by
    have := Nat.le_pow_clog one_lt_two ℓ
    refine pr_not_injective.trans ((div_le_div_iff₀ (by simp) two_pos).2 ?_)
    simp only [Fintype.card_fin]
    norm_cast
    omega
  -- There are two bad events: every list has a repeated entry, or some list is mostly out of range.
  have fails : ((unif Lists).pr fun lists => ∀ a, ¬Injective (lists a)) ≤ (1 / 2) ^ κ := by
    rw [pr_unif_forall fun list => ¬Injective list, Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) repeated κ
  have outOfRange : ((unif Lists).pr fun lists => ∃ a, 4 * #{j | (lists a j).val < ℓ} ≤ κ) ≤ κ * exp (-κ / 8) :=
    (Law.pr_exists_le_card_mul_const _ fun a => (pr_unif_comp (law_apply a) _).trans_le (few_entries_in_range pos)).trans_eq
      (by simp)
  -- Otherwise the sampler finds a list without repetitions, and each of its entries in range gives the key a 1.
  refine (Law.pr_le_add (unif Lists) fun lists => ?_).trans (add_le_add fails outOfRange)
  dsimp only
  split
  next list found =>
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some found)
    have distinct : Injective (lists a) := by simpa using List.find?_some found
    refine fun light => .inr ⟨a, le_trans (Nat.mul_le_mul_left 4 ?_) light⟩
    rw [hammingNorm, ← card_image_of_injective _ (Fin.val_injective.comp distinct)]
    refine (card_le_card (t := image Fin.val _) (forall_mem_image.2 fun j inRange => ?_)).trans card_image_le
    exact mem_image.2 ⟨⟨_, (mem_filter.1 inRange).2⟩, by simp, rfl⟩
  next notFound => exact fun _ => .inl (by simpa using notFound)

end ConstantDepthEncryption
