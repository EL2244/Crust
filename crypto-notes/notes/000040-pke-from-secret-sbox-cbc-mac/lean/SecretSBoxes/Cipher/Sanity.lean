import SecretSBoxes.Cipher
import Shared.Algebra.Fields.Defs

/-!
# Checks on the definitions of the cipher

It is a permutation, the MDS matrices that Theorem 4.1 asks for exist, and the assumption is neither true nor false for a
trivial reason.
-/

set_option synthInstance.maxSize 4096
namespace SecretSBoxes.Cipher
open Complexity Finset Function

variable {K w M : ℕ}

/-! ## The cipher is a permutation of the blocks -/

theorem encrypt_bijective (Λ : Mixing K w) (S : Key K w) : Bijective (encrypt Λ S) := by
  have sub (layer) : Injective (subWords (S layer)) := fun _ _ same =>
    funext₂ fun k i => (S layer k i).injective (congrFun₂ same k i)
  have mix (round) : Injective (mixColumns (Λ round)) := fun _ _ same =>
    funext fun k => (Λ round k).injective (congrFun same k)
  have shift := shiftRows_injective (K := K) (w := w)
  exact Finite.injective_iff_bijective.1 <|
    (sub 2).comp (((mix 1).comp (shift.comp (sub 1))).comp ((mix 0).comp (shift.comp (sub 0))))

/-! ## MDS mixing exists -/

open Polynomial Lagrange in
/-- A Cauchy matrix is invertible: a combination of the `n` functions `1 / (X - b j)` has fewer than `n` roots. -/
theorem cauchy_det_ne_zero {F : Type} [Field F] {n : ℕ} {a b : Fin n → F} (ha : Injective a) (hb : Injective b)
    (apart : ∀ i j, a i ≠ b j) : (Matrix.of fun i j => (a i - b j)⁻¹).det ≠ 0 := by
  intro singular
  obtain ⟨c, nonzero, kernel⟩ := Matrix.exists_mulVec_eq_zero_iff.2 singular
  have weight (j) : nodalWeight univ b j ≠ 0 := nodalWeight_ne_zero hb.injOn (mem_univ j)
  -- By the barycentric formula, this polynomial is the numerator of the combination.
  have zero : interpolate univ b (fun j => c j / nodalWeight univ b j) = 0 :=
    eq_zero_of_degree_lt_of_eval_index_eq_zero univ ha.injOn (degree_interpolate_lt _ hb.injOn) fun i _ => by
      have root : ∑ j, (a i - b j)⁻¹ * c j = 0 := congrFun kernel i
      rw [eval_interpolate_not_at_node _ fun j _ => apart i j]
      refine mul_eq_zero_of_right _ ((sum_congr rfl fun j _ => ?_).trans root)
      rw [mul_right_comm, mul_div_cancel₀ _ (weight j), mul_comm]
  refine nonzero (funext fun l => ?_)
  have atPole := eval_interpolate_at_node (fun j => c j / nodalWeight univ b j) hb.injOn (mem_univ l)
  rw [zero, eval_zero] at atPole
  exact (div_eq_zero_iff.1 atPole.symm).resolve_right (weight l)

/-- There is MDS mixing as soon as there are `2 K` words, since the submatrices of a Cauchy matrix are Cauchy matrices. -/
theorem exists_mds (hw : w ≠ 0) (room : 2 * K ≤ N w) : ∃ L : Column K w ≃+ Column K w, IsMDS L := by
  let F := GaloisField 2 w
  let read : Word w ≃+ F := (Module.finBasisOfFinrankEq F2 F (GaloisField.finrank 2 hw)).equivFun.symm.toAddEquiv
  obtain ⟨point⟩ : Nonempty (Fin K ⊕ Fin K ↪ F) := Embedding.nonempty_of_card_le <| by
    rwa [GaloisField.fintype_card 2 w hw, Fintype.card_sum, Fintype.card_fin, ← two_mul]
  let A : Matrix (Fin K) (Fin K) F := .of fun i j => (point (.inl i) - point (.inr j))⁻¹
  have minors (n) (rows cols : Fin n ↪ Fin K) : (A.submatrix rows cols).det ≠ 0 :=
    cauchy_det_ne_zero (point.injective.comp (Sum.inl_injective.comp rows.injective))
      (point.injective.comp (Sum.inr_injective.comp cols.injective)) fun _ _ => point.injective.ne Sum.inl_ne_inr
  let L : Column K w →+ Column K w := .mk' (fun x i => read.symm (∑ j, A i j * read (x j))) fun x y =>
    funext fun i => by simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
  have multiplies (x i) : read (L x i) = ∑ j, A i j * read (x j) := read.apply_symm_apply _
  have injective : Injective L := (injective_iff_map_eq_zero L).2 fun x zero => by
    have : (fun j => read (x j)) = 0 := Matrix.eq_zero_of_mulVec_eq_zero (minors K (.refl _) (.refl _)) <|
      funext fun i => (multiplies x i).symm.trans (by rw [zero]; exact map_zero read)
    exact funext fun j => read.injective ((congrFun this j).trans (map_zero read).symm)
  exact ⟨.ofBijective L (Finite.injective_iff_bijective.1 injective), F, inferInstance, read, A, minors, multiplies⟩

/-- The hypothesis of Theorem 4.1 on the mixing can be met. -/
theorem exists_mds_mixing (K : ℕ) : ∃ Λ : ∀ w, Mixing K w, ∀ᶠ w in Filter.atTop, ∀ round k, IsMDS (Λ w round k) := by
  have (w : ℕ) : ∃ L : Column K w ≃+ Column K w, 2 * K < w → IsMDS L := by
    by_cases large : 2 * K < w
    · exact (exists_mds (by omega) (large.trans Nat.lt_two_pow_self).le).imp fun _ mds _ => mds
    · exact ⟨.refl _, (absurd · large)⟩
  choose L mds using this
  exact ⟨fun w _ _ => L w, (Filter.eventually_gt_atTop (2 * K)).mono fun w large _ _ => mds w large⟩

/-- Mixing that leaves the words alone is not admissible. -/
theorem not_admissible_refl (two_le : 2 ≤ K) (pos : 1 ≤ w) : ¬Admissible (K := K) (w := w) fun _ _ => .refl _ := by
  intro admissible
  have entry := ((admissible 0 ⟨0, by omega⟩).1 ⟨0, by omega⟩ ⟨1, two_le⟩).1 (a₁ := 0) (a₂ := 1) (by simp)
  simpa using congrFun entry ⟨0, pos⟩

/-! ## The range of the theorem -/

/-- The assumption of Theorems 4.1 and 9.2 on finding a key can be false, and is so above `(K + 1)/2`. -/
theorem not_hard_with_many_plaintexts {ρ : ℝ} (three_le : 3 ≤ K) (many : (K + 1) / 2 < ρ) :
    ¬PolynomiallyHard (HardForSomeKey K) ρ := by
  intro hard
  obtain ⟨c, attack⟩ := many_plaintexts_reveal_a_key K ρ three_le many
  obtain ⟨w, ⟨attack, Λ, admissible, hard⟩, large⟩ := ((attack.and (hard c)).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨A, small, succeeds⟩ := attack Λ admissible
  obtain ⟨S, fails⟩ := hard A small
  have : (1 / N w : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.pow_le_pow_right two_pos large)
  linarith [succeeds S]

/-- Theorem 4.1 also applies far below that threshold, with mixing that is MDS. -/
theorem public_keys_below_the_attacks : ∀ᶠ K : ℕ in Filter.atTop, ∃ Λ : ∀ w, Mixing K w,
    (∀ᶠ w in Filter.atTop, ∀ round k, IsMDS (Λ w round k)) ∧
      GivesPublicKeys (fun w => HardOnAverage (Λ w)) (K ^ (0.01 : ℝ)) ∧ (K : ℝ) ^ (0.01 : ℝ) < K / 2 := by
  rw [show (0.01 : ℝ) = 1 / 100 by norm_num]
  have below : ∀ᶠ K : ℕ in Filter.atTop, (K : ℝ) ^ (1 / 100 : ℝ) < K / 2 := by growth
  filter_upwards [cipher_gives_public_keys (1 / 100) (by norm_num), below] with K all below
  obtain ⟨Λ, mds⟩ := exists_mds_mixing K
  exact ⟨Λ, mds, all _ le_rfl Λ mds, below⟩

/-! ## Guessing fails -/

/-- Under a uniform key, each word of a ciphertext is uniform, thanks to the last layer alone. -/
theorem ciphertext_word_uniform (Λ : Mixing K w) (x : Block K w) (k i : Fin K) :
    (law fun S : Key K w => encrypt Λ S x k i) = unif (Word w) :=
  law_eq_unif_of_symm fun a b => ⟨Equiv.mulLeft fun layer _ _ => if layer = 2 then Equiv.swap a b else 1, fun S =>
    show Equiv.swap a b (encrypt Λ S x k i) = a ↔ _ by rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]⟩

/-- An attacker of any size that ignores the ciphertexts succeeds with probability at most `1 / N`. -/
theorem blind_attacker_fails [NeZero K] (Λ : Mixing K w) (A : (Fin M → Block K w) → Tables K w) :
    (unif (Key K w)).ex (success Λ fun data => A fun i => (data i).1) ≤ 1 / N w := by
  refine (Law.ex_comm _ (unif (Fin M → Block K w)) _).trans_le (Law.ex_le_const _ fun x => ?_)
  change (unif (Key K w)).pr (Equivalent Λ (A x)) ≤ _
  by_cases isKey : ∃ T, tables T = A x
  · obtain ⟨T, guess⟩ := isKey
    rw [← card_word, ← pr_eq_of_unif (ciphertext_word_uniform Λ 0 0 0) (encrypt Λ T 0 0 0)]
    refine Law.pr_mono _ fun S ⟨T', guess', same⟩ => ?_
    obtain rfl : T = T' := funext₃ fun layer k i => DFunLike.coe_injective (congrFun₃ (guess.trans guess'.symm) layer k i)
    rw [same]
  · rw [Law.pr_eq_zero _ fun S ⟨T, guess, _⟩ => isKey ⟨T, guess⟩]
    positivity

/-- So without samples the assumption holds, at every size. -/
theorem hard_without_samples [NeZero K] (Λ : Mixing K w) (two_le : 2 ≤ w) (Z : ℕ) : HardOnAverage Λ 0 Z := by
  intro A _
  have blind := blind_attacker_fails (M := 0) Λ fun _ => A Fin.elim0
  have four : (4 : ℝ) ≤ N w := by exact_mod_cast Nat.pow_le_pow_right two_pos two_le
  rw [show A = fun _ => A Fin.elim0 from funext fun data => congrArg A (Subsingleton.elim _ _)]
  exact blind.trans_lt (one_div_lt_one_div_of_lt two_pos (by linarith))

end SecretSBoxes.Cipher
