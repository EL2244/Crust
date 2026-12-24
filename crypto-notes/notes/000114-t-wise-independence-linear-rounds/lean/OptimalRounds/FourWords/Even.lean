import OptimalRounds.FourWords.FourRounds

/-!
# The cipher is an even permutation

Every shear in the cipher is a commutator, and so is even. The last two values of an even permutation are determined by
the others, so the cipher is never close to `(N - 1)`-wise independent.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv Function

/-- A random even permutation never acts like a transposition on all but one of the points. -/
theorem not_pointwiseClose_of_even {V K : Type} [Fintype V] [DecidableEq V] [Nontrivial V] [Finite K] [Nonempty K]
    {E : K → Perm V} (even : ∀ key, E key ∈ alternatingGroup V) {ε : ℝ} (hε : ε < 1) :
    ¬PointwiseClose (law fun key => ⇑(E key)) (Fintype.card V - 1) ε := fun close => by
  obtain ⟨a, b, ne⟩ := exists_pair_ne V
  let others : Fin (Fintype.card V - 1) ≃ {v // v ≠ a} := (Fintype.equivFinOfCardEq (by simp)).symm
  have distinct : Injective fun i => (others i).val := Subtype.val_injective.comp others.injective
  have likely :=
    separationAtMost_iff.1 (separation_of_pointwise close) _ _ distinct ((Equiv.swap a b).injective.comp distinct)
  obtain ⟨key, agrees⟩ := (unif K).exists_of_pr_pos ((mul_pos (sub_pos.2 hε) (p₀_pos (Nat.sub_le _ 1))).trans_le likely)
  have elsewhere (v : V) (hv : v ≠ a) : E key v = Equiv.swap a b v := by simpa using agrees (others.symm ⟨v, hv⟩)
  have everywhere : E key = Equiv.swap a b := Equiv.ext fun v => by
    obtain ⟨w, hw⟩ := (E key).surjective (Equiv.swap a b v)
    grind
  have sign := Perm.mem_alternatingGroup.1 (even key)
  rw [everywhere, Perm.sign_swap ne] at sign
  exact absurd sign (by decide)

variable {F : Type} [Field F] [CharP F 2] [Fintype F] [DecidableEq F]

omit [Field F] [CharP F 2] in
theorem even_of_commutator {a b c : Perm (Block F)} (h : a * b = b * a * c) : c ∈ alternatingGroup (Block F) := by
  have signs := congrArg Perm.sign h
  rw [map_mul, map_mul, map_mul, mul_comm] at signs
  exact left_eq_mul.1 signs

omit [CharP F 2] in
theorem SL_even : SL F ≤ alternatingGroup (Block F) := adding_le_iff.2 fun i _ k _ => by
  obtain rfl | hik := eq_or_ne i k
  · simp
  obtain ⟨j, hij, hjk⟩ := (by decide : ∀ i k : Fin 4, ∃ j, i ≠ j ∧ j ≠ k) i k
  exact Tv_le_iff.2 fun c => mul_one c ▸ even_of_commutator (root_slope hij hjk hik 1 c)

theorem translations_even : translations (Block F) ≤ alternatingGroup (Block F) :=
  translations_le SL_even <| Tv_le_iff.2 fun c =>
    even_of_commutator (a := shear 3 (· 0) 1) (b := shear 0 (fun _ => 1) c) (by compute_words)

theorem round_even : fourWordRound F ∈ alternatingGroup (Block F) := by
  rw [← inv_mem_iff, round_inv]
  exact mul_mem (even_of_commutator (a := shear 0 (· 3) 1) (b := shear 3 (fun x => x 1 * x 2) 1) (by compute_words))
    (SL_even (permuteWords_mem_SL _))

theorem cipher_even (r : ℕ) (keys : Fin (r + 1) → Block F) :
    keyAlternating (fun _ => fourWordRound F) r keys ∈ alternatingGroup (Block F) := by
  induction r with
  | zero => exact translations_even (addKey_mem _)
  | succ r ih => exact mul_mem (mul_mem (translations_even (addKey_mem _)) round_even) (ih _)

end OptimalRounds.FourWords
