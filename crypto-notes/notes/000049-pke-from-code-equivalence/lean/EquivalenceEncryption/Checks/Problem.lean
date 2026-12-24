import EquivalenceEncryption.Rigidity
import EquivalenceEncryption.Scheme.Decryption
import EquivalenceEncryption.Security.FindingTheEntries

/-! # The problem can be solved, but not by guessing, and it has rigid instances -/

noncomputable section
namespace EquivalenceEncryption
variable {p : OddPrime} {n : ℕ}

theorem instances_are_solvable : InstancesAreSolvable := by
  classical
  intro G p n four
  refine ⟨Law.pr_eq_one_iff.2 fun _ => of_mem_randomInstance four, fun I => .pure (Classical.epsilon (Solves G I)), ?_⟩
  refine (Law.ex_congr_support _ fun key drawn => ?_).trans (Law.ex_const _ 1)
  rw [Law.pr_pure, ite_eq_left (Classical.epsilon_spec ⟨key.2, (of_mem_randomInstance four drawn).2⟩)]

/-- Each of the groups has at least `n!` elements. -/
theorem Symmetry.mass_uniform_le (G : Symmetry) (M : Table p n) : (G.uniform p n).mass M ≤ 1 / n.factorial := by
  classical
  let matrix (π : Equiv.Perm (Fin n)) : Table p n := monomialMatrix π fun _ => 1
  have injective : matrix.Injective := fun π σ h => Equiv.ext fun i => by
    simpa [matrix, monomialMatrix_apply] using (congrFun₂ h i (π i)).symm
  have likelier (π) : (G.uniform p n).mass M ≤ (G.uniform p n).mass (matrix π) := by
    simp only [uniform, Law.mass_cond (G.pr_contains_pos p n), mass_unif]
    rw [ite_eq_left (contains_monomialMatrix π fun _ => G.allows_one)]
    split_ifs
    exacts [le_rfl, div_nonneg (one_div_nonneg.2 (Nat.cast_nonneg _)) (Law.pr_nonneg ..)]
  rw [le_div_iff₀' (Nat.cast_pos.2 n.factorial_pos)]
  calc _ = ∑ _π : Equiv.Perm (Fin n), (G.uniform p n).mass M := by simp [Fintype.card_perm]
    _ ≤ ∑ π, (G.uniform p n).mass (matrix π) := Finset.sum_le_sum fun π _ => likelier π
    _ = (G.uniform p n).pr (· ∈ Finset.univ.image matrix) := by rw [Law.pr_mem, Finset.sum_image injective.injOn]
    _ ≤ 1 := Law.pr_le_one ..

/-- For a rigid code, the guess has to be the secret or its negative. -/
theorem guessing_fails : GuessingFails := by
  intro G p n hG four long large A
  have swap : (success G fun I => A I.1) =
      (uniformSelfDual p n).ex fun C => (A C).ex fun guess => (G.uniform p n).pr fun M => Solves G (C, C ⬝ M) guess :=
    (uniformSelfDual p n).ex_congr fun C => (G.uniform p n).ex_comm (A C) _
  rw [swap]
  refine (Law.ex_le_add_pr _ (bad := (¬Rigid 1 ·)) (c := 2 / n.factorial) (by positivity)
    (fun C => Law.ex_le_const _ fun _ => Law.pr_le_one ..) fun C rigid => Law.ex_le_const _ fun guess => ?_).trans
    (add_le_add le_rfl ((most_codes_are_rigid p n 1 four (by omega) le_rfl large).2 long (by omega)))
  calc _ ≤ (G.uniform p n).pr fun M => M = guess ∨ M = -guess := Law.pr_mono_support _ fun M drawn solves =>
        Rigid.solution_unique (I := (C, C ⬝ M)) (not_not.1 rigid) hG hG solves ⟨Symmetry.mem_support_uniform.1 drawn, rfl⟩
    _ ≤ (G.uniform p n).mass guess + (G.uniform p n).mass (-guess) := Law.pr_or_le ..
    _ ≤ 1 / n.factorial + 1 / n.factorial := add_le_add (G.mass_uniform_le _) (G.mass_uniform_le _)
    _ = _ := by ring

/-- Most codes are rigid, so one is. The secret sum of its noisy tables is biased. -/
theorem rigid_keys_exist : RigidKeysExist := by
  intro G p n B hG four long wide narrow large
  have rare := (most_codes_are_rigid p n B four (by omega) (by omega) large).2 long narrow
  obtain ⟨C, selfDual, rigid⟩ : ∃ C : Code p n, SelfDual C ∧ Rigid B C := by
    by_contra! none
    have always : (uniformSelfDual p n).pr (¬Rigid B ·) = 1 :=
      Law.pr_eq_one_iff.2 fun C drawn => none C ((mem_support_uniformSelfDual four).1 drawn)
    exact (always ▸ rare).not_gt ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
  have small : 2 * B < p.val := lt_of_lt_of_le (by omega) ((Nat.le_self_pow four_ne_zero (16 * B + 4)).trans large)
  let M : Table p n := monomialMatrix 1 fun _ => 1
  have secret : Solves G (C, C ⬝ M) M := ⟨Symmetry.contains_monomialMatrix 1 fun _ => G.allows_one, rfl⟩
  refine ⟨(C, C ⬝ M), M, selfDual, rigid, secret, fun uniform => ?_⟩
  have ne : M ≠ 0 := fun zero => by simpa [M, monomialMatrix_apply] using congrFun₂ zero ⟨0, by omega⟩ ⟨0, by omega⟩
  have coefficient := fourier_noisyTable_smul (I := (C, C ⬝ M)) hG (by omega) small selfDual secret 1
  rw [uniform, one_smul, fourier_unif, ite_eq_right ne, ← Complex.ofReal_pow, eq_comm, Complex.ofReal_eq_zero] at coefficient
  exact (coefficient ▸ inv_two_pow_le_bias wide small n).not_gt (by positivity)

end EquivalenceEncryption
