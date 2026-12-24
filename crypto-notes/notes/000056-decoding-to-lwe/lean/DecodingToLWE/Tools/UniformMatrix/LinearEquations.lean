import DecodingToLWE.Preliminaries.Reductions.Hardness
import DecodingToLWE.Tools.UniformMatrix.Reduction

/-! # Making a designed matrix uniform (Corollary 7.9)

This is Lemma 7.8 for the noisy codewords `M g + e` of a matrix `M` with any distribution, such as one that contains the lines.
To get samples without errors, put an identity matrix beside `M`. Its codewords are uniform, so they need no noise. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card

namespace ColumnHybrids
variable {B : Prims} {R m k : Type} (l I J : Type) [Ring R] [Finite R] [Fintype m] [Fintype k] [Fintype l] [Fintype I]
  [Fintype J] [Nonempty J] (𝓜 : Law (Matrix m k R)) (χ : Law (m → R))

/-- The map `(g, g') ↦ (M g, g')`. -/
def beside (M : Matrix m k R) : (k ⊕ l → R) →+ (m ⊕ l → R) :=
  .mk' (fun v => Sum.elim (M *ᵥ (v ∘ Sum.inl)) (v ∘ Sum.inr)) fun v w => by simp only [Pi.add_comp, mulVec_add, Sum.elim_add_add]

/-- Its noisy codewords are those of `M`, followed by uniform entries. -/
theorem noisyCodeword_of_equations :
    Tight B (noisyEquations 𝓜 (unif _) χ).adv (noisyCodeword 𝓜 (beside l) fun _ => (Sum.elim · 0) <$> χ).adv (#m + 2 * #l) := by
  refine .of_maps (f := fun v => unif (l → R) >>= fun u => pure (v.1, Sum.elim v.2 u)) (by wire; cost)
    (ext_ex fun T => ?_) (ext_ex fun T => ?_)
  all_goals simp only [noisyEquations, noisyCodeword, ex_bind, ex_map, ex_pure, ex_unif_elim]
  refine ex_congr fun M => (ex_comm _ _ _).trans (ex_congr fun e => ex_congr fun s => ex_congr fun u => ?_)
  refine congrArg (fun y => T (M, y)) (funext fun i => ?_)
  cases i with
  | inl i => exact add_comm ((M *ᵥ s) i) (e i)
  | inr i => exact (zero_add (u i)).symm

/-- The conclusion of Lemma 7.8 no longer depends on the designed matrix, so that matrix can be dropped. -/
theorem forget_designed_matrix :
    Tight B (noisySum 𝓜 J fun (_ : I) _ => (Sum.elim · (0 : l → R)) <$> χ).adv
      (noisyKnapsack (G := m ⊕ l → R) do let x ← oneFromEach I J; let e ← total fun _ : I => χ; pure (x, Sum.elim e 0)).adv
      0 := by
  refine .of_maps Prog.snd (ext_ex fun T => ?_) (ext_ex fun T => ?_)
  · dsimp only [noisySum]
    rw [pi_map (fun _ : I => χ) fun _ e => Sum.elim e (0 : l → R)]
    simp only [givenColumns, noisyKnapsack, vsUniform, planted, oneFromEach, total, ex_bind, ex_map, ex_pure, ex_const,
      sum_pick_smul, Finset.sum_add_distrib]
    refine ex_congr fun a => ex_congr fun b => ex_congr fun e => congrArg (fun y => T (a, _ + y)) (funext fun i => ?_)
    cases i <;> simp [Finset.sum_apply]
  · simp only [noisySum, givenColumns, noisyKnapsack, vsUniform, ex_bind, ex_pure, ex_const, ex_unif_pair]

end ColumnHybrids

open ColumnHybrids in
/-- The reduction of Corollary 7.9. It uses the designed matrix twice for each column, and the subset sum once. -/
theorem designed_matrix_to_uniform (B : Prims) (R m k l I J : Type) [Ring R] [Finite R] [Arith B R] [Fintype m] [Fintype k]
    [Fintype l] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] (𝓜 : Law (Matrix m k R)) (χ : Law (m → R)) :
    ReducesFrom B (twoProblems ⟨(noisyEquations 𝓜 (unif _) χ).adv⟩ ⟨(subsetSumIn (k ⊕ l → R) I J).adv⟩)
      (noisyKnapsack (G := m ⊕ l → R) do let x ← oneFromEach I J; let e ← total fun _ : I => χ; pure (x, Sum.elim e 0)).adv
      (1000 * (#I * #J + 1) * (#I + 1) * (#J + (#m + #l + 1) * (#k + 1))) fun ε => 2 * #I * #J * ε true + ε false := by
  obtain ⟨c, hc⟩ : ∃ c, c = (#m + #l + 1) * (#k + 1) := ⟨_, rfl⟩
  have encode : Fn B (fun p : Matrix m k R × (k ⊕ l → R) => Sum.elim (p.1 *ᵥ (p.2 ∘ Sum.inl)) (p.2 ∘ Sum.inr)) (3 * c) := by
    wire; rw [hc]; cost
  have columns := uniform_columns B _ _ _ I J 𝓜 (beside l) (fun _ _ => (Sum.elim · 0) <$> χ) (3 * c)
    ((Adds.vec B R _).le (by rw [hc]; cost)) ((Adds.vec B R _).le (by rw [hc]; cost)) encode
    (fun _ => (Prog.draw _).le (by rw [hc]; cost)) (by rw [hc]; cost)
  let P := twoProblems ⟨(noisyEquations 𝓜 (unif _) χ).adv⟩ ⟨(subsetSumIn (k ⊕ l → R) I J).adv⟩
  have equations := columns.sub (P := P) (c := 2 * c) (l := fun i ε => ε i.isSome) fun
    | some _ => (ReducesFrom.of_reduces (P := P) true (noisyCodeword_of_equations l 𝓜 χ)).cost (by rw [hc]; cost)
    | none => (ReducesFrom.self (P := P) false).cost (Nat.zero_le _)
  refine (equations.step (forget_designed_matrix l I J 𝓜 χ)).le ?_ fun ε => le_of_eq ?_
  · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := Nat.exists_eq_succ_of_ne_zero (hc ▸ Nat.mul_ne_zero (by omega) (by omega))
    rw [← hc]; clear * -; cost
  · simp only [Option.isSome_some, Option.isSome_none, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **Corollary 7.9.** Suppose that `M g + e` is pseudorandom given `M`, and that sparse subset sum is hard with lists indexed
by `I` and entries indexed by `J`. Then `A x + e₁ + … + e_w` is pseudorandom for a uniform matrix `A`, a regular secret `x` and
one copy of the errors for each list. There may be further equations without errors, indexed by `l`. -/
theorem ProgramHard.uniform_matrix [Subroutines] {q K a : ℕ} [NeZero q] {m k l I J : Type} [Fintype m] [Fintype k] [Fintype l]
    [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] {𝓜 : Law (Matrix m k (ZMod q))} {χ : Law (m → ZMod q)}
    (h : ProgramHard (noisyEquations 𝓜 (unif _) χ).adv (K ^ (a + 30)))
    (sums : ProgramHard (subsetSumIn (k ⊕ l → ZMod q) I J).adv (K ^ (a + 30)))
    (two : 2 ≤ K) (hq : q ≤ K) (hm : #m ≤ K) (hk : #k ≤ K) (hl : #l ≤ K) (hI : #I ≤ K) (hJ : #J ≤ K) :
    ProgramHard (noisyKnapsack (G := m ⊕ l → ZMod q) do
      let x ← oneFromEach I J; let e ← total fun _ : I => χ; pure (x, Sum.elim e 0)).adv (K ^ a) := by
  have := Gates.arith (L := K ^ 2) q (by poly) (by poly)
  refine .ofFrom (designed_matrix_to_uniform (gates (K ^ 2)) _ m k l I J 𝓜 χ) (both h sums) (by poly) (by poly)
    (le_trans (le_of_eq ?_) (mul_inv_le_inv (F := 2 * #I * #J + 1) (L := K ^ (a + 30)) (Nat.pow_pos (by omega)) (by poly)))
  rw [Nat.cast_succ, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, add_mul, one_mul]

end DecodingToLWE
