import QuantumMerkle.Quantum.Dephasing
import QuantumMerkle.Quantum.Means

/-! # The inner and outer costs multiply (Section 5.5)

There is an outer table, with an operator `B`, and for each of its entries an inner table, with an operator `W i`. The
entry `key F i` of the outer table `F` is the key of the inner puzzle `i`. We read each key for the attacker ahead of
time, with probability equal to her progress on its puzzle, and evaluate `B` only then. The resulting operator `Γ` is an
affine function of each `W i`, whose coefficient is the effect on `B` of reading one key. So a query to an inner table
moves `Γ` by the product of what it does to `W i` and what a query to the key would do to `B`.

This file has the four steps of Lemma 5.9, for any operators. Nothing here refers to the tree. -/

noncomputable section
namespace QuantumMerkle
open Matrix Shared.Quantum
open scoped Kronecker ComplexOrder
variable {Outer Inner I Y : Type} [DecidableEq Inner] [Fintype I] [DecidableEq I] [DecidableEq Y]

/-- The measurement `{W, 1 - W}` of an inner table. The outcome `true` says that its key is to be read. -/
def solvedTest (W : Op Inner) (solved : Bool) : Op Inner := if solved then 1 - W else W

/-- **Equation (5.7).** The operator `Γ`. -/
def compose (key : Outer → I → Y) (B : Op Outer) (W : I → Op Inner) : Op (Outer × (I → Inner)) :=
  ∑ solved : I → Bool, dephase key {i | solved i} B ⊗ₖ tensorPi fun i => solvedTest (W i) (solved i)

theorem compose_apply (key : Outer → I → Y) (B : Op Outer) (W : I → Op Inner) (x y : Outer × (I → Inner)) :
    compose key B W x y = B x.1 y.1 * ∏ i, (if key x.1 i = key y.1 i then 1 else W i) (x.2 i) (y.2 i) := by
  have each (i) : (if key x.1 i = key y.1 i then 1 else W i) (x.2 i) (y.2 i) =
      ∑ solved : Bool, if solved → key x.1 i = key y.1 i then solvedTest (W i) solved (x.2 i) (y.2 i) else 0 := by
    by_cases same : key x.1 i = key y.1 i <;> simp [solvedTest, same]
  simp only [each, Fintype.prod_sum, Fintype.prod_ite_zero, Finset.mul_sum]
  simp [compose, Matrix.sum_apply, dephase, tensorPi_apply]

variable [Fintype Inner]

theorem isPOVM_solvedTest {W : Op Inner} (effect : IsEffect W) : IsPOVM (solvedTest W) where
  posSemidef := Bool.rec effect.posSemidef effect.le_one
  sum_eq_one := by simp [solvedTest]

variable [Fintype Outer] [DecidableEq Outer] [Fintype Y] {key : Outer → I → Y} {B : Op Outer} {W : I → Op Inner}
  {η η' : ℝ} (inner : ∀ i, IsEffect (W i))
include inner

theorem opNorm_compose_le : (compose key B W).opNorm ≤ B.opNorm :=
  opNorm_sum_kronecker_le (isPOVM_tensorPi fun i => isPOVM_solvedTest (inner i)) (opNorm_nonneg B) fun _ =>
    opNorm_dephase_le ..

theorem isEffect_compose (outer : IsEffect B) : IsEffect (compose key B W) :=
  isEffect_sum_kronecker (isPOVM_tensorPi fun i => isPOVM_solvedTest (inner i)) fun _ => isEffect_dephase _ _ outer

/-- **Step 1: the initial value.** In a product state each key is read with probability `1 - ⟨W i⟩`, at a cost of `η`. -/
theorem le_meanIn_compose (outer : ∀ i, MovesAtMost (key · i) B η) {χ : Ket Outer} {ψ : I → Ket Inner} (hχ : IsState χ)
    (hψ : ∀ i, IsState (ψ i)) :
    meanIn χ B - η * ∑ i, (1 - meanIn (ψ i) (W i)) ≤
      meanIn (tensor χ fun x : I → Inner => ∏ i, ψ i (x i)) (compose key B W) := by
  have test (i) := isPOVM_solvedTest (inner i)
  let outcome (i : I) : Law Bool := .ofMass (fun solved => meanIn (ψ i) (solvedTest (W i) solved))
    (fun solved => meanIn_nonneg _ ((test i).posSemidef solved))
    (by rw [← meanIn_sum, (test i).sum_eq_one, meanIn_one, (hψ i).normSq_eq])
  have chance (i) : ((Law.pi outcome).pr fun solved => solved i = true) = 1 - meanIn (ψ i) (W i) := by
    rw [Law.pr_pi_apply outcome i (· = true), ← Law.mass, Law.mass_ofMass, solvedTest, ite_eq_left rfl, meanIn_sub, meanIn_one,
      (hψ i).normSq_eq]
  calc meanIn χ B - η * ∑ i, (1 - meanIn (ψ i) (W i))
      = (Law.pi outcome).ex fun solved => meanIn χ B - η * Finset.card {i | solved i} := by
        rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul, Law.ex_card_filter]
        simp only [chance]
    _ ≤ (Law.pi outcome).ex fun solved => meanIn χ (dephase key {i | solved i} B) := Law.ex_mono _ fun solved =>
        sub_le_comm.1 <| (meanIn_sub ..).ge.trans <| (meanIn_le_opNorm hχ _).trans (opNorm_sub_dephase_le _ outer)
    _ = _ := by
        rw [compose, meanIn_sum, Law.ex_eq_sum_mass]
        refine Fintype.sum_congr _ _ fun solved => ?_
        rw [meanIn_kronecker_tensorPi _ _ _ fun i => ((test i).posSemidef _).isHermitian, Law.mass_pi, mul_comm]
        simp only [outcome, Law.mass_ofMass]

/-- **Step 2: the coefficient of `W i`**, equation (5.9). If the answer to a query depends only on the inner table `i` and
its key, then the query moves `Γ` as it moves `Γ'' ⊗ W i`, for an operator `Γ''` of norm at most `η`. -/
theorem exists_coefficient (effect : IsEffect B) {i : I} (outer : MovesAtMost (key · i) B η) :
    ∃ Γ'' : Op (Outer × ({j // j ≠ i} → Inner)), Γ''.IsHermitian ∧ Γ''.opNorm ≤ η ∧
      ∀ (value : Y → Inner → Y) (β : ℝ), MovesAtMost (fun r => value (key r.1.1 i) r.2) (Γ'' ⊗ₖ W i) β →
        MovesAtMost (fun x => value (key x.1 i) (x.2 i)) (compose key B W) β := by
  let others (C : Op Outer) := compose (fun F (j : {j // j ≠ i}) => key F j) C fun j => W j
  refine ⟨others (B - dephase key {i} B), ?_, ?_, fun value β moves phase bounded => ?_⟩
  · have hermitian {C} (hC : IsEffect C) : (others C).IsHermitian :=
      (isEffect_compose (fun j : {j // j ≠ i} => inner j) hC).posSemidef.isHermitian
    have linear : others (B - dephase key {i} B) = others B - others (dephase key {i} B) := by
      ext
      simp only [others, compose_apply, Matrix.sub_apply, sub_mul]
    exact linear ▸ (hermitian effect).sub (hermitian (isEffect_dephase _ _ effect))
  · exact (opNorm_compose_le fun j : {j // j ≠ i} => inner j).trans (opNorm_sub_dephase_singleton_le outer)
  let split : Outer × (I → Inner) ≃ (Outer × ({j // j ≠ i} → Inner)) × Inner :=
    ((Equiv.refl _).prodCongr ((Equiv.funSplitAt i _).trans (.prodComm ..))).trans (Equiv.prodAssoc ..).symm
  have split_apply (x) : split x = ((x.1, fun j => x.2 j.1), x.2 i) := rfl
  refine le_of_eq_of_le (.trans (congrArg opNorm ?_) (opNorm_submatrix_equiv _ split split)) (moves phase bounded)
  ext x y
  simp only [submatrix_apply, lie_diagonal_apply, kroneckerMap_apply, others, compose_apply, split_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
  generalize (∏ j : {j // j ≠ i}, (_ : ℂ)) = rest
  by_cases same : key x.1 i = key y.1 i
  · by_cases same' : x.2 i = y.2 i <;> simp [dephase, same, same']
  · simp only [dephase, Matrix.sub_apply, of_apply, Finset.mem_singleton, forall_eq, same, ite_false]
    ring

/-- **Step 3: a query to an inner table.** The two costs multiply. -/
theorem movesAtMost_compose_table (effect : IsEffect B) {i : I} (outer : MovesAtMost (key · i) B η) {value : Inner → Y}
    (moves : MovesAtMost value (W i) η') : MovesAtMost (fun x => value (x.2 i)) (compose key B W) (η * η') := by
  obtain ⟨Γ'', -, small, reduce⟩ := exists_coefficient inner effect outer
  refine reduce (fun _ => value) _ fun phase bounded => ?_
  rw [lie_kronecker_snd Γ'' (W i) fun F => phase (value F), opNorm_kronecker]
  exact mul_le_mul small (moves phase bounded) (opNorm_nonneg _) outer.nonneg

/-- **Step 4: a query to an inner tag or key.** Its answer is constant unless the inner table lies in an event `E`. -/
theorem movesAtMost_compose_key (effect : IsEffect B) {i : I} (outer : MovesAtMost (key · i) B η) (value : Y → Inner → Y)
    (E : Inner → Prop) {y : Y} (const : ∀ K F, ¬E F → value K F = y) :
    MovesAtMost (fun x => value (key x.1 i) (x.2 i)) (compose key B W) (4 * (η * (W i * proj E).opNorm)) := by
  classical
  obtain ⟨Γ'', hermitian, small, reduce⟩ := exists_coefficient inner effect outer
  have both := isHermitian_kronecker hermitian (inner i).posSemidef.isHermitian
  have factor : Γ'' ⊗ₖ W i * proj (fun r : _ × Inner => E r.2) = Γ'' ⊗ₖ (W i * proj E) := by
    ext
    simp only [mul_proj_apply, kroneckerMap_apply, mul_ite, mul_zero]
  refine reduce value _ ((movesAtMost_of_const_outside both (fun r => E r.2) fun r => const _ r.2).mono ?_)
  rw [factor, opNorm_kronecker]
  gcongr

/-- **Step 4: a query to the outer tag or key.** Where `B` nearly vanishes, so does `Γ`. -/
theorem opNorm_compose_mul_proj_le (E : Outer → Prop) :
    (compose key B W * proj fun x : Outer × (I → Inner) => E x.1).opNorm ≤ (B * proj E).opNorm := by
  classical
  refine (congrArg opNorm ?_).trans_le (opNorm_compose_le (key := key) inner)
  ext
  simp only [mul_proj_apply, compose_apply, ite_mul, zero_mul]

end QuantumMerkle
