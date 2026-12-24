import BranchingTimeSpace.Programs
import BranchingTimeSpace.Language
import Shared.Complexity.Math.F2
import Shared.Probability.Basic
import Shared.LinearAlgebra.Logb

/-!
# Tests of the statements

The bound of Theorem 1.2 is a fact about the product, and is not due to a weak model or to hypotheses that nothing meets.
-/

namespace BranchingTimeSpace

open Real

variable {ι : Type}

/-- A deterministic program is a randomized one with the same time and space. -/
theorem runsIn_pure (P : Program ι) (T S : ℝ) : Randomized.RunsIn (Law.pure P) T S ↔ P.RunsIn T S := by
  simp [Randomized.RunsIn]

/-- Its success is the fraction of the inputs on which it is right. -/
theorem success_pure [Finite ι] (P : Program ι) (f : (ι → Bit) → Bit) :
    Randomized.success (Law.pure P) f = (unif (ι → Bit)).pr fun x => P.eval x = f x := rfl

/-- Programs choose where to read: two reads compute a function that depends on three bits. -/
theorem adaptive_program : ∃ P : Program (Fin 3), P.RunsIn 2 1 ∧ ∀ x, P.eval x = x (if x 0 = 0 then 1 else 2) := by
  simpa [run] using exists_program (ι := Fin 3) (V := Bit)
    [⟨fun _ => 0, fun _ b => b⟩, ⟨fun v => if v = 0 then 1 else 2, fun _ b => b⟩] 0 id (S := 1) (by simp)

/-- Whenever Theorem 1.2 applies, some program within its bounds computes parity with certainty. -/
theorem parity_within_bounds {N : ℕ} {S : ℝ} (hS : 1 ≤ S) (large : 2 ^ 1000 ≤ 5 * N / S) :
    ∃ R : Randomized (Position N), R.RunsIn (5 * N * logb 2 (5 * N / S) / 1000) S ∧ R.success (fun x => ∑ q, x q) = 1 := by
  replace large := (le_logb_iff_pow_le one_lt_two ((pow_pos two_pos _).trans_le large)).2 large
  obtain ⟨P, runs, eval⟩ := parity_program (ι := Position N)
  refine ⟨Law.pure P, (runsIn_pure ..).2 ⟨runs.time.trans ?_, runs.space.trans (rpow_le_rpow_of_exponent_le one_le_two hS)⟩,
    (success_pure ..).trans (Law.pr_eq_one _ eval)⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast at large ⊢
  linarith [mul_le_mul_of_nonneg_left large N.cast_nonneg]

/-- The hypotheses of `Tradeoff` and `NLogN` can be met: with more time, a program computes the product in the same space. -/
theorem product_within_space {N : ℕ} [NeZero N] (β : FieldBasis N) {S : ℝ} (hS : 2 ≤ S) :
    ∃ R : Randomized (Position N), R.RunsIn (5 * N ^ 5) S ∧ R.Computes (prodBit β) ∧ R.success (prodBit β) = 1 := by
  obtain ⟨P, runs, eval⟩ := constantSpaceProgram N β
  refine ⟨Law.pure P, (runsIn_pure ..).2 ⟨runs.time, runs.space.trans (rpow_le_rpow_of_exponent_le one_le_two hS)⟩,
    fun x => ?_, (success_pure ..).trans (Law.pr_eq_one _ (congrFun eval))⟩
  rw [Law.pr_pure, ite_eq_left (congrFun eval x)]
  norm_num

/-- Lemma 3.1 is a fact about the product: the fourth derivative of parity is constant. -/
theorem Δ_parity {N : ℕ} [NeZero N] (m : ℕ) : Δ m (fun x : Input N => ∑ q, x q) = 1 := by
  have cancel : ∀ (a : Bit) (b : Fin 4 → Bit), ∑ ω : Fin 4 → Bit, (a + ∑ j, ω j * b j) = 0 := by decide
  have derivative (x : Input N) (d : Fin 4 → Input N) : ∑ ω : Fin 4 → Bit, ∑ q, (x + ∑ j, ω j • d j) q = 0 := by
    refine (Finset.sum_congr rfl fun ω _ => ?_).trans (cancel (∑ q, x q) fun j => ∑ q, d j q)
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [Δ, ← bitSign_sum, derivative, bitSign_zero, Law.ex_const]

/-- The field has a basis of `N` elements, for every `N ≥ 1`. -/
theorem nonempty_fieldBasis (N : ℕ) [NeZero N] : Nonempty (FieldBasis N) :=
  ⟨Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (NeZero.ne N))⟩

/-- No way of writing the field is left out: the first bit of the product in any field, in any basis of `N` elements over
`𝔽₂`, is one of the functions `prodBit β`. -/
theorem exists_fieldBasis {N : ℕ} [NeZero N] {F : Type} [Field F] [Algebra Bit F] (γ : Module.Basis (Fin N) Bit F) :
    ∃ β : FieldBasis N, ∀ x, prodBit β x = γ.repr (∏ j, ∑ i, x (j, i) • γ i) 0 := by
  have e : F ≃ₐ[Bit] GaloisField 2 N := GaloisField.algEquivGaloisField 2 N (by simp [Nat.card_congr γ.equivFun.toEquiv])
  exact ⟨γ.map e.toLinearEquiv, fun x => by simp [prodBit, factor]⟩

open Complexity in
/-- The programs without layers in `HardLanguage` can do whatever those of Definition 1.1 can, in the same time and with as
many nodes as all the layers have together. -/
theorem exists_unlayered (P : Program ι) : ∃ B : BranchingProgram ι Bool, B.size = (P.layers.length + 1) * P.width ∧
    ∀ x, B.Outputs (fun i => x i = 1) (P.eval x = 1) P.layers.length := by
  have e : Fin (P.layers.length + 1) × Fin P.width ≃ Fin ((P.layers.length + 1) * P.width) := finProdFinEquiv
  let node (t : ℕ) (v : Fin P.width) : BranchingProgram.Node ι Bool ((P.layers.length + 1) * P.width) :=
    if h : t < P.layers.length
    then .query (P.layers[t].query v) fun b => e (⟨t + 1, by omega⟩, P.layers[t].next v (if b then 1 else 0))
    else .sink (P.output v = 1)
  let B : BranchingProgram ι Bool := ⟨_, e (0, P.start), fun a => node (e.symm a).1 (e.symm a).2⟩
  have lookup (t v) : B.node (e (t, v)) = node t v := by simp [B]
  refine ⟨B, rfl, fun x => ?_⟩
  have follows (t : ℕ) (h : t ≤ P.layers.length) :
      B.run (fun i => x i = 1) t = e (⟨t, by omega⟩, run (P.layers.take t) x P.start) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [BranchingProgram.run, ih (by omega), lookup, List.take_succ_eq_append_getElem h, run_append]
      simp [node, Nat.lt_of_succ_le h, run, ← F2.eq_ite]
  rw [BranchingProgram.Outputs, follows _ le_rfl, lookup, List.take_length]
  exact dite_eq_right (lt_irrefl _)

open Complexity in
/-- The hypotheses of `HardLanguage` can be met: the language of the product has programs without layers of size `O(n⁵)`. -/
theorem prodLanguage_program (β : ∀ N, FieldBasis (N + 1)) {n : ℕ} (long : 5 ≤ n) :
    ∃ (B : BranchingProgram (Fin n) Bool) (T : ℕ), B.size ≤ 4 * (n ^ 5 + 1) ∧
      ∀ x, B.Outputs x (atLength (prodLanguage β) n x) T := by
  let N := n / 5 - 1 + 1
  obtain ⟨P, runs, eval⟩ := constantSpaceProgram N (β _)
  have inside (q : Position N) : q.2.val + N * q.1.val < n := by
    have := Nat.mul_le_mul_left N q.1.is_le
    have := q.2.is_lt
    omega
  let move (layer : Layer (Position N) (Fin P.width)) : Layer (Fin n) (Fin P.width) :=
    ⟨fun v => ⟨_, inside (layer.query v)⟩, layer.next⟩
  have same (x : Fin n → Bit) (l v) : run (List.map move l) x v = run l (fun q => x ⟨_, inside q⟩) v := by
    induction l generalizing v with
    | nil => rfl
    | cons layer rest ih => exact ih _
  obtain ⟨B, size, outputs⟩ := exists_unlayered ⟨P.width, P.start, P.layers.map move, P.output⟩
  refine ⟨B, (P.layers.map move).length, ?_, fun x => ?_⟩
  · have time : P.layers.length ≤ 5 * N ^ 5 := by exact_mod_cast runs.time
    have space : P.width ≤ 4 := by have := runs.space; norm_num at this; exact_mod_cast this
    have short : 5 * N ^ 5 ≤ n ^ 5 :=
      calc 5 * N ^ 5 ≤ (5 * N) ^ 5 := by rw [mul_pow]; omega
        _ ≤ n ^ 5 := Nat.pow_le_pow_left (by omega) 5
    rw [size, List.length_map, mul_comm]
    exact Nat.mul_le_mul space (by omega)
  · have bits : (fun i => decide ((if x i then 1 else 0 : Bit) = 1)) = x := funext fun i => by cases x i <;> rfl
    have parsed : blocks N (List.ofFn x) = fun q => if x ⟨_, inside q⟩ then 1 else 0 := funext fun q => by
      simp only [blocks, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (inside q), Option.getD_some]
    have := outputs fun i => if x i then 1 else 0
    rw [bits, Program.eval, same] at this
    convert this using 1
    rw [atLength, decide_eq_decide, mem_prodLanguage β List.length_ofFn, parsed, ← eval]
    rfl

end BranchingTimeSpace
