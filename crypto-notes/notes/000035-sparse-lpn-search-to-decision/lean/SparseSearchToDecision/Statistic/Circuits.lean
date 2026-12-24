import SparseSearchToDecision.Background.Subsets
import SparseSearchToDecision.Estimator.Predictor
import SparseSearchToDecision.Statistic.Basic

/-!
# Circuits for the cleaned predictor

The cleaned predictor is a weighted sum of Yao's predictor and of functions of a few samples. A function of a few
samples is looked up in a table, and so is the answer to whether a few tuples form a cover. A weighted sum is computed
in expectation by choosing one of its terms at random, which costs no gates at all.
-/

noncomputable section
namespace SparseSearchToDecision
open Complexity Cryptography Finset Function

variable {X ι : Type} [Bits X] {n m k s w : ℕ}

/-! ## Weighted sums -/

namespace ComputedInMean
variable {f g : X → ℝ} {R R' δ : ℝ}

theorem add_mul (hf : ComputedInMean f R s) (hg : ComputedInMean g 1 s) (pos : 0 < R) (nonneg : 0 ≤ δ) :
    ComputedInMean (fun x => f x + δ * g x) (R + δ) s := by
  obtain ⟨A, circuit_A, computes_f⟩ := hf
  obtain ⟨B, circuit_B, computes_g⟩ := hg
  have total_pos : 0 < R + δ := by linarith
  refine ⟨fun x => (coin (R / (R + δ))).bind fun first => bif first then A x else B x,
    .coins _ fun | true => circuit_A | false => circuit_B, fun x => ?_⟩
  rw [meanSign_bind, ex_coin (div_pos pos total_pos).le ((div_le_one total_pos).2 (by linarith))]
  simp only [computes_f, computes_g, Bool.cond_true, Bool.cond_false]
  field_simp
  ring

theorem mono (hf : ComputedInMean f R s) (pos : 0 < R) (le : R ≤ R') : ComputedInMean f R' s := by
  have zero : ComputedInMean (fun _ : X => 0) 1 s :=
    ⟨_, .coins (unif F2) fun c => .pure (IsProj.const c).hasCirc, fun _ => by simp [meanSign_bind]⟩
  simpa using hf.add_mul zero pos (sub_nonneg.2 le)

end ComputedInMean

namespace Statistic

/-! ## Tables and the test for small covers -/

/-- The size of a table for a function of `w` samples. -/
def tableSize (n k w : ℕ) : ℕ := (n ^ k * 2) ^ w * (w * (k * n + 1) + 2)

/-- The size of the test whether `m` tuples contain a cover of size at most `w`. -/
def coverTestSize (n m k w : ℕ) : ℕ := (m + 1) ^ w * (tableSize n k w + 1)

/-- The number of gates, `n ^ O(L)`, by which the cleaned predictor exceeds the distinguisher. -/
def overhead (n m k L : ℕ) : ℕ := tableSize n k L + coverTestSize n m k (L + 1) + 4

variable [Fintype ι] [NeZero n] {S : Finset ι}

theorem hasCirc_table {f : (ι → Sample n k) → F2} (few : DependsOn f S) (small : #S ≤ w) :
    HasCirc f (tableSize n k w) := by
  have short : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow n.lt_two_pow_self.le
  have pos : 0 < n ^ k * 2 := Nat.mul_pos (Nat.pow_pos (NeZero.pos n)) two_pos
  refine (hasCirc_of_dependsOn few).mono ?_
  calc _ = (n ^ k * 2) ^ #S * (#S * (k * Nat.clog 2 n + 1) + 2) := by simp
    _ ≤ tableSize n k w := Nat.mul_le_mul (Nat.pow_le_pow_right pos small) (by gcongr)

/-- A randomized function of a few samples is a random table. -/
theorem randomCirc_table {A : (ι → Sample n k) → Law F2} (few : DependsOn A S) (small : #S ≤ w) :
    RandomCirc A (tableSize n k w) := by
  classical
  have entry (table : (ι → Sample n k) → F2) : HasCirc (fun z => table (S.piecewise z default)) (tableSize n k w) :=
    hasCirc_table (fun z z' same => congrArg table (S.piecewise_congr same fun _ _ => rfl)) small
  refine (RandomCirc.coins (Law.pi A) fun table => .pure (entry table)).congr fun z => ?_
  rw [Law.bind_pure_comp, Law.pi_map_apply]
  exact few fun i hi => (piecewise_eq_of_mem _ _ _ hi).symm

variable {A : X → ι → Tuple n k}

open Classical in
theorem hasCirc_girthAbove (wires : IsProj A) (t w : ℕ) (count : Fintype.card ι ≤ m) :
    HasCirc (fun x => if GirthAbove t w (A x) then (1 : F2) else 0) (coverTestSize n m k w) := by
  have one_set (I : Finset ι) (small : #I ≤ w) :
      HasCirc (fun x => if IsCover t (A x) I then (0 : F2) else 1) (tableSize n k w) := by
    have few : DependsOn (fun z : ι → Sample n k => if IsCover t (fun i => (z i).1) I then (0 : F2) else 1) I :=
      fun _ _ same => if_congr (isCover_congr fun i hi => congrArg Prod.fst (same i hi)) rfl rfl
    have as_samples : IsProj fun x i => (A x i, (0 : F2)) := by fun_prop
    exact ((hasCirc_table few small).comp_proj as_samples :)
  refine ((HasCirc.prod {I : Finset ι | #I ≤ w} fun I hI => one_set I (mem_filter.1 hI).2).congr fun x => ?_).mono ?_
  · exact F2.prod_eq_ite _ _ (forall_congr' fun I => by by_cases cover : IsCover t (A x) I <;> simp [cover])
  · exact Nat.mul_le_mul_right _ ((card_small_sets_le w).trans (Nat.pow_le_pow_left (Nat.succ_le_succ count) w))

open Classical in
/-- Running `B` only if there is no small cover. -/
theorem randomCirc_if_girthAbove (wires : IsProj A) (t w : ℕ) (count : Fintype.card ι ≤ m) {B : X → Law F2}
    (circuit : RandomCirc B s) (otherwise : Law F2) :
    RandomCirc (fun x => if GirthAbove t w (A x) then B x else otherwise) (s + coverTestSize n m k w + 3) := by
  obtain ⟨C, small, runs⟩ := circuit
  refine ⟨C.bind fun f => otherwise.map fun c x => if GirthAbove t w (A x) then f x else c, fun g hg => ?_, fun x => ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map] at hg
    obtain ⟨f, hf, c, -, rfl⟩ := hg
    have choice := (hasCirc_girthAbove wires t w count).ite (small f hf) ((IsProj.const c).hasCirc (s := 0))
    exact (choice.congr fun x => by simp).mono (by rw [len_F2]; omega)
  · by_cases girth : GirthAbove t w (A x) <;> simp [girth, runs, Law.bind_pure_comp]

/-! ## The terms of the cleaned predictor -/

/-- Yao's predictor for `D_L`. -/
theorem computedInMean_predictor {D : Samples n m k → F2} (circuit : HasCirc D s) (null : Law F2) (t L : ℕ) (j : Fin m)
    (a : Tuple n k) :
    ComputedInMean (fun z => meanSign (predictor null (rejectCovers t L (deterministic D)) j a z)) 1
      (s + overhead n m k L) := by
  have truncated : RandomCirc (rejectCovers t L (deterministic D)) (s + coverTestSize n m k (L + 1) + 3) :=
    randomCirc_if_girthAbove (IsProj.fst .id) t (L + 1) (Fintype.card_fin m).le (.pure circuit) _
  have wires (y : F2) (fresh : Str m) : IsProj fun z => question j a z y fresh := by
    have input (i : Fin m) : IsProj fun z : Fin (m - 1) → Sample n k =>
        (seat j i).elim (a, y) fun l => if i < j then z l else ((z l).1, fresh i) := by
      cases seat j i
      exacts [.const (a, y), .ite _ (.apply _) ((IsProj.apply _).fst.prodMk (.const _))]
    exact (IsProj.pi fun i => (input i).fst).prodMk (.pi fun i => (input i).snd)
  have yao : RandomCirc (predictor null (rejectCovers t L (deterministic D)) j a)
      (s + coverTestSize n m k (L + 1) + 3 + 1) :=
    .coins (null.iid (Fin m)) fun fresh => .coins (unif F2) fun y =>
      (truncated.comp_proj (wires y fresh)).map (IsProj.op (· + ·) .id (.const y))
  exact ⟨_, yao.mono (by unfold overhead; omega), fun _ => (one_mul _).symm⟩

/-- A bounded function of at most `L` samples, set to zero on small covers. -/
theorem computedInMean_few {L : ℕ} {g : (ι → Sample n k) → ℝ} (few : DependsOn g S) (small : #S ≤ L)
    (bounded : ∀ z, |g z| ≤ 1) (count : Fintype.card ι + 1 = m) (t s : ℕ) (a : Tuple n k) :
    ComputedInMean (fun z => ind (GirthAbove t (L + 1) (withTarget a z)) * g z) 1 (s + overhead n m k L) := by
  have table : RandomCirc (fun z => bernoulliBit ((1 - g z) / 2)) (tableSize n k L) :=
    randomCirc_table (fun z z' same => by simp only [few same]) small
  have wires : IsProj fun z : ι → Sample n k => withTarget a z :=
    .pi fun | none => .const a | some i => (IsProj.apply i).fst
  refine ⟨_, (randomCirc_if_girthAbove wires t (L + 1) (Fintype.card_option.trans count).le table (unif F2)).mono
    (by unfold overhead; omega), fun z => ?_⟩
  by_cases girth : GirthAbove t (L + 1) (withTarget a z)
  · obtain ⟨above, below⟩ := abs_le.1 (bounded z)
    simp only [ind_pos girth, ite_eq_left girth, meanSign]
    rw [ex_bernoulliBit (by linarith) (by linarith), bitSign_one, bitSign_zero]
    ring
  · simp [girth]

end Statistic
end SparseSearchToDecision
