import QuantumIdealCipher.Oracles.Soundness.Circuits
import Shared.LinearAlgebra.Estimates
import Shared.Probability.Uniform

/-! # The compressed oracle imitates the ideal object

No algorithm with few queries can tell the compressed oracle from a uniformly random family of functions or
permutations. The paper gets this from isometric embeddings, due to Zhandry for functions and to Kim for permutations
(Lemmas 9.4 and 9.10). Here an embedding that is not known to be an isometry is enough, for the following reason. The
probability of accepting is one amplitude of a longer computation, which runs the algorithm, marks the accepting states
by a sign, and runs it backwards. The mean of that amplitude over the oracle is exactly the value of its embedding at
the empty database. So it suffices that the embedding almost commutes with each query. -/

noncomputable section
namespace QuantumIdealCipher.Compressed
open Finset Matrix Shared.Quantum
open scoped BigOperators Kronecker
variable {σ : Shape} {s n t : ℕ} {R : Type} [Fintype R]

/-! ## The empty table -/

open Classical in
/-- The uniform superposition of all empty tables. -/
def emptyTable (σ : Shape) (s n : ℕ) : Ket (Memory σ s n) :=
  rep fun I => if I = ∅ then (‖(rep fun I => if I = ∅ then 1 else 0 : Ket (Memory σ s n))‖₂⁻¹ : ℝ) else 0

theorem filled_zero : Table.Filled (((fun _ => none, fun _ => 0), 0) : Table σ s (Word n)) 0 :=
  ⟨Nat.zero_le s, fun _ => by simp, nofun, nofun, fun _ _ _ => rfl⟩

theorem isState_emptyTable : IsState (emptyTable σ s n) := by
  set v : Ket (Memory σ s n) := open Classical in rep fun I => if I = ∅ then 1 else 0 with hv
  have one : v (((fun _ => none, fun _ => 0), none), 0) = 1 := by
    rw [hv, rep, ite_eq_left ⟨rfl, 0, filled_zero⟩, ite_eq_left (card_eq_zero.1 filled_zero.card_content)]
  have ne : ‖v‖₂ ≠ 0 := by
    intro zero
    rw [normSq_eq_zero.1 (show normSq v = 0 by rw [← norm₂_sq, zero, zero_pow two_ne_zero])] at one
    exact zero_ne_one one
  have scaled : emptyTable σ s n = ((‖v‖₂⁻¹ : ℝ) : ℂ) • v := by
    funext m
    rw [emptyTable, ← hv, Pi.smul_apply, congrFun hv m]
    simp only [rep]
    split_ifs <;> simp
  rw [isState_iff_norm₂, scaled, norm₂_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (norm₂_nonneg v)),
    inv_mul_cancel₀ ne]

/-- The amplitude of coming back to the empty table is read off at the empty set. -/
theorem braket_emptyTable {T : Op (R × Memory σ s n)} {ψ : Ket R} {φ : R → SetState σ n}
    (run : T *ᵥ repAll (embedAll fun _ => ψ) = repAll φ) :
    braket (tensor ψ (emptyTable σ s n)) (T *ᵥ tensor ψ (emptyTable σ s n)) = braket ψ (φ · ∅) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, emptyTable σ s n = open Classical in rep fun I => if I = ∅ then c else 0 := ⟨_, rfl⟩
  have start : tensor ψ (emptyTable σ s n) = c • repAll (embedAll fun _ => ψ) := by
    funext p
    simp only [tensor_apply, hc, Pi.smul_apply, repAll, rep, embedAll, embed_const]
    split_ifs <;> simp [mul_comm]
  nth_rw 2 [start]
  rw [mulVec_smul, run, ← mul_one (braket ψ _), ← (isState_emptyTable (σ := σ) (s := s) (n := n)).braket_self,
    ← braket_tensor]
  refine sum_congr rfl fun p _ => ?_
  simp only [Pi.star_apply, tensor_apply, hc, Pi.smul_apply, repAll, rep]
  split_ifs <;> simp [*, mul_comm]

/-! ## Amplitudes -/

/-- The amplitude with which a computation returns to its first state is nearly the same with the compressed oracle as
it is, on average, with a random one. -/
theorem Tracks.amplitude {U : Oracle σ (Word n) → Op R} {T : Op (R × Memory σ s n)} (h : Tracks t U T) (room : t ≤ s)
    (small : t * queryError σ s n ≤ 2) {ψ : Ket R} (hψ : IsState ψ) :
    ‖𝔼 O, braket ψ (U O *ᵥ ψ) - braket (tensor ψ (emptyTable σ s n)) (T *ᵥ tensor ψ (emptyTable σ s n))‖ ≤
      (1 + queryError σ s n) ^ t - 1 := by
  let start : R → SetState σ n := embedAll fun _ => ψ
  obtain ⟨φ, run, follows⟩ := h start
  have unit : length (·.card ≤ 0 + t) start = 1 := by
    rw [length_eq_of_empty (φ := start) fun r I _ ne => (embed_const _).trans (ite_eq_right ne), ← hψ.norm₂_eq]
    exact congrArg _ (funext fun r => (embed_const _).trans (ite_eq_left rfl))
  have exact : length (·.card ≤ 0 + t) (start - start) = 0 := by
    rw [sub_self, length_eq_of_empty (φ := 0) fun _ _ _ _ => rfl]
    exact norm₂_zero
  have error := follows.error_le 0 (by omega) small fun _ => ψ
  rw [exact, unit, length_eq_of_empty fun _ I zero ne => (ne (card_eq_zero.1 (Nat.le_zero.1 zero))).elim, mul_zero,
    zero_add, mul_one] at error
  have mean : 𝔼 O, braket ψ (U O *ᵥ ψ) = braket ψ (embedAll (U · *ᵥ ψ) · ∅) :=
    (embed_empty fun O => braket ψ (U O *ᵥ ψ)).symm.trans (embed_sum _ _)
  rw [mean, braket_emptyTable run, ← braket_sub_right]
  refine (norm_braket_le ψ _).trans ?_
  rwa [hψ.norm₂_eq, one_mul]

theorem growth_le {δ : ℝ} (nonneg : 0 ≤ δ) {k : ℕ} (small : k * δ ≤ 1) : (1 + δ) ^ k - 1 ≤ 2 * (k * δ) := by
  have pos : 0 ≤ k * δ := by positivity
  calc (1 + δ) ^ k - 1 ≤ Real.exp (k * δ) - 1 := sub_le_sub_right (Real.one_add_pow_le_exp_mul (by linarith) k) 1
    _ ≤ 2 * |k * δ| := le_of_abs_le (Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg pos]))
    _ = 2 * (k * δ) := by rw [abs_of_nonneg pos]

/-! ## Probabilities -/

variable [DecidableEq R]

open Classical in
/-- Changes the sign of the states outside `E`. -/
def marking (E : R → Prop) : Op R := diagonal fun r => if E r then 1 else -1

theorem isUnitary_marking (E : R → Prop) : IsUnitary (marking E) := isUnitary_diagonal fun r => by split_ifs <;> simp

omit [Fintype R] in
theorem marking_fst {M : Type} [DecidableEq M] (E : R → Prop) : marking (fun p : R × M => E p.1) = marking E ⊗ₖ 1 := by
  rw [marking, marking, ← diagonal_one, diagonal_kronecker_diagonal]
  simp only [mul_one]

/-- A probability as an amplitude of the computation that goes there and back. -/
theorem braket_marking {U : Op R} (hU : IsUnitary U) {ψ : Ket R} (hψ : IsState ψ) (E : R → Prop) :
    braket ψ ((Uᴴ * (marking E * U)) *ᵥ ψ) = (2 * outcomeProb (U *ᵥ ψ) E - 1 : ℝ) := by
  rw [← mulVec_mulVec, ← braket_mulVec_left, ← mulVec_mulVec, ← (hU.isState_mulVec hψ).normSq_eq, outcomeProb, normSq,
    mul_sum, ← sum_sub_distrib, Complex.ofReal_sum]
  refine sum_congr rfl fun r _ => ?_
  have square : star ((U *ᵥ ψ) r) * (U *ᵥ ψ) r = _ := Complex.conj_mul' _
  rw [marking, mulVec_diagonal, mul_left_comm, Pi.star_apply, square]
  split_ifs <;> push_cast <;> ring

/-- **Soundness.** Answering `t` queries by the compressed oracle, in place of a uniformly random one, changes the
probability of any event by `O(t √(s / M))`, where the table has `s ≥ 2t` cells and a query has `M` possible answers. -/
theorem Compresses.sound {U : Oracle σ (Word n) → Op R} {T : Op (R × Memory σ s n)} (h : Compresses t U T)
    (room : 2 * t ≤ s) {ψ : Ket R} (hψ : IsState ψ) (E : R → Prop) :
    |(unif (Oracle σ (Word n))).ex (fun O => outcomeProb (U O *ᵥ ψ) E) -
      outcomeProb (T *ᵥ tensor ψ (emptyTable σ s n)) (E ·.1)| ≤ 2 * t * queryError σ s n := by
  have start := hψ.tensor (isState_emptyTable (σ := σ) (s := s) (n := n))
  rcases le_total 1 (2 * t * queryError σ s n) with large | small
  · rw [← (unif (Oracle σ (Word n))).ex_const (outcomeProb (T *ᵥ _) _)]
    refine (Law.abs_ex_sub_le_const _ fun O => ?_).trans large
    exact abs_sub_le_of_nonneg_of_le (outcomeProb_nonneg ..) (((h.unitary O).isState_mulVec hψ).outcomeProb_le_one _)
      (outcomeProb_nonneg ..) ((h.unitary'.isState_mulVec start).outcomeProb_le_one _)
  have thereAndBack : Tracks (2 * t) (fun O => (U O)ᴴ * (marking E * U O)) (Tᴴ * (marking (E ·.1) * T)) := by
    simpa only [marking_fst, zero_add, two_mul] using
      h.backwards.mul ((Tracks.const (isUnitary_marking E) 0).mul h.forwards)
  have few : (2 * t : ℕ) * queryError σ s n ≤ 1 := by rwa [Nat.cast_mul, Nat.cast_ofNat]
  have mean : 𝔼 O, braket ψ (((U O)ᴴ * (marking E * U O)) *ᵥ ψ) =
      (2 * (unif (Oracle σ (Word n))).ex (fun O => outcomeProb (U O *ᵥ ψ) E) - 1 : ℝ) := by
    simp only [braket_marking (h.unitary _) hψ, ex_unif, ← Fintype.expect_eq_sum_div_card]
    rw [← Complex.ofReal_expect, expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  have close := (thereAndBack.amplitude room (few.trans one_le_two) hψ).trans (growth_le queryError_nonneg few)
  rw [mean, braket_marking h.unitary' start, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le,
    Nat.cast_mul, Nat.cast_ofNat] at close
  rw [abs_le]
  constructor <;> linarith only [close.1, close.2]

end QuantumIdealCipher.Compressed
