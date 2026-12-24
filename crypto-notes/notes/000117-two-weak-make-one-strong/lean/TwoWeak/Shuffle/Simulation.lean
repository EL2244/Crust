import TwoWeak.Circuits.Qubits
import TwoWeak.Shuffle.Coins
import TwoWeak.Shuffle.WholeDeck
import Shared.LinearAlgebra.Growth
import Shared.Probability.Independence
import Shared.Quantum.Circuits.GateSets
import Shared.Quantum.Circuits.Reversible

/-!
# Simulating a uniform permutation

This is Lemma 8.8. A polynomial of degree `2Q` in the table of the shuffle has degree `4QR` in its coins, where `R` is the
number of rounds. So it has the same mean when the coins are only `4QR`-wise independent, and then the shuffle has small
circuits.
-/

noncomputable section
namespace TwoWeak
open Complexity Equiv Shared.Quantum

namespace Shuffle
variable {n s c R w Q t : ℕ}

/-! ## Circuits for the shuffle -/

theorem hasCirc_swapOrNot (K : Block n) {F : Block n → Bool} (coins : HasCirc F s) :
    HasCirc (swapOrNot K F) (2 * s + 5 * n + 1) := by
  have moved : HasCirc (fun x : Block n => x + K) _ := .pi_const fun i =>
    .boolOp xor (f := fun x : Block n => x i) (g := fun _ => K i) (s := 0) (t := 0) (IsProj.hasCirc (by fun_prop))
      (IsProj.hasCirc (by fun_prop))
  refine ((coins.boolOp (fun a b => decide (a = b)) (coins.comp moved)).ifThenElse
    (IsProj.hasCirc (s := 0) (f := fun x => x) (by fun_prop)) moved).mono ?_
  simp only [len_fun, len_bool, Fintype.card_fin]
  omega

theorem hasCirc_shuffle : ∀ {R : ℕ} (K : Fin R → Block n) {F : Fin R → Block n → Bool}, (∀ j, HasCirc (F j) s) →
    HasCirc (shuffle K F) (R * (2 * s + 5 * n + 1)) ∧ HasCirc (shuffle K F).symm (R * (2 * s + 5 * n + 1))
  | 0, _, _, _ => and_self_iff.2 (IsProj.hasCirc (f := fun x : Block n => x) (by fun_prop))
  | R + 1, K, F, coins => by
    obtain ⟨forward, backward⟩ := hasCirc_shuffle (Fin.tail K) (F := Fin.tail F) fun j => coins j.succ
    have first := hasCirc_swapOrNot (K 0) (coins 0)
    rw [add_one_mul]
    exact ⟨forward.comp first, (first.comp backward).mono (add_comm _ _).le⟩

/-- The number of two-qubit gates for the oracles of a permutation, if it and its inverse have Boolean circuits of size `s`. -/
def oracleSize (n s : ℕ) : ℕ := 19 * (8 * (2 * s + 3 * n) + n) + 1

/-- Boolean circuits, made reversible, implement the oracles exactly. -/
theorem hasCircuitSize_of_hasCirc {ν : Law (Perm (Block n))} (le : oracleSize n s ≤ c)
    (small : ∀ π ∈ ν.support, HasCirc π s ∧ HasCirc π.symm s) (sides : Sides) :
    (permutationAccess sides n).HasCircuitSize c ν := by
  rw [oracleSize] at le
  have oracle {a : ℕ} {f : Block a → Block n} (h : HasCirc f (2 * s + 3 * n)) :
      ∃ C : QCircuit (gatesOn 2) (Fin (a + n) ⊕ Fin c), C.length ≤ c ∧ Implements C.op (onQubits (standardOracle f)) := by
    have reversible := (implementable_xorOracle (G := standardGates) Set.subset_union_left h).translate
      expresses_standardGates_gatesOn_two
    obtain ⟨C, length, -, implements⟩ := (reversible.onWires finSumFinEquiv.toEmbedding).mono
      (s' := c) (a' := c) (by rw [Fintype.card_fin]; omega) (by omega) le_rfl
    exact ⟨C, length, onQubits_standardOracle f ▸ implements⟩
  intro π member _
  obtain ⟨forward, backward⟩ := small π member
  cases sides
  · exact ⟨show n + n ≤ c by omega, oracle (forward.mono (by omega))⟩
  · have block : IsProj fun z : Block (n + 1) => (Fin.tail z : Block n) := by unfold Fin.tail; fun_prop
    have direction : HasCirc (fun z : Block (n + 1) => decide (z 0 = true)) 0 :=
      (IsProj.hasCirc (f := fun z : Block (n + 1) => z 0) (by fun_prop)).congr (by simp)
    refine ⟨show n + 1 + n ≤ c by omega,
      oracle ((direction.ifThenElse (backward.comp_proj block) (forward.comp_proj block)).mono ?_)⟩
    simp only [len_fun, len_bool, Fintype.card_fin]
    omega

/-! ## The shuffle with `k`-wise independent coins -/

/-- The coin of the position `z` in round `j` is the value of one function, at a string that names both. -/
def coinName (name : Fin R ↪ Block w) (j : Fin R) (z : Block n) : Fin w ⊕ Fin n → Bool := Sum.elim (name j) z

theorem coinName_injective (name : Fin R ↪ Block w) : Function.Injective (Function.uncurry (coinName (n := n) name)) :=
  fun _ _ same => Prod.ext (name.injective (funext fun i => congrFun same (.inl i))) (funext fun i => congrFun same (.inr i))

theorem isProj_coinName (name : Fin R ↪ Block w) (j : Fin R) : IsProj (coinName (n := n) name j) :=
  .pi <| by rintro (i | i) <;> simp only [coinName, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem nonempty_names (enough : R ≤ 2 ^ w) : Nonempty (Fin R ↪ Block w) :=
  Function.Embedding.nonempty_of_card_le (by simpa using enough)

/-- The circuit size of the shuffle with `R` rounds, names of `w` bits for them, and `4QR`-wise independent coins. -/
def simulatorSize (n R w Q : ℕ) : ℕ := oracleSize n (R * (2 * (2 * Q * (2 * R) * hornerStep (w + n)) + 5 * n + 1))

/-- With such coins, the shuffle has small circuits and looks uniform to polynomials of degree `2Q`. -/
theorem exists_simulator (pos : 0 < n) (enough : rounds n t ≤ 2 ^ w) (le : simulatorSize n (rounds n t) w Q ≤ c) :
    ∃ ν : Law (Perm (Block n)),
      (∀ sides, (permutationAccess sides n).HasCircuitSize c ν) ∧ FoolsDegree (2 * Q) (1 / 2 ^ t) ν := by
  obtain ⟨K, close⟩ := exists_mixing_directions n t
  obtain ⟨name⟩ := nonempty_names enough
  have : Nonempty (Fin w ⊕ Fin n) := ⟨.inr ⟨0, pos⟩⟩
  obtain ⟨coins, independent, small⟩ := exists_kWiseUniform_hasCirc (Fin w ⊕ Fin n) (2 * Q * (2 * rounds n t))
  simp only [Fintype.card_sum, Fintype.card_fin] at small
  refine ⟨coins.map fun c => shuffle K fun j z => c (coinName name j z), hasCircuitSize_of_hasCirc le fun π member => ?_,
    fun f degree range => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Law.mem_support_map.1 member
    exact hasCirc_shuffle K fun j => (small c hc).comp_proj (isProj_coinName name j)
  · rw [← law_shuffle_of_injective K (coinName_injective name)] at close
    rw [Law.ex_map, (degreeIn_shuffle degree K (coinName name)).ex_eq fun S few =>
      (independent S few).trans (Law.kWiseUniform_unif _ S few).symm]
    exact close.abs_ex_sub_le (fun π => (range π).1) fun π => (range π).2

/-- The size is `Q` times a polynomial in `n` and `t`. -/
theorem simulatorSize_le : ∃ C : ℕ, ∀ n Q t : ℕ, 2 ≤ n → 1 ≤ Q → 1 ≤ t →
    simulatorSize n (rounds n t) (rounds n t) Q ≤ Q * (n * t) ^ C := by
  have polynomial : Shared.PolyBounded fun z => simulatorSize z (rounds z z) (rounds z z) 1 := by
    unfold simulatorSize oracleSize hornerStep rounds
    fun_prop
  obtain ⟨C, small⟩ := polynomial.exists_le_pow
  refine ⟨C, fun n Q t hn hQ ht => ?_⟩
  have n_le : n ≤ n * t := Nat.le_mul_of_pos_right n ht
  have t_le : t ≤ n * t := Nat.le_mul_of_pos_left t (by omega)
  calc simulatorSize n (rounds n t) (rounds n t) Q ≤ Q * simulatorSize n (rounds n t) (rounds n t) 1 := by
        obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le hQ
        exact Nat.le.intro (k := Q * simulatorSize n (rounds n t) (rounds n t) 0) (by unfold simulatorSize oracleSize; ring)
    _ ≤ Q * simulatorSize (n * t) (rounds (n * t) (n * t)) (rounds (n * t) (n * t)) 1 := by
        generalize n * t = z at n_le t_le
        unfold simulatorSize oracleSize hornerStep rounds
        gcongr
    _ ≤ Q * (n * t) ^ C := Nat.mul_le_mul_left Q (small _ (hn.trans n_le))

theorem rounds_le_of_cube (hn : 3 ≤ n) : rounds n (n * 3) ≤ 32 * n ^ 2 := by unfold rounds; nlinarith

theorem rounds_le_two_pow (hn : 3 ≤ n) : rounds n (n * 3) ≤ 2 ^ (2 * n + 5) :=
  calc _ ≤ 32 * n ^ 2 := rounds_le_of_cube hn
    _ ≤ 32 * (2 ^ n) ^ 2 := by gcongr; exact Nat.lt_two_pow_self.le
    _ = _ := by ring

/-- The size for an error of `1/N³`, in numbers. -/
theorem simulatorSize_le_of_cube (hn : 3 ≤ n) (hQ : 1 ≤ Q) :
    simulatorSize n (rounds n (n * 3)) (2 * n + 5) Q ≤ 10 ^ 9 * Q * n ^ 7 := by
  have few := rounds_le_of_cube hn
  generalize rounds n (n * 3) = R at few
  have step : hornerStep (2 * n + 5 + n) ≤ 3 * (5 * n) ^ 3 :=
    calc hornerStep (2 * n + 5 + n) ≤ hornerStep (5 * n) := by unfold hornerStep; gcongr <;> omega
      _ ≤ _ := by
          unfold hornerStep
          linarith [Nat.le_self_pow three_ne_zero n, Nat.mul_le_mul_left n (Nat.le_self_pow two_ne_zero n)]
  have main : Q * (R ^ 2 * hornerStep (2 * n + 5 + n)) ≤ Q * ((32 * n ^ 2) ^ 2 * (3 * (5 * n) ^ 3)) := by gcongr
  have rest : n ^ 3 ≤ Q * n ^ 7 := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_left _ hQ)
  unfold simulatorSize oracleSize
  linarith [Nat.mul_le_mul_right n few, Nat.le_mul_of_pos_right R (show 0 < n by omega), Nat.le_self_pow three_ne_zero n]

end Shuffle

/-- **Lemma 8.8,** with `δ = 1 / 2 ^ t`. -/
theorem exists_foolsDegree : ∃ C : ℕ, ∀ n Q t : ℕ, 2 ≤ n → 1 ≤ Q → 1 ≤ t → ∃ ν : Law (Perm (Block n)),
    (∀ sides, (permutationAccess sides n).HasCircuitSize (Q * (n * t) ^ C) ν) ∧ FoolsDegree (2 * Q) (1 / 2 ^ t) ν := by
  obtain ⟨C, small⟩ := Shuffle.simulatorSize_le
  exact ⟨C, fun n Q t hn hQ ht => Shuffle.exists_simulator (by omega) Nat.lt_two_pow_self.le (small n Q t hn hQ ht)⟩

end TwoWeak
