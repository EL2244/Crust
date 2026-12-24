import EarlyWarning.Statements.Sanity
import EarlyWarning.Background.Monotone
import EarlyWarning.Security.Recovery
import Shared.LinearAlgebra.Numerical

/-!
# Message recovery

The strong monotone attack decodes the sender's syndromes by exhaustive search. For almost all matrices it succeeds on every
list of at most `t` errors. It is a function, as a test sees it, and nothing is claimed about its running time.
-/

noncomputable section
namespace EarlyWarning
open Matrix

theorem recovery_at_full_size : RecoveryAtFullSize := by
  intro Coins coins A
  simp only [success_messageRecovery, attempt_eq, Law.ex_map]
  exact Law.ex_comm _ _ _

namespace Exhaustive

/-- The sum of exactly `t` errors. -/
def sumOf (y : Fin t → Error) : ErrorVector := errorVector (List.ofFn y)

/-- A short list can be padded with errors of value zero. -/
theorem exists_padding {n : ℕ} {x : List Error} (short : x.length ≤ n) :
    ∃ y : Fin n → Error, errorVector (List.ofFn y) = errorVector x := by
  induction x generalizing n with
  | nil => exact ⟨fun _ => (.inl 0, 0), by simp [errorVector, Function.comp_def]⟩
  | cons a x ih =>
    obtain _ | n := n
    · simp at short
    obtain ⟨y, hy⟩ := ih (Nat.le_of_succ_le_succ short)
    exact ⟨Fin.cons a y, by simp [hy]⟩

/-- Two different sums of `t` errors give the sender the same syndrome. -/
def Ambiguous (B : Square) : Prop :=
  ∃ y : (Fin t → Error) × (Fin t → Error), let f := sumOf y.1 - sumOf y.2; f ≠ 0 ∧ (f ∘ .inl) ᵥ* B + f ∘ .inr = 0

/-- There are far fewer pairs of lists of errors than syndromes. -/
theorem few_pairs {Place Value : Type} [Fintype Place] [Fintype Value] (places : Fintype.card Place = 65536)
    (values : Fintype.card Value = q) :
    Fintype.card ((Fin t → Place × Value) × (Fin t → Place × Value)) * (1 / q ^ k : ℝ) ≤ 1 / q := by
  have pos : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have errors : (Fintype.card (Place × Value) : ℝ) ≤ q ^ 3 := by rw [Fintype.card_prod, places, values]; norm_num [q_eq]
  rw [mul_one_div, div_le_div_iff₀ (pow_pos pos k) pos, one_mul, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
    Nat.cast_pow]
  grw [errors, ← pow_mul, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num [q_eq]) (by norm_num [t_eq, k_eq])

theorem pr_ambiguous_le : (unif Square).pr Ambiguous ≤ 1 / q := by
  have one (f : ErrorVector) : ((unif Square).pr fun B => f ≠ 0 ∧ (f ∘ .inl) ᵥ* B + f ∘ .inr = 0) ≤ 1 / q ^ k := by
    by_cases zero : f ∘ Sum.inl = 0
    · rw [Law.pr_eq_zero]
      · positivity
      refine fun B h => h.1 (funext fun | .inl i => congrFun zero i | .inr i => ?_)
      simpa [zero] using congrFun h.2 i
    · refine (Law.pr_mono _ fun B h => eq_neg_of_add_eq_zero_left h.2).trans ?_
      rw [pr_eq_of_unif (law_vecMul zero), Fintype.card_fun, card_field, Fintype.card_fin, Nat.cast_pow]
  exact (Law.pr_exists_le_card_mul_const _ fun y : (Fin t → Error) × (Fin t → Error) => one (sumOf y.1 - sumOf y.2)).trans
    (few_pairs card_position card_field)

/-- The polynomial `P` explains `ct₀`, with sums of `t` errors as the sender's error vectors. -/
def Explains (B : Square) (b : Vectors) (body : Body) (P : Secret) : Prop :=
  ∃ y : Fin J → Fin t → Error, bodyOf B b P (sumOf ∘ y) = body

theorem Explains.unique {B : Square} {b body P P'} (h : Explains B b body P) (h' : Explains B b body P') (clear : ¬Ambiguous B) :
    P = P' := by
  obtain ⟨y, same⟩ := h
  obtain ⟨y', rfl⟩ := h'
  have errors : sumOf ∘ y = sumOf ∘ y' := funext fun j => by_contra fun ne => clear ⟨(y j, y' j), sub_ne_zero.2 ne, by
    have : Bᵀ *ᵥ (sumOf (y j) ∘ .inl) + sumOf (y j) ∘ .inr = Bᵀ *ᵥ (sumOf (y' j) ∘ .inl) + sumOf (y' j) ∘ .inr :=
      congrArg (·.1 j) same
    show (sumOf (y j) ∘ .inl - sumOf (y' j) ∘ .inl) ᵥ* B + (sumOf (y j) ∘ .inr - sumOf (y' j) ∘ .inr) = 0
    rw [← mulVec_transpose, mulVec_sub, sub_add_sub_comm, this, sub_self]⟩
  rw [errors] at same
  exact eq_of_encode_eq (S := Finset.univ) (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num [K_eq, J_eq])
    fun x _ => add_left_cancel (congrArg (·.2 x.1 x.2) same)

/-- Output a polynomial that explains the ciphertext. -/
def attack {Coins : Type} : RecoveryAttack Coins := fun (O, (pk, ct), _) => Classical.epsilon (Explains (O.G pk.1) pk.2 ct.1)

theorem attack_solves {Coins : Type} (coins : Law Coins) {O : Hashes} {seed : Seed} (P : Secret) (c : Coins)
    (clear : ¬Ambiguous (O.G seed)) {x : List (Fin J ⊕ Fin J → Error)} (short : x.length ≤ t) :
    (messageRecovery coins).Solves attack (O, seed, P, c) x := by
  choose y hy using fun j : Fin J => exists_padding ((List.length_map (· (Sum.inr j))).trans_le short)
  have explains (b) : Explains (O.G seed) b (bodyOf (O.G seed) b P fun j => errorVector (x.map (· (.inr j)))) P :=
    ⟨y, congrArg _ (funext hy)⟩
  exact Explains.unique (Classical.epsilon_spec ⟨P, explains _⟩) (explains _) clear

end Exhaustive

open Exhaustive in
theorem strong_monotone_recovery_attacks_exist : StrongMonotoneRecoveryAttacksExist := by
  refine fun Coins coins => ⟨attack, ?_⟩
  rw [Problem.MonotoneWorkFactorLE, show (167 - 40.5 : ℝ) = 126.499 + 0.001 by norm_num]
  refine Problem.isMonotone_of_good (d := 1) (fun ρ => ¬Ambiguous (ρ.1.G ρ.2.1)) (fun _ => {x | x.length ≤ t})
    (fun _ x short y hy => le_trans (hy.elim (·.length_eq.le) (·.length_le)) short)
    (fun _ => Law.pr_eq_one_iff.2 fun x hx => (mem_support_randomList.1 hx).le)
    (fun ⟨O, seed, P, c⟩ clear x short => attack_solves coins P c clear short) (by numerical) ?_
  refine le_trans (show _ ≤ 1 - 1 / (q : ℝ) by rw [q_eq]; push_cast; numerical) ?_
  show _ ≤ ((unif Hashes).prod ((unif Seed).prod ((unif Secret).prod coins))).pr _
  rw [Law.pr_prod']
  refine Law.const_le_ex _ fun rest => ?_
  rw [pr_unif_comp (isPart_matrix rest.1).law_get fun B => ¬Ambiguous B, Law.pr_not]
  linarith [pr_ambiguous_le]

end EarlyWarning
