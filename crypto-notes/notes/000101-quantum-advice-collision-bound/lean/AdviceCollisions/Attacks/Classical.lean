import AdviceCollisions.Attacks.Advice
import AdviceCollisions.Attacks.Chains
import AdviceCollisions.Attacks.Sizes
import AdviceCollisions.Attacks.StoredPairs
import AdviceCollisions.Success
import Shared.LinearAlgebra.Estimates

/-!
# The classical attack (Section 2)

A classical adversary can try only `T` edges, and prepares more targets to compensate. It puts each stored pair at the end of a
chain of edges that all use one block, and walks from the salt along that same block. If the advice has no room for even one pair,
it runs the birthday attack instead.
-/

noncomputable section
namespace AdviceCollisions
open Cryptography

namespace Attacks
variable {V Block : Type} {S T B s u : ℕ}

/-! ## Repeating one block -/

theorem hasQueries_iterates (m : Block) (n : ℕ) (start : V) :
    HasQueries (fun (H : V × Block → V) (j : Fin n) => (fun v => H (v, m))^[j] start) n := by
  induction n generalizing start with
  | zero => exact (HasQueries.const Fin.elim0).congr fun _ => funext fun j => j.elim0
  | succ n ih =>
    refine (((HasQueries.query (start, m)).bind fun next => (ih next).map fun rest =>
      (Fin.cons start rest : Fin (n + 1) → V)).mono (by omega)).congr fun H => funext fun j => ?_
    cases j using Fin.cases <;> simp

/-! ## The attacks -/

variable [Fintype V] [Nonempty V] [Fintype Block]

theorem le_pr_not_injective (small : u ^ 2 ≤ Fintype.card V) :
    u ^ 2 / (4 * Fintype.card V) ≤ (unif (Fin (u + 1) → V)).pr fun values => ¬values.Injective := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have le : (u ^ 2 : ℝ) ≤ Fintype.card V := by exact_mod_cast small
  have distinct := pr_unif_injective_le_exp (ι := Fin (u + 1)) (α := V)
  rw [Fintype.card_fin, Nat.cast_choose_two, Nat.cast_succ] at distinct
  generalize (Fintype.card V : ℝ) = N at pos le distinct
  have pairs : u ^ 2 / 2 / N ≤ (u + 1) * (u + 1 - 1) / 2 / N :=
    div_le_div_of_nonneg_right (by linarith [u.cast_nonneg (α := ℝ)]) pos.le
  rw [Law.pr_not, show u ^ 2 / (4 * N) = u ^ 2 / 2 / N / 2 by ring]
  linarith [Real.exp_le_exp.2 (neg_le_neg pairs),
    Real.exp_neg_le_one_sub_half (x := u ^ 2 / 2 / N) (by positivity) ((div_le_one pos).2 (by linarith))]

/-- **The birthday attack** queries `u + 1` edges out of the salt, and hopes that two have the same end. -/
theorem birthday (hM : u + 1 ≤ Fintype.card Block) (hB : 1 ≤ B) (small : u ^ 2 ≤ Fintype.card V) (queries : u + 1 ≤ T) :
    ClassicalSucceeds V Block S T B (u ^ 2 / (4 * Fintype.card V)) := by
  obtain ⟨block⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hM)
  have find (values : Fin (u + 1) → V) : ∃ i j, ¬values.Injective → values i = values j ∧ i ≠ j := by
    by_cases injective : values.Injective
    · exact ⟨0, 0, absurd injective⟩
    · exact (Function.not_injective_iff.1 injective).imp fun _ => Exists.imp fun _ found _ => found
  choose i j found using find
  refine .of_algorithm no_advice_fits (fun _ => ()) (fun _ salt => ((HasQueries.pi fun i => .query (salt, block i)).map
    fun values => ([block (i values)], [block (j values)])).mono (by simpa using queries)) ?_
  rw [ex_pr_swap]
  refine Law.const_le_ex _ fun salt => (le_pr_not_injective small).trans ?_
  rw [← pr_unif_comp (law_restrict ((Prod.mk_right_injective salt).comp block.injective))]
  exact Law.pr_mono _ fun H repeats =>
    isCollision_singleton hB (block.injective.ne (found _ repeats).2) (found _ repeats).1

theorem birthday_succeeds (hN : 16 ≤ Fintype.card V) (hM : Fintype.card V ≤ Fintype.card Block) (hT : 2 ≤ T) (hB : 1 ≤ B) :
    ClassicalSucceeds V Block S T B (1 / 8192 * min 1 (16 * T ^ 2 / Fintype.card V : ℝ)) := by
  obtain ⟨u, hu, below, above⟩ : ∃ u, 1 ≤ u ∧ 2 * u ≤ T ∧ T ≤ 4 * u := ⟨T / 2, by omega⟩
  obtain ⟨s', s_le, u', u_le, modest, enough⟩ := exists_modest (x := 16 * T ^ 2) hN le_rfl hu
    (by exact_mod_cast (by linarith [Nat.pow_le_pow_left above 2] : 16 * T ^ 2 ≤ 256 * (1 * u ^ 2)))
  obtain rfl : s' = 1 := le_antisymm s_le modest.one_le_s
  have room := modest.add_le
  have := Nat.le_self_pow (n := 2) (by decide) u'
  refine (birthday (u := u') (by omega) hB (by omega) (by omega)).mono (enough.trans ?_)
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  rw [Nat.cast_one, one_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

/-- **Coretti, Dodis, Guo and Steinberger** store a pair at the end of each of `s` chains of `u` edges. A walk that hits a chain
anywhere is carried to its pair. -/
theorem walk_into_chains (hM : Fintype.card V ≤ Fintype.card Block) (modest : Modest (Fintype.card V) s u)
    (fits : (Fintype.card V ^ 3) ^ s ≤ 2 ^ S) (queries : 2 * u ≤ T) :
    ClassicalSucceeds V Block S T T (s * u ^ 2 / (32 * Fintype.card V)) := by
  classical
  have : Nonempty (Fin (2 * u)) := ⟨⟨0, Nat.mul_pos two_pos modest.one_le_u⟩⟩
  obtain ⟨block⟩ := Function.Embedding.nonempty_of_card_le hM
  obtain ⟨m⟩ : Nonempty Block := Nonempty.map block ‹Nonempty V›
  obtain ⟨start, reaches⟩ := exists_chains (V := V) (u := u) modest.one_le_s (by have := modest.small; omega)
  rw [← ex_unif_comp (law_restrict (Prod.mk_left_injective (α := V) m))] at reaches
  let ends (H : V × Block → V) (i : Fin s) := (fun v => H (v, m))^[u] (start i)
  -- The adversary walks for `2u` steps, and cuts its walk off at a stored target.
  let output (table : Table V s) (walk : Fin (2 * u) → V) :=
    let j := Classical.epsilon fun j => ∃ i, (table i).1 = walk j
    finish block table (List.replicate j m) (walk j)
  refine .of_algorithm (card_table.trans_le fits) (fun H => storePairs block H (ends H))
    (fun table salt => ((hasQueries_iterates m (2 * u) salt).map (output table)).mono queries) ?_
  have finds (H : V × Block → V) (pairs : HasPairs block H) (salt : V)
      (carried : ∃ j < 2 * u, ∃ i, (fun v => H (v, m))^[u] (start i) = (fun v => H (v, m))^[j] salt) :
      IsCollision T H salt (output (storePairs block H (ends H)) fun j => (fun v => H (v, m))^[j] salt) := by
    obtain ⟨j, hj, hit⟩ := carried
    refine isCollision_finish block pairs
      (Classical.epsilon_spec (p := fun j : Fin (2 * u) => ∃ i, ends H i = (fun v => H (v, m))^[j] salt) ⟨⟨j, hj⟩, hit⟩) ?_
      (MD_replicate H salt m _)
    rw [List.length_replicate]
    exact (Fin.isLt _).trans_le queries
  have success := ex_le_of_hasPairs block modest.sixteen_le (fun _ => unif V) finds
  have nonneg : (0 : ℝ) ≤ 1 / (32 * Fintype.card V) := by positivity
  rw [show (s * u ^ 2 / (4 * Fintype.card V) : ℝ) = 8 * (s * u ^ 2 / (32 * Fintype.card V)) by ring] at reaches
  linarith [modest.one_div_le]

theorem classical_succeeds (hN : 16 ≤ Fintype.card V) (hM : Fintype.card V ≤ Fintype.card Block) (S : ℕ) (hT : 2 ≤ T) :
    ClassicalSucceeds V Block S T T (1 / 8192 * min 1 ((1 + S / Real.logb 2 (Fintype.card V)) * T ^ 2 / Fintype.card V)) := by
  obtain ⟨s, fits, full⟩ := exists_room (N := Fintype.card V) (by omega) S
  rcases Nat.eq_zero_or_pos s with rfl | room
  · refine (birthday_succeeds hN hM hT (by omega)).mono ?_
    gcongr _ * min 1 (?_ * _ / _)
    push_cast at full
    linarith
  obtain ⟨u, hu, below, above⟩ : ∃ u, 1 ≤ u ∧ 2 * u ≤ T ∧ T ≤ 4 * u := ⟨T / 2, by omega⟩
  have gain : (1 + S / Real.logb 2 (Fintype.card V)) * T ^ 2 ≤ 256 * (s * u ^ 2) := calc
    _ ≤ (1 + 3 * (s + 1) : ℝ) * T ^ 2 := mul_le_mul_of_nonneg_right (add_le_add le_rfl full) (sq_nonneg _)
    _ ≤ 16 * s * (4 * u) ^ 2 := by
        exact_mod_cast Nat.mul_le_mul (by omega : 1 + 3 * (s + 1) ≤ 16 * s) (Nat.pow_le_pow_left above 2)
    _ = _ := by ring
  obtain ⟨s', s_le, u', u_le, modest, enough⟩ := exists_modest hN room hu gain
  exact (walk_into_chains hM modest (fits s' s_le) (by omega)).mono enough

end Attacks

theorem classical_attack : ClassicalAttack := by
  refine ⟨1 / 8192, by norm_num, fun N M S T _ hN hM hT => ?_⟩
  have attack := Attacks.classical_succeeds (V := ZMod N) (Block := Fin M) (T := T)
  rw [ZMod.card, Fintype.card_fin] at attack
  exact attack hN hM S hT

end AdviceCollisions
