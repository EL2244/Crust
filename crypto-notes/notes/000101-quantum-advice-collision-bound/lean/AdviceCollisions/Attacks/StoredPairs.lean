import AdviceCollisions.Definitions
import Shared.Probability.Birthday
import Shared.Probability.Part

/-!
# Stored pairs (Section 2)

Almost every vertex has a pair of edges with a common end. The advice records such a pair for each of `s` targets, and a message
that leads to a target is continued along either edge of its pair. The quantum and the classical attack both end in this way.

Only `N` of the blocks are used for the pairs, so that a block takes `lg N` bits. They are named by the vertices, through `block`.
-/

noncomputable section
namespace AdviceCollisions.Attacks
open Finset
variable {V Block : Type} {s B : ℕ} {H : V × Block → V} {salt : V} {message : List Block}

/-- Two blocks that collide after a message make a collision. -/
theorem isCollision_append {m m' : Block} (short : message.length < B) (ne : m ≠ m')
    (same : H (MD H salt message, m) = H (MD H salt message, m')) : IsCollision B H salt (message ++ [m], message ++ [m']) := by
  have length (m : Block) : 1 ≤ (message ++ [m]).length ∧ (message ++ [m]).length ≤ B := by
    rw [List.length_append, List.length_singleton]
    omega
  exact ⟨by simpa using ne, length m, length m', by simpa [MD] using same⟩

theorem isCollision_singleton {m m' : Block} (pos : 0 < B) (ne : m ≠ m') (same : H (salt, m) = H (salt, m')) :
    IsCollision B H salt ([m], [m']) := isCollision_append (message := []) pos ne same

variable (block : V ↪ Block)

/-! ## Almost every vertex has a pair -/

/-- The two blocks are different, and lead from `v` to the same vertex. -/
def IsPair (H : V × Block → V) (v : V) (pair : V × V) : Prop := H (v, block pair.1) = H (v, block pair.2) ∧ pair.1 ≠ pair.2

/-- Every vertex has a pair. -/
def HasPairs (H : V × Block → V) : Prop := ∀ v, ∃ pair, IsPair block H v pair

theorem factorial_le {N : ℕ} (hN : 16 ≤ N) : N * N.factorial * (32 * N) ≤ N ^ N := by
  obtain ⟨n, eq⟩ : ∃ n, N = n + 5 := ⟨N - 5, by omega⟩
  calc N * N.factorial * (32 * N) = N * (120 * N.descFactorial n) * (32 * N) := by
        rw [← Nat.factorial_mul_descFactorial (n := N) (k := n) (by omega), show N - n = 5 by omega]
        rfl
    _ = N.descFactorial n * (N ^ 2 * 3840) := by ring
    _ ≤ N ^ n * (N ^ 2 * N ^ 3) :=
        Nat.mul_le_mul (N.descFactorial_le_pow n) (Nat.mul_le_mul_left _ (le_trans (by decide) (Nat.pow_le_pow_left hN 3)))
    _ = N ^ N := by rw [← pow_add, ← pow_add, ← eq]

variable [Nonempty V]

/-- A vertex has no pair only if its `N` edges all have different ends, which has probability `N! / N ^ N`. -/
theorem pr_not_hasPairs_le [Fintype V] [Fintype Block] (hN : 16 ≤ Fintype.card V) :
    ((unif (V × Block → V)).pr fun H => ¬HasPairs block H) ≤ 1 / (32 * Fintype.card V) := by
  have pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have each (v : V) := (pr_unif_comp (law_restrict (Ω := V) ((Prod.mk_right_injective v).comp block.injective))
    Function.Injective).trans pr_unif_injective
  refine (Law.pr_mono _ fun H none => ?_).trans ((Law.pr_exists_le_card_mul_const _ fun v => (each v).le).trans ?_)
  · obtain ⟨v, none⟩ := not_forall.1 none
    exact ⟨v, fun a b same => not_not.1 fun ne => none ⟨(a, b), same, ne⟩⟩
  · rw [Nat.descFactorial_self, ← mul_div_assoc, div_le_div_iff₀ (pow_pos pos _) (by linarith), one_mul]
    exact_mod_cast factorial_le hN

/-- So an attack loses little if it works only when every vertex has a pair. -/
theorem ex_le_of_hasPairs [Fintype V] [Fintype Block] (hN : 16 ≤ Fintype.card V) {α : Type} (coins : (V × Block → V) → Law α)
    {reaches finds : (V × Block → V) → α → Prop} (implies : ∀ H, HasPairs block H → ∀ a, reaches H a → finds H a) :
    ((unif (V × Block → V)).ex fun H => (coins H).pr (reaches H)) ≤
      ((unif (V × Block → V)).ex fun H => (coins H).pr (finds H)) + 1 / (32 * Fintype.card V) := by
  have loss := (unif (V × Block → V)).ex_le_add_pr (φ := fun H => (coins H).pr (reaches H) - (coins H).pr (finds H))
    (bad := fun H => ¬HasPairs block H) le_rfl (fun H => (sub_le_self _ (Law.pr_nonneg _ _)).trans (Law.pr_le_one _ _))
    fun H pairs => sub_nonpos.2 (Law.pr_mono _ (implies H (not_not.1 pairs)))
  rw [Law.ex_sub] at loss
  linarith [pr_not_hasPairs_le block hN]

/-! ## The advice -/

/-- A list of `s` targets, each with a pair of blocks. -/
abbrev Table (V : Type) (s : ℕ) := Fin s → V × V × V

omit [Nonempty V] in
theorem card_table [Fintype V] : Fintype.card (Table V s) = (Fintype.card V ^ 3) ^ s := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, pow_three]

/-- The advice for the given targets. -/
def storePairs (H : V × Block → V) (target : Fin s → V) : Table V s :=
  fun i => (target i, Classical.epsilon (IsPair block H (target i)))

/-- Continue a message along either block of the pair that the table holds for `v`. -/
def finish (table : Table V s) (message : List Block) (v : V) : List Block × List Block :=
  let pair := Classical.epsilon fun pair => ∃ i, table i = (v, pair)
  (message ++ [block pair.1], message ++ [block pair.2])

/-- **A message that leads to a target gives a collision.** -/
theorem isCollision_finish (pairs : HasPairs block H) {target : Fin s → V} {v : V} (is_target : ∃ i, target i = v)
    (short : message.length < B) (leads : MD H salt message = v) :
    IsCollision B H salt (finish block (storePairs block H target) message v) := by
  obtain ⟨i, stored⟩ := Classical.epsilon_spec (p := fun pair => ∃ i, storePairs block H target i = (v, pair))
    (let ⟨i, eq⟩ := is_target; ⟨(storePairs block H target i).2, i, Prod.ext eq rfl⟩)
  obtain ⟨first, second⟩ := Prod.mk.inj stored
  have valid := Classical.epsilon_spec (pairs (target i))
  rw [second, first] at valid
  exact isCollision_append short (block.injective.ne valid.2) (by rw [leads]; exact valid.1)

end AdviceCollisions.Attacks
