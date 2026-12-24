import TweakableRounds.Entries.Constraints
import TweakableRounds.Sampling.Path

/-!
# The gambler's gains along one backward path

In each round the fortune is multiplied by `α` for every prescribed entry that appears, and it is lost if the constraint is
contradicted. Weighted by these gains, the path is at most as likely as it would be if the prescribed entries were known already.
-/

noncomputable section
namespace TweakableRounds
open Finset Function Equiv Setting History

/-- Knowing the entries at `Z` in advance makes those at `B` more likely, by a factor of at least `a` for each new one
among them. -/
theorem pow_mul_pr_agreeOn_le {X : Type} [Fintype X] [DecidableEq X] (K Z B : Finset X) (σ : Perm X) {a : ℝ} (nonneg : 0 ≤ a)
    (room : a + #K + #B ≤ Fintype.card X) :
    a ^ #((B \ K) ∩ Z) * (extension K σ).pr (AgreeOn B σ) ≤ (extension (K ∪ Z) σ).pr (AgreeOn B σ) := by
  have split : #(B \ (K ∪ Z)) + #((B \ K) ∩ Z) = #(B \ K) := by
    rw [← card_sdiff_add_card_inter (B \ K) Z, sdiff_sdiff_left, sup_eq_union]
  have more (γ β : ℕ) (le : γ + β ≤ #B) :
      a ^ β * (Fintype.card X - #(K ∪ Z)).descFactorial γ ≤ (Fintype.card X - #K).descFactorial (γ + β) := by
    have le : (γ + β : ℝ) ≤ #B := mod_cast le
    rw [← Nat.descFactorial_mul_descFactorial (γ.le_add_right β), Nat.add_sub_cancel_left, Nat.sub_sub, Nat.cast_mul]
    exact mul_le_mul (pow_le_descFactorial_sub nonneg (by push_cast; linarith))
      (Nat.cast_le.2 (Nat.descFactorial_le γ (Nat.sub_le_sub_left (card_le_card subset_union_left) _))) (by positivity) (by positivity)
  have pos (K : Finset X) : (0 : ℝ) < (Fintype.card X - #K).descFactorial #(B \ K) := by
    rw [← one_div_pos, ← pr_extension_agreeOn K B σ]
    exact Law.pr_pos_iff.2 ⟨σ, mem_support_extension.2 (Set.eqOn_refl _ _), Set.eqOn_refl _ _⟩
  rw [pr_extension_agreeOn, pr_extension_agreeOn, mul_one_div, div_le_div_iff₀ (pos _) (pos _), one_mul, ← split]
  exact more _ _ (split.trans_le (card_le_card sdiff_subset))

variable {τ : Setting} {o : Outcome τ} {j : τ.ι} {i : ℕ} {v v' : τ.State}

theorem Setting.entries_le (τ : Setting) : (τ.p + τ.w * τ.q : ℝ) ≤ τ.ε * τ.N :=
  (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 τ.one_le_w)).trans ((div_le_iff₀ τ.N_pos).1 τ.load_le)

/-- The odds are unfair: each bet on an entry returns at most this fraction of the stake on average. -/
def Setting.odds (τ : Setting) : ℝ := (1 - 2 * τ.ε) / (1 - τ.ε)

theorem Setting.odds_nonneg (τ : Setting) : 0 ≤ τ.odds := (div_pos τ.one_sub_two_ε_pos τ.one_sub_ε_pos).le
theorem Setting.odds_le_one (τ : Setting) : τ.odds ≤ 1 := (div_le_one τ.one_sub_ε_pos).2 (by linarith [τ.ε_nonneg])

namespace Constraint

variable (C : Constraint τ) (h : History o)

/-- The number βᵢ of blocks of `v` whose entry is prescribed and not yet known. -/
def bets (i : ℕ) (v : τ.State) : ℕ := #((blocks v \ h.known i) ∩ C.Z i)

open Classical in
/-- The factor Yᵢ₊₁ by which the fortune changes when `j` goes from the state `v` in round `i + 1` to `v'` in round `i`. -/
def gain (j : τ.ι) (i : ℕ) (v v' : τ.State) : ℝ :=
  if ∃ π, (AgreeOn (h.known (i + 1)) (h.S (i + 1)) π ∧ ∀ b ∈ C.Z (i + 1), π.symm b = C.input (i + 1) b) ∧ o.undo j i π v = v'
  then τ.α ^ C.bets h (i + 1) v else 0

/-- The product `Y` of the gains along the path `p`, from round `i` down to the join. -/
def gains (j : τ.ι) (i : ℕ) (p : ℕ → τ.State) : ℝ := ∏ k ∈ Ico (o.m j) i, C.gain h j k (p (k + 1)) (p k)

open Classical in
/-- The mean of `Y` on the event `E`, for the unconditioned path from the state `v` in round `i`. -/
def value (j : τ.ι) (E : (ℕ → τ.State) → Prop) (i : ℕ) (v : τ.State) : ℝ :=
  (h.path j i v).ex fun p => if E p then C.gains h j i p else 0

variable {C h} {E E' : (ℕ → τ.State) → Prop}

theorem gain_nonneg : 0 ≤ C.gain h j i v v' := by
  rw [gain]
  split_ifs
  exacts [pow_nonneg τ.α_pos.le _, le_rfl]

theorem gains_nonneg {p : ℕ → τ.State} : 0 ≤ C.gains h j i p := prod_nonneg fun _ _ => gain_nonneg

theorem value_nonneg : 0 ≤ C.value h j E i v := Law.ex_nonneg _ _ fun _ => by split_ifs; exacts [gains_nonneg, le_rfl]

theorem gain_le_one (none : C.bets h (i + 1) v = 0) : C.gain h j i v v' ≤ 1 := by
  rw [gain, none]
  split_ifs <;> simp

theorem value_mono (imp : ∀ p, E p → E' p) : C.value h j E i v ≤ C.value h j E' i v :=
  Law.ex_mono _ fun p => by
    split_ifs with e e'
    exacts [le_rfl, absurd (imp p e) e', gains_nonneg, le_rfl]

theorem value_eq_zero (never : ∀ p, p i = v → ¬E p) : C.value h j E i v = 0 :=
  (h.fill.ex_congr fun _ => ite_eq_right (never _ Outcome.run_self)).trans (Law.ex_const _ 0)

theorem value_succ (le : o.m j ≤ i) (hi : i < τ.r) (same : ∀ p p', p (i + 1) = v → (∀ k ≤ i, p k = p' k) → (E p ↔ E' p')) :
    C.value h j E (i + 1) v = (h.back j i v).ex fun v' => C.gain h j i v v' * C.value h j E' i v' := by
  simp only [value, ← Law.ex_const_mul]
  refine ex_path_succ hi _ fun p p' top rest => ?_
  have : C.gains h j (i + 1) p = C.gain h j i v (p' i) * C.gains h j i p' := by
    rw [gains, prod_Ico_succ_top le, top, rest i le_rfl, mul_comm]
    exact congrArg _ (prod_congr rfl fun k hk => by rw [rest k (mem_Ico.1 hk).2.le, rest (k + 1) (mem_Ico.1 hk).2])
  rw [mul_ite, mul_zero, this, same p p' top rest]

namespace Consistent

/-- One round, weighted by its gain, is dominated by a round of an S-box `σ` in which the prescribed entries are known. -/
theorem ex_gain_le (consistent : C.Consistent h) (next : h.Next j) (le : o.m j ≤ i) (hi : i < τ.r) :
    ∃ σ, ∀ (v : τ.State) (φ : τ.State → ℝ), (∀ v', 0 ≤ φ v') → ((h.back j i v).ex fun v' => C.gain h j i v v' * φ v') ≤
      τ.odds ^ C.bets h (i + 1) v * (extension (h.known (i + 1) ∪ C.Z (i + 1)) σ).ex fun π => φ (o.undo j i π v) := by
  obtain ⟨σ, known, prescribed⟩ := consistent.extendable (i + 1) (mem_Icc.2 ⟨by omega, hi⟩)
  refine ⟨σ, fun v φ nonneg => ?_⟩
  rw [← Law.ex_map _ (o.undo j i · v) φ, Law.ex_eq_sum, Law.ex_eq_sum, mul_sum]
  refine sum_le_sum fun v' _ => ?_
  rw [← mul_assoc, ← mul_assoc, gain]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg v')
  split_ifs with possible
  swap
  · exact (mul_zero _).trans_le (mul_nonneg (pow_nonneg τ.odds_nonneg _) (Law.pr_nonneg _ _))
  obtain ⟨π, ⟨known', prescribed'⟩, rfl⟩ := possible
  have both : AgreeOn (h.known (i + 1) ∪ C.Z (i + 1)) σ π := fun b hb =>
    (mem_union.1 hb).elim (known'.trans known.symm ·) fun hb => (prescribed' b hb).trans (prescribed b hb).symm
  have event (π' : Perm τ.X) : o.undo j i π' v = o.undo j i π v ↔ AgreeOn (blocks v) π π' := by
    rw [Outcome.undo_apply, Outcome.undo_apply, (Equiv.injective _).eq_iff]
    simp [AgreeOn, Set.EqOn, funext_iff]
  have room : (#(h.known (i + 1)) + #(blocks v) : ℝ) ≤ τ.p + τ.w * τ.q := by
    exact_mod_cast (Nat.add_le_add_left (card_blocks_le v) _).trans (next.room (le.trans i.le_succ))
  have α : τ.α = τ.odds * ((1 - τ.ε) * τ.N) := by rw [odds, ← mul_assoc, div_mul_cancel₀ _ τ.one_sub_ε_pos.ne', Setting.α]
  rw [back, Law.pr_map, Law.pr_map, Law.pr_congr _ event, Law.pr_congr _ event, ← both.extension_eq, ← known'.extension_eq,
    mul_comm, α, mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_mul_pr_agreeOn_le _ _ _ π (mul_pos τ.one_sub_ε_pos τ.N_pos).le
    (by rw [← N]; linarith [τ.entries_le])) (pow_nonneg τ.odds_nonneg _)

private theorem value_succ_le_of_le (consistent : C.Consistent h) (next : h.Next j) (le : o.m j ≤ i) (hi : i < τ.r)
    (rest : ∀ E v, C.value h j E i v ≤ 1) : C.value h j E (i + 1) v ≤ τ.odds ^ C.bets h (i + 1) v := by
  obtain ⟨σ, bound⟩ := consistent.ex_gain_le next le hi
  calc _ ≤ C.value h j (fun _ => True) (i + 1) v := value_mono fun _ _ => trivial
    _ = _ := value_succ (E' := fun _ => True) le hi fun _ _ _ _ => Iff.rfl
    _ ≤ _ := bound v _ fun _ => value_nonneg
    _ ≤ _ := mul_le_of_le_one_right (pow_nonneg τ.odds_nonneg _) (Law.ex_le_const _ fun _ => rest _ _)

/-- Without the conditioning, the gambler does not win on average. -/
theorem value_le_one (consistent : C.Consistent h) (next : h.Next j) (le : o.m j ≤ i) (hi : i ≤ τ.r) : C.value h j E i v ≤ 1 := by
  induction i, le using Nat.le_induction generalizing E v with
  | base => exact Law.ex_le_const _ fun p => by split_ifs <;> simp [gains]
  | succ i le ih =>
    exact (value_succ_le_of_le consistent next le hi fun _ _ => ih (by omega)).trans (pow_le_one₀ τ.odds_nonneg τ.odds_le_one)

/-- Equation (7.3): if there is a bet, the gambler loses on average. -/
theorem value_le_odds (consistent : C.Consistent h) (next : h.Next j) (le : o.m j ≤ i) (hi : i < τ.r)
    (bet : C.bets h (i + 1) v ≠ 0) : C.value h j E (i + 1) v ≤ τ.odds :=
  (value_succ_le_of_le consistent next le hi fun _ _ => consistent.value_le_one next le hi.le).trans
    (pow_le_of_le_one τ.odds_nonneg τ.odds_le_one bet)

end Consistent
end Constraint
end TweakableRounds
