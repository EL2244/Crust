import ShannonKEM.Quantum.Chain.Rerouting
import ShannonKEM.Quantum.Reprogramming.Unpredictable
import Shared.Probability.Part
/-!
# A layer of queries seldom meets the change

A layer may contain many cells of the chain. If the change is at any but the highest of them, then in
the neighbor the layer has guessed a later link. So only one of the κ levels counts, however wide the
layer is. This is why a chain slows down a parallel search as much as a sequential one.
-/
noncomputable section
namespace ShannonKEM.KEM.Chain
open Classical Params Reprogramming
variable {P : Params} (seed : Seed) (x : P.Point) (hidden : Bits P.HashInput → Prop)

theorem pr_piece {start : ℕ} (h : start ≤ 208) (v c : Bits (Fin 256)) :
    (unif Block).pr (fun Δ => v = c + piece start Δ) ≤ 1 / 2 ^ 208 := by
  let e (j : Fin 208) : Fin 1088 := ⟨start + j, by omega⟩
  have inj : Function.Injective e := fun a b eq => Fin.ext (by simpa [e] using eq)
  refine le_trans (Law.pr_mono _ ?_) ((pr_unif_comp (law_restrict (Ω := Bit) inj)
    fun a => a = fun j : Fin 208 => (-c + v) ⟨j.1, by omega⟩).trans_le
    (pr_bits_le fun _ _ a b => a.trans b.symm))
  rintro Δ rfl
  funext j
  rw [neg_add_cancel_left, piece_apply h, ite_eq_left j.2]

variable [NeZero P.κ]

theorem pr_guesses (H : P.Hash) (q) : (unif (Move P)).pr (fun ω => Guesses seed x H ω.2.1 q) ≤
    2 / 2 ^ 208 * oneIf (pointOf q = x) := by
  refine pr_le_oneIf_mul (fun _ h => h.1) ?_
  rw [pr_unif_snd fun p : Block × Block => Guesses seed x H p.1 q,
    pr_unif_fst fun Δ => Guesses seed x H Δ q]
  exact (Law.pr_le_add _ fun _ h => h.2).trans
    ((add_le_add (pr_piece (by omega) _ _) (pr_piece le_rfl _ _)).trans (by norm_num))

theorem pr_level {A : Fin P.κ → Prop} (h : ∀ a b, A a → A b → a = b) :
    (unif (Move P)).pr (fun ω => A ω.1) ≤ 1 / P.κ :=
  (pr_unif_fst A).trans_le ((pr_le_of_unique h).trans_eq (by rw [Fintype.card_fin]))

/-- The weight of a hash query that does not depend on the neighbor. The two worlds may also differ on
a fixed set `hidden`. -/
def fixedWeight (q : Bits P.HashInput) : ℝ :=
  (1 / P.κ + 2 / 2 ^ 100) * oneIf (pointOf q = x) + oneIf (hidden q) / 2 ^ 16

/-- The weight of a hash query in the neighbor `H`. -/
def movingWeight (H : P.Hash) (ω : Move P) (q : Bits P.HashInput) : ℝ :=
  oneIf (q = cell seed x H ω.1) + oneIf (pointOf q = x) / 2 ^ 100 +
    2 ^ 100 * oneIf (Guesses seed x H ω.2.1 q) + 2 ^ 16 * oneIf (hidden q)

omit [NeZero P.κ] in
theorem fixedWeight_nonneg (q) : 0 ≤ fixedWeight x hidden q :=
  add_nonneg (mul_nonneg (by positivity) (oneIf_nonneg _)) (div_nonneg (oneIf_nonneg _) (by norm_num))

omit [NeZero P.κ] in
theorem movingWeight_nonneg (H ω q) : 0 ≤ movingWeight seed x hidden H ω q := by
  rw [movingWeight]
  linarith [oneIf_nonneg (q = cell seed x H ω.1), oneIf_nonneg (pointOf q = x),
    oneIf_nonneg (Guesses seed x H ω.2.1 q), oneIf_nonneg (hidden q)]

variable (short : P.κ ≤ 2 ^ 13)
include short

theorem le_inv_length : (1 : ℝ) / 2 ^ 13 ≤ 1 / P.κ :=
  one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))) (by exact_mod_cast short)

theorem mean_weight (H q) :
    (unif (Move P)).ex (fun ω => fixedWeight x hidden q + movingWeight seed x hidden H ω q) ≤
      2001 / 1000 * (1 / P.κ) * oneIf (pointOf q = x) + 2 ^ 17 * oneIf (hidden q) := by
  have atCell : (unif (Move P)).pr (fun ω => q = cell seed x H ω.1) ≤
      1 / P.κ * oneIf (pointOf q = x) :=
    pr_le_oneIf_mul (fun _ h => congrArg pointOf h) <|
      pr_level (A := fun i => q = cell seed x H i) fun a b ha hb => Fin.ext <| by
        simpa only [cell, blockOf_level short a.2, blockOf_level short b.2] using
          congrArg blockOf (ha.symm.trans hb)
  simp only [fixedWeight, movingWeight, Law.ex_add, Law.ex_const, Law.ex_const_mul _ (2 ^ 100)]
  rw [ex_oneIf, ex_oneIf]
  linarith [pr_guesses seed x H q, oneIf_nonneg (pointOf q = x), oneIf_nonneg (hidden q),
    mul_le_mul_of_nonneg_right (le_inv_length short) (oneIf_nonneg (pointOf q = x))]

omit short in
/-- The hash queries at which a world and its neighbor may differ. -/
def Changed (H : P.Hash) (ω : Move P) (q : Bits P.HashInput) : Prop :=
  (q = cell seed x H ω.1 ∨ Guesses seed x H ω.2.1 q ∨
    Guesses seed x (neighbor seed x ω H) ω.2.1 q) ∨ hidden q

theorem rare_layer (H : P.Hash) {n : ℕ} (t : Fin n → Bits P.HashInput) :
    Rare (unif (Move P)) (fun ω => ∃ k, Changed seed x hidden H ω (t k))
      (min (113 / 100 * (1 / P.κ)) (∑ k, fixedWeight x hidden (t k)))
      fun ω => ∑ k, movingWeight seed x hidden (neighbor seed x ω H) ω (t k) := by
  generalize hw : (fun ω => ∑ k, movingWeight seed x hidden (neighbor seed x ω H) ω (t k)) = w
  have w0 (ω) : 0 ≤ w ω := hw ▸ Finset.sum_nonneg fun _ _ => movingWeight_nonneg ..
  have parts (ω : Move P) : oneIf (∃ k, t k = cell seed x H ω.1) ≤ w ω ∧
      (∑ k, oneIf (pointOf (t k) = x)) / 2 ^ 100 ≤ w ω ∧
      2 ^ 100 * oneIf (∃ k, Guesses seed x (neighbor seed x ω H) ω.2.1 (t k)) ≤ w ω ∧
      2 ^ 16 * oneIf (∃ k, hidden (t k)) ≤ w ω := by
    have between (A : Fin n → Prop) := And.intro (oneIf_nonneg (∃ k, A k)) (oneIf_exists_le A)
    obtain ⟨_, _⟩ := between fun k => t k = cell seed x H ω.1
    obtain ⟨_, _⟩ := between fun k => pointOf (t k) = x
    obtain ⟨_, _⟩ := between fun k => Guesses seed x (neighbor seed x ω H) ω.2.1 (t k)
    obtain ⟨_, _⟩ := between fun k => hidden (t k)
    simp only [← hw, movingWeight, cell_neighbor short, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_div]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have count := oneIf_exists_le fun k => pointOf (t k) = x
  -- The change is at the highest cell in the layer.
  have highest : Rare (unif (Move P)) (fun ω => (∃ k, t k = cell seed x H ω.1) ∧
      ∀ j : Fin P.κ, (∃ k, t k = cell seed x H j) → j.1 ≤ ω.1)
      (1 / P.κ * oneIf (∃ k, pointOf (t k) = x)) w := by
    refine .of_pr one_pos (fun ω h => (oneIf_pos h.1).ge.trans (parts ω).1) ?_
    rw [mul_one]
    exact pr_le_oneIf_mul (fun _ h => h.1.imp fun _ e => congrArg pointOf e) <|
      pr_level (A := fun i => (∃ k, t k = cell seed x H i) ∧
        ∀ j : Fin P.κ, (∃ k, t k = cell seed x H j) → j.1 ≤ i) fun a b ha hb =>
        Fin.ext (le_antisymm (hb.2 a ha.1) (ha.2 b hb.1))
  -- The layer guesses a link of the neighbor.
  have new : Rare (unif (Move P)) (fun ω => ∃ k, Guesses seed x H ω.2.1 (t k))
      (oneIf (∃ k, pointOf (t k) = x) / 2 ^ 100) w := by
    by_cases some : ∃ k, pointOf (t k) = x
    · rw [oneIf_pos some] at count ⊢
      refine .of_pr (by linarith) (fun ω _ => (parts ω).2.1) ((Law.pr_exists_le _ _).trans
        ((Finset.sum_le_sum fun k _ => pr_guesses seed x H (t k)).trans ?_))
      rw [← Finset.mul_sum]
      linarith
    · exact ⟨fun _ => 0, fun _ => le_rfl, by simp [oneIf_neg some],
        fun _ h => (some (h.imp fun _ g => g.1)).elim⟩
  -- In the neighbor, it guesses a link of the first world.
  have old : Rare (unif (Move P)) (fun ω => ∃ k, Guesses seed x (neighbor seed x ω H) ω.2.1 (t k))
      (oneIf (∃ k, pointOf (t k) = x) / 2 ^ 100) w :=
    .of_pr (c := 2 ^ 100) (by positivity)
      (fun ω h => by simpa only [oneIf_pos h, mul_one] using (parts ω).2.2.1)
      ((pr_le_oneIf_mul (p := ∃ k, pointOf (t k) = x) (fun _ h => h.imp fun _ g => g.1)
        (Law.pr_le_one _ _)).trans (by linarith))
  have fixed : Rare (unif (Move P)) (fun _ => ∃ k, hidden (t k)) (oneIf (∃ k, hidden (t k)) / 2 ^ 16) w :=
    .of_pr (c := 2 ^ 16) (by positivity)
      (fun ω h => by simpa only [oneIf_pos h, mul_one] using (parts ω).2.2.2)
      ((pr_le_oneIf_mul (fun _ h => h) (Law.pr_le_one _ _)).trans (by linarith))
  refine (highest.or w0 (new.or w0 (old.or w0 fixed))).mono ?_ (le_min ?_ ?_)
  · rintro ω ⟨k, (h | h | h) | h⟩
    · refine or_iff_not_imp_right.2 fun rest => ⟨⟨k, h⟩, fun j ⟨k', e⟩ => not_lt.1 fun lt => ?_⟩
      exact rest (.inr (.inl ⟨k', e ▸ guesses_cell short lt⟩))
    exacts [.inr (.inl ⟨k, h⟩), .inr (.inr (.inl ⟨k, h⟩)), .inr (.inr (.inr ⟨k, h⟩))]
  · linarith [le_inv_length short, oneIf_le_one (∃ k, pointOf (t k) = x),
      oneIf_le_one (∃ k, hidden (t k)), mul_le_of_le_one_right (a := (1 : ℝ) / P.κ) (by positivity)
        (oneIf_le_one (∃ k, pointOf (t k) = x))]
  · simp only [fixedWeight, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    linarith [oneIf_exists_le fun k => hidden (t k),
      mul_le_mul_of_nonneg_left count (show (0 : ℝ) ≤ 1 / P.κ by positivity)]

end ShannonKEM.KEM.Chain
