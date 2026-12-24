import CipherToDecoding.Rates.Equations
import Shared.Cryptography.Noise.Elimination

/-!
# Eliminating an error of low rank

The linear algebra of Lemma 14.5. Choose as many columns as the rank of the error, so that all of it is a linear
function of them. Combining the rows so that these columns vanish then removes the whole error.
-/

noncomputable section
namespace CipherToDecoding.Rates
open Complexity Cryptography Filter Function Matrix
open Fintype (card)

section Pivots
variable {Ω X Y J K : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype K]

/-- The columns `K` of `E G` are independent, and its columns `J` are combinations of them. -/
def Pivots (G : Matrix Y (J ⊕ K) F2) (E : Matrix X Y F2) : Prop :=
  Injective (E * G.toCols₂).mulVec ∧ ∃ Θ : Matrix K J F2, E * G.toCols₁ = E * G.toCols₂ * Θ

/-- A uniform `G` often has pivots, because a uniform square matrix is often invertible. -/
theorem pr_pivots {E : Matrix X Y F2} {j : ℕ} (rank : E.rank = j) :
    1 / 4 ≤ (unif (Matrix Y (J ⊕ Fin j) F2)).pr (Pivots · E) := by
  obtain ⟨B, A, rfl, hB, hA⟩ := exists_rank_factorization rank
  have uniform : (law fun G : Matrix Y (J ⊕ Fin j) F2 => A * G.toCols₂) = unif _ :=
    (law_comp (Noise.law_submatrix injective_id Sum.inr_injective) fun G : Matrix Y (Fin j) F2 => A * G).trans
      (law_mul_of_surjective (rank_eq_card_height_iff_surjective.1 (hA.trans (Fintype.card_fin j).symm)))
  refine (quarter_lt_pr_isUnit.le.trans (pr_unif_comp uniform IsUnit).ge).trans (Law.pr_mono _ ?_)
  rintro G ⟨u, hu⟩
  rw [Pivots, Matrix.mul_assoc B A G.toCols₂, ← hu]
  refine ⟨rank_eq_card_width_iff_injective.1 (by rw [rank_mul_unit, hB, Fintype.card_fin]),
    u⁻¹.val * (A * G.toCols₁), ?_⟩
  rw [Matrix.mul_assoc B u.val, ← Matrix.mul_assoc u.val, Units.mul_inv, Matrix.one_mul, Matrix.mul_assoc]

/-- A random number that is at most `k` has a value of probability at least `1 / (k + 1)`. -/
theorem exists_likely_value (π : Law Ω) {f : Ω → ℕ} {k : ℕ} (le : ∀ ω ∈ π.support, f ω ≤ k) :
    ∃ j ≤ k, 1 ≤ (k + 1 : ℕ) * π.pr fun ω => f ω = j := by
  obtain ⟨j, likely⟩ := (unif (Fin (k + 1))).exists_ex_le fun j => π.pr fun ω => f ω = j
  have total := π.pr_exists_le fun (j : Fin (k + 1)) ω => f ω = j
  have sure : (π.pr fun ω => ∃ j : Fin (k + 1), f ω = j) = 1 :=
    Law.pr_eq_one_iff.2 fun ω hω => ⟨⟨_, Nat.lt_succ_of_le (le ω hω)⟩, rfl⟩
  rw [sure, sum_eq_card_mul_ex_unif, Fintype.card_fin] at total
  exact ⟨j, Nat.le_of_lt_succ j.2, total.trans (mul_le_mul_of_nonneg_left likely (Nat.cast_nonneg _))⟩

/-- By averaging, one injective `G` has pivots for an eighth of the errors of rank `j`. -/
theorem exists_pivots_of_rank (π : Law Ω) (E : Ω → Matrix X Y F2) {j : ℕ}
    (room : (2 : ℝ) ^ card (J ⊕ Fin j) / 2 ^ card Y ≤ 1 / 8) : ∃ G : Matrix Y (J ⊕ Fin j) F2,
      (π.pr fun ω => (E ω).rank = j) / 8 ≤ π.pr fun ω => Injective G.mulVec ∧ Pivots G (E ω) := by
  obtain ⟨G, best⟩ := (unif (Matrix Y (J ⊕ Fin j) F2)).exists_ex_le fun G =>
    π.pr fun ω => Injective G.mulVec ∧ Pivots G (E ω)
  have dependent := (pr_dependent (I := Y) (J := J ⊕ Fin j)).trans room
  rw [Law.pr_not] at dependent
  refine ⟨G, le_trans ?_ best⟩
  rw [ex_pr_comm, Law.pr_eq, ← Law.ex_div_const]
  refine π.ex_mono fun ω => ?_
  split_ifs with rank
  · refine le_trans ?_ (Law.le_pr_and _ (fun G : Matrix Y (J ⊕ Fin j) F2 => Injective G.mulVec) (Pivots · (E ω)))
    linarith [pr_pivots (J := J) rank]
  · simpa using Law.pr_nonneg _ _

/-- One choice of columns serves for a noticeable fraction of the errors. Take their most likely rank. -/
theorem exists_pivots (J : Type) [Fintype J] (π : Law Ω) (E : Ω → Matrix X Y F2) (k : ℕ) :
    ∃ j ≤ k, ∃ G : Matrix Y (J ⊕ Fin j) F2,
      (∀ ω ∈ π.support, (E ω).rank ≤ k) ∧ (2 : ℝ) ^ (card J + k) / 2 ^ card Y ≤ 1 / 8 →
      Injective G.mulVec ∧ 1 ≤ (8 * (k + 1) : ℕ) * π.pr fun ω => Pivots G (E ω) := by
  by_cases h : (∀ ω ∈ π.support, (E ω).rank ≤ k) ∧ (2 : ℝ) ^ (card J + k) / 2 ^ card Y ≤ 1 / 8
  swap
  · exact ⟨0, k.zero_le, 0, fun h' => (h h').elim⟩
  obtain ⟨j, le, likely⟩ := exists_likely_value π h.1
  obtain ⟨G, serves⟩ := exists_pivots_of_rank (J := J) (j := j) π E <| le_trans (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) (by positivity)) h.2
  rw [div_le_iff₀ (by norm_num)] at serves
  have large : 1 ≤ (8 * (k + 1) : ℕ) * π.pr fun ω => Injective G.mulVec ∧ Pivots G (E ω) :=
    (likely.trans (mul_le_mul_of_nonneg_left serves (Nat.cast_nonneg _))).trans_eq (by push_cast; ring)
  refine ⟨j, le, G, fun _ => ⟨by_contra fun bad => ?_,
    large.trans (mul_le_mul_of_nonneg_left (π.pr_mono fun _ h => h.2) (Nat.cast_nonneg _))⟩⟩
  rw [π.pr_eq_zero fun _ h => bad h.1, mul_zero] at large
  linarith

end Pivots

variable {Ω C J K R R' : ℕ → Type} [∀ s, Fintype (C s)] [∀ s, Fintype (J s)] [∀ s, Fintype (K s)] [∀ s, Fintype (R s)]
  [∀ s, Fintype (R' s)] [Few C] [Few J] [Few R] [Few R']

/-- Gaussian elimination: the rows `R'` of a uniform matrix `B` are used up to clear its rows `R`. -/
theorem exists_eliminator (hK : Feasible fun s => card (K s)) (room : Negl fun s => 2 ^ card (K s) / 2 ^ card (R' s)) :
    ∃ U : ∀ s, Matrix (R s ⊕ R' s) (K s) F2 → Matrix (R s) (R s ⊕ R' s) F2,
      Easy U ∧ (∀ s B, Surjective (U s B).mulVec) ∧ Negl fun s => (unif _).pr fun B => ¬U s B * B = 0 := by
  classical
  refine ⟨fun s B => fromCols 1 (B.toRows₁ * Noise.generalizedInverse B.toRows₂),
    easy_fromCols (.const _) ?_, fun s B v => ⟨Sum.elim v 0, by simp⟩, room.mono fun s => ?_⟩
  · exact .of_circ (fun s => ringCirc_F2.matrixMul (n := card (R s) + card (R' s) + card (K s)) (by omega) (by omega)
      (by omega) ((IsProj.id.submatrix Sum.inl id).hasCirc (s := 0))
      ((Noise.hasCirc_generalizedInverse (n := card (R' s) + card (K s)) ringCirc_F2
        (IsProj.id.op (fun a _ => a⁻¹) IsProj.id) (by omega) (by omega)).comp_proj (IsProj.id.submatrix Sum.inr id)))
      (by feasible)
  · refine le_trans ?_ (pr_dependent_on_rows (J := K s) (Sum.inr_injective (α := R s) (β := R' s)))
    refine Law.pr_mono _ fun B bad inj => bad ?_
    obtain ⟨L, hL⟩ := exists_left_inverse (A := B.toRows₂) inj
    have inverse := congrArg (L * ·) (Noise.mul_generalizedInverse_mul B.toRows₂)
    simp only [← Matrix.mul_assoc, hL, Matrix.one_mul] at inverse
    have blocks (U : Matrix (R s) (R s ⊕ R' s) F2) : U * B = U * fromRows B.toRows₁ B.toRows₂ := by rw [fromRows_toRows]
    rw [blocks, fromCols_mul_fromRows, Matrix.mul_assoc, inverse, Matrix.one_mul, Matrix.mul_one, LinearBits.add_self]

/-- If the columns `K` carry uniform noise `A`, and the columns `J` the noise `A Θ`, then clearing the former removes
the noise from the latter. -/
theorem hidden_eliminate {ρ : ∀ s, Law (Ω s)} (Z : ∀ s, Ω s → Matrix (C s) (J s) F2)
    (Z' : ∀ s, Ω s → Matrix (C s) (K s) F2) (Θ : ∀ s, Ω s → Matrix (K s) (J s) F2) (hK : Feasible fun s => card (K s))
    (room : Negl fun s => 2 ^ card (K s) / 2 ^ card (R' s))
    (h : (fun s => (ρ s).bind fun ω => (unif (Matrix (R s ⊕ R' s) (K s) F2)).bind fun A =>
      law fun H : Matrix (R s ⊕ R' s) (C s) F2 => (H * Z' s ω + A, H, H * Z s ω + A * Θ s ω)) ≋ fun _ => unif _) :
    Hidden fun s => (ρ s).bind fun ω => law fun H : Matrix (R s) (C s) F2 => (H, H * (Z s ω - Z' s ω * Θ s ω)) := by
  obtain ⟨U, easy, onto, clears⟩ := exists_eliminator (R := R) hK room
  have cleared := h.map (((easy.comp Easy.id.fst).matMul Easy.id.snd.fst).prodMk
    ((easy.comp Easy.id.fst).matMul Easy.id.snd.snd))
  let after (s) (B : Matrix (R s ⊕ R' s) (K s) F2) := (ρ s).bind fun ω => law fun H : Matrix (R s ⊕ R' s) (C s) F2 =>
    (U s B * H, U s B * H * (Z s ω - Z' s ω * Θ s ω) + U s B * B * Θ s ω)
  -- the columns `K` form a uniform matrix `B`, which is independent of the rest
  have uniform : Hidden fun s => (unif _).bind (after s) := by
    refine .of_alike_prod (π := fun _ => unif _) (cleared.congr (fun s => ?_) fun s => ?_)
    · unfold after
      same_law φ
      draw ω from ρ s
      draw H from unif (Matrix (R s ⊕ R' s) (C s) F2)
      refine (ex_shift (H * Z' s ω) _).trans (Law.ex_congr _ fun A => ?_)
      rw [add_comm A]
      refine congrArg φ (congrArg (Prod.mk _) ?_)
      simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub]
      abel
    · same_law φ
      simp only [ex_unif_pair]
      refine Eq.symm <| (Law.ex_congr _ fun B => ?_).trans (Law.ex_const _ _)
      refine Eq.trans (Law.ex_congr _ fun H => ?_) (ex_unif_comp (law_mul_of_surjective (onto s B)) _)
      exact ex_unif_comp (law_mul_of_surjective (onto s B)) fun Y => φ (U s B * H, Y)
  -- nearly always `U B = 0`, and `U H` is uniform
  refine uniform.of_alike ((Alike.bind_of_good _ (f := fun s _ => (ρ s).bind fun ω =>
    law fun H : Matrix (R s) (C s) F2 => (H, H * (Z s ω - Z' s ω * Θ s ω))) (g := after) (fun s B => U s B * B = 0)
    clears fun B _ zero => .of_eventually_eq (zero.mono fun s zero => Law.bind_congr _ fun ω => ?_)).congr
    (fun s => (Law.bind_const _ _).symm) fun _ => rfl)
  simp only [zero, Matrix.zero_mul, add_zero]
  exact (law_comp (law_mul_of_surjective (onto s (B s))) fun H => (H, H * (Z s ω - Z' s ω * Θ s ω))).symm

end CipherToDecoding.Rates
