import RefutingSat.Dense.Walks.Pieces
import RefutingSat.Dense.Walks.Assignments

/-!
# There are few solutions (Lemma 10.7)

The values of a difference of solutions at a list of random letters form a heavy string, and differences that are far
apart have different strings. So up to small changes there are few of them. Those with very few violations are then, up
to small changes, a linear space of small dimension. We use a maximal family of far assignments where the paper uses
clusters.
-/

noncomputable section
namespace RefutingSat.Dense.Walks
open Complexity Finset

variable {V I : Type} [Fintype V] [Nonempty V] [Fintype I] {H : System V I} {Λ : ℕ}

/-- The paper's space `V`. It represents all assignments with very few violations. `cost` bounds the harm that any of
its members does to a step. -/
structure IsSolutionSpace (H : System V I) (Λ : ℕ) (Z : Submodule F2 (V → F2)) (cost : V → ℝ) : Prop where
  few : Module.finrank F2 Z ≤ 2 * Λ
  error : ∀ z ∈ Z, H.homogeneous.error z ≤ 2 * tiny Λ 28
  far : ∀ z ∈ Z, z ≠ 0 → 1 / 4 < weight z
  covers : ∀ z, H.homogeneous.error z ≤ tiny Λ 29 → ∃ z' ∈ Z, weight (z + z') ≤ 1 / 4
  steps : ∀ z ∈ Z, ∀ a, H.homogeneous.stepError z a ≤ cost a
  cheap : (unif V).ex cost ≤ 4 * tiny Λ 27

omit [Fintype V] [Nonempty V] in
theorem subadditive_combination {k : ℕ} {φ : (V → F2) → ℝ} (nonneg : ∀ z, 0 ≤ φ z) (zero : φ 0 = 0)
    (add : ∀ z z', φ (z + z') ≤ φ z + φ z') (b : Fin k → V → F2) (α : Fin k → F2) :
    φ (∑ i, α i • b i) ≤ ∑ i, φ (b i) :=
  (le_sum_of_subadditive φ zero.le add _ _).trans <| sum_le_sum fun i _ => by
    rcases F2.eq_zero_or_one (α i) with h | h <;> simp [h, zero, nonneg]

theorem Large.sum_le (large : Large Λ) {k : ℕ} (few : k ≤ 2 * Λ) {φ : Fin k → ℝ} {c : ℝ} (pos : 0 ≤ c) (j : ℕ)
    (le : ∀ i, φ i ≤ c * tiny Λ (j + 1)) : ∑ i, φ i ≤ 2 * c * tiny Λ j := by
  refine (sum_le_card_nsmul _ _ _ fun i _ => le i).trans ?_
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [large.mul_le j (le_refl (c * tiny Λ (j + 1))),
    mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ 2 * Λ by exact_mod_cast few)
      (mul_nonneg pos (large.tiny_pos (j + 1)).le)]

variable (quasi : H.Quasirandom Λ) (large : Large Λ)
include quasi large

/-- The values of a difference of solutions at a random list of letters usually form a heavy string. -/
theorem Near.heavy {z : V → F2} (near : Near H Λ z) :
    ((unif (Fin (9 * Λ) → V)).pr fun q => ¬Heavy H q fun k => z (q k)) ≤ 1 / 4 := by
  have nonneg := stepError_nonneg H.homogeneous z
  refine (Law.pr_le_ex _ (φ := fun q => 4 * ∑ k, H.homogeneous.stepError z (q k))
    (fun q => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => nonneg _)) fun q light => ?_).trans ?_
  · have small := not_lt.1 (not_exists.1 light (character z))
    have big : 1 - 2 * ∑ k, H.homogeneous.stepError z (q k) ≤
        dot (character z) (piece H q (fun k => z (q k)) (character z)) := by
      rw [dot_piece]
      refine Law.const_le_ex _ fun ζ => ?_
      have close := abs_le.1 (Reversible.reading_true quasi.reversible z (word q ζ))
      rw [← total_word_bits, ← reading]
      rcases bitSign_eq_or (total z (word q ζ)) with e | e <;> rw [e] at close ⊢ <;>
        linarith [close.1, close.2, total_word_le nonneg q ζ]
    rw [dot_character] at small
    linarith
  · rw [Law.ex_const_mul, ex_sum_letters]
    push_cast
    linarith [large.mul_le 1 (ex_stepError_le quasi large 2 near), large.small 1]

/-- There are not as many as `4 ^ Λ` differences of solutions that are pairwise far apart. They would have more heavy
strings than the states have room for. -/
theorem not_many_solutions {ι : Type} [Fintype ι] (z : ι → V → F2) (near : ∀ i, Near H Λ (z i))
    (far : ∀ i j, i ≠ j → 1 / 4 < weight (z i + z j)) : Fintype.card ι ≠ 4 ^ Λ := by
  classical
  intro many
  have big : (16 : ℝ) ≤ 2 ^ Λ :=
    le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 4 ≤ Λ from le_trans (by norm_num) large))
  have square : (Fintype.card ι : ℝ) = 2 ^ Λ * 2 ^ Λ := by rw [many, ← mul_pow]; norm_num
  let Clash (i : ι) (q : Fin (9 * Λ) → V) : Prop := ∃ j, i ≠ j ∧ ∀ k, ¬(z i + z j) (q k) ≠ 0
  have rare (i) : (unif _).pr (Clash i) ≤ 1 / 4 := by
    refine (Law.pr_exists_le_card_mul_const _ (p := (1 / 8) ^ Λ) fun j => ?_).trans ?_
    · by_cases same : i = j
      · exact (Law.pr_eq_zero _ fun _ h => h.1 same).le.trans (by positivity)
      refine (Law.pr_mono _ fun _ => And.right).trans ?_
      rw [pr_unif_forall fun a => ¬(z i + z j) a ≠ 0, Fintype.card_fin, pow_mul]
      have le : (unif V).pr (fun a => ¬(z i + z j) a ≠ 0) ≤ 3 / 4 := by
        rw [Law.pr_not, ← weight]
        linarith [far i j same]
      exact pow_le_pow_left₀ (pow_nonneg (Law.pr_nonneg _ _) _)
        ((pow_le_pow_left₀ (Law.pr_nonneg _ _) le 9).trans (by norm_num)) Λ
    · have one : (2 : ℝ) ^ Λ * (2 ^ Λ * 2 ^ Λ * (1 / 8) ^ Λ) = 1 := by simp only [← mul_pow]; norm_num
      rw [square]
      linarith [mul_le_mul_of_nonneg_right big (show (0 : ℝ) ≤ 2 ^ Λ * 2 ^ Λ * (1 / 8) ^ Λ by positivity)]
  -- For some list of letters, half of the assignments have heavy strings of their own.
  let Own (i : ι) (q : Fin (9 * Λ) → V) : Prop := ¬((¬Heavy H q fun k => z i (q k)) ∨ Clash i q)
  obtain ⟨q, mean⟩ := (unif _).exists_ex_le fun q => ((univ.filter (Own · q)).card : ℝ)
  rw [Law.ex_card_filter] at mean
  replace mean := (card_nsmul_le_sum _ _ (1 / 2 : ℝ) fun i _ => show 1 / 2 ≤ (unif _).pr (Own i) by
    rw [Law.pr_not]
    linarith [Law.pr_or_le (unif _) (fun q => ¬Heavy H q fun k => z i (q k)) (Clash i), rare i,
      (near i).heavy quasi large]).trans mean
  have few : (univ.filter (Own · q)).card ≤ 4 * 2 ^ Λ := by
    refine le_trans ?_ ((card_heavy_le H q).trans (Nat.mul_le_mul_left 4 quasi.few_states))
    refine card_le_card_of_injOn (fun i k => z i (q k)) (fun i own => ?_) fun i own j _ same => by_contra fun ne => ?_
    · exact mem_filter.2 ⟨mem_univ _, by_contra fun light => (mem_filter.1 own).2 (.inl light)⟩
    · exact (mem_filter.1 own).2 (.inr ⟨j, ne, fun k => not_not.2
        ((congrArg (· + z j (q k)) (congrFun same k)).trans (F2.module_add_self _))⟩)
  replace few : ((univ.filter (Own · q)).card : ℝ) ≤ 4 * 2 ^ Λ := by exact_mod_cast few
  rw [card_univ, nsmul_eq_mul, square] at mean
  nlinarith

/-- Every difference of solutions is close to one of a short list. -/
theorem exists_net : ∃ net : Finset (V → F2), net.card ≤ 4 ^ Λ ∧ (∀ w ∈ net, Near H Λ w) ∧
    ∀ z, Near H Λ z → ∃ w ∈ net, weight (z + w) ≤ 1 / 4 := by
  let close : SetRel (V → F2) (V → F2) := {p | weight (p.1 + p.2) ≤ 1 / 4}
  have : close.IsRefl := ⟨fun z => by simp [close, F2.module_add_self, weight_zero]⟩
  have : close.IsSymm := ⟨fun z w => by simp [close, add_comm]⟩
  obtain ⟨net, maximal⟩ := exists_maximal_of_wellFoundedGT (fun net => net ⊆ {z | Near H Λ z} ∧ close.IsSeparated net)
    ⟨∅, Set.empty_subset _, .empty⟩
  lift net to Finset (V → F2) using net.toFinite
  obtain ⟨near, far⟩ := maximal.prop
  refine ⟨net, not_lt.1 fun many => ?_, near, SetRel.IsCover.of_maximal_isSeparated maximal⟩
  obtain ⟨Z, sub, size⟩ := exists_subset_card_eq many.le
  exact not_many_solutions quasi large (fun z : Z => z.1) (fun z => near (sub z.2))
    (fun z w ne => not_le.1 (far (sub z.2) (sub w.2) (Subtype.coe_ne_coe.2 ne))) ((Fintype.card_coe Z).trans size)

/-- **Lemma 10.7.** Up to small changes, the very good differences of solutions form a small linear space. -/
theorem exists_solutionSpace : ∃ Z cost, IsSolutionSpace H Λ Z cost := by
  have error {k} (few : k ≤ 2 * Λ) (b : Fin k → V → F2) (good : ∀ i, H.homogeneous.error (b i) ≤ tiny Λ 29)
      (α : Fin k → F2) : H.homogeneous.error (∑ i, α i • b i) ≤ 2 * tiny Λ 28 :=
    (subadditive_combination (φ := H.homogeneous.error) (fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)
      (by simp [homogeneous_error]) (error_add H.homogeneous) b α).trans
      (by simpa using large.sum_le few zero_le_one 28 fun i => (good i).trans (one_mul _).ge)
  let Independent (k : ℕ) : Prop := ∃ b : Fin k → V → F2,
    (∀ i, H.homogeneous.error (b i) ≤ tiny Λ 29) ∧ ∀ α : Fin k → F2, α ≠ 0 → 1 / 4 < weight (∑ i, α i • b i)
  have bounded : ¬Independent (2 * Λ) := by
    rintro ⟨b, good, far⟩
    refine not_many_solutions quasi large (fun α : Fin (2 * Λ) → F2 => ∑ i, α i • b i)
      (fun α => (error le_rfl b good α).trans (by linarith [large.gap 3 28, large.tiny_pos 28])) (fun α β ne => ?_)
      (by simp [pow_mul])
    simpa only [Pi.add_apply, add_smul, sum_add_distrib]
      using far (α + β) fun e => ne (by rw [← add_add_cancel_right α β, e, zero_add])
  obtain ⟨k, few, ⟨b, good, far⟩, largest⟩ : ∃ k ≤ 2 * Λ, Independent k ∧ ¬Independent (k + 1) := by
    generalize 2 * Λ = n at bounded
    induction n with
    | zero => exact absurd ⟨Fin.elim0, (·.elim0), fun α ne => absurd (funext (·.elim0)) ne⟩ bounded
    | succ n ih =>
      by_cases last : Independent n
      exacts [⟨n, n.le_succ, last, bounded⟩, (ih last).imp fun _ h => ⟨h.1.trans n.le_succ, h.2⟩]
  refine ⟨.span F2 (Set.range b), fun a => ∑ i, H.homogeneous.stepError (b i) a,
    (finrank_range_le_card b).trans (by simpa using few), ?_, ?_, fun z small => ?_, ?_, ?_⟩
  any_goals simp only [Submodule.mem_span_range_iff_exists_fun]
  · rintro _ ⟨α, rfl⟩
    exact error few b good α
  · rintro _ ⟨α, rfl⟩ ne
    exact far α fun zero => ne (by simp [zero])
  · by_contra none
    refine largest ⟨Fin.cons z b, Fin.cases small good, fun α ne => ?_⟩
    rw [Fin.sum_univ_succ]
    rcases F2.eq_zero_or_one (α 0) with first | first <;>
      simp only [first, zero_smul, one_smul, zero_add, Fin.cons_zero, Fin.cons_succ]
    · exact far _ fun rest => ne (funext (Fin.cases first (congrFun rest)))
    · exact not_le.1 fun le => none ⟨_, ⟨_, rfl⟩, le⟩
  · rintro _ ⟨α, rfl⟩ a
    exact subadditive_combination (φ := (H.homogeneous.stepError · a)) (stepError_nonneg _ · a)
      (by simp [System.stepError, System.homogeneous, Law.pr_map]) (stepError_add H.homogeneous · · a) b α
  · rw [Law.ex_sum]
    exact (large.sum_le few zero_le_two 27 fun i => ex_stepError_le quasi large 28 (good i)).trans (by norm_num)

end RefutingSat.Dense.Walks
