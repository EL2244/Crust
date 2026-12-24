import RandomFrege.Labeling.Gate
import RandomFrege.Sensitivity.Lists
/-!
# A gate rarely makes many repairs in a row (Lemma 11.4)

Each repair needs another lucky guess. A chain can be recovered backwards, with few choices, from the point at which all
its clauses have been resampled, and that point is independent of their being violated.
-/
noncomputable section
namespace RandomFrege
open Finset
variable {κ : Constants}

section
variable {Φ : SparseCNF κ}

/-- The sets of `s` clauses that can be recovered from `z`: guess the last clause from the list, push its falsifying
bits back, and repeat. The stacks in `A` have had their bits pushed back already. -/
def recoverable (W : Predictor Φ) : ℕ → Finset Φ.Var → Point Φ.Var → Finset (Finset Φ.Clause)
  | 0, _, _ => {∅}
  | s + 1, A, z => (W z).biUnion fun C =>
    (recoverable W s (Φ.vars C ∪ A) (push (Φ.vars C \ A) (Φ.falsifying C) z)).image (insert C)

variable {V W : Predictor Φ} {w s : ℕ} {x : Point Φ.Var} {J later : Finset Φ.Clause}

theorem card_recoverable_le (short : ∀ z, #(W z) ≤ w) : ∀ s A z, #(recoverable W s A z) ≤ w ^ s
  | 0, _, _ => (card_singleton _).le
  | s + 1, _, z => (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (card_recoverable_le short s ..)).trans
      ((Nat.mul_le_mul_right _ (short z)).trans (pow_succ' ..).ge)

theorem measurable_recoverable (hW : Measurable W) (s : ℕ) (A : Finset Φ.Var) : Measurable (recoverable W s A) := by
  induction s generalizing A with
  | zero => exact measurable_const
  | succ s ih =>
    simp only [measurable_finset_iff, recoverable, mem_biUnion, mem_image] at hW ih ⊢
    exact fun J => .exists fun C => (hW C).and (.exists fun J' => ((ih _ J').comp measurable_push).and measurable_const)

theorem Chain.mem_recoverable (covers : ∀ z ∈ ball κ.ρ x, nearby κ.ρ V z ⊆ W z) (chain : Chain V x s J)
    (disjoint : Disjoint J later) (few : s + #later ≤ κ.R) : J ∈ recoverable W s (varsOf later) x⟪J, varsOf later⟫ := by
  induction s generalizing J later with
  | zero => exact mem_singleton.2 chain
  | succ s ih =>
    obtain ⟨size, violated⟩ := chain.card_and_violated
    obtain ⟨C, hC, earlier, -, Y, spared, listed⟩ := chain
    -- Only the few shared variables are really spared, so the point that listed `C` is near.
    have shared := card_shared_le_b disjoint (by omega) (by omega)
    have guessed : C ∈ W x⟪J, varsOf later⟫ := by
      rw [show x⟪J, varsOf later⟫ = x⟪J, varsOf J ∩ varsOf later⟫ by simp [resampleSparing]]
      exact covers _ (reach violated (by omega) (by omega)).1
        (mem_nearby.2 ⟨_, resampleSparing_mem_ball (by unfold Constants.ρ; omega), listed⟩)
    have undone : push (Φ.vars C \ varsOf later) (Φ.falsifying C) x⟪J, varsOf later⟫ =
        x⟪J.erase C, varsOf (insert C later)⟫ := by
      have split : varsOf J = Φ.vars C ∪ varsOf (J.erase C) := by rw [← varsOf_insert, insert_erase hC]
      refine (push_pop (sdiff_subset_sdiff (split ▸ subset_union_left) subset_rfl) fun v hv =>
        violated C hC v (mem_sdiff.1 hv).1).trans
        (congrArg (pop · x) (ext fun v => ?_))
      simp only [split, varsOf_insert, mem_sdiff, mem_union]
      tauto
    refine mem_biUnion.2 ⟨C, guessed, mem_image.2 ⟨J.erase C, ?_, insert_erase hC⟩⟩
    rw [undone, ← varsOf_insert]
    exact ih earlier (disjoint_insert_right.2 ⟨notMem_erase C J, disjoint.mono_left (erase_subset ..)⟩)
      (by have := card_insert_le C later; omega)

/-- There are `wʳ` candidates for a chain, and each is violated with probability about `2⁻ᵏʳ`. -/
theorem Pr_hasChain_le (hV : Measurable (nearby κ.ρ V)) (w : ℕ) :
    Pr (fun x => HasChain V x ∧ #(nearby (κ.ρ + κ.ρ) V x) ≤ w) ≤ w ^ κ.r * (2 ^ (κ.q * κ.r ^ 2) / 2 ^ (κ.r * Φ.k)) := by
  classical
  let candidates := recoverable (truncate w (nearby κ.ρ V)) κ.r ∅
  calc _ ≤ meanSize {J : Finset Φ.Clause | #J = κ.r} fun x J => AllViolated x J ∧ J ∈ candidates (pop (varsOf J) x) := by
        refine Pr_le_meanSize fun x ⟨⟨J, chain⟩, short⟩ =>
          ⟨J, by simp [chain.card_and_violated.1], chain.card_and_violated.2, ?_⟩
        have covers (z) (hz : z ∈ ball κ.ρ x) : nearby κ.ρ V z ⊆ truncate w (nearby κ.ρ V) z := by
          rw [truncate, ite_eq_left ((card_le_card fun C hC => ?_).trans short)]
          obtain ⟨y, near, mem⟩ := mem_nearby.1 hC
          exact mem_nearby.2 ⟨y, ball_trans hz near, mem⟩
        simpa [resampleSparing] using chain.mem_recoverable covers (disjoint_empty_right J)
          (by have := κ.two_mul_r_le_R; rw [card_empty]; omega)
    _ ≤ (meanSize {J : Finset Φ.Clause | #J = κ.r} fun z J => J ∈ candidates z) *
      (2 ^ (κ.q * κ.r ^ 2) / 2 ^ (κ.r * Φ.k)) := by
        rw [meanSize, meanSize, sum_mul]
        refine sum_le_sum fun J hJ => ?_
        obtain ⟨a, pattern⟩ : ∃ a : Φ.Var → Bool, ∀ x, AllViolated x J → ∀ v ∈ varsOf J, x v 0 = a v := by
          refine ⟨fun v => Classical.epsilon (AllViolated · J) v 0, fun x violated v hv => ?_⟩
          obtain ⟨C, hC, vC⟩ := mem_varsOf.1 hv
          exact (violated C hC v vC).trans (Classical.epsilon_spec (p := (AllViolated · J)) ⟨x, violated⟩ C hC v vC).symm
        refine (Pr_mono fun x => And.imp_left (pattern x)).trans ((Pr_pop _ a (J ∈ candidates ·)).trans_le ?_)
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (Pr_nonneg _)
        rw [div_le_div_iff₀ (pow_pos two_pos _) (pow_pos two_pos _), one_mul, ← pow_add, add_comm]
        exact pow_le_pow_right₀ one_le_two ((mem_filter.1 hJ).2 ▸ le_card_varsOf J)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((meanSize_mem_le (measurable_recoverable (measurable_truncate w hV) κ.r ∅)
        (card_recoverable_le card_truncate_le κ.r ∅)).trans_eq (Nat.cast_pow ..)) (by positivity)

end

variable {ι : Type*} {Φ : ι → SparseCNF κ} {V : ∀ i, Predictor (Φ i)}

/-- A long list has a chain so rarely that we can take a union over `2 ^ (γ k)` gates. This dictates the choice of
`r`. -/
theorem rare_hasChain (long : ∀ s, Long Φ fun i => nearby s (V i)) :
    Rare Φ (fun i => (κ.γ + 1) * (Φ i).k) fun i => HasChain (V i) := by
  obtain ⟨X, few, length⟩ := (long (κ.ρ + κ.ρ)).length
  obtain ⟨w, hw, tooLong⟩ := few _ ((Polylog.const (κ.γ + 1)).mul .width)
  have lucky : Rare Φ (fun i => (κ.γ + 1) * (Φ i).k) fun i x =>
      HasChain (V i) x ∧ #(nearby (κ.ρ + κ.ρ) (V i) x) ≤ 2 ^ ((Φ i).k / 4) * w i := by
    refine ⟨_, (hw.pow κ.r).mul (.const (2 ^ (κ.q * κ.r ^ 2))), fun i =>
      (Pr_hasChain_le ((long κ.ρ).mem.measurable_list i) _).trans ?_⟩
    have exponent : (Φ i).k / 4 * κ.r + (κ.γ + 1) * (Φ i).k ≤ κ.r * (Φ i).k := by
      have := Nat.mul_le_mul_left (κ.γ + 1) (by omega : 2 * ((Φ i).k / 4) ≤ (Φ i).k)
      unfold Constants.r
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two exponent) (Nat.cast_nonneg _))
    push_cast
    ring
  exact (lucky.or tooLong).mono fun i x chain =>
    (le_or_gt ..).imp_left fun short => ⟨chain, (length i x).trans (Nat.mul_le_mul_left _ short)⟩

theorem simple_hasChain (h : SimpleIn Φ fun i C x => C ∈ V i x) : Simple Φ fun i => HasChain (V i) := by
  have chain (s : ℕ) : SimpleIn Φ fun i J x => Chain (V i) x s J := by
    induction s with
    | zero => exact .const (P := fun p : Σ i, Finset (Φ i).Clause => p.2 = ∅)
    | succ s ih =>
      exact .ex .clauses <| .and .const <| .and (ih.at _) <| .and .violated <| .exists_set .vars (.const _) <|
        (h.at fun p : Σ p : Σ p : Σ i, Finset (Φ i).Clause, (Φ p.1).Clause, Finset (Φ p.1.1).Var => p.1.2).pop _
  exact (Simple.exists_set .clauses (.const κ.r) (chain κ.r)).congr fun i x =>
    exists_congr fun J => ⟨fun chain => ⟨chain.card_and_violated.1.le, chain⟩, And.right⟩

end RandomFrege
