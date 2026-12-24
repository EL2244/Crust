import DenseCNF.Criterion.Walk
/-!
# From random answers to size (Section 8)

A prover can win only by passing through a target, a line with `r` independent answers. The adversary gives each target
a weight, which grows as the prover approaches it, so that reaching one would about double the total weight. But by
answering in advance whatever is popular among the targets, on every time scale, it keeps the total from doubling.

* `Adversary`: what the adversary must be able to do.
* `Interrogation`: the prover that a refutation gives.
* `Parameters`, `Gains`: the numbers, and how progress toward a target is measured.
* `Batches`: which forms to answer in advance, and with which values.
* `Excess`, `Walk`: the recursion on the two halves of a stretch.

The family `𝓛` of spaces lets one proof serve both systems.
-/
namespace DenseCNF
open ProofSystems Finset Criterion
variable {V : Type} [DecidableEq V] [Finite V] {𝓛 : Sublattice (Space (Form V))} {Φ lines : List (LinearClause V)}
  {L β μ : ℝ}

/-- A prover with `2 ^ w` lines cannot get to an axiom or a target in `2 ^ h` steps. -/
theorem Criterion.prover_loses (adv : Adversary 𝓛 Φ L β μ) {c : Parameters L β μ} (prover : Interrogation 𝓛 Φ c.r)
    (small : #prover.narrow ≤ 2 ^ c.w) (short : prover.remaining [] ≤ 2 ^ c.h) : False := by
  classical
  -- The whole walk is one stretch. It starts at the empty clause, with every target a piece of weight 1.
  have room : 0 ≤ L := c.room.trans' (have := c.K_nonneg; by positivity)
  have hL : Fits 𝓛 L ⊥ := ⟨by simpa using prover.span_mem _ prover.start, by simpa using room⟩
  have start : Position adv prover ⊥ [] 0 :=
    ⟨prover.start, hL, (adv.cl_bot hL).symm ▸ adv.empty 0, by simp, LinearClause.not_holds_nil⟩
  have few_targets : #prover.targets ≤ 2 ^ c.w := (card_filter_le _ _).trans small
  let pieces : Finset (Piece V) := prover.targets.image fun B => (B, span B)
  obtain ⟨A, σ, finish, -, finished, rate⟩ := playsStretch adv prover small (zero_add c.h) pieces 1 start
    ⟨start.fits, by simp [adv.cl_bot hL]⟩ (forall_mem_image.2 fun B hB => prover.span_mem B (mem_filter.1 hB).1)
    (card_image_le.trans (by simpa using few_targets)) fun _ => zero_le_one
  rw [adv.cl_bot hL] at rate
  -- It does not end at an axiom, so it ends at a target, and this target has gained all of its `r` answers.
  have rank : dim (span A) = c.r := prover.arrives A finish.narrow finish.not_axiom (by omega)
  have target : A ∈ prover.targets := mem_filter.2 ⟨finish.narrow, rank⟩
  have reached : c.r ≤ gain pieces σ A (span A) ⊥ :=
    rank ▸ dimOver_bot.ge.trans (le_gain (mem_image_of_mem _ target) le_rfl ⟨le_rfl, agree_negation finish.falsified⟩)
  -- That is more than the excess allows.
  refine (c.η_lt_φ reached).not_ge ?_
  calc c.φ (gain pieces σ A (span A) ⊥) ≤ excess prover 1 pieces σ (span A) ⊥ := by
        simpa [excess] using single_le_sum (fun B _ => c.φ_nonneg (gain pieces σ B (span A) ⊥)) target
    _ ≤ c.η c.h * #prover.targets * c.r := by simpa [totalWeight, rank] using rate _ finish.answered
    _ ≤ c.η c.h * 2 ^ c.w * c.r := by have := c.η_nonneg c.h; gcongr; exact_mod_cast few_targets

/-- **Theorem 8.3.** Against an `(L, β, μ)`-adversary, size `2 ^ w` and depth `2 ^ h` require `h⁶ w⁴ > 2⁻¹¹ L μ / β`.
This holds for any family of spaces that has the forms of the lines. -/
theorem Adversary.size_depth (adv : Adversary 𝓛 Φ L β μ) (hβ : 1 ≤ β) (hμ : 0 < μ) (hμ1 : μ ≤ 1) {h w : ℕ}
    (hh : 2 ≤ h) (hw : h ≤ w) (refutes : ParityResolution.Refutation Φ lines) (within : Within 𝓛 lines)
    (size : lines.length ≤ 2 ^ w) (depth : HeightAtMost (ParityResolution.Infers Φ) lines (2 ^ h)) :
    L * μ / β < 2 ^ 11 * h ^ 6 * w ^ 4 := by
  by_contra! large
  let c : Parameters L β μ := ⟨h, w, hβ, hμ, hμ1, hh, hw, large⟩
  obtain ⟨prover, small, short⟩ := exists_interrogation refutes within depth c.r
  exact prover_loses adv prover (small.trans size) short

/-- The empty clause is not an axiom, so a refutation has at least two lines. -/
theorem Adversary.two_le_length (adv : Adversary 𝓛 Φ L β μ) (hL : Fits 𝓛 L ⊥)
    (refutes : ParityResolution.Refutation Φ lines) : 2 ≤ lines.length := by
  obtain ⟨_ | ⟨-, ⟨is_axiom⟩ | -, premises⟩, last⟩ := refutes
  · cases last
  · obtain rfl | earlier := List.mem_cons.1 last
    · exact (LinearClause.not_holds_nil <|
        adv.consistency ⊥ 0 hL ((adv.cl_bot hL).symm ▸ adv.empty 0) [] is_axiom (by simp)).elim
    · exact Nat.succ_le_succ (List.length_pos_of_mem earlier)
  · exact Nat.succ_le_succ (List.length_pos_of_mem (premises (.head _)))

/-- At any depth, the size is `2 ^ Ω((L μ / β) ^ (1/10))`. -/
theorem Adversary.le_length (adv : Adversary 𝓛 Φ L β μ) (hL : 0 ≤ L) (hβ : 1 ≤ β) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (refutes : ParityResolution.Refutation Φ lines) (within : Within 𝓛 lines) :
    2 ^ ((L * μ / β) ^ (1 / 10 : ℝ) / 5) ≤ (lines.length : ℝ) := by
  have two_lines := adv.two_le_length ⟨within.bot, by simpa using hL⟩ refutes
  -- Take `h = w = s + 1`, where `2 ^ s ≤ size < 2 ^ (s + 1)`.
  let s := Nat.log 2 lines.length
  have hs : 1 ≤ s := Nat.log_pos one_lt_two two_lines
  have size : lines.length ≤ 2 ^ (s + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
  have tenth_power := calc L * μ / β ≤ 2 ^ 11 * (s + 1 : ℕ) ^ 6 * (s + 1 : ℕ) ^ 4 :=
        (adv.size_depth hβ hμ hμ1 (by omega) le_rfl refutes within size (refutes.1.heightAtMost_length.mono size)).le
    _ ≤ 2 ^ 11 * (s + s : ℕ) ^ 6 * (s + s : ℕ) ^ 4 := by gcongr
    _ ≤ (5 * s : ℝ) ^ 10 := by push_cast; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 10]
  have root : (L * μ / β) ^ (1 / 10 : ℝ) ≤ 5 * s := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    exact_mod_cast tenth_power
  calc (2 : ℝ) ^ ((L * μ / β) ^ (1 / 10 : ℝ) / 5) ≤ 2 ^ (s : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ ≤ lines.length := mod_cast Nat.pow_log_le_self 2 (by omega)

/-- **Theorem 8.3 for Res(⊕), at any depth.** The adversary deals with all spaces. -/
theorem Adversary.needsSize (adv : Adversary ⊤ Φ L β μ) (hL : 0 ≤ L) (hβ : 1 ≤ β) (hμ : 0 < μ) (hμ1 : μ ≤ 1) :
    NeedsSize Φ (2 ^ ((L * μ / β) ^ (1 / 10 : ℝ) / 5)) :=
  fun _ refutes => adv.le_length hL hβ hμ hμ1 refutes ⟨trivial, fun _ _ _ _ => trivial⟩

theorem within_variableSpaces (lines : CNF V) : Within (variableSpaces V) lines.toLinear :=
  ⟨⟨∅, formsOn_empty⟩, List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun l _ =>
    ⟨{l.1}, by simp [formsOn_singleton]⟩⟩

/-- **Theorem 8.3 for resolution, at any depth.** The lines are ordinary clauses, and the adversary deals only with sets
of variables. -/
theorem Adversary.le_length_of_clauses (adv : Adversary (variableSpaces V) Φ L β μ) (hL : 0 ≤ L) (hβ : 1 ≤ β)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) {lines : CNF V} (refutes : ParityResolution.Refutation Φ lines.toLinear) :
    2 ^ ((L * μ / β) ^ (1 / 10 : ℝ) / 5) ≤ (lines.length : ℝ) := by
  simpa [CNF.toLinear] using adv.le_length hL hβ hμ hμ1 refutes (within_variableSpaces lines)

/-- A resolution refutation is, line for line, a refutation over parities in ordinary clauses. A line that contains
a clause of `Φ` is replaced by it. -/
theorem exists_clauses_of_resolution {V : Type} {Φ lines : CNF V} (refutes : Resolution.Refutation Φ lines) :
    ∃ clauses : CNF V, ParityResolution.Refutation Φ.toLinear clauses.toLinear ∧ clauses.length = lines.length := by
  have (C : Clause V) : ∃ A, A ⊆ C ∧ (A ∈ Φ ∨ A = C ∧ ∀ B ∈ Φ, ¬B ⊆ C) := by grind [List.Subset.refl]
  choose core sub cases using this
  refine ⟨lines.map core, ⟨?_, ?_⟩, List.length_map _⟩
  · rw [show CNF.toLinear (lines.map core) = _ from List.map_map]
    refine refutes.1.map _ fun premises C step => ?_
    obtain given | ⟨same, new⟩ := cases C
    · exact ⟨[], .clause (List.mem_map_of_mem given), by simp⟩
    have implied {A B : Clause V} (h : ∀ x, A.Holds x → B.Holds x → C.Holds x) :
        ParityResolution.Infers Φ.toLinear [(core A).toLinear, (core B).toLinear] (core C).toLinear :=
      .implied fun x a b => by
        rw [Clause.holds_toLinear] at a b ⊢
        exact same.symm ▸ h x (a.mono (sub A)) (b.mono (sub B))
    cases step with
    | clause hA within => exact absurd within (new _ hA)
    | @weaken A _ h => exact ⟨_, implied (A := A) (B := A) fun _ a _ => a.mono h, by simp⟩
    | @resolve A B _ v hA hB => exact ⟨_, implied (A := A) (B := B) fun x a b =>
        (Resolution.Infers.resolve (Φ := []) v hA hB).sound (by simp [CNF.Holds]) (by simp [a, b]), by simp⟩
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem refutes.2, by rw [List.subset_nil.1 (sub [])]; rfl⟩

/-- So the bound holds for the usual rules of resolution. -/
theorem Adversary.needsResolutionSize {Φ : CNF V} (adv : Adversary (variableSpaces V) Φ.toLinear L β μ) (hL : 0 ≤ L)
    (hβ : 1 ≤ β) (hμ : 0 < μ) (hμ1 : μ ≤ 1) : NeedsResolutionSize Φ (2 ^ ((L * μ / β) ^ (1 / 10 : ℝ) / 5)) :=
  fun _ refutes => have ⟨_, refutes, same⟩ := exists_clauses_of_resolution refutes
    same ▸ adv.le_length_of_clauses hL hβ hμ hμ1 refutes

end DenseCNF
