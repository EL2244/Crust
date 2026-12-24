import DenseCNF.Criterion.Excess
/-!
# The walk (Section 8.4)

The adversary divides the walk into halves, quarters and so on. It opens each of these stretches with a batch of
answers, which it holds until the stretch ends, and half way through it raises its suspicion of the targets that the
prover has approached.
-/
noncomputable section
namespace DenseCNF.Criterion
open ProofSystems Finset
variable {V : Type} [DecidableEq V] [Finite V] {𝓛 : Sublattice (Space (Form V))} {Φ : List (LinearClause V)}
  {L β μ : ℝ} (adv : Adversary 𝓛 Φ L β μ) {c : Parameters L β μ} (prover : Interrogation 𝓛 Φ c.r)

/-- The prover is at the line `A`, and the adversary holds good answers `σ` to `cl X` that falsify it. -/
structure Position (X : Space (Form V)) (A : LinearClause V) (σ : Point (Form V)) : Prop where
  narrow : A ∈ prover.narrow
  fits : Fits 𝓛 L X
  good : adv.Good (adv.cl X) σ
  answered : span A ≤ adv.cl X
  falsified : ¬TrueAt σ A

/-- The adversary can play a stretch of `2 ^ j` steps, inside `i` longer ones, with an excess rate of `η j`. At the end
it holds only what it held at the start, and the prover's line. -/
def PlaysStretch (i j : ℕ) : Prop :=
  ∀ ⦃X A ρ⦄ (pieces : Finset (Piece V)) (p : LinearClause V → ℝ), Position adv prover X A ρ →
    CostAtMost adv c X (i * (c.K + 1)) → (∀ q ∈ pieces, q.2 ∈ 𝓛) → #pieces ≤ 2 ^ ((i + 1) * c.w) → (∀ B, 0 ≤ p B) →
    ∃ A' σ, Position adv prover (X ⊔ span A') A' σ ∧ Agree (adv.cl X) ρ σ ∧
      prover.remaining A' ≤ prover.remaining A - 2 ^ j ∧
      ExcessRate prover p pieces σ (adv.cl X) (adv.cl (X ⊔ span A')) (c.η j)

section
variable {adv prover} {X Y : Space (Form V)} {A : LinearClause V} {ρ σ : Point (Form V)}

omit [Finite V] in
theorem Position.not_axiom (pos : Position adv prover X A σ) : A ∉ Φ :=
  fun hA => pos.falsified (adv.consistency X σ pos.fits pos.good A hA pos.answered)

/-- The adversary may hold more answers. -/
theorem Position.extend (pos : Position adv prover X A ρ) (hXY : X ≤ Y) (fits : Fits 𝓛 L Y)
    (agree : Agree (adv.cl X) ρ σ) (good : adv.Good (adv.cl Y) σ) : Position adv prover Y A σ :=
  ⟨pos.narrow, fits, good, pos.answered.trans (adv.cl_mono pos.fits hXY fits),
    (not_trueAt_iff_agree pos.falsified).2 (agree.mono pos.answered)⟩

omit [Finite V] in
/-- The adversary may release everything but `X` and the prover's line. -/
theorem Position.release (pos : Position adv prover Y A σ) (hXY : X ≤ Y) (fits : Fits 𝓛 L (X ⊔ span A)) :
    Position adv prover (X ⊔ span A) A σ ∧ adv.cl (X ⊔ span A) ≤ adv.cl Y :=
  have less := adv.cl_le_cl _ Y fits pos.fits (_root_.sup_le (hXY.trans (adv.le_cl Y pos.fits)) pos.answered)
  ⟨⟨pos.narrow, fits, adv.restriction _ Y σ fits pos.fits less pos.good, le_sup_right.trans (adv.le_cl _ fits),
    pos.falsified⟩, less⟩

end

/-- In a single step, the batch is the prover's question. -/
theorem playsStretch_zero : PlaysStretch adv prover c.h 0 := by
  intro X A ρ pieces p pos cost allowed few_pieces _
  obtain ⟨f, asks, moves⟩ := prover.step A pos.narrow pos.not_axiom
  let Y := X ⊔ Submodule.span 𝔽₂ {f}
  have fits : Fits 𝓛 L Y := (cost.sup le_rfl asks ((dim_span_singleton_le f).trans (Nat.cast_pos.1 c.r_pos))).fits
  obtain ⟨σ, agree, good, unguessed⟩ :=
    exists_unguessed_answers adv c pos.fits fits (adv.cl_mono pos.fits le_sup_left fits) pos.good allowed few_pieces
  have asked := pos.extend le_sup_left fits agree good
  obtain ⟨A', narrow, falsified, known, closer⟩ := moves σ asked.falsified
  have moved : Position adv prover Y A' σ :=
    ⟨narrow, fits, good, known.trans (_root_.sup_le asked.answered (le_sup_right.trans (adv.le_cl Y fits))), falsified⟩
  obtain ⟨released, less⟩ :=
    moved.release le_sup_left (cost.sup le_rfl (prover.span_mem A' narrow) (prover.dim_le A' narrow)).fits
  exact ⟨A', σ, released, agree, closer, (excessRate_zero unguessed).mono less⟩

/-- A longer stretch consists of a batch and two halves. -/
theorem playsStretch_succ (small : #prover.narrow ≤ 2 ^ c.w) {i j : ℕ} (scales : i + (j + 1) = c.h)
    (half : PlaysStretch adv prover (i + 1) j) : PlaysStretch adv prover i (j + 1) := by
  classical
  intro X A ρ pieces p pos cost allowed few_pieces nonneg
  have := c.K_nonneg
  have budget : (i + 1) * (c.K + 1) ≤ c.h * (c.K + 1) := by gcongr; norm_cast; omega
  -- Step 1: answer the popular forms in advance, with values that no target has guessed.
  obtain ⟨Y, hXY, costY, prepared⟩ := exists_popular_batch adv prover nonneg cost (by linarith)
  obtain ⟨ρ', agree₀, good, unguessed⟩ := exists_unguessed_answers adv c (pieces := cut pieces (adv.cl Y)) pos.fits
    costY.fits (adv.cl_mono pos.fits hXY costY.fits) pos.good (cut_mem allowed (adv.cl_mem Y costY.fits))
    (card_cut_le.trans (few_pieces.trans (by gcongr <;> omega)))
  have costC (C) (hC : C ∈ prover.narrow) := costY.sup (by linarith) (prover.span_mem C hC) (prover.dim_le C hC)
  -- Step 2: play the first half, watching every piece that one of its possible last lines can cut out.
  let pieces₁ := prover.narrow.biUnion fun C => cut pieces (adv.cl (Y ⊔ span C))
  have few_pieces₁ : #pieces₁ ≤ 2 ^ ((i + 1 + 1) * c.w) :=
    (card_biUnion_le_card_mul _ _ _ fun _ _ => card_cut_le.trans few_pieces).trans
      ((Nat.mul_le_mul_right _ small).trans_eq (by ring))
  obtain ⟨A₁, σ₁, pos₁, agree₁, closer₁, first⟩ := half pieces₁ p (pos.extend hXY costY.fits agree₀ good)
    (costY.mono (by push_cast; linarith))
    (fun q hq => let ⟨C, hC, hq⟩ := mem_biUnion.1 hq; cut_mem allowed (adv.cl_mem _ (costC C hC).fits) q hq)
    few_pieces₁ nonneg
  -- Step 3: play the second half with the new weights, and then release the batch.
  obtain ⟨A', σ, pos₂, agree₂, closer₂, second⟩ :=
    half pieces (reweighted c p pieces₁ σ₁ (adv.cl Y) (adv.cl (Y ⊔ span A₁))) pos₁
      ((costC A₁ pos₁.narrow).mono (by push_cast; linarith)) allowed
      (few_pieces.trans (by gcongr <;> omega)) (reweighted_nonneg nonneg)
  have released := (pos₂.release (le_sup_of_le_left (le_sup_of_le_left hXY))
    (cost.sup (by linarith) (prover.span_mem A' pos₂.narrow) (prover.dim_le A' pos₂.narrow)).fits).1
  -- Steps 4 to 6: add up the excess.
  have hUW := adv.cl_mono pos.fits hXY costY.fits
  have hW₁ : adv.cl Y ≤ adv.cl (Y ⊔ span A₁) := adv.cl_mono costY.fits le_sup_left pos₁.fits
  have batch_kept : Agree (adv.cl Y) ρ' σ := agree₁.trans (agree₂.mono hW₁)
  have batch (P B) : gain pieces σ B P (adv.cl X) ≤ c.δ + gain pieces σ B P (adv.cl Y) :=
    (gain_split subset_rfl batch_kept).trans (Nat.add_le_add_right ((gain_mono inf_le_right).trans (unguessed B)) _)
  have rate := excessRate_succ nonneg (by omega) hUW hW₁ batch (prepared A' pos₂.narrow).1 (prepared A₁ pos₁.narrow).2
    (fun _ piece => mem_biUnion.2 ⟨A₁, pos₁.narrow, piece⟩) agree₂ first
    (second.mono (adv.cl_mono (costC A' pos₂.narrow).fits (sup_le_sup_right le_sup_left _) pos₂.fits))
  exact ⟨A', σ, released, agree₀.trans (batch_kept.mono hUW), by omega,
    rate.mono (adv.cl_mono released.fits (sup_le_sup_right hXY _) (costC A' pos₂.narrow).fits)⟩

/-- **Lemma 8.7.** Against a prover with at most `2 ^ w` lines, the adversary can play the stretches of every length up
to `2 ^ h`. -/
theorem playsStretch (small : #prover.narrow ≤ 2 ^ c.w) {i j : ℕ} (scales : i + j = c.h) :
    PlaysStretch adv prover i j := by
  induction j generalizing i with
  | zero => exact (show i = c.h from scales) ▸ playsStretch_zero adv prover
  | succ j ih => exact playsStretch_succ adv prover small scales (ih (by omega))

end DenseCNF.Criterion
