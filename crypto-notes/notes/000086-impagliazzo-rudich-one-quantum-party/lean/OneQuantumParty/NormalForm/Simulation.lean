import OneQuantumParty.NormalForm.Measurements
import OneQuantumParty.NormalForm.Queries

/-!
# A classical Bob in place of a quantum one with classical queries

The classical Bob keeps a description of the machine's state. He draws the outcomes of its measurements, among them the
point of each query, and then asks the oracle for the value at that point. Once the computation has stopped, he ignores
the answers.
-/

noncomputable section
namespace OneQuantumParty.NormalForm
open Matrix Shared.Quantum
variable {X Y W W' R α M K : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
  [Fintype α]

variable (X Y W R) in
/-- The classical memory: either the point to ask or the result of the computation, and the state of the machine. -/
abbrev Notes := (X ⊕ R) × State (Memory X Y W)

/-- One step of a computation, followed by the measurement of the point if there is to be a query. -/
def pointOrResult (Φ : Option α → Op (Memory X Y W) → Op (Memory X Y W)) : X ⊕ α → Op (Memory X Y W) → Op (Memory X Y W)
  | .inl x, σ => atPoint x (Φ none σ)
  | .inr a, σ => Φ (some a) σ

theorem isInstrument_pointOrResult {Φ : Option α → Op (Memory X Y W) → Op (Memory X Y W)} (valid : IsInstrument Φ) :
    IsInstrument (pointOrResult Φ) := by
  refine isInstrument_iff.2 ⟨?_, fun σ => ?_⟩
  · rintro (x | a)
    exacts [(isInstrument_atPoint.hasKraus x).comp (valid.hasKraus none), valid.hasKraus (some a)]
  · simp only [Fintype.sum_sum_type, pointOrResult, isInstrument_atPoint.sum_trace]
    rw [← valid.sum_trace σ, Fintype.sum_option]

/-- Imitate a measurement and make a note of its outcome, unless the computation has stopped. -/
def imitate {Φ : α → Op (Memory X Y W) → Op (Memory X Y W)} (valid : IsInstrument Φ) (note : α → X ⊕ R) :
    Notes X Y W R → Law (Notes X Y W R)
  | (.inl _, σ) => (measure valid σ).map fun z => (note z.1, z.2)
  | (.inr r, σ) => .pure (.inr r, σ)

variable [AddCommGroup Y]

/-- Give the oracle's answer to the machine, unless the computation has stopped. -/
def deliver : Notes X Y W R → Y → Notes X Y W R
  | (.inl x, σ), y => (.inl x, ⟨_, (isChannel_quantumQuery fun _ => y).isDensity σ.2⟩)
  | (.inr r, σ), _ => (.inr r, σ)

variable [Nonempty X] [Fintype W'] [DecidableEq W'] [Fintype M] [Fintype K] (tag : α → R)

/-- The imitation of a computation that may have stopped already, followed by the steps `next`. -/
def resume : Computation (Memory X Y W) α → Steps X Y (Memory X Y W') (Notes X Y W R) M K →
    Steps X Y (Memory X Y W') (Notes X Y W R) M K
  | .step _ valid rest, next => .bobComputes (imitate (isInstrument_pointOrResult valid) (Sum.map id tag)) <|
    .bobQueries (fun b => b.1.elim id fun _ => Classical.arbitrary X) deliver <| resume rest next
  | .last _ valid, next => .bobComputes (imitate valid fun a => .inr (tag a)) next

variable (c : Computation (Memory X Y W) α) (next : Steps X Y (Memory X Y W') (Notes X Y W R) M K)

/-- The imitation of a computation from its beginning, followed by the steps `next`. -/
def simulate : Steps X Y (Memory X Y W') (Notes X Y W R) M K :=
  .bobComputes (fun b => .pure (.inl (Classical.arbitrary X), b.2)) <| resume tag c next

variable {next} {H : X → Y} {ρ : Op (Memory X Y W')} {E : Event M K}

theorem atMost_simulate {n : ℕ} (few : next.AtMost n) : (simulate tag c next).AtMost (n + c.queries) := by
  induction c with
  | last => exact few
  | step _ _ _ ih => exact ⟨Nat.succ_pos _, ih⟩

theorem prob_resume_stopped (r : R) (σ : State (Memory X Y W)) :
    (resume tag c next).prob H ρ (.inr r, σ) E = next.prob H ρ (.inr r, σ) E := by
  induction c with
  | last => rfl
  | step _ _ _ ih => exact ih

/-- Later steps that are linear in the machine's state cannot tell the imitation from the computation. -/
theorem prob_simulate {F : α → Op (Memory X Y W) → ℝ} (linear : ∀ a, IsLinearMap ℝ (F a))
    (after : ∀ a σ, next.prob H ρ (.inr (tag a), σ) E = F a σ) (b : Notes X Y W R) :
    (simulate tag c next).prob H ρ b E = ∑ a, F a (c.run (classicalQuery H) a b.2) := by
  suffices h : ∀ x σ, (resume tag c next).prob H ρ (.inl x, σ) E = ∑ a, F a (c.run (classicalQuery H) a σ) from h _ _
  induction c with
  | last Φ valid => exact fun _ σ => ex_measure valid σ linear after
  | step Φ valid rest ih =>
    intro _ σ
    have later : IsLinearMap ℝ fun τ => ∑ a, F a (rest.run (classicalQuery H) a τ) :=
      .sum fun a => (linear a).comp_kraus ((isInstrument_run (isChannel_classicalQuery H) rest).hasKraus a)
    let afterPoint x τ := ∑ a, F a (rest.run (classicalQuery H) a (quantumQuery (fun _ => H x) τ))
    refine (ex_measure (isInstrument_pointOrResult valid) σ (F := Sum.elim afterPoint F) ?_ ?_).trans ?_
    · rintro (x | a)
      exacts [later.comp_kraus (isChannel_quantumQuery _).hasKraus, linear a]
    · rintro (x | a) τ
      exacts [ih x _, (prob_resume_stopped tag rest (tag a) τ).trans (after a τ)]
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, pointOrResult, afterPoint, Computation.run,
        (linear _).map_add]
      rw [Finset.sum_add_distrib, add_comm, classicalQuery_eq_sum]
      exact congrArg _ (map_sum later.mk' _ _).symm

end OneQuantumParty.NormalForm
