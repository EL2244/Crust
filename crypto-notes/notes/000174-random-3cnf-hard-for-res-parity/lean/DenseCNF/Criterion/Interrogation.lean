import DenseCNF.Lines
/-!
# A refutation is an interrogation (Section 2 and Lemma 7.2)

Read backward, a refutation tells a prover what to ask. At each line the prover asks for one form, and moves to a
premise that the answers falsify. We stop it at the *targets*, the lines of rank `r`, so that it sees only *narrow*
lines, those of rank at most `r`.
-/
noncomputable section
namespace DenseCNF.Criterion
open ProofSystems Finset
variable {V : Type} [DecidableEq V] {A B C : LinearClause V}

/-- **Lemma 7.2.** Every inference amounts to asking for one form: where the conclusion is false, the value of this form
tells which premise is false. The form is zero or occurs in a premise, so for ordinary clauses it is zero or a
variable. -/
theorem exists_question (implied : ∀ x, TrueAt x A → TrueAt x B → TrueAt x C) :
    ∃ f : Form V, (f = 0 ∨ ∃ e ∈ A, f = form e.1) ∧
      ∀ answer, ∃ premise ∈ [A, B], ∀ x, ¬TrueAt x C → x f = answer → ¬TrueAt x premise := by
  by_cases hA : ∀ x, ¬TrueAt x C → ¬TrueAt x A
  · exact ⟨0, .inl rfl, fun _ => ⟨A, by simp, fun x hx _ => hA x hx⟩⟩
  by_cases hB : ∀ x, ¬TrueAt x C → ¬TrueAt x B
  · exact ⟨0, .inl rfl, fun _ => ⟨B, by simp, fun x hx _ => hB x hx⟩⟩
  -- Now `C` is false at a point `a` where only `A` is true, and at a point `b` where only `B` is.
  -- We ask for the form of an equation of `A` that holds at `a`.
  push Not at hA hB
  obtain ⟨a, haC, haA⟩ := hA
  obtain ⟨b, hbC, hbB⟩ := hB
  obtain ⟨e, he, hae⟩ := trueAt_iff.1 haA
  have B_false (x) (hx : ¬TrueAt x C) (hxe : x (form e.1) = bit e.2) : ¬TrueAt x B :=
    fun hxB => hx (implied x (trueAt_iff.2 ⟨e, he, hxe⟩) hxB)
  refine ⟨form e.1, .inr ⟨e, he, rfl⟩, fun answer => ?_⟩
  by_cases holds : answer = bit e.2
  · exact ⟨B, by simp, holds ▸ B_false⟩
  refine ⟨A, by simp, fun x hxC hxe hxA => ?_⟩
  -- If `A` were true at `x`, then `B` would be false at `a`, `x` and `x + b - a`, and so at `b`.
  have shifted : ¬TrueAt (x + b - a) B := by
    refine B_false _ ((not_trueAt_iff_agree hxC).2 fun f hf => ?_) ?_
    · simp [(not_trueAt_iff_agree haC).1 hbC hf]
    · exact (by decide : ∀ x b a v : 𝔽₂, x ≠ v → b ≠ v → a = v → x + b - a = v) _ _ _ _ (hxe ▸ holds)
        (fun h => B_false b hbC h hbB) hae
  have haB := B_false a haC hae
  refine (not_trueAt_iff_agree haB).2 (fun f hf => ?_) hbB
  have := (not_trueAt_iff_agree fun hxB => hxC (implied x hxA hxB)).1 shifted hf
  rw [LinearMap.sub_apply, LinearMap.add_apply] at this
  linear_combination this

/-- Answers to `X` can falsify only a line whose forms are all in `X`. -/
theorem span_le_of_falsified {X : Space (Form V)} {x : Point (Form V)} (h : ∀ y, Agree X x y → ¬TrueAt y C) :
    span C ≤ X := fun f hf => by
  by_contra outside
  obtain ⟨d, hdf, hdX⟩ := Submodule.exists_dual_eq_one_of_notMem outside
  simpa [hdf] using (not_trueAt_iff_agree (h x fun _ _ => rfl)).1 (h (x + d) fun g hg => by simp [hdX g hg]) hf

/-- A prover who starts at the empty clause, and within `remaining []` steps reaches an axiom or a line of rank `r`. Its
lines and questions span spaces of `𝓛`. -/
structure Interrogation (𝓛 : Sublattice (Space (Form V))) (Φ : List (LinearClause V)) (r : ℕ) where
  narrow : Finset (LinearClause V)
  span_mem : ∀ A ∈ narrow, span A ∈ 𝓛
  dim_le : ∀ A ∈ narrow, dim (span A) ≤ r
  start : [] ∈ narrow
  /-- A bound on the number of steps still to come. -/
  remaining : LinearClause V → ℕ
  step : ∀ A ∈ narrow, A ∉ Φ → ∃ f : Form V, Submodule.span 𝔽₂ {f} ∈ 𝓛 ∧ ∀ x, ¬TrueAt x A →
    ∃ A' ∈ narrow, ¬TrueAt x A' ∧ span A' ≤ span A ⊔ Submodule.span 𝔽₂ {f} ∧ remaining A' ≤ remaining A - 1
  arrives : ∀ A ∈ narrow, A ∉ Φ → remaining A = 0 → dim (span A) = r

variable {𝓛 : Sublattice (Space (Form V))} {Φ lines : List (LinearClause V)}

def Interrogation.targets {r : ℕ} (prover : Interrogation 𝓛 Φ r) : Finset (LinearClause V) :=
  {B ∈ prover.narrow | dim (span B) = r}

/-- The family `𝓛` has the zero space and the span of each form in the lines. -/
structure Within (𝓛 : Sublattice (Space (Form V))) (lines : List (LinearClause V)) : Prop where
  bot : ⊥ ∈ 𝓛
  forms : ∀ C ∈ lines, ∀ e ∈ C, Submodule.span 𝔽₂ {form e.1} ∈ 𝓛

theorem Within.span_mem (h : Within 𝓛 lines) (hC : C ∈ lines) : span C ∈ 𝓛 := by
  have sum : span C = C.toFinset.sup fun e => Submodule.span 𝔽₂ {form e.1} := eq_of_forall_ge_iff fun _ => by
    simp [span_le_iff]
  exact sum ▸ sup_induction h.bot (fun _ hX _ hY => 𝓛.sup_mem hX hY) fun e he => h.forms C hC e (List.mem_toFinset.1 he)

open ParityResolution in
/-- A refutation gives an interrogation with no more lines than its size, and no more steps than its depth. -/
theorem exists_interrogation [Finite V] {depth : ℕ} (refutes : Refutation Φ lines) (within : Within 𝓛 lines)
    (shallow : HeightAtMost (Infers Φ) lines depth) (r : ℕ) :
    ∃ prover : Interrogation 𝓛 Φ r, #prover.narrow ≤ lines.length ∧ prover.remaining [] ≤ depth := by
  obtain ⟨level, hlevel⟩ := shallow
  let narrow := {A ∈ lines.toFinset | dim (span A) ≤ r}
  have mem_narrow {A} : A ∈ narrow ↔ A ∈ lines ∧ dim (span A) ≤ r := by simp [narrow]
  let remaining (A : LinearClause V) := if dim (span A) = r then 0 else level A
  have remaining_le (A) : remaining A ≤ level A := by simp only [remaining]; split <;> omega
  have zero : Submodule.span 𝔽₂ {(0 : Form V)} ∈ 𝓛 := by simpa using within.bot
  refine ⟨⟨narrow, fun A hA => within.span_mem (mem_narrow.1 hA).1, fun A hA => (mem_narrow.1 hA).2,
      mem_narrow.2 ⟨refutes.2, by simp⟩, remaining, ?_, ?_⟩,
    (card_filter_le _ _).trans lines.toFinset_card_le, (remaining_le _).trans (hlevel _ refutes.2).1⟩
  · intro A hA not_axiom
    by_cases target : dim (span A) = r
    · exact ⟨0, zero, fun x hx => ⟨A, hA, hx, le_sup_left, by simp [remaining, target]⟩⟩
    obtain ⟨-, _, ⟨is_axiom⟩ | ⟨implied⟩, premises⟩ := hlevel A (mem_narrow.1 hA).1
    · exact absurd is_axiom not_axiom
    obtain ⟨f, origin, question⟩ := exists_question fun x => implied (values x)
    refine ⟨f, ?_, fun x hx => ?_⟩
    · obtain rfl | ⟨e, he, rfl⟩ := origin
      exacts [zero, within.forms _ (premises _ (.head _)).1 e he]
    obtain ⟨A', hA', falsified⟩ := question (x f)
    obtain ⟨is_line, lower⟩ := premises A' hA'
    have known : span A' ≤ span A ⊔ Submodule.span 𝔽₂ {f} := span_le_of_falsified (x := x) fun y hy =>
      falsified y ((not_trueAt_iff_agree hx).2 fun _ h => hy (Submodule.mem_sup_left h))
        (hy (Submodule.mem_sup_right (Submodule.mem_span_singleton_self f))).symm
    refine ⟨A', mem_narrow.2 ⟨is_line, ?_⟩, falsified x hx rfl, known, (remaining_le A').trans ?_⟩
    · have := (dim_mono known).trans (dim_sup_le _ _)
      have := dim_span_singleton_le f
      have := (mem_narrow.1 hA).2
      omega
    · simp only [remaining, ite_eq_right target]; omega
  · intro A hA not_axiom finished
    by_contra not_target
    obtain ⟨-, _, ⟨is_axiom⟩ | ⟨-⟩, premises⟩ := hlevel A (mem_narrow.1 hA).1
    · exact not_axiom is_axiom
    · exact Nat.ne_zero_of_lt (premises _ (.head _)).2 ((ite_eq_right not_target).symm.trans finished)

end DenseCNF.Criterion
