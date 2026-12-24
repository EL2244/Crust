import TwoSource.CorrelationBreaker.Construction
import TwoSource.CorrelationBreaker.Extraction

/-!
# The look-ahead extractor (Appendix A.3)

The late string of one evaluation looks uniform even given the early strings of all the evaluations.

The paper replaces a state that is `δ`-close to uniform by a uniform one. Here the state is used as it is, which triples
`δ` in each round. A smaller error of the seeded extractors makes up for that.
-/

noncomputable section

namespace TwoSource.FlipFlop

variable {Ω ι β τ : Type} {n D w d r N e : ℕ} {B : FlipFlop n D w d r} {μ : Law Ω} {X : Ω → ι → BitString n}
  {Y : Ω → β} {T : Ω → τ} {Q : Ω → ι → BitString w} {i : ι} {δ : ℝ}

theorem Valid.seed_le_state (valid : B.Valid N e) : d ≤ w := by have := valid.state_long; omega

/-- **Lemma A.3**, for the early string. -/
theorem Valid.early_uniform (valid : B.Valid N e) (h : Transcript μ X Y T)
    (source : Unguessable μ (X · i) T (2 * d + 1) (2⁻¹ ^ e)) (known : Knows Y T Q)
    (state : μ.UniformGiven (Q · i) T δ) :
    μ.UniformGiven (fun ω => B.early (X ω i) (Q ω i)) (fun ω => (T ω, Y ω)) (δ + 3 * 2⁻¹ ^ e) := by
  have early := (h.component i).extract valid.extX (by positivity) source (known.comp fun q => prefixOf d (q i))
    (state.map (fun _ => prefixOf d) fun _ => law_prefixOf valid.seed_le_state)
  exact early.mono (by linarith)

/-- **Lemma A.3**, for the late string. -/
theorem Valid.late_uniform [Fintype ι] (valid : B.Valid N e) (hN : Fintype.card ι ≤ N) (h : Transcript μ X Y T)
    (source : Unguessable μ (X · i) T (2 * d + 1 + N * d) (2⁻¹ ^ e)) (known : Knows Y T Q)
    (state : μ.UniformGiven (Q · i) T δ) :
    μ.UniformGiven (fun ω => B.late (X ω i) (Q ω i)) (fun ω => ((T ω, Y ω), fun j => B.early (X ω j) (Q ω j)))
      (3 * δ + 9 * 2⁻¹ ^ e) := by
  -- The right party announces the prefixes of all states, after which the left party knows all early strings.
  let P (ω : Ω) (j : ι) := prefixOf d (Q ω j)
  let E (ω : Ω) (j : ι) := B.early (X ω j) (Q ω j)
  have knowsP : Knows Y T P := known.comp fun q j => prefixOf d (q j)
  have knowsE : Knows X (fun ω => (T ω, P ω)) E :=
    .compute fun (t : τ × (ι → _)) (x : ι → _) j => B.extX (x j) (t.2 j)
  have h₁ := h.sendRight knowsP
  have early := knowsP.uniformGiven (valid.early_uniform h (source.mono (by omega)) known state)
  -- The state has entropy beyond its prefix, from which the early string extracts a second seed.
  have second := (h₁.symm.left (known.later.comp (· i))).extract valid.extQ (by positivity)
    ((Unguessable.of_uniformGiven state valid.state_long).reveal P hN) (knowsE.comp (· i)) early
  -- That seed looks uniform to the left party, who can therefore announce all early strings before using it.
  have knowsSecond : Knows Y (fun ω => ((T ω, P ω), E ω)) fun ω => B.extQ (Q ω i) (E ω i) := fun _ _ eq =>
    congrArg₂ B.extQ (congrFun (known.later.later eq) i) (congrArg (·.1.2 i) eq)
  have late := ((h₁.sendLeft knowsE).component i).extract valid.extX (by positivity)
    ((((h.component i).right knowsP).unguessable source).reveal E hN) knowsSecond
    (knowsE.uniformGiven second)
  have := late.comp fun ((t, early), y) => ((t.1, y), early)
  exact this.mono (by linarith)

/-- Evaluations whose states are apart stay apart. If `i` takes the late string, it also gets apart from all those that
take the early one. -/
theorem Valid.lookAhead_apart [Fintype ι] (valid : B.Valid N e) (hN : Fintype.card ι ≤ N) (h : Transcript μ X Y T)
    (source : Unguessable μ (X · i) T (2 * d + 1 + N * d + N * d) (2⁻¹ ^ e)) (known : Knows Y T Q)
    {J J' : Finset ι} (apart : Apart μ Q i J T δ) (b : ι → Bool)
    (hJ : ∀ j ∈ J', j ∈ J ∨ b i = true ∧ b j = false) :
    Apart μ (fun ω j => B.lookAhead (X ω j) (Q ω j) (b j)) i J' (fun ω => (T ω, Y ω)) (3 * δ + 9 * 2⁻¹ ^ e) := by
  obtain ⟨h', source', state⟩ :=
    h.reveal_others (fun j x q => B.lookAhead x q (b j)) (J.card_le_univ.trans hN) source known apart
  cases hb : b i
  · have early := valid.early_uniform h' (source'.mono (by omega)) known.later.later state
    have pos : (0 : ℝ) < 2⁻¹ ^ e := by positivity
    refine ((early.of_determined fun ω _ ω' _ eq => ?_).congr
      fun ω _ => by simp only [lookAhead, hb, Bool.cond_false]).mono (by linarith [state.nonneg])
    simp only [Prod.mk.injEq] at eq ⊢
    obtain ⟨⟨⟨hT, -⟩, old⟩, hY⟩ := eq
    exact ⟨⟨hT, hY⟩, funext fun j => congrFun old ⟨j, by simpa [hb] using hJ j j.2⟩⟩
  · have late := valid.late_uniform hN h' source' known.later.later state
    refine (late.of_determined fun ω _ ω' _ eq => ?_).congr fun ω _ => by simp only [lookAhead, hb, Bool.cond_true]
    simp only [Prod.mk.injEq] at eq ⊢
    obtain ⟨⟨⟨⟨hT, -⟩, old⟩, hY⟩, early⟩ := eq
    refine ⟨⟨hT, hY⟩, funext fun j => ?_⟩
    obtain hj | ⟨-, hj⟩ := hJ j j.2
    · exact congrFun old ⟨j, hj⟩
    · simpa only [lookAhead, hj, Bool.cond_false] using congrFun early j

end TwoSource.FlipFlop
