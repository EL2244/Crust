import RigidMatrices.AlmostLinear.Descriptions
import RigidMatrices.Prover.Rules
import RigidMatrices.Universal.Size

/-!
# Statements that the prover can prove cheaply

A statement is *verifiable* if a verifier with polylog(N) multiplication gates accepts it only when it is true, and the
prover, given a true instance, makes it accept or aborts. The second theorem is proved by showing that more and more
statements are verifiable. The paper's single-valued nondeterministic circuits are the functions whose graphs are.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

variable (p : ℕ) [Fact p.Prime]

/-- The matrices at which the prover aborts. They may have any order between `s` and `N`. -/
def Hard (ν n : ℕ) (M : Square n (ZMod p)) : Prop :=
  2 ^ logSparsity ν < n ∧ n ≤ 2 ^ ν ∧ ¬Decomposable (n / 2 ^ logRatio ν) (2 ^ logSparsity ν) M

variable {Γ Δ : Type} [Context Γ] [Context Δ] {P Q : Γ → Prop} {D : Γ → Type} [∀ γ, Data (D γ)]

/-- The oracle can decide `P`, and the prover can prove it to a verifier of size `2 ^ e · N² · polylog(N)`. Only the
very last step has an `e` other than zero. -/
structure Verifiable (P : Γ → Prop) (e : Γ → ℕ := fun _ => 0) : Prop where
  inNP : InNP P
  verifier : ∃ Accepts, HasSize 0 e Accepts ∧ (∀ γ, Accepts γ → P γ) ∧ OrAborts (Hard p) fun γ => P γ → Accepts γ

namespace Verifiable

variable {p} {e : Γ → ℕ}

theorem congr (h : Verifiable p P e) (same : ∀ γ, Q γ ↔ P γ) : Verifiable p Q e :=
  (funext fun γ => propext (same γ) : Q = P) ▸ h

theorem larger : Verifiable p P → Verifiable p P e
  | ⟨inNP, V, small, rest⟩ => ⟨inNP, V, small.mono fun _ => Nat.zero_le _, rest⟩

/-- What the verifier can check without help is verifiable. -/
theorem of_hasSize (h : HasSize 0 (fun _ => 0) P) : Verifiable p P :=
  ⟨h.inNP .const, P, h, fun _ => id, .of_forall fun _ => id⟩

theorem of_checkable (h : Checkable (fun γ => 2 * logOrder γ) P) : Verifiable p P :=
  of_hasSize (.of_checkable (by simpa using h))

/-- The prover may prove a stronger statement, if it can make that true. -/
theorem of_stronger (Q : Γ → Prop) (h : Verifiable p Q e) (follows : ∀ γ, Q γ → P γ)
    (prover : OrAborts (Hard p) fun γ => P γ → Q γ) (inNP : InNP P := by checkable) : Verifiable p P e :=
  let ⟨V, small, sound, complete⟩ := h.verifier
  ⟨inNP, V, small, fun γ => follows γ ∘ sound γ, prover.combine complete fun _ first second => second ∘ first⟩

theorem and : Verifiable p P e → Verifiable p Q e → Verifiable p (fun γ => P γ ∧ Q γ) e
  | ⟨inNP, _, small, sound, complete⟩, ⟨inNP', _, small', sound', complete'⟩ =>
    ⟨inNP.and inNP', _, small.and small', fun γ => And.imp (sound γ) (sound' γ),
      complete.combine complete' fun _ => And.imp⟩

/-- The proof may rely on a condition that the verifier checks first. -/
theorem andThen {Q : ∀ γ, P γ → Prop} (h : Verifiable p fun x : Subtype P => Q x.1 x.2)
    (hP : Checkable (fun γ => 2 * logOrder γ) P := by checkable) : Verifiable p fun γ => ∃ holds, Q γ holds := by
  obtain ⟨inNP, V, small, sound, complete⟩ := h
  have first := (of_checkable (p := p) hP).inNP
  refine ⟨first.andThen inNP, fun γ => ∃ holds, V ⟨γ, holds⟩, .andThen hP small,
    fun γ => .imp fun holds => sound ⟨γ, holds⟩, ?_⟩
  exact (OrAborts.assume (Q := fun γ holds => Q γ holds → V ⟨γ, holds⟩) first complete).mono
    fun _ proves ⟨holds, rest⟩ => ⟨holds, proves holds rest⟩

/-- The verifier can be run on a computed input. -/
theorem comp {Q : Δ → Prop} (h : Verifiable p P) (g : Δ → Γ) (hg : Accessible g := by checkable)
    (same : ∀ δ, Q δ ↔ P (g δ) := by exact fun _ => .rfl)
    (order : ∀ δ, logOrder (g δ) = logOrder δ := by exact fun _ => rfl) : Verifiable p Q :=
  let ⟨inNP, _, small, sound, complete⟩ := h
  congr ⟨inNP.comp g hg.of_polylog order, _, small.comp g hg order, fun _ => sound _,
    complete.comp g hg.of_polylog order⟩ same

/-- The oracle finds a witness, and the prover proves that it is one. -/
theorem guess {P : ∀ γ, D γ → Prop} (h : Verifiable p (fun x : Σ γ, D γ => P x.1 x.2) fun x => e x.1)
    (hD : Guessable .polylog D := by checkable) : Verifiable p (fun γ => ∃ d, P γ d) e :=
  let ⟨inNP, V, small, sound, complete⟩ := h
  ⟨.exists hD.of_polylog inNP, fun γ => ∃ d, V ⟨γ, d⟩, .guess hD small, fun γ => .imp fun d => sound ⟨γ, d⟩,
    .search hD.of_polylog inNP (complete.mono fun x proves holds => ⟨x.2, proves holds⟩)⟩

/-- The prover supplies an intermediate result and proves it `Correct`. What is then left to prove is `Rest`. -/
theorem by_way_of (Correct Rest : ∀ γ, D γ → Prop) (first : Verifiable p fun x : Σ γ, D γ => Correct x.1 x.2)
    (second : Verifiable p fun x : Σ γ, D γ => Rest x.1 x.2) (possible : ∀ γ, ∃ d, Correct γ d)
    (same : ∀ γ d, Correct γ d → (P γ ↔ Rest γ d)) (hD : Guessable .polylog D := by checkable) : Verifiable p P :=
  (guess (P := fun γ d => Correct γ d ∧ Rest γ d) (e := fun _ => 0) (first.and second) hD).congr fun γ =>
    ⟨fun holds => (possible γ).imp fun d correct => ⟨correct, (same γ d correct).1 holds⟩,
      fun ⟨d, correct, rest⟩ => (same γ d correct).2 rest⟩

/-- About `2 ^ e` statements are proved one after the other. -/
theorem many {n : Γ → ℕ} {P : ∀ γ, Fin (n γ) → Prop} (h : Verifiable p fun x : Σ γ, Fin (n γ) => P x.1 x.2)
    (hn : Accessible n := by checkable) (size : HasExponent e n := by checkable)
    (polynomial : PolySize n := by checkable) : Verifiable p (fun γ => ∀ i, P γ i) e := by
  obtain ⟨inNP, V, small, sound, complete⟩ := h
  refine ⟨.forall_few (.fin hn.of_polylog) polynomial inNP, fun γ => ∀ i, V ⟨γ, i⟩,
    .all (e := fun _ => 0) hn size small, fun γ accepts i => sound ⟨γ, i⟩ (accepts i), ?_⟩
  exact (OrAborts.loop (Q := fun γ i => P γ i → V ⟨γ, i⟩) hn.of_polylog polynomial complete).mono
    fun _ proves holds i => proves i (holds i)

/-- Polylogarithmically many statements cost no more than one. -/
theorem all {P : ∀ γ, D γ → Prop} (h : Verifiable p fun x : Σ γ, D γ => P x.1 x.2)
    (range : ∃ n, Enumerated .polylog n D ∧ Polylog n := by apply Exists.intro; constructor; checkable; checkable) :
    Verifiable p fun γ => ∀ i, P γ i := by
  obtain ⟨n, ⟨hn, nth, onto, hnth⟩, few⟩ := range
  have each : Verifiable p fun x : Σ γ, Fin (n γ) => P x.1 (nth x.1 x.2) := h.comp fun x => ⟨x.1, nth x.1 x.2⟩
  exact congr (P := fun γ => ∀ i, P γ (nth γ i)) (many each) fun γ => (onto γ).2.forall

end Verifiable

end RigidMatrices.AlmostLinear
