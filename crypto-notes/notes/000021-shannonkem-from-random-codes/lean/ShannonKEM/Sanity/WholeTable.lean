import ShannonKEM.Definitions.Programs
/-!
# A program can compute any function of its input and an oracle

It asks every query, and runs a circuit on the input and the table of the answers.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Sum Function
variable {I : Interface} {W W' In Out : Type}

/-- Gates may run on some of the wires of a larger program. -/
theorem embed_gates {ρ : W → W'} (inj : Injective ρ) (steps : List (Step noQueries W))
    (gates : ∀ s ∈ steps, ∃ op a b result, s = .gate op a b result) :
    ∃ steps' : List (Step I W'), ∀ O (s' : State W') (s : State W), s'.wires ∘ ρ = s.wires →
      (steps'.foldl (Step.run O) s').wires ∘ ρ = (steps.foldl (Step.run fun _ => id) s).wires := by
  induction steps with
  | nil => exact ⟨[], fun _ _ _ => id⟩
  | cons step steps ih =>
    obtain ⟨⟨op, a, b, result, rfl⟩, rest⟩ := List.forall_mem_cons.1 gates
    obtain ⟨steps', run⟩ := ih rest
    refine ⟨.gate op (ρ a) (ρ b) (ρ result) :: steps',
      fun O s' s same => run O _ _ (funext fun w => ?_)⟩
    by_cases h : result = w <;> simp [Step.run, State.write, extend, inj.eq_iff, h, ← same]

/-- The answers to a list of queries go to the wires `inr`. The other wires, among them two
constants, keep their values. -/
theorem ask_all (k : I.Kind) (constant : Bit → W) (ρ : W ⊕ Bits (I.Query k) × I.Answer k ↪ W')
    (queries : List (Bits (I.Query k))) :
    ∃ steps : List (Step I W'), ∀ O (s : State W'), (∀ b, s.wires (ρ (inl (constant b))) = b) →
      (∀ w, (steps.foldl (Step.run O) s).wires (ρ (inl w)) = s.wires (ρ (inl w))) ∧
      ∀ q ∈ queries, ∀ a, (steps.foldl (Step.run O) s).wires (ρ (inr (q, a))) = O k q a := by
  induction queries with
  | nil => exact ⟨[], fun _ _ _ => ⟨fun _ => rfl, nofun⟩⟩
  | cons q queries ih =>
    obtain ⟨steps, run⟩ := ih
    let answer : I.Answer k ↪ W' :=
      ⟨fun a => ρ (inr (q, a)), fun _ _ h => by cases ρ.injective h; rfl⟩
    refine ⟨steps ++ [.ask k (fun i => ρ (inl (constant (q i)))) answer], fun O s constants => ?_⟩
    obtain ⟨kept, answered⟩ := run O s constants
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Step.run, State.write]
    refine ⟨fun w => ?_, fun q' hq a => ?_⟩
    · rw [extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases ρ.injective h), kept]
    by_cases same : q' = q
    · subst same
      refine (answer.injective.extend_apply _ _ a).trans (congrArg (O k · a) (funext fun i => ?_))
      exact (kept _).trans (constants _)
    · rw [extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases ρ.injective h; exact same rfl),
        answered q' ((List.mem_cons.1 hq).resolve_left same)]

theorem program_of_table (k : I.Kind) [Finite (I.Query k)]
    (C : Circuit (In ⊕ Bits (I.Query k) × I.Answer k) Out) :
    ∃ E : ClassicalProgram I In Out, ∀ O x, E.run O x = C.eval (x ⧺ fun p => O k p.1 p.2) := by
  have := Fintype.ofFinite (Bits (I.Query k))
  let Wire := (Bit ⊕ C.Wire) ⊕ Bits (I.Query k) × I.Answer k
  let one : In ⊕ Wire := inr (inl (inl 1))
  obtain ⟨asks, asked⟩ := ask_all (W := In ⊕ Bit ⊕ C.Wire) (W' := In ⊕ Wire) k
    (fun b => inr (inl b)) (Equiv.sumAssoc ..).toEmbedding Finset.univ.toList
  let ρ : (In ⊕ Bits (I.Query k) × I.Answer k) ⊕ C.Wire → In ⊕ Wire :=
    (inl ⧺ fun p => inr (inr p)) ⧺ fun w => inr (inl (inr w))
  obtain ⟨gates, computed⟩ := embed_gates (I := I) (ρ := ρ)
    (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) C.steps C.gates_only
  refine ⟨⟨Wire, .gate (fun _ _ => 1) one one one :: (asks ++ gates), ρ ∘ C.output⟩, fun O x => ?_⟩
  let s := Step.run O (.start x) (.gate (fun _ _ => 1) one one one)
  have unchanged (w) (h : one ≠ w) : s.wires w = (x ⧺ (0 : Bits Wire)) w := by
    simp [s, Step.run, State.write, State.start, extend, h]
  obtain ⟨kept, answered⟩ := asked O s <| Fin.forall_fin_two.2 ⟨unchanged (inr (inl (inl 0)))
    (by simp [one, Wire]), show s.wires one = 1 by simp [s, Step.run, State.write, extend]⟩
  simp only [ClassicalProgram.run, List.foldl_cons, List.foldl_append]
  refine congrArg (· ∘ C.output) (computed O (asks.foldl (Step.run O) s) (.start _) (funext ?_))
  rintro ((i | ⟨q, a⟩) | w)
  · exact (kept (inl i)).trans (unchanged (inl i) nofun)
  · exact answered q (by simp) a
  · exact (kept (inr (inr w))).trans (unchanged (inr (inl (inr w))) (by simp [one, Wire]))

end ShannonKEM.KEM.Sanity
