import ShannonKEM.Sanity
import ShannonKEM.Statements.ManyKeys
/-!
# The games with many keys contain the usual game

A program for one key is moved to other wires, and its queries are addressed to the only user. In the game
with corruptions it first obtains its challenge by a test query.
-/
noncomputable section
namespace ShannonKEM.KEM.Sanity
open Classical Params Function Sum
variable {P : Params} {S h d : ℕ} {W W' κ Ω : Type} {I I' : Interface}

/-- The same state on other wires. The remaining ones hold 0. -/
def moved (e : W ↪ W') (s : State W) : State W' := ⟨extend e s.wires 0, s.memory⟩

theorem moved_wires (e : W ↪ W') (s : State W) : (moved e s).wires ∘ e = s.wires :=
  extend_comp e.injective ..

theorem moved_write (e : W ↪ W') (s : State W) (w : κ → W) (x : Bits κ) :
    (moved e s).write (e ∘ w) x = moved e (s.write w x) := by
  refine congrArg (State.mk · s.memory) (funext fun a' => ?_)
  by_cases old : ∃ a, e a = a'
  · obtain ⟨a, rfl⟩ := old
    rw [e.injective.extend_apply, State.write]
    dsimp only
    rw [extend_def, extend_def, show (moved e s).wires (e a) = _ from congrFun (moved_wires e s) a]
    simp
  · rw [extend_apply' _ _ _ old, extend_apply' (f := e ∘ w) _ _ _ fun ⟨i, same⟩ => old ⟨w i, same⟩]
    exact extend_apply' _ _ _ old

/-- If each query can be translated into an allowed one, then so can a whole program. -/
theorem exists_moved (e : W ↪ W') (O : Ω → I.Oracles) (O' : Ω → I'.Oracles) (allowed : I'.Kind → Prop)
    (asks : ∀ k (query : I.Query k → W) (answer : I.Answer k ↪ W), ∃ k' query' answer',
      allowed k' ∧ I'.cost k' = I.cost k ∧ ∀ ω s, (Step.ask k' query' answer').run (O' ω) (moved e s) =
        (moved e s).write (e ∘ answer) (O ω k (s.wires ∘ query)))
    (steps : List (Step I W)) :
    ∃ steps' : List (Step I' W'), (steps'.map Step.cost).sum = (steps.map Step.cost).sum ∧
      (∀ ω s, steps'.foldl (Step.run (O' ω)) (moved e s) = moved e (steps.foldl (Step.run (O ω)) s)) ∧
      ∀ ω s, ∀ q ∈ queriesOf (O' ω) steps' s, allowed q.1 := by
  induction steps with
  | nil => exact ⟨[], rfl, fun _ _ => rfl, fun _ _ => nofun⟩
  | cons step steps ih =>
    obtain ⟨steps', cost, run, queries⟩ := ih
    suffices ∃ step' : Step I' W', step'.cost = step.cost ∧
        (∀ ω s, step'.run (O' ω) (moved e s) = moved e (step.run (O ω) s)) ∧
        ∀ ω s, ∀ q ∈ queriesOf (O' ω) (step' :: steps') s, allowed q.1 by
      obtain ⟨step', first, same, ok⟩ := this
      exact ⟨step' :: steps', by simp [first, cost], by simp [same, run], ok⟩
    cases step with
    | gate op a b result =>
      refine ⟨.gate op (e a) (e b) (e result), rfl, fun _ s => ?_, fun ω _ => queries ω _⟩
      rw [Step.run, Step.run, ← moved_write, ← moved_wires e s]
      rfl
    | load memory address word =>
      refine ⟨.load memory (address.map e) (e ∘ word), by simp [Step.cost], fun _ s => ?_,
        fun ω _ => queries ω _⟩
      rw [Step.run, Step.run, List.map_map, moved_wires, moved_write]
      rfl
    | store memory address word =>
      refine ⟨.store memory (address.map e) (word.map e), by simp [Step.cost], fun _ s => ?_,
        fun ω _ => queries ω _⟩
      rw [Step.run, List.map_map, List.map_map, moved_wires]
      rfl
    | ask k query answer =>
      obtain ⟨k', query', answer', ok, price, same⟩ := asks k query answer
      exact ⟨.ask k' query' answer', price, fun ω s => (same ω s).trans (moved_write ..),
        fun ω _ => List.forall_mem_cons.2 ⟨ok, queries ω _⟩⟩

/-- The oracles of the usual game. -/
def usualOracles (w : World P 1 S) : (P.attackerQueries h d).Oracles
  | .hash => w.H
  | .decaps => w.decaps 0

def usualInput (w : World P 1 S) : Bits (P.Challenge S) :=
  w.user 0 ∘ inl ⧺ w.user 0 ∘ inr ⧺ fun p => (w.ciphertext p.1 ⧺ w.challenge p.1) p.2

theorem usual_advantage (X : P.Implementation)
    (E : ClassicalProgram (P.attackerQueries h d) (P.Challenge S) Unit) {accepts : World P 1 S → Prop}
    (same : ∀ w, accepts w ↔ E.run (usualOracles w) (usualInput w) () = 1) :
    X.manyKeyAdvantage 0 accepts = X.advantage E.accepts := by
  suffices game : ∀ real, X.experiment 0 real accepts = X.game E.accepts real by
    rw [Implementation.manyKeyAdvantage, game, game, Implementation.advantage]
  have keyed (real H s₀) (sk : P.SecretKey) (x : Fin S → P.Point) (random) :
      usualOracles (h := h) (d := d) (X.world 0 real H s₀ (fun _ => sk) x random) =
        X.oracles H sk fun s => (X.encaps H (publicKey H sk) (x s)).1 := by
    funext k q
    cases k
    · rfl
    · exact if_congr (exists_congr fun _ => and_iff_right rfl) rfl rfl
  have single {α : Type} (key : MasterSeed → Option α) (f : (Fin 1 → MasterSeed) → (Fin 1 → α) → ℝ)
      (g : α → ℝ) (eq : ∀ s₀ a, f s₀ (fun _ => a) = g a) : (unif (Fin 1 → MasterSeed)).ex (fun s₀ =>
        if ok : ∀ u, (key (s₀ u)).isSome then f s₀ fun u => (key (s₀ u)).get (ok u) else 0) =
        (unif MasterSeed).ex fun s => (key s).elim 0 g := by
    rw [← ex_unif_comp (law_bijective (e := fun (s : MasterSeed) (_ : Fin 1) => s)
      (Equiv.funUnique (Fin 1) MasterSeed).symm.bijective)]
    refine Law.ex_congr _ fun s => ?_
    rcases eq_or_ne (key s) none with error | some
    · simp [error]
    · obtain ⟨a, found⟩ := Option.ne_none_iff_exists'.1 some
      simp [found, eq]
  intro real
  unfold Implementation.experiment withKeys Implementation.game
  refine Law.ex_congr _ fun H => single (keyGen H) (fun s₀ sk => (unif _).ex fun x =>
    (unif _).pr fun random => accepts (X.world 0 real H s₀ sk x random)) _ fun s₀ sk =>
    Law.ex_congr _ fun x => Law.ex_congr _ fun random => if_congr ((same _).trans ?_) rfl rfl
  exact iff_of_eq (congrArg₂ (fun O y => E.run O y () = 1) (keyed ..) rfl)

theorem one_key_is_the_usual_game : OneKeyIsTheUsualGame := by
  intro P X S h d E
  let e : P.Challenge S ⊕ E.Wire ≃
      (Fin 1 × (P.KeyPosition ⊕ Fin 320) ⊕ Fin S × (P.CiphertextPosition ⊕ Fin P.keyLength)) ⊕ E.Wire :=
    .sumCongr ((Equiv.sumAssoc ..).symm.trans (.sumCongr (Equiv.uniqueProd ..).symm (.refl _))) (.refl _)
  obtain ⟨steps, cost, run, -⟩ := exists_moved e.toEmbedding (usualOracles (P := P) (S := S))
    (World.oracles (h := h) (d := d)) (fun _ => True) (fun k query answer => by
      cases k
      · exact ⟨none, e ∘ query, answer.trans e.toEmbedding, trivial, rfl, fun w s => by
          rw [← moved_wires e.toEmbedding s]; rfl⟩
      · exact ⟨some 0, e ∘ query, answer.trans e.toEmbedding, trivial, rfl, fun w s => by
          rw [← moved_wires e.toEmbedding s]; rfl⟩) E.steps
  refine ⟨⟨E.Wire, steps, e ∘ E.output⟩, cost, usual_advantage X E fun w => ?_⟩
  have start : .start (uncurry w.user ⧺ uncurry fun s => w.ciphertext s ⧺ w.challenge s) =
      moved e.toEmbedding (.start (usualInput w)) := by
    refine congrArg (State.mk · _) (funext (e.surjective.forall.2 fun a => ?_))
    refine Eq.trans ?_ (e.injective.extend_apply ..).symm
    rcases a with (i | i | i) | i <;> rfl
  rw [World.Accepts, ClassicalProgram.run, start, run]
  exact iff_of_eq (congrArg (· = 1) (congrFun (moved_wires e.toEmbedding _) (E.output ())))

theorem network_game_can_be_won : NetworkGameCanBeWon := by
  intro P specified X h d
  obtain ⟨E, wins⟩ := game_can_be_won P specified X h d
  let net : Network 1 1 :=
    ⟨0, ⟨0, injective_of_subsingleton _⟩, ⟨0, injective_of_subsingleton _⟩, .univ⟩
  -- The new wires hold the challenge and a constant 0, from which the only index is made.
  let e : P.Challenge 1 ⊕ E.Wire ↪ (Fin 1 × (P.KeyPosition ⊕ Fin 320) ⊕ Fin 1 × P.CiphertextPosition) ⊕
      Option (Fin P.keyLength ⊕ E.Wire) :=
    ⟨((fun i => inl (inl (0, inl i))) ⧺ (fun i => inl (inl (0, inr i))) ⧺
      fun p => ((fun i => inl (inr (0, i))) ⧺ fun i => inr (some (inl i))) p.2) ⧺
      fun i => inr (some (inr i)), by
      rintro ((i | i | ⟨s, i | i⟩) | i) ((j | j | ⟨t, j | j⟩) | j) <;> simp [eq_iff_true_of_subsingleton]⟩
  have zero (s : State _) : (moved e s).wires (inr none) = 0 :=
    extend_apply' _ _ _ (by rintro ⟨(i | i | ⟨s, i | i⟩) | i, same⟩ <;> cases same)
  obtain ⟨steps, -, run, queries⟩ := exists_moved e (usualOracles (P := P) (S := 1))
    (net.oracles (h := h) (d := d)) (fun k => k = .hash ∨ k = .decaps) (fun k query answer => by
      cases k
      · exact ⟨.hash, e ∘ query, answer.trans e, .inl rfl, rfl, fun w s => by
          rw [← moved_wires e s]; rfl⟩
      · refine ⟨.decaps, (fun _ => inr none) ⧺ e ∘ query, answer.trans e, .inr rfl, rfl, fun w s =>
          congrArg ((moved e s).write (e ∘ answer)) ?_⟩
        change extend net.userIndex (w.decaps · (((moved e s).wires ∘ e) ∘ query)) 0
          (fun _ => (moved e s).wires (inr none)) = _
        rw [zero, moved_wires]
        exact net.userIndex.injective.extend_apply _ _ 0) E.steps
  let place : Fin P.keyLength ↪ _ := ⟨fun i => e (inl (inr (inr (0, inr i)))), fun _ _ => by simp⟩
  let test : Step (P.networkQueries h d) _ := .ask .test (fun _ => inr none) place
  refine ⟨net, ⟨_, test :: steps, e ∘ E.output⟩, wins.trans_eq (usual_advantage X E fun w => ?_).symm⟩
  have start : test.run (net.oracles w) (.start (uncurry w.user ⧺ uncurry w.ciphertext)) =
      moved e (.start (usualInput w)) := by
    refine congrArg (State.mk · _) (funext fun a => ?_)
    have old (b) := (congrFun (moved_wires e (.start (usualInput w))) b).symm
    rcases a with (⟨u, i | i⟩ | ⟨u, i⟩) | _ | i | i
    on_goal 5 =>
      exact (place.injective.extend_apply _ _ i).trans
        ((congrFun (net.index.injective.extend_apply _ _ 0) i).trans (old (inl (inr (inr (0, inr i))))))
    all_goals refine (extend_apply' _ _ _ (by rintro ⟨_, same⟩; cases same)).trans ?_
    · rw [Fin.eq_zero u]; exact old (inl (inl i))
    · rw [Fin.eq_zero u]; exact old (inl (inr (inl i)))
    · rw [Fin.eq_zero u]; exact old (inl (inr (inr (0, inl i))))
    · exact (zero _).symm
    · exact old (inr i)
  refine (and_iff_left fun s _ => ⟨Finset.mem_univ s, ?_, ?_⟩).trans ?output
  case output =>
    rw [ClassicalProgram.run, List.foldl_cons, start, run]
    exact iff_of_eq (congrArg (· = 1) (congrFun (moved_wires e _) (E.output ())))
  -- The run is legitimate, since nothing is revealed and nobody is corrupted.
  all_goals
    intro asked
    rcases List.mem_cons.1 asked with first | later
    · cases congrArg Sigma.fst first
    · rcases queries w _ _ later with wrong | wrong <;> cases wrong

end ShannonKEM.KEM.Sanity
