import QuantumIdealCipher.Compiler.Soundness

/-! # Every program is a test circuit with queries

The paper writes its procedures as lists of reversible instructions, and keeps track of their work registers by hand. We
write them in the language of `Programs/Language`, and a compiler does that work once.

| File | What it shows |
|-|-|
| `Machine` | The registers of a compiled program, and what it means to implement a program. |
| `Involutions` | The steps that the compiler uses, all of which are their own inverses. |
| `Instructions` | The translation. |
| `Effects`, `Soundness` | It is correct on symbolic states. |

Here we count the queries and tests of a translation, and see that a large enough stack suffices for any program. -/

noncomputable section
namespace QuantumIdealCipher
variable {σ : Shape} {C W X E : Type} {L D m k : ℕ} [Fintype W] [DecidableEq W]

theorem OracleCircuit.cost_between [Fintype C] (S S') (T : OracleCircuit σ C W) (kind : TestKind) :
    (steps (some S :: (T ++ [some S']))).cost kind =
      TestCircuit.cost [S] kind + TestCircuit.cost [S'] kind + T.steps.cost kind := by
  have parts : steps (some S :: (T ++ [some S'])) = [S] ++ T.steps ++ [S'] := by simp [steps]
  rw [parts, TestCircuit.cost_append, TestCircuit.cost_append, add_right_comm]

namespace Machine

/-- A slot with one bit for each value is large enough. -/
theorem Codec.nonempty (J : Type) [Fintype J] (h : Fintype.card J ≤ m) : Nonempty (Codec J m) := by
  let put (j : J) : Word m := Form.reg (Fin.castLE h (Fintype.equivFin J j))
  have injective : Function.Injective put := fun i j same => (Fintype.equivFin J).injective <| Fin.ext <| by
    simpa [put, Form.reg_apply, Fin.ext_iff] using congrFun same (Fin.castLE h (Fintype.equivFin J i))
  exact ⟨put, Function.extend put some fun _ => none, fun _ => injective.extend_apply ..⟩

variable [DecidableEq C] {p : Program σ C W E} {env : X → Stack D m → Option E} {T : Circuit σ C W L D m X}

/-- Each query of the program is made twice. -/
theorem Compiles.queries (h : Compiles p k env T) : T.queries = 2 * p.queries := by
  simp only [CircuitFamily.queries, Program.queries]
  induction h with
  | seq _ _ ih ih' => rw [List.countP_append, ih, ih', Program.price, mul_add]
  | inv _ ih => rwa [List.countP_reverse]
  | call _ ih => exact ih
  | when _ _ _ ih | observe _ _ _ ih => simpa [Program.price] using ih
  | _ => rfl

variable [Fintype C]

/-- The only tests are the two batches for each observation. -/
theorem Compiles.cost (h : Compiles p k env T) (x : X) (kind : TestKind) :
    (T.given x).steps.cost kind ≤ p.cost kind := by
  have free {π M} {T : TestCircuit (FullControl σ C L D m) (σ.Port ⊕ Words W L)} (h : T.cost kind ≤ 0) :
      TestCircuit.cost (.linear π M :: T) kind ≤ 0 := by
    rwa [TestCircuit.cost_cons, TestCircuit.cost_linear, zero_add]
  induction h with
  | skip => exact le_rfl
  | seq _ _ ih ih' =>
    rw [given_append, OracleCircuit.steps, List.filterMap_append, TestCircuit.cost_append]
    exact add_le_add ih ih'
  | inv _ ih =>
    rwa [given_reverse, OracleCircuit.steps, List.filterMap_reverse, TestCircuit.cost, List.map_reverse,
      List.sum_reverse]
  | call _ ih => exact ih
  | when _ _ _ ih =>
    simpa only [given_between, OracleCircuit.cost_between, note, Step.permute, TestCircuit.cost_linear, zero_add,
      Program.cost, Program.price] using ih
  | @observe _ I _ _ _ kind' _ _ _ _ k _ _ _ _ _ ih =>
    have batch (test : Stack D m → C → I → Form W) (value) :
        TestCircuit.cost [(record k kind' test value : Instruction σ C W L D m)] kind ≤
          if kind' = kind then √(Fintype.card I) else 0 :=
      (TestCircuit.cost_singleton_le fun c => (Step.depth_batch ..).le).trans (by split_ifs <;> simp)
    rw [given_between, OracleCircuit.cost_between]
    refine add_le_add ((add_le_add (batch _ _) (batch _ _)).trans ?_) ih
    dsimp only
    split_ifs <;> linarith
  | control => exact free (free (free le_rfl))
  | assign | draw => exact free (free (free (free le_rfl)))
  | query => exact free (free (free (free (free le_rfl))))

/-- A translation at depth zero implements the program. -/
theorem Compiles.implemented {T : Circuit σ C W L D m E} (h : Compiles p 0 (fun e _ => some e) T) :
    p.Implemented 0 T where
  queries := h.queries
  cost := h.cost
  moves {_ _ _ O K e s t} run :=
    have ⟨δ, small, links⟩ := h.correct O K e 0 s t (fun _ _ => rfl) run
    ⟨δ, small, fun height room => (links height room).1⟩

/-- Every program has a translation, given enough free slots with enough bits. -/
theorem exists_compiles (L : ℕ) (p : Program σ C W E) : ∃ N, ∀ (D m k : ℕ) (env : X → Stack D m → Option E),
    N + k ≤ D → N ≤ m → ∃ T : Circuit σ C W L D m X, Compiles p k env T := by
  induction p with
  | skip => exact ⟨0, fun _ _ _ _ _ _ => ⟨_, .skip⟩⟩
  | assign => exact ⟨0, fun _ _ _ _ _ _ => ⟨_, .assign⟩⟩
  | query => exact ⟨0, fun _ _ _ _ _ _ => ⟨_, .query⟩⟩
  | seq _ _ ih ih' =>
    obtain ⟨N, ih⟩ := ih
    obtain ⟨N', ih'⟩ := ih'
    refine ⟨N + N', fun D m k env _ _ => ?_⟩
    obtain ⟨_, first⟩ := ih D m k env (by omega) (by omega)
    obtain ⟨_, second⟩ := ih' D m k env (by omega) (by omega)
    exact ⟨_, first.seq second⟩
  | inv _ ih => exact ih.imp fun _ ih D m k env hD hm => (ih D m k env hD hm).elim fun _ h => ⟨_, h.inv⟩
  | call _ _ ih => exact ih.imp fun _ ih D m k _ hD hm => (ih D m k _ hD hm).elim fun _ h => ⟨_, .call h⟩
  | control =>
    refine ⟨Fintype.card (Flagged C L × Flagged C L) + 1, fun _ _ _ _ _ _ => ?_⟩
    exact ⟨_, .control (by omega) (Codec.nonempty _ (by omega)).some⟩
  | draw =>
    refine ⟨Fintype.card (Flagged C L × Flagged C L) + 1, fun _ _ _ _ _ _ => ?_⟩
    exact ⟨_, .draw (by omega) (Codec.nonempty _ (by omega)).some⟩
  | when _ _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + Fintype.card Bool + 1, fun D m k _ _ _ => ?_⟩
    exact (ih D m (k + 1) _ (by omega) (by omega)).elim fun _ body =>
      ⟨_, .when (by omega) (Codec.nonempty _ (by omega)).some body⟩
  | @observe _ _ J _ _ _ _ _ _ _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + Fintype.card J + 1, fun D m k _ _ _ => ?_⟩
    exact (ih D m (k + 1) _ (by omega) (by omega)).elim fun _ body =>
      ⟨_, .observe (by omega) (Codec.nonempty _ (by omega)).some body⟩

end Machine

/-- **Every program is implemented**, for any size of the pool. -/
theorem Program.exists_implemented [DecidableEq C] [Fintype C] (p : Program σ C W E) (L : ℕ) :
    ∃ (N : ℕ) (T : Machine.Circuit σ C W L N N E), p.Implemented 0 T := by
  obtain ⟨N, compiles⟩ := Machine.exists_compiles (X := E) L p
  obtain ⟨T, compiles⟩ := compiles N N 0 (fun e _ => some e) le_rfl le_rfl
  exact ⟨N, T, compiles.implemented⟩

end QuantumIdealCipher
