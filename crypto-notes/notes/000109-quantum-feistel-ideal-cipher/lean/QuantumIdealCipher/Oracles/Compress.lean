import QuantumIdealCipher.Oracles.Query.Symbolic

/-! # Answering the queries of a circuit by the compressed oracle

This turns a circuit with queries into a test circuit. On formal variables, it runs as if its oracle were one fixed
total function, while the table holds the entries that the other registers keep from being useless (`Moves.compress`).
So the rest of the proof never has to think about the table of an oracle while a circuit is running. -/

noncomputable section
namespace QuantumIdealCipher.OracleCircuit
variable {σ : Shape} {C W V : Type}

/-- The circuit's registers, beside those of the compressed oracle. -/
def ownRegisters (σ : Shape) (s : ℕ) (C W : Type) :
    Placement (σ.Request × C) (σ.Port ⊕ W) (Hidden σ s) (Cells σ s)
      ((σ.Request × C) × Hidden σ s) ((σ.Port ⊕ W) ⊕ Cells σ s) :=
  ⟨.refl _, .refl _⟩

/-- The port and the registers of the compressed oracle, beside the rest. -/
def queryRegisters (σ : Shape) (s : ℕ) (C W : Type) :
    Placement (σ.Request × Hidden σ s) (σ.Port ⊕ Cells σ s) C W
      ((σ.Request × C) × Hidden σ s) ((σ.Port ⊕ W) ⊕ Cells σ s) where
  control := ⟨fun c => ((c.1.1, c.2), c.1.2), fun c => ((c.1.1, c.2), c.1.2), fun _ => rfl, fun _ => rfl⟩
  word := ⟨Sum.elim (Sum.map .inl id) (.inl ∘ .inr), Sum.elim (Sum.map .inl id) (.inl ∘ .inr),
    by rintro ((_ | _) | _) <;> rfl, by rintro ((_ | _) | _) <;> rfl⟩

theorem queryRegisters_join {A : Type} {s : ℕ} (r : σ.Request) (port : σ.Port → A) (own : C × (W → A))
    (hidden : Hidden σ s × (Cells σ s → A)) :
    (queryRegisters σ s C W).join (((r, hidden.1), Sum.elim port hidden.2), own) =
      (ownRegisters σ s C W).join (((r, own.1), Sum.elim port own.2), hidden) := by
  refine Prod.ext rfl ?_
  ext ((_ | _) | _) <;> rfl

variable [Fintype W] [DecidableEq W] {s : ℕ}

/-- The circuit, with its queries answered by a compressed oracle whose table has `s` cells. -/
def compress (s : ℕ) (T : OracleCircuit σ C W) :
    TestCircuit ((σ.Request × C) × Hidden σ s) ((σ.Port ⊕ W) ⊕ Cells σ s) :=
  T.flatMap fun
    | some S => TestCircuit.place (ownRegisters σ s C W) [S]
    | none => (Query.circuit σ s).place (queryRegisters σ s C W)

theorem compress_step (S) (T : OracleCircuit σ C W) :
    compress s (some S :: T) = TestCircuit.place (ownRegisters σ s C W) [S] ++ T.compress s := rfl

theorem compress_query (T : OracleCircuit σ C W) :
    compress s (none :: T) = (Query.circuit σ s).place (queryRegisters σ s C W) ++ T.compress s :=
  List.flatMap_cons

theorem compress_append (T T' : OracleCircuit σ C W) : compress s (T ++ T') = T.compress s ++ T'.compress s :=
  List.flatMap_append

theorem compress_steps (T : TestCircuit (σ.Request × C) (σ.Port ⊕ W)) :
    compress s (T.map some) = T.place (ownRegisters σ s C W) := by
  induction T with
  | nil => rfl
  | cons S T ih => exact congrArg (_ :: ·) ih

/-! ## Costs -/

private theorem queries_step (S) (T : OracleCircuit σ C W) : queries (some S :: T) = T.queries := by simp [queries]

private theorem queries_query (T : OracleCircuit σ C W) : queries (none :: T) = T.queries + 1 := by simp [queries]

private theorem cost_step [Fintype C] (S) (T : OracleCircuit σ C W) (kind : TestKind) :
    (steps (some S :: T)).cost kind = TestCircuit.cost [S] kind + T.steps.cost kind :=
  TestCircuit.cost_cons ..

private theorem steps_query (T : OracleCircuit σ C W) : steps (none :: T) = T.steps := rfl

theorem cost_compress [Fintype C] (T : OracleCircuit σ C W) (kind : TestKind) :
    (T.compress s).cost kind ≤ T.steps.cost kind + T.queries * Query.cost σ s kind := by
  induction T with
  | nil => simp [compress, steps, queries]
  | cons S T ih =>
    obtain _ | S := S
    · have query := TestCircuit.cost_placeIf (queryRegisters σ s C W) (fun _ => true) (Query.circuit σ s) kind
      rw [compress_query, TestCircuit.cost_append, steps_query, queries_query, Nat.cast_succ]
      linarith only [ih, query.trans (Query.cost_circuit kind)]
    · have step := TestCircuit.cost_placeIf (ownRegisters σ s C W) (fun _ => true) [S] kind
      rw [compress_step, TestCircuit.cost_append, cost_step, queries_step]
      linarith only [ih, step]

/-- A search only costs as much as the part of the table that is in use. -/
theorem costs_compress [Fintype C] (T : OracleCircuit σ C W) {m m' : ℕ} (room : m + 2 * T.queries ≤ m') :
    (T.compress s).Costs {c | c.2.Within m} {c | c.2.Within m'}
      fun kind => T.steps.cost kind + T.queries * Query.cost σ m' kind := by
  induction T generalizing m with
  | nil => exact ⟨fun c h => Hidden.Within.mono h (by omega), by simp [steps, queries]⟩
  | cons S T ih =>
    obtain _ | S := S
    · rw [queries_query] at room ⊢
      rw [compress_query, steps_query]
      refine (((Query.costs_circuit m).place (queryRegisters σ s C W)).append (ih (m := m + 2) (by omega))).le ?_
      intro kind
      rw [Nat.cast_succ]
      linarith only [Query.cost_mono (σ := σ) (show m + 1 ≤ m' by omega) kind]
    · rw [queries_step] at room ⊢
      rw [compress_step]
      have step := TestCircuit.preserves_placeIf (ownRegisters σ s C W) (fun _ => true) [S] {c | c.Within m}
      refine (step.costs.append (ih room)).le fun kind => ?_
      rw [cost_step]
      linarith only [TestCircuit.cost_placeIf (ownRegisters σ s C W) (fun _ => true) [S] kind]

/-! ## Symbolic execution -/

variable [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V}

/-- A symbolic run with a total oracle is a symbolic run with the compressed oracle, whose table follows the held
entries. Each query adds at most one. -/
theorem Moves.compress (pos : 0 < σ.width) {T : OracleCircuit σ C W} {a b} (h : T.Moves O K a b)
    {r : Sketch (Hidden σ s) (Cells σ s) V} (shows : r.Shows (O.held (K ⊔ namedSpan a.2)))
    (room : (O.held (K ⊔ namedSpan a.2)).ncard + T.queries ≤ s) :
    ∃ r' : Sketch (Hidden σ s) (Cells σ s) V, r'.Shows (O.held (K ⊔ namedSpan b.2)) ∧
      (O.held (K ⊔ namedSpan b.2)).ncard ≤ (O.held (K ⊔ namedSpan a.2)).ncard + T.queries ∧
      (T.compress s).Moves K ((ownRegisters σ s C W).join (a, r)) ((ownRegisters σ s C W).join (b, r')) := by
  induction h generalizing r with
  | @steps T a b moves held =>
    rw [held, compress_steps]
    exact ⟨r, shows, Nat.le_add_right _ _, .place _ r (shows.namedSpan ▸ moves)⟩
  | query z y own =>
    have known (y) : K ⊔ namedSpan (Sketch.atPort z y own).2 = Query.withPort (K ⊔ namedSpan own.2) z y := by
      rw [Sketch.atPort, namedSpan_elim, namedSpan_some, Query.withPort, sup_assoc, sup_comm (namedSpan _)]
    rw [known] at shows room
    obtain ⟨r', shows', size, moves⟩ := Query.circuit_moves pos O shows room
    rw [known, known, compress_query]
    refine ⟨r', shows', size, .append ?_ (.refl _)⟩
    have placed := moves.place (queryRegisters σ s C W) own
    rwa [Sketch.atPort, Sketch.atPort, queryRegisters_join, queryRegisters_join] at placed
  | @append T T' _ _ _ _ _ ih ih' =>
    rw [show queries (T ++ T') = T.queries + T'.queries from List.countP_append] at room ⊢
    obtain ⟨r₁, shows₁, size₁, moves₁⟩ := ih shows (by omega)
    obtain ⟨r₂, shows₂, size₂, moves₂⟩ := ih' shows₁ (by omega)
    exact ⟨r₂, shows₂, by omega, compress_append T T' ▸ moves₁.append moves₂⟩

end QuantumIdealCipher.OracleCircuit
