import QuantumIdealCipher.Worlds.Computing

/-! # Serving a query with a circuit

The real world and the ideal world have the same form. Each has one oracle. At one interface it passes the
distinguisher's query on to that oracle (`relay`). At the other it runs a circuit that makes queries to it: the network
in the real world, and the simulator in the ideal world. When the compressed oracle answers all these queries, both
interfaces are test circuits (`serve`). -/

noncomputable section
namespace QuantumIdealCipher
open Submodule
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s : ℕ} {C P W A V : Type}

/-! ## The registers -/

/-- The control register of a world: the port, the circuit's own register, a place to keep the content of the port while
a query is passed on, and the table of the oracle. -/
abbrev ServerControl (σ : Shape) (s : ℕ) (C : Type) : Type := (σ.Request × C × σ.Request) × Hidden σ s

/-- The words of a world: the port, the circuit's own words, and the table of the oracle. -/
abbrev ServerWords (σ : Shape) (s : ℕ) (W : Type) : Type := (σ.Port ⊕ W) ⊕ Cells σ s

/-- The memory of a world between calls, from the registers of its circuit and those of its oracle. -/
def serverState (m : (σ.Request × C) × (σ.Port ⊕ W → A)) (r : Hidden σ s × (Cells σ s → A)) :
    ServerControl σ s C × (ServerWords σ s W → A) :=
  (((m.1.1, m.1.2, default), r.1), Sum.elim m.2 r.2)

/-- The registers of a circuit, together with the words `x` of its caller. -/
def withCaller (x : P → A) (m : (σ.Request × C) × (σ.Port ⊕ W → A)) : (σ.Request × C) × (σ.Port ⊕ P ⊕ W → A) :=
  (m.1, Sum.elim (fun i => m.2 (.inl i)) (Sum.elim x fun i => m.2 (.inr i)))

/-- The memory of a world, together with the words `x` of the distinguisher's query. -/
def Sketch.called (x : P → V) (m : Sketch C W V) : Sketch C (P ⊕ W) V := (m.1, Sum.elim (fun i => some (x i)) m.2)

/-- The words of a query once it has been answered. -/
def Oracle.reply [Add V] (O : Oracle σ V) (request : σ.Request) (x : σ.Port → V) : σ.Port → V :=
  Sum.elim (fun a => x (.inl a)) fun l => x (.inr l) + O.answer ⟨request.1, request.2, fun a => x (.inl a)⟩ l

/-- Puts the caller's words first. -/
def callerFirst (σ : Shape) (s : ℕ) (C P W : Type) :
    Placement C ((σ.Port ⊕ P ⊕ W) ⊕ Cells σ s) Unit Empty C (P ⊕ ServerWords σ s W) where
  control := .prodPUnit C
  word :=
    { toFun := Sum.elim (Sum.elim (Sum.elim (.inr ∘ .inl ∘ .inl) (Sum.map id (.inl ∘ .inr))) (.inr ∘ .inr)) Empty.elim
      invFun := .inl ∘ Sum.elim (.inl ∘ .inr ∘ .inl) (Sum.map (Sum.map id .inr) id)
      left_inv := by rintro (((_ | _ | _) | _) | ⟨⟨⟩⟩) <;> rfl
      right_inv := by rintro (_ | (_ | _) | _) <;> rfl }

/-- Adds the register that only `relay` uses. -/
def besideRequest (σ : Shape) (C W : Type) : Placement C W σ.Request Empty (C × σ.Request) W :=
  ⟨.refl _, .sumEmpty W Empty⟩

theorem callerFirst_join (x : P → A) (m : (σ.Request × C) × (σ.Port ⊕ W → A)) (r : Hidden σ s × (Cells σ s → A)) (u) :
    (callerFirst σ s _ P W).join ((OracleCircuit.ownRegisters σ s C (P ⊕ W)).join (withCaller x m, r), u) =
      ((m.1, r.1), Sum.elim x (Sum.elim m.2 r.2)) := by
  refine Prod.ext rfl ?_
  ext (_ | (_ | _) | _) <;> rfl

theorem besideRequest_join (m : (σ.Request × C) × (σ.Port ⊕ W → A)) (u : σ.Request × (Empty → A)) :
    ((besideRequest σ C W).withPort σ).join (m, u) = ((m.1.1, m.1.2, u.1), m.2) := by
  refine Prod.ext rfl ?_
  ext (_ | _) <;> rfl

theorem namedSpan_withCaller [AddCommGroup V] [Module F2 V] {K : Submodule F2 V} (x : P → V)
    (m : Sketch (σ.Request × C) (σ.Port ⊕ W) V) :
    K ⊔ namedSpan (withCaller (fun i => some (x i)) m).2 = K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2 := by
  refine eq_of_forall_ge_iff fun U => ?_
  simp only [← namedSpan_some, sup_le_iff, namedSpan_le, withCaller, Sum.forall (α := σ.Port), Sum.forall (α := P),
    Sum.elim_inl, Sum.elim_inr]
  tauto

variable [Fintype P] [DecidableEq P] [Fintype W] [DecidableEq W]

/-! ## Passing a query on -/

namespace OracleCircuit

/-- Exchanges the content of the port with the caller's query. -/
def exchange (request : σ.Request) : Step (σ.Request × C × σ.Request) (σ.Port ⊕ σ.Port ⊕ W) :=
  let f (c : σ.Request × C × σ.Request) := (Equiv.swap default request c.2.2, c.2.1, Equiv.swap default request c.1)
  let g : σ.Port ⊕ σ.Port ⊕ W → σ.Port ⊕ σ.Port ⊕ W := Sum.elim (.inr ∘ .inl) (Sum.map id .inr)
  have hf : f.Involutive := fun c => by simp [f]
  have hg : g.Involutive := by rintro (_ | _ | _) <;> rfl
  .ofPerms hf.toPerm fun _ => hg.toPerm

/-- Passes the caller's query on to the oracle. -/
def relay (request : σ.Request) : OracleCircuit σ (C × σ.Request) (σ.Port ⊕ W) :=
  [some (exchange request), none, some (exchange request)]

theorem queries_relay (request : σ.Request) : (relay (C := C) (W := W) request).queries = 1 := rfl

theorem cost_relay [Fintype C] (request : σ.Request) (kind : TestKind) :
    (relay (C := C) (W := W) request).steps.cost kind = 0 := by
  have free : TestCircuit.cost [exchange (C := C) (W := W) request] kind = 0 := TestCircuit.cost_linear ..
  exact (TestCircuit.cost_cons ..).trans ((congrArg₂ _ free free).trans (add_zero _))

end OracleCircuit

variable [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V}

/-- A step that only moves words about may move words without names. -/
theorem TestCircuit.Moves.ofPerms (π : Equiv.Perm C) (τ : C → Equiv.Perm W) (u : Sketch C W V) :
    Moves [.ofPerms π τ] K u (π u.1, u.2 ∘ τ u.1) := by
  have row (M : (Matrix W W F2)ˣ) (i) : M.val i = act M Form.reg i := by
    ext j
    simp [act, combine_eq_sum, Form.reg_apply]
  refine .linear π (fun i v value => ?_) fun i v value => ?_
  · rw [row, act_matrixOfPerm]
    exact .reg value
  · have back : (Form.reg : W → Form W) = act (matrixOfPerm (τ u.1)) (Form.reg ∘ (τ u.1).symm) := by
      simp [Function.comp_def]
    rw [row, back, act_inv_act]
    exact .reg (by simpa using value)

namespace OracleCircuit

theorem relay_moves (O : Oracle σ V) (request : σ.Request) (x : σ.Port → V)
    (m : Sketch (σ.Request × C) (σ.Port ⊕ W) V) :
    (relay request).Moves O K (withCaller (fun i => some (x i)) ((m.1.1, m.1.2, default), m.2))
      (withCaller (fun i => some (O.reply request x i)) ((m.1.1, m.1.2, default), m.2)) := by
  obtain ⟨⟨kept, c⟩, words⟩ := m
  let port (i : σ.Port) := words (.inl i)
  let own (i : W) := words (.inr i)
  have exchanges (r r' : σ.Request) (u v : σ.Port → Option V) :
      Moves O K [some (exchange request)] ((r, c, r'), Sum.elim u (Sum.elim v own))
        ((Equiv.swap default request r', c, Equiv.swap default request r), Sum.elim v (Sum.elim u own)) := by
    refine .steps (T := [exchange request]) ?_ (by simp only [namedSpan_elim, sup_left_comm (namedSpan u)])
    refine (TestCircuit.Moves.ofPerms ..).congr rfl (congrArg _ (Prod.ext rfl (funext ?_)))
    rintro (_ | _ | _) <;> rfl
  have first := exchanges kept default port fun i => some (x i)
  rw [Equiv.swap_apply_left] at first
  have asks := Moves.query (O := O) (K := K) ⟨request.1, request.2, x ∘ .inl⟩ (x ∘ .inr)
    ((c, Equiv.swap default request kept), Sum.elim port own)
  rw [Sketch.atPort, Sum.elim_comp_inl_inr] at asks
  have last := exchanges request (Equiv.swap default request kept) (fun i => some (O.reply request x i)) port
  rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at last
  exact first.append (asks.append last)

/-! ## Compressing the oracle -/

/-- The circuit as one interface of a world whose oracle is compressed. -/
def serve (s : ℕ) (T : OracleCircuit σ C (P ⊕ W)) :
    TestCircuit ((σ.Request × C) × Hidden σ s) (P ⊕ ServerWords σ s W) :=
  (T.compress s).place (callerFirst σ s _ P W)

theorem cost_serve [Fintype C] (T : OracleCircuit σ C (P ⊕ W)) (kind : TestKind) :
    (T.serve s).cost kind ≤ T.steps.cost kind + T.queries * Query.cost σ s kind :=
  (TestCircuit.cost_placeIf ..).trans (cost_compress ..)

theorem queries_place {R O C' W' : Type} [Fintype O] [Fintype W'] [DecidableEq W'] (p : Placement C W R O C' W')
    (T : OracleCircuit σ C W) : (T.place p).queries = T.queries := by
  simp [queries, place, List.countP_map, Function.comp_def]

theorem steps_place {R O C' W' : Type} [Fintype O] [Fintype W'] [DecidableEq W'] (p : Placement C W R O C' W')
    (T : OracleCircuit σ C W) : (T.place p).steps = T.steps.place (p.withPort σ) := by
  simp [steps, place, TestCircuit.placeIf, List.filterMap_map, List.map_filterMap]

/-- A call on formal variables. The table follows the entries that the words of the caller and of the circuit keep from
being useless. -/
theorem Moves.serve (pos : 0 < σ.width) {T : OracleCircuit σ (C × σ.Request) (P ⊕ W)} {x x' : P → V}
    {m m' : Sketch (σ.Request × C) (σ.Port ⊕ W) V} {r : Sketch (Hidden σ s) (Cells σ s) V}
    (h : T.Moves O K (withCaller (fun i => some (x i)) ((m.1.1, m.1.2, default), m.2))
      (withCaller (fun i => some (x' i)) ((m'.1.1, m'.1.2, default), m'.2)))
    (shows : r.Shows (O.held (K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2)))
    (room : (O.held (K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2)).ncard + T.queries ≤ s) :
    ∃ r' : Sketch (Hidden σ s) (Cells σ s) V, r'.Shows (O.held (K ⊔ span F2 (Set.range x') ⊔ namedSpan m'.2)) ∧
      (T.serve s).Moves K (.called x (serverState m r)) (.called x' (serverState m' r')) := by
  rw [← namedSpan_withCaller] at shows room ⊢
  obtain ⟨r', shows', -, moves⟩ := h.compress pos shows room
  refine ⟨r', shows', ?_⟩
  have placed := TestCircuit.Moves.place (K := K) (callerFirst σ s _ P W) ((), Empty.elim)
    (by rwa [sup_eq_left.2 (namedSpan_le.2 nofun)])
  rwa [callerFirst_join, callerFirst_join] at placed

end OracleCircuit
end QuantumIdealCipher
