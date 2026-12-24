import QuantumIdealCipher.Worlds.Servers

/-! # The ideal world as a test circuit

A compressed oracle keeps the cipher. A query to a round goes to the simulator, which may be any circuit with queries to
the cipher, and a query to the cipher is passed on. -/

noncomputable section
namespace QuantumIdealCipher
open Submodule
set_option synthInstance.maxSize 2048
variable {σ : Shape} {s : ℕ} {C P W V Z Z' : Type} [Fintype P] [DecidableEq P] [Fintype W] [DecidableEq W]

/-- The ideal world, with the simulator `sim` and a compressed oracle for the cipher. -/
def idealWorld (s : ℕ) (sim : Z → OracleCircuit σ C (P ⊕ W)) (request : Z' → σ.Request) :
    World Z P Z' σ.Port (ServerControl σ s C) (ServerWords σ s W) where
  round z := ((sim z).place (besideRequest σ C (P ⊕ W))).serve s
  cipher z := (OracleCircuit.relay (request z)).serve s

variable (sim : Z → OracleCircuit σ C (P ⊕ W)) (request : Z' → σ.Request)

/-! ## Costs -/

theorem idealWorld_round_costs [Fintype C] (z : Z) {m m' : ℕ} (room : m + 2 * (sim z).queries ≤ m') :
    ((idealWorld s sim request).round z).Costs {c | c.2.Within m} {c | c.2.Within m'}
      fun kind => (sim z).steps.cost kind + (sim z).queries * Query.cost σ m' kind := by
  have costs := OracleCircuit.costs_compress (s := s) (m := m) (m' := m') ((sim z).place (besideRequest σ C (P ⊕ W)))
    (by rwa [OracleCircuit.queries_place])
  refine (costs.place (callerFirst σ s _ P W)).le fun kind => ?_
  rw [OracleCircuit.queries_place, OracleCircuit.steps_place]
  exact add_le_add (TestCircuit.cost_placeIf ..) le_rfl

theorem idealWorld_cipher_costs [Fintype C] (z : Z') {m m' : ℕ} (room : m + 2 ≤ m') :
    ((idealWorld s sim request).cipher z).Costs {c | c.2.Within m} {c | c.2.Within m'} (Query.cost σ m') := by
  refine ((OracleCircuit.costs_compress (.relay (request z)) room).place (callerFirst σ s _ _ W)).le fun kind => ?_
  rw [OracleCircuit.cost_relay, OracleCircuit.queries_relay, zero_add, Nat.cast_one, one_mul]

/-! ## Symbolic execution -/

variable [AddCommGroup V] [Module F2 V] {O : Oracle σ V} {K : Submodule F2 V}

/-- A call to the simulator, on formal variables. -/
theorem idealWorld_round_moves (pos : 0 < σ.width) {z : Z} {x x' : P → V}
    {m m' : Sketch (σ.Request × C) (σ.Port ⊕ W) V} {r : Sketch (Hidden σ s) (Cells σ s) V}
    (h : (sim z).Moves O K (withCaller (fun i => some (x i)) m) (withCaller (fun i => some (x' i)) m'))
    (shows : r.Shows (O.held (K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2)))
    (room : (O.held (K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2)).ncard + (sim z).queries ≤ s) :
    ∃ r' : Sketch (Hidden σ s) (Cells σ s) V, r'.Shows (O.held (K ⊔ span F2 (Set.range x') ⊔ namedSpan m'.2)) ∧
      ((idealWorld s sim request).round z).Moves K (.called x (serverState m r)) (.called x' (serverState m' r')) := by
  have placed := OracleCircuit.Moves.place (K := K) (F := O) (T := sim z) (besideRequest σ C (P ⊕ W))
    (default, Empty.elim) (by rwa [sup_eq_left.2 (namedSpan_le.2 nofun)])
  rw [besideRequest_join, besideRequest_join] at placed
  exact OracleCircuit.Moves.serve (m' := m') (x' := x') pos placed shows (by rwa [OracleCircuit.queries_place])

/-- A query to the cipher, on formal variables. -/
theorem idealWorld_cipher_moves (pos : 0 < σ.width) (z : Z') {x : σ.Port → V}
    {m : Sketch (σ.Request × C) (σ.Port ⊕ W) V} {r : Sketch (Hidden σ s) (Cells σ s) V}
    (shows : r.Shows (O.held (K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2)))
    (room : (O.held (K ⊔ span F2 (Set.range x) ⊔ namedSpan m.2)).ncard < s) :
    ∃ r' : Sketch (Hidden σ s) (Cells σ s) V,
      r'.Shows (O.held (K ⊔ span F2 (Set.range (O.reply (request z) x)) ⊔ namedSpan m.2)) ∧
      ((idealWorld s sim request).cipher z).Moves K (.called x (serverState m r))
        (.called (O.reply (request z) x) (serverState m r')) :=
  (OracleCircuit.relay_moves O (request z) x m).serve pos shows room

end QuantumIdealCipher
