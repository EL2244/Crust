import QuantumIdealCipher.Worlds.Evaluation

/-! # The real world as a test circuit

A compressed oracle keeps the round functions. A query to a round is passed on, and a query to the cipher evaluates the
network. On formal variables, the table always has the entries that the distinguisher's words keep from being useless.
This takes the place of Lemma 12.4, whose bound on the size is in `Chains/Size`. -/

noncomputable section
namespace QuantumIdealCipher
open Submodule
set_option synthInstance.maxSize 2048
variable {Z Z' V : Type} (net : Network) (s : ℕ) (round : Z → net.roundShape.Request)
  (cipher : Z' → net.cipherShape.Request)

/-- The real world, with a compressed oracle for the round functions. -/
def realWorld : World Z net.roundShape.Port Z' net.cipherShape.Port (ServerControl net.roundShape s Unit)
    (ServerWords net.roundShape s (Fin net.r)) where
  round z := (OracleCircuit.relay (round z)).serve s
  cipher z := (Evaluation.circuit (cipher z)).serve s

/-! ## Costs -/

theorem realWorld_round_cost (z : Z) (kind : TestKind) :
    ((realWorld net s round cipher).round z).cost kind ≤ Query.cost net.roundShape s kind := by
  refine (OracleCircuit.cost_serve ..).trans ?_
  rw [OracleCircuit.cost_relay, OracleCircuit.queries_relay, zero_add, Nat.cast_one, one_mul]

theorem realWorld_cipher_cost (z : Z') (kind : TestKind) :
    ((realWorld net s round cipher).cipher z).cost kind ≤ 2 * net.r * Query.cost net.roundShape s kind := by
  refine (OracleCircuit.cost_serve ..).trans ?_
  rw [(Evaluation.circuit_computes (V := F2) default _ 0).cost_eq, Evaluation.queries_circuit]
  simp

/-! ## Symbolic execution -/

variable {net s} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K : Submodule F2 V}

/-- The memory of the real world between calls: the table `r`, and nothing else. -/
def realState (r : Sketch (Hidden net.roundShape s) (Cells net.roundShape s) V) :
    Sketch (ServerControl net.roundShape s Unit) (ServerWords net.roundShape s (Fin net.r)) V :=
  serverState (default, fun _ => some 0) r

theorem namedSpan_zero {W : Type} : namedSpan (fun _ : W => some (0 : V)) = ⊥ :=
  le_bot_iff.1 (namedSpan_le.2 fun _ _ h => Option.some.inj h ▸ zero_mem _)

/-- A query to a round function, on formal variables. -/
theorem realWorld_round_moves (z : Z) {x : net.roundShape.Port → V}
    {r : Sketch (Hidden net.roundShape s) (Cells net.roundShape s) V}
    (shows : r.Shows (F.held (K ⊔ span F2 (Set.range x)))) (room : (F.held (K ⊔ span F2 (Set.range x))).ncard < s) :
    ∃ r' : Sketch (Hidden net.roundShape s) (Cells net.roundShape s) V,
      r'.Shows (F.held (K ⊔ span F2 (Set.range (F.reply (round z) x)))) ∧
      ((realWorld net s round cipher).round z).Moves K (.called x (realState r))
        (.called (F.reply (round z) x) (realState r')) := by
  have run := OracleCircuit.relay_moves (K := K) (C := Unit) (W := Fin net.r) F (round z) x (default, fun _ => some 0)
  have served := run.serve (r := r) one_pos
  simp only [namedSpan_zero, sup_bot_eq] at served
  exact served shows room

/-- A query to the network, on formal variables. -/
theorem realWorld_cipher_moves (z : Z') {x : net.cipherShape.Port → V}
    {r : Sketch (Hidden net.roundShape s) (Cells net.roundShape s) V}
    (shows : r.Shows (F.held (K ⊔ span F2 (Set.range x))))
    (room : (F.held (K ⊔ span F2 (Set.range x))).ncard + 2 * net.r ≤ s) :
    ∃ r' : Sketch (Hidden net.roundShape s) (Cells net.roundShape s) V,
      r'.Shows (F.held (K ⊔ span F2 (Set.range (F.cipher.reply (cipher z) x)))) ∧
      ((realWorld net s round cipher).cipher z).Moves K (.called x (realState r))
        (.called (F.cipher.reply (cipher z) x) (realState r')) := by
  have named (x : net.cipherShape.Port → V) :
      Sketch.named (withCaller (σ := net.roundShape) (C := Unit × net.roundShape.Request) (W := Fin net.r) x
        (default, 0)) = withCaller (fun i => some (x i)) (default, fun _ => some 0) :=
    Prod.ext rfl (funext (by rintro (_ | _ | _) <;> rfl))
  have run := (Evaluation.circuit_computes F (cipher z) x).moves K
  rw [named, named] at run
  have served := run.serve (r := r) (m := (default, fun _ => some 0)) (m' := (default, fun _ => some 0)) one_pos
  simp only [namedSpan_zero, sup_bot_eq, Evaluation.queries_circuit] at served
  exact served shows room

end QuantumIdealCipher
