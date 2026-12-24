import EKEM.Machine.Attacker.Host
import EKEM.Machine.Attacker.Measuring
import EKEM.Machine.Probability

/-! # The attacker's program inside the reduction

The attacker gets arrays and qubits of its own. An instruction that is not a query is simply moved there. -/

noncomputable section
namespace EKEM.Machine
open Matrix Shared.Quantum Function
open Complexity (F2 Bits Idx bit len)

/-- The arrays of one run. -/
inductive Part (Array Bit : Type)
  | attacker (a : Array)
  | scratch (i : ℕ)
  | state (j : Bit)
  /-- The result: the run was interrupted in the target. -/
  | hit
  | stop

/-- The layout of one run of `A`. There are `N` blank qubits for each of its own, so none if it is classical. -/
structure Cage (A : Program Query) (α σ κ : Type) [Bits α] [Bits σ] (N : ℕ) (Array Qubit : Type) extends
  Layout α κ (Part A.Array (Idx σ)) (A.Qubit ⊕ A.Qubit × Fin N) Array Qubit

namespace Cage
variable {A : Program Query} {X α σ κ Array Qubit : Type} [Bits α] [Bits σ] {N : ℕ} (L : Cage A α σ κ N Array Qubit)
  (h : Host X α σ κ)

abbrev cell (c : Cell A.Array) : Cell Array := (L.own (.attacker c.1), c.2)
abbrev register (r : Register A.Array) : Register Array := ⟨L.own (.attacker r.array), r.start, r.length⟩
abbrev hit : Cell Array := (L.own .hit, 0)
abbrev stop : Cell Array := (L.own .stop, 0)
abbrev state (j : Idx σ) : Cell Array := (L.own (.state j), 0)
def qubit : A.Qubit ↪ Qubit := .trans .inl L.mine
def blank : Finset Qubit := Finset.univ.map (.trans .inr L.mine)

/-- The memory as the attacker sees it. -/
def view (M : Memory Array) : Memory A.Array := fun c => M (L.cell c)

/-- The first instruction for a line of the attacker. For a query it is a jump that is never taken. -/
def head : Instr Query A.Line A.Array A.Qubit → Step Array Qubit
  | .not c => .not (L.cell c)
  | .cnot a c => .cnot (L.cell a) (L.cell c)
  | .toffoli a b c => .toffoli (L.cell a) (L.cell b) (L.cell c)
  | .input r c => fetch (L.place h.input) (L.register r) (L.cell c)
  | .load a r c => .load (L.own (.attacker a)) (L.register r) (L.cell c)
  | .store a r c => .store (L.own (.attacker a)) (L.register r) (L.cell c)
  | .jump c _ => .jump (L.cell c) none
  | .coin c => .coin (L.cell c)
  | .gate g => .gate (g.relabel L.qubit)
  | .measure q c => .measure (L.qubit q) (L.cell c)
  | .hash .. | .superposedHash .. | .ask .. => .jump L.hit none

theorem operation_head (o) : (L.head h o).operation = .elementary := by
  cases o with
  | input => simp only [head]; cases L.place h.input <;> rfl
  | _ => rfl

variable [Fintype Qubit] [DecidableEq Qubit]

/-- The circumstances of a run, which began with the memory `M₀` and leaves at the claim `out`. -/
structure Trial (H : Hash) (input : ℕ → Bool) (out : Claim Array Qubit) where
  x : X
  M₀ : Memory Array
  /-- The state of all qubits, given that of the attacker's. -/
  lift : Ket (A.Qubit → Bool) → Ket (Qubit → Bool)
  /-- What each result is worth. -/
  g : Bool → ℝ
  hash_eq : h.hash x = H
  given : L.Given (h.arg x) (h.table · x) input M₀
  op : ∀ U φ, onWires L.qubit U *ᵥ lift φ = lift (U *ᵥ φ)
  clean : ∀ φ, Clean L.blank (lift φ)
  exit : ∀ M φ, Changes (cells L.own) M₀ M → out.yields M (lift φ) (g (M L.hit) * normSq φ)

namespace Trial
variable {L h} {H : Hash} {input : ℕ → Bool} {out : Claim Array Qubit} (T : L.Trial h H input out)

/-- The invariant between two lines of the attacker. -/
structure Ready (s : Record) (M : Memory Array) : Prop where
  changes : Changes (cells L.own) T.M₀ M
  state : Keeps L.state (h.state T.x s) M
  hit : M L.hit = false

/-- The claim `V` says what the attacker's run from the line `l` and the memory `m` is worth. -/
def Right (V : Claim Array Qubit) (t : ℕ) (l : Option A.Line) (m : Memory A.Array) : Prop :=
  ∀ s M φ, T.Ready s M → L.view M = m → V.yields M (T.lift φ) (T.g false * normSq φ + (T.g true - T.g false) *
    A.caughtFrom (h.world T.x) (h.marks T.x) (h.target T.x) (h.table h.input T.x) t l m s φ)

theorem proj (E : (A.Qubit → Bool) → Prop) (φ) :
    proj (fun z => E (z ∘ L.qubit)) *ᵥ T.lift φ = T.lift (proj E *ᵥ φ) := by
  rw [← T.op, Shared.Quantum.proj, Shared.Quantum.proj, onWires_diagonal]

theorem Ready.keeps {T : L.Trial h H input out} {s M} (ready : T.Ready s M) :
    Keeps (β := α × σ) (Sum.elim L.arg L.state) (h.arg T.x, h.state T.x s) M :=
  Sum.rec (T.given.changes ready.changes).1 ready.state

end Trial

/-- In `k` steps from the claim `V₀`, the line `l` of the attacker is carried out. -/
structure Simulates (l : A.Line) (k : ℕ) (H : Hash) (input : ℕ → Bool) (V₀ : Claim Array Qubit)
    (V : Option A.Line → Claim Array Qubit) : Prop where
  halts : ∀ M t, (∀ M', Changes (cells L.own) M M' → (V none).halts M' t) →
    (∀ y M', Changes (cells L.own) M M' →
      L.view M' = (A.instr l).effect (contents (L.place h.input) input M) y (L.view M) →
        (V (A.after l (L.view M))).halts M' t) → V₀.halts M (k + t)
  right : ∀ (T : L.Trial h H input (V none)) t m,
    (∀ y, T.Right (V (A.after l m)) t (A.after l m) ((A.instr l).effect (h.table h.input T.x) y m)) →
      T.Right V₀ (t + 1) (some l) m

variable {L h} {l : A.Line} {k k' : ℕ} {H : Hash} {input : ℕ → Bool} {V₀ V' : Claim Array Qubit}
  {V : Option A.Line → Claim Array Qubit}

theorem Simulates.mono (sim : L.Simulates h l k H input V₀ V) (le : k ≤ k') : L.Simulates h l k' H input V₀ V :=
  ⟨fun M t exit rest => V₀.mono (sim.halts M t exit rest) (by omega), sim.right⟩

theorem Simulates.jump (sim : L.Simulates h l k H input V' V)
    (jump : Follows (.jump L.hit none) H input V₀ fun b => bif b then V none else V') :
    L.Simulates h l (1 + k) H input V₀ V := by
  refine ⟨fun M t exit rest => Nat.add_assoc .. ▸ jump.halts M (k + t) fun _ => ?_,
    fun T t m rest s M φ ready eq => jump.deterministic trivial ?_⟩
  · simp only [Instr.jumps]
    cases M L.hit
    exacts [sim.halts M t exit rest, (V none).mono (exit M .refl) (by omega)]
  · simp only [Instr.jumps, ready.hit]
    exact sim.right T t m rest s M φ ready eq

omit [Fintype Qubit] [DecidableEq Qubit] in
theorem effect_head {o : Instr Query A.Line A.Array A.Qubit} (elementary : o.operation = .elementary) (input y M) :
    L.view ((L.head h o).effect input y M) = o.effect (contents (L.place h.input) input M) y (L.view M) ∧
      Changes (cells fun a => L.own (.attacker a)) M ((L.head h o).effect input y M) := by
  classical
  have one (c : Cell A.Array) (b : Bool) : L.view (update M (L.cell c) b) = update (L.view M) c b ∧
      Changes (cells fun a => L.own (.attacker a)) M (update M (L.cell c) b) :=
    ⟨funext fun d => by simp [view, update_apply, Prod.ext_iff],
      fun d hd => update_of_ne (fun eq : d = L.cell c => hd ⟨c.1, (congrArg Prod.fst eq).symm⟩) b M⟩
  cases o with
  | input r c => simp only [head]; cases L.place h.input <;> exact one c _
  | store a r c => exact one (a, r.address (L.view M)) _
  | not c | cnot _ c | toffoli _ _ c | load _ _ c | coin c | measure _ c => exact one c _
  | jump | gate => exact ⟨rfl, .refl⟩
  | _ => cases elementary

theorem _root_.EKEM.Program.caughtFrom_elementary (elementary : (A.instr l).operation = .elementary) (H : Hash)
    {W Z target t m s φ} : A.caughtFrom W Z target input (t + 1) (some l) m s φ =
      (A.instr l).weight * ∑ b, A.caughtFrom W Z target input t (A.after l m)
        ((A.instr l).effect input ((A.instr l).outcome H m b) m) s ((A.instr l).act H b φ) := by
  rw [Program.caughtFrom]
  generalize A.instr l = o at elementary
  cases o <;> cases elementary <;> simp only [Instr.weight, Instr.outcome, Instr.act, Fintype.sum_bool] <;> ring

theorem simulates_elementary (elementary : (A.instr l).operation = .elementary)
    (step : Follows (L.head h (A.instr l)) H input V₀ fun b => bif b then V (A.instr l).target else V (A.next l)) :
    L.Simulates h l 1 H input V₀ V := by
  have same (M b) : (L.head h (A.instr l)).jumps M = (A.instr l).jumps (L.view M) ∧
      (L.head h (A.instr l)).outcome H M b = (A.instr l).outcome H (L.view M) b ∧
      (L.head h (A.instr l)).weight = (A.instr l).weight := by
    generalize A.instr l = o at elementary
    cases o with
    | input => simp only [head]; cases L.place h.input <;> exact ⟨rfl, rfl, rfl⟩
    | hash | superposedHash | ask => cases elementary
    | _ => exact ⟨rfl, rfl, rfl⟩
  have after (M) : (bif (L.head h (A.instr l)).jumps M then V (A.instr l).target else V (A.next l)) =
      V (A.after l (L.view M)) := by
    rw [A.after_eq, (same M true).1]
    cases (A.instr l).jumps (L.view M) <;> rfl
  have sub : (cells fun a => L.own (.attacker a)) ⊆ cells L.own := fun _ ⟨_, eq⟩ => ⟨_, eq⟩
  have effect := effect_head (L := L) (h := h) elementary input
  refine ⟨fun M t _ rest => ?_, ?_⟩
  · simpa only [price, operation_head, solverSteps] using
      step.halts M t fun y => after M ▸ rest y _ ((effect y M).2.mono sub) (effect y M).1
  · rintro T t _ rest s M φ ready rfl
    have act (b) : (L.head h (A.instr l)).act H b (T.lift φ) = T.lift ((A.instr l).act H b φ) := by
      clear step same after effect rest
      generalize A.instr l = o at elementary
      cases o with
      | input => simp only [head]; cases L.place h.input <;> rfl
      | gate g => exact (congrArg (· *ᵥ _) (g.op_relabel _)).trans (T.op _ _)
      | measure q _ => exact T.proj (· q = b) φ
      | superposedHash => cases elementary
      | _ => rfl
    have next (y) : T.Ready s ((L.head h (A.instr l)).effect input y M) :=
      ⟨ready.changes.trans ((effect y M).2.mono sub), fun j =>
        ((effect y M).2 _ (by simp [cells])).trans (ready.state j),
        ((effect y M).2 _ (by simp [cells])).trans ready.hit⟩
    have each (b) := rest ((A.instr l).outcome H (L.view M) b) s _ ((A.instr l).act H b φ) (next _)
      ((effect ((A.instr l).outcome H (L.view M) b) M).1.trans (by rw [(T.given.changes ready.changes).2]))
    refine (congrArg (V₀.yields M _) ?_).mp (step.yields M (T.lift φ) _ fun b => by
      rw [after, act, (same M b).2.1]
      exact each b)
    rw [(same M true).2.2, A.caughtFrom_elementary elementary H, ← (A.instr l).sum_normSq_act H φ]
    simp only [Fintype.sum_bool]
    ring

end Cage
end EKEM.Machine
