import Superlinear.Wires.History

/-! # A circuit of channels on two qubits is a wired circuit

Cut the line of each qubit at every gate that acts on it. The pieces are the wires, and each is read at most once. A
gate on fewer than two qubits is filled up with constants, which pass through it unchanged. -/

noncomputable section
namespace Superlinear
open Complexity Shared.Quantum Wires Function

namespace Wires
variable {In Out : Type} {a s : ℕ}

/-- The number of gates that have run when the wire is written. -/
def birth : QWire In a s → ℕ
  | .gate g _ => g + 1
  | _ => 0

/-- The qubits on which each of `s` gates acts, and the side of the gate on which each of them enters and leaves. -/
structure Placement (In : Type) (a s : ℕ) : Type where
  arity : Fin s → ℕ
  qubit : ∀ g, Fin (arity g) ↪ In ⊕ Fin a
  side : ∀ g, Fin (arity g) ↪ Fin 2

namespace Placement
variable (P : Placement In a s)

/-! ## The pieces of a line -/

/-- The wire that carries a qubit when `t` gates have run. -/
def wireAt : ℕ → In ⊕ Fin a → QWire In a s
  | 0 => Sum.elim .input .advice
  | t + 1 => if h : t < s then extend (P.qubit ⟨t, h⟩) (.gate ⟨t, h⟩ ∘ P.side ⟨t, h⟩) (wireAt t) else wireAt t

theorem wireAt_succ (g : Fin s) : P.wireAt (g + 1) = extend (P.qubit g) (.gate g ∘ P.side g) (P.wireAt g) :=
  dite_eq_left g.is_lt

theorem wireAt_qubit (g j) : P.wireAt (g.val + 1) (P.qubit g j) = .gate g (P.side g j) := by
  rw [wireAt_succ, (P.qubit g).injective.extend_apply, comp_apply]

theorem same_or_touched (t k) : P.wireAt (t + 1) k = P.wireAt t k ∨ ∃ g j, g.val = t ∧ P.qubit g j = k := by
  refine or_iff_not_imp_right.2 fun untouched => ?_
  rw [wireAt]
  split_ifs with h
  exacts [extend_apply' _ _ _ fun ⟨j, same⟩ => untouched ⟨_, j, rfl, same⟩, rfl]

theorem birth_le (t k) : birth (P.wireAt t k) ≤ t := by
  induction t with
  | zero => cases k <;> exact le_rfl
  | succ t ih =>
    obtain same | ⟨g, j, rfl, rfl⟩ := P.same_or_touched t k
    exacts [same ▸ Nat.le_succ_of_le ih, (congrArg birth (P.wireAt_qubit g j)).le]

/-- A wire belongs to one qubit. -/
theorem qubit_eq {t t' k k'} (same : P.wireAt t k = P.wireAt t' k') : k = k' := by
  let line : QWire In a s → In ⊕ Fin a
    | .input i => .inl i
    | .constant _ => k
    | .advice j => .inr j
    | .gate g i => extend (P.side g) (P.qubit g) (fun _ => k) i
  have belongs (t l) : line (P.wireAt t l) = l := by
    induction t with
    | zero => cases l <;> rfl
    | succ t ih =>
      obtain same | ⟨g, j, rfl, rfl⟩ := P.same_or_touched t l
      · rwa [same]
      · exact (congrArg line (P.wireAt_qubit g j)).trans ((P.side g).injective.extend_apply ..)
  rw [← belongs t k, same, belongs]

/-- A wire ends at the gate that reads it. -/
theorem le_of_read {g j t k} (same : P.wireAt g.val (P.qubit g j) = P.wireAt t k) : t ≤ g := by
  obtain rfl := P.qubit_eq same
  have younger (t) (later : g.val + 1 ≤ t) : g.val < birth (P.wireAt t (P.qubit g j)) := by
    induction t, later using Nat.le_induction with
    | base => rw [wireAt_qubit]; exact Nat.lt_succ_self _
    | succ t later ih =>
      obtain same | ⟨g', j', rfl, same⟩ := P.same_or_touched t (P.qubit g j)
      · rwa [same]
      · rw [← same, wireAt_qubit]; exact Nat.lt_succ_of_lt later
  exact not_lt.1 fun later => not_le.2 (younger t later) (same ▸ P.birth_le _ _)

/-- And it ends nowhere else. -/
theorem wireAt_of_unread {t k} (unread : ∀ g j, P.wireAt g.val (P.qubit g j) ≠ P.wireAt t k) {t'} (later : t ≤ t') :
    P.wireAt t' k = P.wireAt t k := by
  induction t', later using Nat.le_induction with
  | base => rfl
  | succ t' _ ih =>
    obtain same | ⟨g, j, rfl, rfl⟩ := P.same_or_touched t' k
    exacts [same.trans ih, (unread g j ih).elim]

/-! ## The circuit -/

def reads (g : Fin s) : Fin 2 → QWire In a s := extend (P.side g) (P.wireAt g ∘ P.qubit g) fun _ => .constant false

theorem reads_side (g j) : P.reads g (P.side g j) = P.wireAt g (P.qubit g j) := (P.side g).injective.extend_apply ..

theorem side_or_constant (g i) : (∃ j, P.side g j = i) ∨ P.reads g i = .constant false :=
  or_iff_not_imp_left.2 (extend_apply' _ _ _)

theorem last_unread (k g i) : P.reads g i ≠ P.wireAt s k := by
  obtain ⟨j, rfl⟩ | constant := P.side_or_constant g i
  · exact fun same => not_le.2 g.is_lt (P.le_of_read ((P.reads_side g j).symm.trans same))
  · suffices ∀ t, .constant false ≠ P.wireAt t k from constant ▸ this s
    intro t
    induction t with
    | zero => cases k <;> exact nofun
    | succ t ih =>
      obtain same | ⟨g, j, rfl, rfl⟩ := P.same_or_touched t k
      · rwa [same]
      · rw [wireAt_qubit]; exact nofun

variable {advice : Op (Fin a → Bool)} (density : IsDensity advice)
  {Φ : ∀ g, Op (Fin (P.arity g) → Bool) → Op (Fin (P.arity g) → Bool)} (channel : ∀ g, IsChannel (Φ g))
  (output : Out → In ⊕ Fin a)

/-- The wires between gates are quantum, and those at the ends of the lines are measured. -/
@[reducible] def circuit : WiredCircuit In Out where
  size := s
  adviceQubits := a
  advice := advice
  reads := P.reads
  channel g := onQubits (P.side g) (Φ g)
  output := P.wireAt s ∘ output
  IsClassical w := (w ∈ Set.range .input ∨ w ∈ Set.range .constant) ∨ ∀ g i, P.reads g i ≠ w
  isDensity := density
  isChannel g := Sanity.isChannel_gate ⟨_, le_rfl, _, _, channel g, rfl⟩
  reads_earlier g i g' _ same := by
    obtain ⟨j, rfl⟩ | constant := P.side_or_constant g i
    · have old := P.birth_le g (P.qubit g j)
      rwa [← reads_side, same] at old
    · cases constant.symm.trans same
  reads_once g i g' i' same quantum := by
    have notConstant : P.reads g i ≠ .constant false := fun h => quantum (.inl (.inr ⟨_, h.symm⟩))
    obtain ⟨j, rfl⟩ := (P.side_or_constant g i).resolve_right notConstant
    obtain ⟨j', rfl⟩ := (P.side_or_constant g' i').resolve_right (same ▸ notConstant)
    rw [reads_side, reads_side] at same
    obtain rfl : g = g' := Fin.ext (le_antisymm (P.le_of_read same.symm) (P.le_of_read same))
    exact ⟨rfl, congrArg _ ((P.qubit g).injective (P.qubit_eq same))⟩
  input_classical i := .inl (.inl ⟨i, rfl⟩)
  constant_classical b := .inl (.inr ⟨b, rfl⟩)
  output_classical _ := .inr (P.last_unread _)

variable [Fintype In] [DecidableEq In]

/-- In a term of the sum that agrees at the ends of the lines, so does every wire that no gate reads. -/
theorem eq_of_unread {x y z} (occurs : (P.circuit density channel output).history x s y z ≠ 0)
    (ends : y ∘ P.wireAt s = z ∘ P.wireAt s) {w} (unread : ∀ g i, P.reads g i ≠ w) : y w = z w := by
  obtain ⟨inputs, constants⟩ := WiredCircuit.sources_eq _ occurs
  have onLine (t k) (ht : t ≤ s) (same : P.wireAt t k = w) : y w = z w := by
    rw [← same, ← P.wireAt_of_unread (fun g j => by rw [← reads_side, same]; exact unread _ _) ht]
    exact congrFun ends k
  obtain i | b | j | ⟨g, i⟩ := w
  · exact congrFun inputs i
  · exact congrFun constants b
  · exact onLine 0 (.inr j) (Nat.zero_le _) rfl
  by_cases used : ∃ j, P.side g j = i
  · obtain ⟨j, rfl⟩ := used
    exact onLine _ _ g.is_lt (P.wireAt_qubit g j)
  · -- The wire carries a constant that has passed through the gate.
    have passes := WiredCircuit.factor_ne_zero _ occurs g
    simp only [WiredCircuit.factor, ite_eq_left g.is_lt, onQubits_dyad _ (channel g), written_apply,
      ite_ne_right_iff] at passes
    refine (passes.1.1 i used).trans (Eq.trans ?_ (passes.1.2 i used).symm)
    rw [comp_apply, comp_apply, (P.side_or_constant g i).resolve_left used]
    exact congrFun constants false

theorem simulates : (P.circuit density channel output).Simulates advice (fun g => onQubits (P.qubit g) (Φ g)) output
    fun t y => y ∘ P.wireAt t where
  start x := congrArg (relabel · advice) (funext fun u => funext fun k => by cases k <;> rfl)
  isChannel g := Sanity.isChannel_gate ⟨_, le_rfl, _, _, channel g, rfl⟩
  step g y z _ := by
    have before (y : QWire In a s → Bool) : (y ∘ P.reads g) ∘ P.side g = (y ∘ P.wireAt g) ∘ P.qubit g :=
      funext fun j => congrArg y (P.reads_side g j)
    have after (p y) : overwrite ((P.circuit density channel output).writes g) p y ∘ P.wireAt (g + 1) =
        overwrite (P.qubit g) (p ∘ P.side g) (y ∘ P.wireAt g) := by
      refine (eq_overwrite_iff ..).2 ⟨fun k outside => ?_, funext fun j => ?_⟩
      · rw [comp_apply, wireAt_succ, extend_apply' _ _ _ outside]
        exact overwrite_of_notMem _ _ _ fun ⟨_, same⟩ =>
          Nat.not_succ_le_self _ ((congrArg birth same).trans_le (P.birth_le g k))
      · rw [comp_apply, comp_apply, wireAt_qubit]
        exact overwrite_apply ..
    simp only [onQubits_dyad _ (channel g), written, expand_expand, dyad_expand, before, after, overwrite_comp]
  measured x y z occurs := by
    refine ⟨fun ends w measured => ?_, fun agree => funext fun k => agree _ (.inr (P.last_unread k))⟩
    obtain ⟨inputs, constants⟩ := WiredCircuit.sources_eq _ occurs
    obtain (⟨i, rfl⟩ | ⟨b, rfl⟩) | unread := or_self_right.1 measured
    exacts [congrFun inputs i, congrFun constants b, P.eq_of_unread density channel output occurs ends unread]
  output _ := rfl

end Placement
end Wires

theorem HasChannelCirc.hasWiredCirc {α β : Type} [Bits α] [Bits β] {f : α → Law β} {s : ℕ}
    (h : HasChannelCirc 2 f s) : HasWiredCirc f s := by
  classical
  letI := Fintype.ofFinite (Idx α)
  obtain ⟨a, advice, gates, output, density, small, size, outcome⟩ := h
  choose arity few qubit Φ channel acts using fun g : Fin gates.length => small _ (gates.get_mem g)
  let P : Placement (Idx α) a gates.length := ⟨arity, qubit, fun g => Fin.castLEEmb (few g)⟩
  refine ⟨P.circuit density channel output, size, fun x E => ?_⟩
  have same : (List.ofFn fun g => onQubits (P.qubit g) (Φ g)) = gates := by rw [← funext acts, List.ofFn_get]
  rw [outcome, (P.simulates density channel output).prob_eq, same]

end Superlinear
