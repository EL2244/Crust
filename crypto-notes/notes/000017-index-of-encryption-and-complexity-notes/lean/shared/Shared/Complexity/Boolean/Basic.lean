import Mathlib
import Shared.Complexity.Definitions.Circuit

/-!
# First facts about circuits

The equation that the value of a gate satisfies, induction over the levels of a circuit, and the circuit that is given
by any finite acyclic graph of gates.
-/

noncomputable section

namespace Complexity

variable {ι κ : Type}

/-- The bit on a wire, given the inputs and the values of the gates. -/
@[simp] def Source.value {s : ℕ} (x : ι → Bool) (v : Fin s → Bool) : Source ι s → Bool
  | .input i => x i
  | .const b => b
  | .gate j => v j

/-- A wire is an input, a constant or a gate. -/
def Source.equivSum (ι : Type) (s : ℕ) : Source ι s ≃ ι ⊕ Bool ⊕ Fin s where
  toFun | .input i => .inl i | .const b => .inr (.inl b) | .gate j => .inr (.inr j)
  invFun := Sum.elim .input (Sum.elim .const .gate)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance [Fintype ι] (s : ℕ) : Fintype (Source ι s) := .ofEquiv _ (Source.equivSum ι s).symm

theorem Source.card [Fintype ι] (s : ℕ) : Fintype.card (Source ι s) = Fintype.card ι + 2 + s := by
  simp [Fintype.card_congr (Source.equivSum ι s), Nat.add_assoc]

namespace Circuit

/-- The bit on a wire of the circuit, on the input `x`. -/
abbrev wire (C : Circuit ι κ) (x : ι → Bool) (w : Source ι C.size) : Bool := w.value x (C.value x)

/-- The equation of a gate. -/
theorem value_eq (C : Circuit ι κ) (x : ι → Bool) (j : Fin C.size) :
    C.value x j = (C.gate j).fn fun a => C.wire x (C.arg j a) := by
  rw [value]
  congr 1
  funext a
  split <;> simp [*]

theorem eval_eq (C : Circuit ι κ) (x : ι → Bool) (k : κ) : C.eval x k = C.wire x (C.out k) := by
  unfold eval
  split <;> simp [*]

theorem wires_eq_sum (C : Circuit ι κ) : C.wires = ∑ j, (C.gate j).arity := List.sum_ofFn

/-- Induction over the gates: a gate may assume the claim for the gates that it reads. -/
theorem gate_induction (C : Circuit ι κ) {P : Fin C.size → Prop}
    (step : ∀ j, (∀ a i, C.arg j a = .gate i → P i) → P j) (j : Fin C.size) : P j :=
  step j fun a i h => have := C.acyclic j a i h; gate_induction C step i
termination_by j.val

/-- The values of the gates are the only solution of their equations. -/
theorem value_unique (C : Circuit ι κ) (x : ι → Bool) {v : Fin C.size → Bool}
    (h : ∀ j, v j = (C.gate j).fn fun a => (C.arg j a).value x v) : C.value x = v := by
  refine funext (C.gate_induction fun j ih => ?_)
  rw [value_eq, h j]
  congr 1
  funext a
  cases e : C.arg j a
  exacts [rfl, rfl, ih a _ e]

theorem depthAtMost_iff {C : Circuit ι κ} {d : ℕ} : C.DepthAtMost d ↔
    ∃ level : Fin C.size → ℕ, (∀ j, level j < d) ∧ ∀ j a i, C.arg j a = .gate i → level i < level j :=
  ⟨fun ⟨l, h⟩ => ⟨fun j => l j, fun j => (l j).2, h⟩, fun ⟨l, lt, h⟩ => ⟨fun j => ⟨l j, lt j⟩, h⟩⟩

theorem DepthAtMost.mono {C : Circuit ι κ} {d d' : ℕ} (h : C.DepthAtMost d) (le : d ≤ d') : C.DepthAtMost d' :=
  let ⟨l, lt, h⟩ := depthAtMost_iff.1 h
  depthAtMost_iff.2 ⟨l, fun j => (lt j).trans_le le, h⟩

theorem depthAtMost_size (C : Circuit ι κ) : C.DepthAtMost C.size := ⟨id, C.acyclic⟩

/-- Induction over the levels. Here `P h w` is a claim about a wire `w` of depth at most `h`. -/
theorem DepthAtMost.induction {C : Circuit ι κ} {d : ℕ} (hd : C.DepthAtMost d) {P : ℕ → Source ι C.size → Prop}
    (input : ∀ h i, P h (.input i)) (const : ∀ h b, P h (.const b))
    (gate : ∀ h j, (∀ a, P h (C.arg j a)) → P (h + 1) (.gate j)) (w : Source ι C.size) : P d w := by
  obtain ⟨level, lt, below⟩ := depthAtMost_iff.1 hd
  have key (h : ℕ) : ∀ w, (∀ j, w = .gate j → level j < h) → P h w := by
    induction h with
    | zero => rintro (i | b | j) hw; exacts [input _ i, const _ b, absurd (hw j rfl) (Nat.not_lt_zero _)]
    | succ h ih =>
      rintro (i | b | j) hw
      exacts [input _ i, const _ b,
        gate h j fun a => ih _ fun i e => (below j a i e).trans_le (Nat.le_of_lt_succ (hw j rfl))]
  exact key d w fun j _ => lt j

/-- A finite set can be listed in the order of any function to the natural numbers. -/
theorem exists_listing {V : Type} [Fintype V] (level : V → ℕ) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ u v, level u < level v → e u < e v := by
  let f := level ∘ (Fintype.equivFin V).symm
  exact ⟨(Fintype.equivFin V).trans (Tuple.sort f).symm, fun u v h => (Tuple.monotone_sort f).reflect_lt (by simpa [f] using h)⟩

/-- **Any finite acyclic graph of gates is a circuit.** The gates are indexed by any finite type, each reads gates of
lower `level`, and `val` is a solution of their equations. -/
theorem exists_of_graph {V : Type} [Fintype V] (gate : V → Gate) (arg : ∀ v, Fin (gate v).arity → ι ⊕ Bool ⊕ V)
    (out : κ → ι ⊕ Bool ⊕ V) (level : V → ℕ) (below : ∀ v a u, arg v a = .inr (.inr u) → level u < level v)
    (val : (ι → Bool) → V → Bool) (eq : ∀ x v, val x v = (gate v).fn fun a => (arg v a).elim x (Sum.elim id (val x))) :
    ∃ (C : Circuit ι κ) (e : Fin C.size ≃ V), C.size = Fintype.card V ∧ (∀ j, C.gate j = gate (e j)) ∧
      C.wires = ∑ v, (gate v).arity ∧ (∀ d, (∀ v, level v < d) → C.DepthAtMost d) ∧
      C.eval = fun x k => (out k).elim x (Sum.elim id (val x)) := by
  obtain ⟨e, mono⟩ := exists_listing level
  let src : ι ⊕ Bool ⊕ V → Source ι (Fintype.card V) := Sum.elim .input (Sum.elim .const fun v => .gate (e v))
  have lower (j a i) (h : src (arg (e.symm j) a) = .gate i) : level (e.symm i) < level (e.symm j) := by
    refine below _ a _ ?_
    generalize arg (e.symm j) a = w at h
    rcases w with _ | _ | u <;> cases h
    simp
  let C : Circuit ι κ := ⟨Fintype.card V, fun j => gate (e.symm j), fun j a => src (arg _ a), fun k => src (out k),
    fun j a i h => by simpa using mono _ _ (lower j a i h)⟩
  have read (x w) : (src w).value x (fun j => val x (e.symm j)) = w.elim x (Sum.elim id (val x)) := by
    rcases w with _ | _ | _ <;> simp [src]
  have value (x) : C.value x = fun j => val x (e.symm j) :=
    C.value_unique x fun j => (eq x _).trans (congrArg _ (funext fun a => (read x _).symm))
  refine ⟨C, e.symm, rfl, fun _ => rfl, C.wires_eq_sum.trans (Equiv.sum_comp e.symm fun v => (gate v).arity),
    fun d h => depthAtMost_iff.2 ⟨fun j => level (e.symm j), fun _ => h _, lower⟩, ?_⟩
  funext x k
  rw [eval_eq, wire, value]
  exact read x _

end Circuit

end Complexity
