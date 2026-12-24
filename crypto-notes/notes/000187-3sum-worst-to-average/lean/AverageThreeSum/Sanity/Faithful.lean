import AverageThreeSum.Definitions.Problems

/-!
# Writing loses nothing

Different values are written as different strings. So an algorithm sees all of its input, and its output determines its
answer. There is one instance here for each instance of `Written` in the definitions.
-/

namespace AverageThreeSum
open Function

class Faithful (X : Type) [Written X] : Prop where
  injective : Injective (write : X → _)

variable {X Y : Type} [Written X] [Written Y] [Faithful X] [Faithful Y] {n u v : ℕ}

/-- A circuit does not confuse two values. -/
theorem wires_injective : Injective (wires : X → _) :=
  fun _ _ same => Faithful.injective (Vector.ext fun i lt => congrFun same ⟨i, lt⟩)

/-- Nor does a program. -/
theorem cells_injective : Injective (cells : X → _) :=
  fun _ _ same => Faithful.injective (Vector.toList_inj.1 ((List.map_inj_right (by decide)).1 same))

private theorem eq_of_binary_eq (hu : u ≤ n) (hv : v ≤ n) (same : binary n u = binary n v) : u = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases lt_or_ge i n.size with inside | beyond
  · simpa [binary] using congrArg (·[i]) same
  · have short : n < 2 ^ i := Nat.size_le.1 beyond
    rw [Nat.testBit_lt_two_pow (hu.trans_lt short), Nat.testBit_lt_two_pow (hv.trans_lt short)]

instance : Faithful Bool := ⟨fun _ _ same => congrArg (fun v : Vector Bool 1 => v[0]) same⟩

instance : Faithful (Fin n) := ⟨fun i j same => Fin.ext (eq_of_binary_eq (by omega) (by omega) same)⟩

instance [NeZero n] : Faithful (ZMod n) := ⟨fun y z same =>
  ZMod.val_injective n (eq_of_binary_eq (Nat.le_sub_one_of_lt y.val_lt) (Nat.le_sub_one_of_lt z.val_lt) same)⟩

instance : Faithful (Bounded n) := ⟨fun y z same => by
  have := abs_le.1 y.2
  have := abs_le.1 z.2
  have := eq_of_binary_eq (by omega) (by omega) same
  exact Subtype.ext (by omega)⟩

instance : Faithful (X × Y) := ⟨fun _ _ same =>
  Prod.ext (Faithful.injective (Vector.append_inj same).1) (Faithful.injective (Vector.append_inj same).2)⟩

instance : Faithful (Fin n → X) := ⟨fun x y same => funext fun i => Faithful.injective <| by
  simpa using congrArg (·[i.val]) (Vector.eq_iff_flatten_eq.2 same)⟩

instance {p : X → Prop} : Faithful {x // p x} := ⟨fun _ _ same => Subtype.ext (Faithful.injective same)⟩

instance : Faithful (Option X) := by
  have flag (x : X) : Vector.replicate (1 + Written.length X) false ≠ #v[true] ++ write x := fun same => by
    simpa [Vector.getElem_append] using congrArg (·[0]) same
  exact ⟨fun
    | none, none, _ => rfl
    | none, some y, same => (flag y same).elim
    | some x, none, same => (flag x same.symm).elim
    | some _, some _, same => congrArg some (Faithful.injective (Vector.append_inj same).2)⟩

instance {k : ℕ} : Faithful (Pair k → X) := ⟨fun w w' same => funext fun ⟨(p, p'), lt⟩ => by
  simpa [show p < p' from lt] using congrFun₂ (Faithful.injective (X := Fin k → Fin k → Option X) same) p p'⟩

/-! ## The types in the statements -/

/-- The entries of lists and graphs are integers, residues or bit vectors. -/
theorem faithful_entries (W P m : ℕ) [NeZero P] :
    Faithful (Bounded W) ∧ Faithful (ZMod P) ∧ Faithful (Fin m → ZMod 2) := by
  and_intros <;> infer_instance

/-- An input is a list, a list with a target, three lists, a graph with `k` parts or a directed graph. -/
theorem faithful_inputs (k n : ℕ) :
    Faithful (Fin n → X) ∧ Faithful ((Fin n → X) × X) ∧ Faithful (Fin 3 → Fin n → X) ∧
      Faithful (Pair k → Fin n → Fin n → X) ∧ Faithful (Fin n → Fin n → Option X) := by
  and_intros <;> infer_instance

/-- An output is a verdict, a verdict for each edge, a table of distances, a triple, a list of triples or a clique. -/
theorem faithful_outputs (k n W : ℕ) :
    Faithful Bool ∧ Faithful (Fin n → Fin n → Bool) ∧ Faithful (Fin n → Fin n → Option (Bounded W)) ∧
      Faithful (Option (Triple n)) ∧ Faithful (Fin k → Option (Triple n)) ∧ Faithful (Option (Fin k → Fin n)) := by
  and_intros <;> infer_instance

end AverageThreeSum
