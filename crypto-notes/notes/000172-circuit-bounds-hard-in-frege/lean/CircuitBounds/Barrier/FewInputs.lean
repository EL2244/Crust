import CircuitBounds.Seeded.Descriptions
import Shared.Complexity.Math.ListSum
/-!
# For some function, a few inputs rule out every circuit

Take any `(n + s + 2)³` inputs. There are more functions on them than there are circuits, so some `f` differs there from every
circuit. The clauses for these inputs are a small unsatisfiable part of Circuit_s(f). The paper counts more closely, and needs
only `O(s log s)` inputs.
-/
noncomputable section
namespace CircuitBounds.Barrier
open ProofSystems
open Complexity (length_flatMap_le)
variable {V I : Type} [Fintype I] {n s b : ℕ} {α : I → Input n} {f : Input n → Bool}

/-! ## Counting circuits -/

theorem values_unique (K : Circuit n s) {α : Input n} {val val' : Fin s → Bool} (right : ∀ g, K.CorrectAt α val g)
    (right' : ∀ g, K.CorrectAt α val' g) (g : Fin s) : val g = val' g := by
  have same (i) : (K.arg g i).value α val = (K.arg g i).value α val' := by
    rcases e : K.arg g i with _ | _ | a
    exacts [rfl, rfl, have := K.acyclic g i a e; values_unique K right right' a]
  rw [right g, right' g, same, same]
termination_by g.val

instance : Fintype Op := .ofList Op.all Op.mem_all

deriving instance Fintype for Node

theorem card_op : Fintype.card Op = 3 := rfl

theorem card_node : Fintype.card (Node n s) = n + s + 2 := by
  simp [← Fintype.card_congr (proxy_equiv% (Node n s)), add_comm]

theorem exists_unsatisfiable_on (pos : 0 < s) (distinct : Function.Injective α)
    (many : (3 * (n + s + 2) ^ 2) ^ s < 2 ^ Fintype.card I) : ∃ f, ¬(formulaOn α s f).Satisfiable := by
  classical
  by_contra! easy
  choose K right using fun y : I → Bool => description_of_satisfiable (easy fun β => ∃ k, α k = β ∧ y k)
  have injective : Function.Injective fun y => ((K y).type, (K y).arg) := fun y y' same => funext fun k => by
    obtain ⟨types, args⟩ := Prod.mk.inj same
    let last : Fin s := ⟨s - 1, by omega⟩
    have output (y) : (K y).val (α k) last = y k :=
      ((right y k last).2 (Nat.sub_add_cancel pos)).trans (by simp [distinct.eq_iff])
    rw [← output y, ← output y']
    refine values_unique _ (fun g => (right y k g).1) (fun g => ?_) last
    rw [Circuit.CorrectAt, types, args]
    exact (right y' k g).1
  exact many.not_ge (by simpa [card_op, card_node, mul_pow] using Fintype.card_le_of_injective _ injective)

/-! ## Counting clauses -/

theorem formulaOn_subset : formulaOn α s f ⊆ circuitFormula s f := fun _ mem => by
  refine mem_forAll.2 ((mem_forAll.1 mem).imp fun g mem => List.mem_append.2 ((List.mem_append.1 mem).imp_right fun mem => ?_))
  obtain ⟨k, mem⟩ := mem_forAll.1 mem
  exact mem_forAll.2 ⟨α k, mem⟩

theorem length_forAll_le {Φ : I → CNF V} (each : ∀ i, (Φ i).length ≤ b) : (forAll Φ).length ≤ Fintype.card I * b :=
  (length_flatMap_le fun i _ => each i).trans_eq (by simp)

theorem length_exactlyOne_le [DecidableEq V] {zs : List V} (le : zs.length ≤ b) : (exactlyOne zs).length ≤ b * b + 1 :=
  Nat.succ_le_succ <| (Nat.mul_le_mul_right b le).trans' <|
    length_flatMap_le fun _ _ => (List.length_map _).trans_le ((List.length_filter_le ..).trans le)

theorem length_formulaOn_le {M : ℕ} (nodes : n + s + 2 ≤ M) :
    (formulaOn α s f).length ≤ s * (3 * 3 + 1 + 2 * (M * M + 1) + Fintype.card I * (2 * (M * 2) + 3 * 3 + 1)) := by
  have both {Φ Ψ : CNF (Var n s)} {a b} (left : Φ.length ≤ a) (right : Ψ.length ≤ b) : (Φ ++ Ψ).length ≤ a + b :=
    List.length_append.trans_le (Nat.add_le_add left right)
  refine (length_forAll_le fun g => ?_).trans_eq (congrArg (· * _) (Fintype.card_fin s))
  have few := (length_nodesBefore_le g).trans nodes
  refine both (both (length_exactlyOne_le le_rfl) ?_) (length_forAll_le fun k => both (both ?_ ?_) (by split <;> simp))
  · exact length_forAll_le (I := Fin 2) fun i => length_exactlyOne_le (by rwa [List.length_map])
  · exact length_forAll_le (I := Fin 2) fun i =>
      (length_flatMap_le fun a _ => by cases a <;> simp [whenever, equalsNode]).trans (Nat.mul_le_mul_right 2 few)
  · exact length_flatMap_le (l := Op.all) fun op _ => by cases op <;> simp [whenever, gateClauses]

/-- **For some `f`, Circuit_s(f) has an unsatisfiable part of size polynomial in `n + s`.** -/
theorem exists_small_unsatisfiable_part {M : ℕ} (pos : 0 < s) (nodes : n + s + 2 ≤ M) (inputs : M ^ 3 ≤ 2 ^ n) :
    ∃ (f : Input n → Bool) (Ψ : CNF (Var n s)),
      Ψ ⊆ circuitFormula s f ∧ ¬Ψ.Satisfiable ∧ Ψ.length ≤ M ^ 8 ∧ Ψ.WidthAtMost (M + 1) := by
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (M ^ 3)) (β := Input n) (by simpa using inputs)
  have three : 3 ≤ M := by omega
  obtain ⟨f, hard⟩ := exists_unsatisfiable_on pos α.injective <| calc
    _ ≤ (M * M ^ 2) ^ s := by gcongr
    _ = M ^ (3 * s) := by ring
    _ < (2 ^ M) ^ (3 * s) := Nat.pow_lt_pow_left M.lt_two_pow_self (by omega)
    _ ≤ (2 ^ M) ^ (M * M) := Nat.pow_le_pow_right M.two_pow_pos (Nat.mul_le_mul three (by omega))
    _ = _ := by rw [Fintype.card_fin]; ring
  refine ⟨f, _, formulaOn_subset, hard, (length_formulaOn_le nodes).trans ?_, fun C mem => ?_⟩
  · rw [Fintype.card_fin, pow_succ' M 7]
    refine Nat.mul_le_mul (by omega) ?_
    have step (e) : 3 * M ^ e ≤ M * M ^ e := Nat.mul_le_mul_right _ three
    linarith [step 1, step 2, step 3, step 4, step 5, step 6]
  · obtain short | ⟨g, i, rfl⟩ := short_or_wires (formulaOn_subset mem)
    · omega
    · simpa using Nat.le_succ_of_le ((length_nodesBefore_le g).trans nodes)

end CircuitBounds.Barrier
