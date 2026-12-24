import TwoWeak.Programs.Simulates

/-!
# The oracles of a product

This is Lemma 8.4 for uniform algorithms: a machine that simulates each of polynomially many elements also simulates their
product. For functions and unitaries, an oracle of the product is the product of the same oracle for the factors, in the same or
in the reverse order. Permutations are evaluated one after the other, and the intermediate values are erased.
-/

noncomputable section
namespace TwoWeak.Programs
open Complexity Function Matrix Shared.Quantum
open Equiv (Perm)
variable {N : Type} {G : ℕ → Type} {n ℓ : ℕ → ℕ}

/-! ## Access models that a machine can use -/

/-- There are finitely many oracles, which are unitary and act on a computable number of qubits. -/
structure IsUniformAccess (A : ∀ κ, Access N (G κ)) : Prop where
  finite : Finite N
  arity : ∀ m, PolyTime fun κ => (A κ).arity m
  unitary : ∀ κ, (A κ).HasUnitaryOracles

instance : Fintype Form := derive_fintype% Form

instance : Fintype UnitaryOracle := derive_fintype% UnitaryOracle

theorem isUniformAccess_unitary (S : Set UnitaryOracle) (hn : PolyTime n) : IsUniformAccess fun κ => unitaryAccess S (n κ) :=
  ⟨inferInstance, fun m => ((PTime.const m.1.controls.val).addNat hn.ptime).polyTime,
    fun _ => hasUnitaryOracles_unitaryAccess _ _⟩

theorem isUniformAccess_permutation (sides : Sides) (hn : PolyTime n) : IsUniformAccess fun κ => permutationAccess sides (n κ) :=
  ⟨inferInstance, fun _ => by cases sides <;> simp only [permutationAccess] <;> polytime,
    fun _ => hasUnitaryOracles_permutationAccess _ _⟩

theorem isUniformAccess_function (hn : PolyTime n) (hℓ : PolyTime ℓ) : IsUniformAccess fun κ => functionAccess (n κ) (ℓ κ) :=
  ⟨inferInstance, fun _ => (hn.ptime.addNat hℓ.ptime).polyTime, fun _ => hasUnitaryOracles_functionAccess _ _⟩

theorem isUniformAccess_functionGroup (hn : PolyTime n) (hℓ : PolyTime ℓ) :
    IsUniformAccess fun κ => functionGroupAccess (n κ) (ℓ κ) := isUniformAccess_function hn hℓ

/-! ## Products -/

/-- A machine that simulates `g x` for every `x` also simulates their product over any list that it can write. -/
def SimulatesProducts [∀ κ, Group (G κ)] (A : ∀ κ, Access N (G κ)) : Prop :=
  ∀ {α Name : Type} [Coded Name] {e : α → Tree} {E : α → Env Name} {X : α → Type} [∀ a, Coded (X a)] {κ : α → ℕ}
    (g : ∀ a, X a → G (κ a)) {l : ∀ a, List (X a)}, PTime e κ → PTime e l →
    (Simulates (ext e X) (fun p => E p.1) (fun p => A (κ p.1)) fun p => g p.1 p.2) →
    Simulates e E (fun a => A (κ a)) fun a => ((l a).map (g a)).prod

open Classical in
/-- Each oracle for a unitary keeps products or reverses them. -/
theorem oracle_listProd {S : Set UnitaryOracle} {n : ℕ} (m : S) (l : List (Unitary n)) : (unitaryAccess S n).oracle l.prod m =
    ((if m.1.form = .plain ∨ m.1.form = .conjugate then l else l.reverse).map ((unitaryAccess S n).oracle · m)).prod := by
  obtain ⟨⟨form, controls⟩, _⟩ := m
  have conjugate (U V : Op (Block n)) : (U * V).map star = U.map star * V.map star := Matrix.map_mul (f := starRingEnd ℂ)
  induction l with
  | nil => cases form <;> simp [Form.of, controlled_one, onQubits_one]
  | cons U l ih =>
    cases form <;>
      simp only [reduceCtorEq, or_false, or_true, ↓reduceIte, List.reverse_cons, List.map_cons, List.map_append, List.map_nil,
        List.prod_cons, List.prod_append, List.prod_nil, mul_one] at ih ⊢ <;>
      rw [← ih, ← onQubits_mul, controlled_mul] <;>
      refine congrArg (onQubits <| controlled ·) (funext fun c => ?_) <;>
      split_ifs <;> simp [Form.of, conjugate]

theorem simulatesProducts_unitary (S : Set UnitaryOracle) (hn : PolyTime n) :
    SimulatesProducts fun κ => unitaryAccess S (n κ) := by
  intro α Name _ e E X _ κ g l hκ hl h m
  have qubits : Listed e fun a => Fin (m.1.controls + n (κ a)) := .fin ((PTime.const _).addNat (hn.call hκ))
  have inOrder {l : ∀ a, List (X a)} (hl : PTime e l) :
      Runs e E fun a => ((l a).map fun x => (unitaryAccess S (n (κ a))).oracle (g a x) m).prod := .listProd (h m) hl qubits
  refine .congr ?_ fun a => oracle_listProd m _
  split_ifs <;> simp only [← List.map_reverse, List.map_map]
  exacts [inOrder hl, inOrder hl.reverse]

theorem simulatesProducts_permutation (sides : Sides) (hn : PolyTime n) :
    SimulatesProducts fun κ => permutationAccess sides (n κ) := by
  intro α Name _ e E X _ κ g l hκ hl h
  have length := hn.call hκ
  obtain ⟨forward, backward⟩ := (simulates_permutation_iff length.weaken).1 h
  refine (simulates_permutation_iff length).2 ⟨?_, fun two => ?_⟩
  · refine (Computes.foldr (e := e) (E := E) (f := fun a x => g a x) forward hl (.fin length)).congr fun a y => ?_
    induction l a <;> simp [*]
  · refine (Computes.foldr (e := e) (E := E) (f := fun a x => (g a x).symm) (backward two) hl.reverse (.fin length)).congr
      fun a y => ?_
    rw [List.foldr_reverse]
    induction l a generalizing y with
    | nil => rfl
    | cons x l ih => exact ih _

theorem simulatesProducts_functionGroup (hn : PolyTime n) (hℓ : PolyTime ℓ) :
    SimulatesProducts fun κ => functionGroupAccess (n κ) (ℓ κ) := by
  intro α Name _ e E X _ κ g l hκ hl h
  have inputs := hn.call hκ
  have outputs := hℓ.call hκ
  exact (simulates_function_iff inputs outputs).2 <| .listSum (f := fun a x => (g a x).toAdd)
    ((simulates_function_iff inputs.weaken outputs.weaken).1 h) hl (.fin inputs) (.fin outputs)

end TwoWeak.Programs
