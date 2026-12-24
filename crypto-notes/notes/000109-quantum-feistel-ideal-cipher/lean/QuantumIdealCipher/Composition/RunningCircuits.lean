import QuantumIdealCipher.Composition.Inlining
import QuantumIdealCipher.Composition.Codes
import QuantumIdealCipher.Gates.EfficientOperators

/-! # A distinguisher can run a circuit

She applies its gates herself, and sends its queries to one of her interfaces. Here every string of bits in a query
register stands for a query. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {K : Type*} {Q R X Y X' Y' : Type} {N m : ℕ}

/-- Every string of bits is the layout of exactly one value. -/
abbrev FullLayout (Q : Type) [Layout Q] : Prop := Function.Bijective (Layout.bits (α := Q))

namespace FullLayout

theorem bool : FullLayout Bool :=
  ⟨fun _ _ h => congrFun h (0 : Fin 1),
    fun y => ⟨y (0 : Fin 1), funext fun i => congrArg y (Subsingleton.elim (α := Fin 1) _ i)⟩⟩

theorem word (n : ℕ) : FullLayout (Word n) :=
  Function.Bijective.comp_left (g := fun a : F2 => decide (a = 1))
    (by unfold Function.Bijective Function.Injective Function.Surjective; decide)

theorem prod [Layout Q] [Layout R] (h : FullLayout Q) (h' : FullLayout R) : FullLayout (Q × R) :=
  (Fin.appendEquiv _ _).bijective.comp (h.prodMap h')

theorem ancillas [Layout Q] (h : FullLayout Q) (m : ℕ) : FullLayout (Q × (Fin m → Bool)) := h.prod Function.bijective_id

theorem inhabited [Layout Q] (h : FullLayout Q) : Nonempty Q := (h.2 fun _ => false).nonempty

/-- A value followed by clean ancillas. -/
theorem injective_clean [Layout Q] (h : FullLayout Q) (m : ℕ) :
    Function.Injective fun x : Q => Fin.append (Layout.bits x) fun _ : Fin m => false :=
  fun _ _ same => congrArg Prod.fst ((h.ancillas m).1 (a₁ := (_, _)) (a₂ := (_, _)) same)

end FullLayout

/-! ## Queries to the first interface -/

/-- A call to `S`, on the qubits of the query. -/
def rawCall [Layout Q] (full : FullLayout Q) (S : StatefulOracle Q) (j : ℕ) : Op ((Fin (width Q) → Bool) × S.Memory) :=
  let e := (Equiv.ofBijective _ full).symm.prodCongr (.refl S.Memory)
  (S.call j).submatrix e e

variable [Fintype Q]

theorem actsOn_rawCall [Layout Q] (full : FullLayout Q) (S : StatefulOracle Q) (j : ℕ) :
    ActsOn (S.call j) (Prod.map (Equiv.ofBijective _ full).symm id) (rawCall full S j) :=
  .submatrix _ (.prodCongr _ (.refl _))

variable [DecidableEq Q] [Fintype R] [DecidableEq R]

theorem Code.performs_calls [Layout Q] (full : FullLayout Q) {S : K → StatefulOracle Q} {O : K → Op R} {code : Code}
    (below : code.Below N) (tidy : code.Tidy (width Q)) (j : ℕ) :
    Performs S O code.queries j (j + code.queries) fun k => code.withMemory N (rawCall full (S k)) j := by
  have := full.inhabited
  induction code generalizing j with
  | nil => exact .one
  | cons g code ih =>
    have rest := ih (fun g h => below g (.tail _ h)) fun g h => tidy g (.tail _ h)
    obtain ⟨_ | g, l⟩ := g
    · rw [queries_query, ← add_assoc, add_right_comm]
      refine (rest _).mul ?_
      have wires : ∃ w : Fin (width Q) ↪ Fin N, l = _ := exists_wires_iff.2 ⟨tidy _ (.head _) rfl, below _ (.head _)⟩
      simp only [dite_eq_left wires]
      exact (Performs.call.clean (Equiv.injective _) fun k => actsOn_rawCall full (S k) j).place
        (wiresEquiv wires.choose) fun _ y => actsOn_onWiresWith _ _ y.1
    · rw [queries_gate]
      exact (rest j).mul (.const (isUnitary_gate g l))

/-! ## Queries to the second interface -/

variable [Fintype X] [DecidableEq X] [Layout X] [Fintype Y] [DecidableEq Y] [Layout Y] [AddCommGroup Y]
  [Fintype X'] [DecidableEq X'] [Layout X'] [Fintype Y'] [DecidableEq Y'] [Layout Y'] [AddCommGroup Y']
  (full : FullLayout (X × Y))
include full

theorem actsOn_queryGate (f : X → Y) :
    ActsOn (standardOracle f) (Equiv.ofBijective _ full).symm (queryGate f).matrix :=
  .of_entries (Equiv.injective _) (isUnitary_standardOracle f) (isUnitary_queryGate full.1 f) <|
    full.2.forall₂.2 fun a b => by
      simp only [Equiv.ofBijective_symm_apply_apply, standardOracle, basisMap_apply, full.1.extend_apply, full.1.eq_iff]

theorem Code.performs_asks [Nonempty Q] {S : K → StatefulOracle Q} {f : K → X → Y} (code : Code) (j : ℕ) :
    Performs S (fun k => standardOracle (f k)) code.queries j j fun k => code.matrix (queryGate (f k)) N ⊗ₖ 1 := by
  induction code with
  | nil => exact .const isUnitary_one
  | cons g code rest =>
    have split (k) (A B : Op (Fin N → Bool)) : (A * B) ⊗ₖ (1 : Op (S k).Memory) = A ⊗ₖ 1 * B ⊗ₖ 1 := by
      simp [← mul_kronecker_mul]
    simp only [matrix_cons, split]
    obtain ⟨_ | g, l⟩ := g
    case some => rw [queries_gate]; exact rest.mul (.const (isUnitary_gate g l))
    rw [queries_query]
    refine rest.mul ?_
    by_cases wires : ∃ w : Fin (width (X × Y)) ↪ Fin N, l = List.ofFn fun i => (w i).val
    · simp only [Option.elim_none, show ∀ k, gateAt N (queryGate (f k)) l = _ from fun k => dite_eq_left wires]
      exact (Performs.ask.clean (Equiv.injective _) fun k => (actsOn_queryGate full (f k)).kronecker id).place
        (wiresEquiv wires.choose) fun k y => ActsOn.kronecker (e := (overwrite wires.choose · y.1))
          (fun ψ v => by simp only [onWires_mulVec, overwrite_overwrite, overwrite_comp]) id
    · simp only [Option.elim_none, show ∀ k, gateAt N (queryGate (f k)) l = _ from fun k => dite_eq_right wires]
      exact (Performs.const isUnitary_one).mono zero_le_one

theorem Code.computes_iff (full' : FullLayout (X' × Y')) {code : Code} {f : X → Y} {g : X' → Y'} :
    code.Computes m f g ↔ code.Uses 3 ∧ ActsOn (code.matrix (queryGate f) (width (X' × Y') + m))
      (fun p => Fin.append (Layout.bits p) fun _ => false) (standardOracle g) := by
  have injective := full'.injective_clean m
  have unitary := isUnitary_matrix (N := width (X' × Y') + m) (isUnitary_queryGate full.1 f) code
  refine and_congr_right fun _ => ⟨fun columns => ?_, fun acts x y => funext fun ⟨a, μ⟩ => ?_⟩
  · exact .of_entries injective unitary (isUnitary_standardOracle g) fun a b =>
      (congrFun (columns b.1 b.2) (a, _)).trans (by simp [ket_apply, standardOracle, basisMap_apply])
  by_cases clean : μ = fun _ => false
  · subst clean
    exact (acts.entries injective a (x, y)).trans (by simp [ket_apply, standardOracle, basisMap_apply])
  · have stays := acts.support injective unitary (isUnitary_standardOracle g) (ψ := ket _)
      (fun z outside => ket_of_ne fun same => outside ⟨(x, y), same.symm⟩) (Layout.bits (a, μ))
      fun ⟨b, same⟩ => clean (congrArg Prod.snd ((full'.ancillas m).1 (a₁ := (b, _)) same)).symm
    rw [mulVec_ket] at stays
    exact stays.trans (ket_of_ne fun same => clean (congrArg Prod.snd same)).symm

/-- A distinguisher can compute a construction herself. -/
theorem exists_computing [Nonempty Q] (full' : FullLayout (X' × Y')) {code : Code} {g : (X → Y) → X' → Y'}
    (computes : ∀ f, code.Computes m f (g f)) (D : QueryAlgorithm (Q ⊕ X' × Y') Bool) :
    ∃ D' : QueryAlgorithm (Q ⊕ X × Y) Bool, D'.queries = D.queries * (code.queries + 1) ∧
      ∀ (S : StatefulOracle Q) (f), S.IsValid →
        measuredAcceptance D' S (standardOracle f) = measuredAcceptance D S (standardOracle (g f)) := by
  let e (S : StatefulOracle Q) : (Q × Unit) × S.Memory ≃ Q × S.Memory := .prodCongr (.prodPUnit Q) (.refl _)
  have asks (j) : Performs (K := {S : StatefulOracle Q // S.IsValid} × (X → Y)) (·.1.1) (standardOracle ·.2)
      code.queries j j fun k => standardOracle (g k.2) ⊗ₖ 1 :=
    (code.performs_asks (N := width (X' × Y') + m) (f := Prod.snd) full j).clean (full'.injective_clean m)
      fun k => ((Code.computes_iff full full').1 (computes k.2)).2.kronecker id
  obtain ⟨D', queries, same⟩ := exists_inlined (K := {S : StatefulOracle Q // S.IsValid} × (X → Y)) (S := (·.1.1))
    (O := (standardOracle ·.2)) (n := code.queries + 1) (·.1.2) (fun _ => isUnitary_standardOracle _) D (isState_ket ())
    (fun k j => (k.1.1.call j).submatrix (e _) (e _)) (fun k => standardOracle (g k.2)) id rfl
    (left := fun j _ => (Performs.call.clean (Equiv.prodPUnit Q).injective fun k => .submatrix _ (e _)).mono (by omega))
    (right := fun j => (asks j).mono (by omega))
  refine ⟨D', queries, fun S f valid => (same (⟨S, valid⟩, f)).trans ?_⟩
  exact measuredAcceptance_of_actsOn D valid
    (isValid_layered valid (isState_ket ()) fun j => isUnitary_reindex (valid.call_isUnitary j) (e S))
    (isUnitary_standardOracle _) (ι := ((), ·)) (fun _ _ h => congrArg Prod.snd h) (by simp)
    fun j _ => ActsOn.reindex (S.call j) ((Equiv.prodAssoc ..).symm.trans (e S))

end QuantumIdealCipher
