import SymmetricActions.Quantum.Reading

/-! # From ideal states to the output of a circuit

On a classical input, a circuit that reads a value gives that value when it is measured, except with probability
`s / 2 ^ p`. The qubits on which no gate acts are left out, so that they do not count toward the size. -/

noncomputable section
namespace SymmetricActions.Quantum
open Matrix Finset Function Complexity Shared.Quantum

variable {I X V ι : Type} {p s : ℕ}

/-- A gate acts on at most three qubits, and the circuit can be run on any set of qubits that contains these. -/
theorem exists_used_qubits [DecidableEq ι] (C : QCircuit toffoliHadamard ι) : ∃ used : Finset ι, used.card ≤ 3 * C.length ∧
    ∀ W : Finset ι, used ⊆ W → ∃ D : QCircuit toffoliHadamard W, D.relabel (Embedding.subtype (· ∈ W)) = C := by
  induction C with
  | nil => exact ⟨∅, le_rfl, fun _ _ => ⟨[], rfl⟩⟩
  | cons g C ih =>
    obtain ⟨used, few, h⟩ := ih
    refine ⟨univ.map g.wires ∪ used, (card_union_le ..).trans ?_, fun W sub => ?_⟩
    · have := (toffoliHadamard_subset_gatesOn g.mem).1
      simp
      omega
    · obtain ⟨D, rfl⟩ := h W (subset_union_right.trans sub)
      exact ⟨⟨g.gate, g.mem, g.wires.codRestrict W fun _ => sub (by simp)⟩ :: D, rfl⟩

variable [Bits X] [Bits V] [Faithful X] [Faithful V] [Fintype X] [Fintype V]

theorem Takes.exists_narrow {ψ : I → Ket X} {φ : I → Ket V} (h : Takes p s ψ φ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (C : QCircuit toffoliHadamard ι) (w : Idx X ↪ ι) (w' : Idx V ↪ ι),
      C.length + Fintype.card ι ≤ 4 * s + len X + len V ∧ ∀ i, deviation C w w' (ψ i) (φ i) ≤ s / 2 ^ p := by
  obtain ⟨ι, _, _, C, w, w', size, h⟩ := h
  obtain ⟨used, few, run⟩ := exists_used_qubits C
  let W := used ∪ univ.map w ∪ univ.map w'
  obtain ⟨D, rfl⟩ := run W (subset_union_left.trans subset_union_left)
  let v : Idx X ↪ W := w.codRestrict W (by simp [W])
  let v' : Idx V ↪ W := w'.codRestrict W (by simp [W])
  refine ⟨W, inferInstance, inferInstance, D, v, v', ?_,
    fun i => (deviation_relabel D v v' (Embedding.subtype (· ∈ W)) _ _).ge.trans (h i)⟩
  have : W.card ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  simp only [card_map, card_univ, card_idx, QCircuit.length_relabel, Fintype.card_coe] at this size few ⊢
  omega

/-- Measuring the value that a circuit reads from a classical input. -/
theorem Reads.measure {v : X → V} (h : Reads p s (fun x : X => {x}) v) :
    ∃ f : X → Law (Idx V → Bool), HasQCirc toffoliHadamard .classical f (4 * s + 2 * len X + len V) ∧
      ∀ x, 1 - (s : ℝ) / 2 ^ p ≤ (f x).pr (· = toBools (v x)) := by
  classical
  obtain ⟨ι, _, _, C, w, w', size, close⟩ := Takes.exists_narrow h
  have state (x : Idx X → Bool) : IsState (C.op *ᵥ ket (pad w x)) := (isUnitary_op C).isState_mulVec (isState_ket _)
  let out : Idx (Idx V → Bool) ↪ ι := (positions _).toEmbedding.trans (Embedding.inr.trans w')
  refine ⟨fun x => (state (toBools x)).law.map fun z j => z (w' (.inr j)),
    hasQCirc_iff.2 ⟨fun x => (state x).law.map (· ∘ out), ?_, fun x => ?_⟩, fun x => ?_⟩
  · let e : Idx X ⊕ {i // i ∉ Set.range w} ≃ ι :=
      ((Equiv.ofInjective w w.injective).sumCongr (.refl _)).trans (.sumCompl (· ∈ Set.range w))
    refine .of_circuit e C out Advice.permits_zeros ?_ (fun x => ket (pad w x)) (fun x z => ?_)
      fun x E => (Law.pr_map ..).trans (IsState.pr_law ..)
    · have := Fintype.card_subtype_le (· ∉ Set.range w)
      rw [len_prod] at size
      omega
    · have start : Sum.elim x (fun _ => false) = pad w x ∘ e :=
        funext (Sum.rec (fun j => (pad_apply w x j).symm) fun i => (pad_of_notMem w x i.2).symm)
      simp only [inputState_zeros, start, ket_apply, e.surjective.injective_comp_right.eq_iff]
  · have bit : ∀ b : Bool, b = decide ((if b then 1 else 0 : F2) = 1) := by decide
    rw [Law.map_map]
    exact congrArg _ (funext fun z => funext fun j => bit _)
  · have basis {Y : Type} [Bits Y] [Faithful Y] [Fintype Y] (w : Idx Y ↪ ι) (y : Y) :
        placeKet w (flat {y}) = ket (pad w (toBools y)) := by
      rw [placeKet, ← flat_image (pad_toBools_injective w), Set.image_singleton, flat_singleton]
      rfl
    have near := close x
    simp only [deviation, Set.singleton_prod_singleton, basis] at near
    have gap := (abs_outcomeProb_sub_le (state (toBools x)) (isState_ket _)
      fun z => (fun j => z (w' (.inr j))) = toBools (v x)).trans near
    have ideal : (fun j => pad w' (toBools (x, v x)) (w' (.inr j))) = toBools (v x) :=
      funext fun j => pad_apply w' (toBools (x, v x)) (.inr j)
    rw [outcomeProb_ket, ite_eq_left ideal] at gap
    rw [Law.pr_map, IsState.pr_law]
    linarith [(abs_le.1 gap).1]

end SymmetricActions.Quantum
