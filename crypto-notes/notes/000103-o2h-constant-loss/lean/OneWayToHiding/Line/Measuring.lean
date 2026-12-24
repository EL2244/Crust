import OneWayToHiding.Line.Buffers

/-! # From a cheap action to an extractor's program

Write the program with NOT gates, run the circuit, and measure. -/

noncomputable section
namespace OneWayToHiding.Line
open Matrix Shared.Quantum Function
variable {a b h m s : ℕ} {Q X I ι β : Type}

/-- An event is at least as likely as some distinct outcomes in it. -/
theorem sum_outcomeProb_le [Fintype ι] [Fintype β] {Ψ : Ket β} {E : β → Prop} (t : Finset I) (outcome : I → ι → β) (φ : I → Ket ι)
    (E' : I → ι → Prop) (distinct : ∀ i ∈ t, ∀ j ∈ t, ∀ z z', outcome i z = outcome j z' → i = j ∧ z = z')
    (amplitude : ∀ i ∈ t, ∀ z, Ψ (outcome i z) = φ i z) (event : ∀ i z, E' i z → E (outcome i z)) :
    ∑ i ∈ t, outcomeProb (φ i) (E' i) ≤ outcomeProb Ψ E := by
  classical
  calc ∑ i ∈ t, outcomeProb (φ i) (E' i)
      ≤ ∑ i ∈ t, outcomeProb (fun z => Ψ (outcome i z)) fun z => E (outcome i z) :=
        Finset.sum_le_sum fun i hi => by simpa only [amplitude i hi] using outcomeProb_mono (φ i) (event i)
    _ = ∑ y ∈ (t ×ˢ Finset.univ).image fun p => outcome p.1 p.2, if E y then ‖Ψ y‖ ^ 2 else 0 := by
        rw [Finset.sum_image fun p hp q hq e =>
          Prod.ext_iff.2 (distinct _ (Finset.mem_product.1 hp).1 _ (Finset.mem_product.1 hq).1 _ _ e), Finset.sum_product]
        rfl
    _ ≤ outcomeProb Ψ E := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity

theorem outcomeProb_le [Fintype ι] [Fintype β] {Ψ : Ket β} {φ : Ket ι} {E : β → Prop} {E' : ι → Prop} {outcome : ι → β}
    (distinct : Injective outcome) (amplitude : ∀ z, Ψ (outcome z) = φ z) (event : ∀ z, E' z → E (outcome z)) :
    outcomeProb φ E' ≤ outcomeProb Ψ E := by
  simpa using sum_outcomeProb_le {()} (fun _ => outcome) (fun _ => φ) (fun _ => E') (fun _ _ _ _ _ _ e => ⟨rfl, distinct e⟩)
    (fun _ _ => amplitude) fun _ => event

variable [Fintype Q] [DecidableEq Q]

theorem outputs_add_normSq_le (o : Oracles a b) (goal : Set (Bits a)) (P : Program a b Q) (ψ : Ket (Q → Bool)) :
    P.outputs o.O o.side o.S goal ψ + normSq (P.op o.O o.side o.S *ᵥ ψ) ≤ normSq ψ := by
  induction P generalizing ψ with
  | nil => simp
  | cons i P ih =>
    rw [Program.outputs_cons, Program.op_cons, ← mulVec_mulVec]
    linarith [ih (i.op o.O o.side o.S *ᵥ ψ), i.outputs_add_normSq_le o.O o.side o.S goal ψ]

/-- A program with `R` ancillas performs `U`, and outputs a register if the qubit `q` is 1. -/
theorem Cheap.exists_program [Fintype X] [DecidableEq X] {𝓕 : Set (Action a b (Q ⊕ X))} (H : Cheap h 𝓕 m s)
    {U : Action a b (Q ⊕ X)} (hU : U ∈ 𝓕) {R : ℕ} (enough : Fintype.card X + room m ≤ R) (q : Q ⊕ X) (register : Fin a → Q ⊕ X) :
    ∃ P : Program a b (Q ⊕ Fin R), P.cost ⟨h, h, h⟩ ≤ room m + (s + overhead m) + 1 ∧ P.memory ≤ 0 ∧
      ∀ (o : Oracles a b) ψ goal, IsState ψ →
        outcomeProb (U o (sideBySide ψ zeros)) (fun z => z q = true ∧ z ∘ register ∈ goal) ≤
          P.outputs o.O o.side o.S goal (sideBySide ψ zeros) ∧
        P.outputs o.O o.side o.S goal (sideBySide ψ zeros) + outcomeProb (U o (sideBySide ψ zeros)) (· q = false) ≤ 1 := by
  obtain ⟨D, _, _, 𝓑, -, program, covers⟩ := H
  obtain ⟨f, V, hV, eq⟩ := covers U hU
  obtain ⟨K, _, _, W, bits, cost, runs⟩ := program.place f
  obtain ⟨c, runs⟩ := runs U ⟨V, hV, eq⟩
  obtain ⟨k⟩ : Nonempty (X ⊕ K ↪ Fin R) := Embedding.nonempty_of_card_le (by simp; omega)
  let wires := (Equiv.sumAssoc Q X K).toEmbedding.trans ((Embedding.refl Q).sumMap k)
  let write (y : (Q ⊕ X) ⊕ K → Bool) : (Q ⊕ X) ⊕ K → Bool := Sum.elim (y ∘ Sum.inl) fun i => xor (y (.inr i)) (c i)
  have writes : HasCircuit h (permute write : Action a b _) (Fintype.card K) :=
    hasCircuit_flips Sum.inr Sum.inr_injective (fun i _ => c i) (fun _ => []) (by simp) (by simp) (by simp) (fun _ _ => rfl)
      (by rintro y (_ | i) ne; exacts [rfl, (ne i rfl).elim])
  obtain ⟨P, cost, plain, acts⟩ := (writes.andThen cost).place wires
  refine ⟨P ++ [.outputIf (wires (.inl q)) fun i => wires (.inl (register i))], by simp [Instruction.cost]; omega,
    Program.memory_le_sum _ ∅ id (by simp [plain]), fun o ψ goal state => ?_⟩
  let outcome (c : K → Bool) (v : Q ⊕ X → Bool) := overwrite wires (Sum.elim v c) fun _ => false
  have read (c v i) : outcome c v (wires (.inl i)) = v i := overwrite_apply ..
  have distinct : Injective (outcome c) := fun v v' e => funext fun i => by rw [← read c v, e, read]
  have initial (v) : sideBySide ψ zeros (outcome (fun _ => false) v) = sideBySide ψ zeros v := by
    simp only [sideBySide, zeros, ket_apply]
    refine congrArg₂ (ψ · * ·) (funext fun i => read _ v (.inl i)) (if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl)
    · exact funext fun x => (read _ v (.inr x)).symm.trans (congrFun e (k (.inl x)))
    · funext t
      by_cases used : Sum.inr t ∈ Set.range wires
      · obtain ⟨i, hi⟩ := used
        refine (congrArg (outcome _ v) hi.symm).trans ((overwrite_apply ..).trans ?_)
        rcases i with (_ | x) | _
        exacts [(by cases hi), congrFun e x, rfl]
      · exact overwrite_of_notMem _ _ _ used
  have final (v) : (P.op o.O o.side o.S *ᵥ sideBySide ψ zeros) (outcome c v) = U o (sideBySide ψ zeros) v := by
    simp only [acts, placed, outcome, overwrite_overwrite, overwrite_comp]
    refine (congrFun (runs o _) v).trans (congrArg (U o · v) (funext fun v => Eq.trans ?_ (initial v)))
    simp [slice, permute, write, outcome]
  have total := outputs_add_normSq_le o goal (P ++ [.outputIf (wires (.inl q)) fun i => wires (.inl (register i))])
    (sideBySide ψ zeros)
  rw [show normSq (sideBySide ψ zeros) = 1 from state.sideBySide (isState_ket _)] at total
  simp only [Program.outputs_append, Program.outputs_cons, Program.outputs_nil, Instruction.outputs, Program.op_append,
    Program.op_cons, Program.op_nil, Instruction.op, one_mul, ← mulVec_mulVec, ← outcomeProb_eq_normSq, add_zero] at total ⊢
  constructor
  · exact (outcomeProb_le distinct final fun v hv => by simpa only [comp_def, read] using hv).trans
      (le_add_of_nonneg_left (Program.outputs_nonneg ..))
  · exact (add_le_add le_rfl (outcomeProb_le distinct final fun v hv => by simpa only [read] using hv)).trans total

end OneWayToHiding.Line
