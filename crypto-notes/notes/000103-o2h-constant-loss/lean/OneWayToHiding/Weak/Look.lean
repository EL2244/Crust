import OneWayToHiding.Circuits.Ancillas
import OneWayToHiding.Weak.Ladder

/-! # The weak measurement of a layer, as a program

For each query in turn, the program weakly measures whether it is the *first* crucial query of the layer. These events are
disjoint, so together they are one weak measurement of the layer, and a report says which register to output. -/

noncomputable section
namespace OneWayToHiding.Weak
open Matrix Shared.Quantum Function
variable {a b : ℕ} {Q W : Type}

/-! ## Rules for building weak measurements -/

section Rules
variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S : Set (Bits a)) (u : ℝ)

/-- On superpositions of basis states that satisfy `ready`, the program `P` is the measurement of `E` with strength `u`, and
when it reports it outputs an element of `S`. -/
def Measures (P : Program a b Q) (ready E : (Q → Bool) → Prop) : Prop :=
  ∀ Ψ : Ket (Q → Bool), (∀ z, Ψ z ≠ 0 → ready z) →
    P.op O side S *ᵥ Ψ = damp (zeta u) E *ᵥ Ψ ∧ P.outputs O side S S Ψ = (1 - zeta u ^ 2) * outcomeProb Ψ E

variable {O side S u} {P P' : Program a b Q} {ready ready' E E' : (Q → Bool) → Prop}

theorem Measures.nil (never : ∀ z, ¬E z) : Measures O side S u [] ready E := fun Ψ _ => by
  simp [damp, outcomeProb, never]

/-- Measurements of disjoint events add up. -/
theorem Measures.append (h : Measures O side S u P ready E) (h' : Measures O side S u P' ready E')
    (disjoint : ∀ z, E z → ¬E' z) : Measures O side S u (P ++ P') ready fun z => E z ∨ E' z := fun Ψ hΨ => by
  classical
  obtain ⟨op, out⟩ := h Ψ hΨ
  obtain ⟨op', out'⟩ := h' (damp (zeta u) E *ᵥ Ψ) fun z hz => hΨ z fun zero => hz (by simp [damp_mulVec, zero])
  rw [Program.op_append, Program.outputs_append, ← mulVec_mulVec, op, op', out, out', ← mul_add]
  constructor
  · ext z
    by_cases hz : E z <;> simp [damp_mulVec, hz, disjoint z]
  · simp only [outcomeProb, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun z _ => ?_)
    by_cases hz : E z <;> simp [damp_mulVec, hz, disjoint z]

/-- Compute, measure, uncompute. -/
theorem Measures.between (h : Measures O side S u P ready' E') {i : Instruction a b Q} {f : (Q → Bool) → Q → Bool}
    (hf : Involutive f) (acts : i.op O side S = basisMap f) (silent : ∀ Ψ, i.outputs S Ψ = 0)
    (computes : ∀ z, ready z → ready' (f z) ∧ (E' (f z) ↔ E z)) : Measures O side S u (i :: (P ++ [i])) ready E := fun Ψ hΨ => by
  classical
  obtain ⟨op, out⟩ := h (Ψ ∘ f) fun z hz => hf z ▸ (computes _ (hΨ _ hz)).1
  simp only [Program.op_cons, Program.op_append, Program.outputs_cons, Program.outputs_append, ← mulVec_mulVec, acts, silent,
    basisMap_mulVec_of_involutive hf, op, out, Program.op_nil, Program.outputs_nil, one_mulVec, zero_add, add_zero]
  constructor
  · ext z
    simp only [Function.comp_apply, damp_mulVec, hf z]
    by_cases hz : Ψ z = 0
    · simp [hz]
    · simp only [(computes z (hΨ z hz)).2]
  · rw [← outcomeProb_congr Ψ fun z hz => (computes z (hΨ z hz)).2, outcomeProb, outcomeProb, ← Equiv.sum_comp (hf.toPerm f)]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => by simp only [Function.comp_apply, Involutive.coe_toPerm, hf z])

/-- Turn a clear qubit if a condition holds, and measure it. -/
theorem measures_turn {flag : Q} {condition : (Q → Bool) → Bool} {i : Instruction a b Q} {register : Fin a → Q}
    (acts : i.op O side S = onQubit flag fun z => if condition z then reflection u else 1) (silent : ∀ Ψ, i.outputs S Ψ = 0)
    (reads : ∀ z v, condition (update z flag v) = condition z ∧ update z flag v ∘ register = z ∘ register)
    (sound : ∀ z, ready z → z flag = false ∧ (condition z → z ∘ register ∈ S)) :
    Measures O side S u [i, .outputIf flag register] ready (condition · = true) := fun Ψ hΨ => by
  classical
  have clear (z) (h : z flag = true) : Ψ z = 0 := by_contra fun hz => by simp [(sound z (hΨ z hz)).1] at h
  have turned (z) :
      (i.op O side S *ᵥ Ψ) z = (if condition z then reflection u else 1) (z flag) false * Ψ (update z flag false) := by
    rw [acts, onQubit_mulVec, Fintype.sum_bool, clear (update z flag true) (update_self ..), mul_zero, zero_add]
  have stay : reflection u false false = zeta u := by
    rw [reflection_apply]; exact congrArg _ (by simp [zeta]; field_simp; ring)
  have raise : ‖reflection u true false‖ ^ 2 = 1 - zeta u ^ 2 := by
    rw [reflection_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp [zeta]; field_simp; ring
  constructor
  · ext z
    rw [Program.op_cons, ← mulVec_mulVec, Program.op_cons, Program.op_nil, one_mul]
    refine (proj_mulVec ..).trans ?_
    rw [turned, damp_mulVec]
    cases h : z flag
    · rw [update_eq_self_iff.2 h.symm]
      cases condition z <;> simp [stay]
    · simp [clear z h]
  · have flip := flipIf_involutive (t := flag) (f := fun _ => true) fun _ _ => rfl
    rw [Program.outputs_cons, silent, Program.outputs_cons, Program.outputs_nil, zero_add, add_zero, Instruction.outputs,
      outcomeProb, outcomeProb, Finset.mul_sum, ← Equiv.sum_comp (flip.toPerm _)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Involutive.coe_toPerm, flipIf, turned, reads, update_self, update_idem]
    cases h : z flag
    · rw [update_eq_self_iff.2 h.symm]
      by_cases hz : Ψ z = 0
      · simp [hz]
      cases hc : condition z
      · simp
      · simp [(sound z (hΨ z hz)).2 hc, mul_pow, raise]
    · simp [clear z h]

end Rules

/-! ## Gates on the ancillas -/

section Own
variable [Fintype W] [DecidableEq W]

/-- The gate `M`, on the extractor's own qubits. -/
abbrev own (M : Op (W → Bool)) : Instruction a b (Q ⊕ W) := .apply ((Operation.gate (gateOf M)).map Embedding.inr)

variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S : Set (Bits a))

theorem op_own {M : Op (W → Bool)} (h : IsGate M) : (own M : Instruction a b (Q ⊕ W)).op O side S = onWires Embedding.inr M :=
  (Operation.op_map O side Embedding.inr (.gate (gateOf M))).trans (congrArg _ h.op_gateOf)

theorem onWires_onQubit (e : W ↪ Q) (t : W) (U : (W → Bool) → Op Bool) :
    onWires e (onQubit t U) = onQubit (e t) fun z => U (z ∘ e) := ext_ket fun x => funext fun z => by
  rw [onWires_mulVec, onQubit_mulVec, onQubit_mulVec]
  simp only [overwrite_update]; rfl

theorem onWires_flipIf (e : W ↪ Q) (t : W) (f : (W → Bool) → Bool) :
    onWires e (basisMap (flipIf t f)) = basisMap (flipIf (e t) fun z => f (z ∘ e)) :=
  (onWires_basisMap ..).trans (congrArg _ (funext fun _ => overwrite_update ..))

end Own

/-! ## The program -/

/-- The ancillas for layers of at most `N` queries. `none` is the qubit that is measured. -/
abbrev Ancilla (N : ℕ) : Type := Option (Bool × Fin (N + 1))

variable (N : ℕ) (u : ℝ)

/-- Whether the query that has `k` more after it is crucial. -/
def tested (k : ℕ) : Ancilla N := some (false, ⟨min k N, by omega⟩)

/-- Whether some query before the last `k` is crucial. -/
def seen (k : ℕ) : Ancilla N := some (true, ⟨min k N, by omega⟩)

def lookAt : List (Fin a ⊕ Fin b ↪ Q) → Program a b (Q ⊕ Ancilla N)
  | [] => []
  | w :: L =>
    let k := L.length
    let test : Instruction a b (Q ⊕ Ancilla N) := .test (testWires w (tested N k))
    let turn := own (onQubit none fun c => if c (tested N k) && !c (seen N (k + 1)) then reflection u else 1)
    let note := own (basisMap (flipIf (seen N k) fun c => c (tested N k) || c (seen N (k + 1))))
    test :: ([turn, .outputIf (.inr none) (inputRegister w)] ++ note :: (lookAt L ++ [note]) ++ [test])

theorem cost_lookAt (p : Prices) (L : List (Fin a ⊕ Fin b ↪ Q)) : (lookAt N u L).cost p = L.length * (2 * p.test + 4) := by
  induction L with
  | nil => simp [lookAt]
  | cons w L ih => simp [lookAt, ih, Instruction.cost, Operation.map, Operation.cost]; ring

/-- Of her qubits, the program touches only the input registers of the layer, and only reads them. -/
theorem mem_lookAt {L : List (Fin a ⊕ Fin b ↪ Q)} {i : Instruction a b (Q ⊕ Ancilla N)} (h : i ∈ lookAt N u L) :
    (∃ M, i = own M) ∨ ∃ w ∈ L, (∃ t : Ancilla N, i = .test (testWires w t)) ∨ i = .outputIf (.inr none) (inputRegister w) := by
  induction L with
  | nil => cases h
  | cons w L ih =>
    simp only [lookAt, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | ((h | h) | h | h | h) | h
    exacts [.inr ⟨w, .head _, .inl ⟨_, h⟩⟩, .inl ⟨_, h⟩, .inr ⟨w, .head _, .inr h⟩, .inl ⟨_, h⟩,
      (ih h).imp_right fun ⟨v, hv, e⟩ => ⟨v, .tail _ hv, e⟩, .inl ⟨_, h⟩, .inr ⟨w, .head _, .inl ⟨_, h⟩⟩]

variable [Fintype Q] [DecidableEq Q] (O side : Oracle a b) (S : Set (Bits a))

theorem measures_lookAt (L : List (Fin a ⊕ Fin b ↪ Q)) (short : L.length ≤ N) :
    Measures O side S u (lookAt N u L)
      (fun z => z (.inr none) = false ∧ ∀ k < L.length, z (.inr (tested N k)) = false ∧ z (.inr (seen N k)) = false)
      fun z => z (.inr (seen N L.length)) = false ∧ Crucial S L (z ∘ Sum.inl) := by
  induction L with
  | nil => exact .nil (by simp [Crucial])
  | cons w L ih =>
    rw [List.length_cons] at short ⊢
    have hers (z : Q ⊕ Ancilla N → Bool) (t v) : update z (.inr t) v ∘ Sum.inl = z ∘ Sum.inl := funext fun q => by simp
    have apart (j k) : tested N j ≠ seen N k ∧ seen N k ≠ tested N j ∧ none ≠ tested N j ∧ none ≠ seen N j := by simp [tested, seen]
    have earlier : seen N (L.length + 1) ≠ seen N L.length := by simp [seen]; omega
    have later (k) (h : k < L.length) : tested N k ≠ tested N L.length ∧ seen N k ≠ seen N L.length := by
      simp [tested, seen]; omega
    have turn : IsGate (onQubit none fun c => if c (tested N L.length) && !c (seen N (L.length + 1)) then reflection u else 1) :=
      isGate_onQubit [tested N L.length, seen N (L.length + 1)] le_rfl (by simp [tested, seen])
        (fun c c' h => by rw [h _ (.head _), h (seen N _) (.tail _ (.head _))]) fun c => by
          split_ifs
          exacts [isUnitary_reflection u, isUnitary_one]
    have note : IsGate (basisMap (flipIf (seen N L.length) fun c => c (tested N L.length) || c (seen N (L.length + 1)))) :=
      isGate_flipIf [tested N L.length, seen N (L.length + 1)] le_rfl (by simp [apart, earlier.symm])
        fun c c' h => by rw [h _ (.head _), h (seen N _) (.tail _ (.head _))]
    refine .between (ready' := fun z => (z (.inr none) = false ∧ (z (.inr (tested N L.length)) → input w (z ∘ Sum.inl) ∈ S)) ∧
        z (.inr (seen N L.length)) = false ∧ ∀ k < L.length, z (.inr (tested N k)) = false ∧ z (.inr (seen N k)) = false)
      (.append (E := fun z => (z (.inr (tested N L.length)) && !z (.inr (seen N (L.length + 1)))) = true)
        (E' := fun z => (z (.inr (tested N L.length)) || z (.inr (seen N (L.length + 1)))) = false ∧ Crucial S L (z ∘ Sum.inl))
        ?first ?rest ?disjoint)
      (flipIf_involutive fun z v => by rw [hers]) (op_test ..) (fun _ => rfl) ?test
    case first =>
      exact measures_turn ((op_own O side S turn).trans (onWires_onQubit ..)) (fun _ => rfl)
        (fun z v => ⟨by simp [tested, seen], funext fun i => by simp [inputRegister]⟩)
        fun z h => ⟨h.1.1, fun hc => h.1.2 (Bool.and_eq_true_iff.1 hc).1⟩
    case rest =>
      refine (ih (by omega)).between (f := flipIf (.inr (seen N L.length)) fun z => z (.inr (tested N L.length)) ||
        z (.inr (seen N (L.length + 1)))) (flipIf_involutive fun z v => by simp [apart, earlier])
        ((op_own O side S note).trans (onWires_flipIf ..)) (fun _ => rfl) fun z h => ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
      · simp [flipIf, (apart _ 0).2.2, h.1.1]
      · simp [flipIf, apart, later k hk, h.2.2 k hk]
      · simp only [flipIf, hers, update_self, h.2.1, Bool.false_xor]
    case disjoint => simp +contextual
    case test =>
      intro z h
      have clear := h.2 L.length (Nat.lt_succ_self _)
      simp only [flipIf, hers, update_self, clear, Bool.false_xor]
      refine ⟨⟨by simp [(apart _ 0).2.2, h.1], by simp [apart, clear],
        fun k hk => by simp [apart, later k hk, h.2 k (by omega)]⟩, ?_⟩
      by_cases crucial : input w (z ∘ Sum.inl) ∈ S <;> simp [Crucial, crucial, apart]

/-- With all ancillas clear, it is the weak measurement of Definition 14.1. -/
theorem lookAt_withAncilla (L : List (Fin a ⊕ Fin b ↪ Q)) (short : L.length ≤ N) (ψ : Ket (Q → Bool)) :
    (lookAt N u L).op O side S *ᵥ withAncilla ψ (fun _ => false) = withAncilla (damp (zeta u) (Crucial S L) *ᵥ ψ) (fun _ => false) ∧
    (lookAt N u L).outputs O side S S (withAncilla ψ fun _ => false) = (1 - zeta u ^ 2) * outcomeProb ψ (Crucial S L) := by
  obtain ⟨op, out⟩ := measures_lookAt N u O side S L short (withAncilla ψ fun _ => false) fun z hz => by
    have : z ∘ Sum.inr = fun _ => false := by_contra fun h => hz (by simp [withAncilla, sideBySide, ket_apply, h])
    exact ⟨congrFun this _, fun _ _ => ⟨congrFun this _, congrFun this _⟩⟩
  refine ⟨op.trans (ext_elim fun z c => ?_), by simp [out, outcomeProb_withAncilla]⟩
  classical
  simp only [damp_mulVec, withAncilla_elim]
  by_cases h : c = fun _ => false <;> simp [h]

end OneWayToHiding.Weak
