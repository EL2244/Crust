import QuantumLubyRackoff.Pseudorandom.Circuits

/-! # Reversible classical steps

The reduction answers a query with NOT gates, CNOT gates and calls to its own oracle. Such a circuit permutes the basis
states, so it can be followed on bit strings. -/

noncomputable section
namespace QuantumLubyRackoff.Reduction
open Matrix Function Finset Shared.Quantum
open Complexity (Bits Idx Faithful)
variable {gates : Set QGate} {X Y P ι κ : Type} [Bits X] [Bits Y]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem onWires_takes (w : κ ↪ ι) {U : Op (κ → Bool)} {z z' : ι → Bool} (inside : U *ᵥ ket (z ∘ w) = ket (z' ∘ w))
    (outside : ∀ i, (∀ k, w k ≠ i) → z' i = z i) : onWires w U *ᵥ ket z = ket z' := by
  have same (y : ι → Bool) : y = z' ↔ (∀ i, i ∉ Set.range w → y i = z i) ∧ y ∘ w = z' ∘ w := by
    rw [← eq_overwrite_iff, ← (eq_overwrite_iff w (z' ∘ w) z' z).2 ⟨fun i h => outside i fun k e => h ⟨k, e⟩, rfl⟩]
  rw [mulVec_ket] at inside ⊢
  ext y
  by_cases agree : ∀ i, i ∉ Set.range w → y i = z i
  · rw [onWires_of_agree w U agree, congrFun inside, ket_apply, ket_apply]
    exact if_congr ((same y).trans (and_iff_right agree)).symm rfl rfl
  · rw [onWires_of_not_agree w U agree, ket_of_ne fun h => agree ((same y).1 h).1]

variable (gates) in
/-- One circuit, with at most `calls` calls and `length` gates in all, takes the string `s p` to the string `t p` in every
situation `p`. In that situation its oracle is `O p`. -/
def Takes (O : P → X → Y) (calls length : ℕ) (s t : P → ι → Bool) : Prop :=
  ∃ C : Circuit gates X Y ι, C.queries ≤ calls ∧ C.length ≤ length ∧ ∀ p, run C (O p) *ᵥ ket (s p) = ket (t p)

namespace Takes
variable {O : P → X → Y} {q q' g g' : ℕ} {s t u : P → ι → Bool}

theorem of_eq (h : s = t) : Takes gates O q g s t := ⟨[], Nat.zero_le _, Nat.zero_le _, fun _ => h ▸ one_mulVec _⟩

theorem mono : Takes gates O q g s t → q ≤ q' → g ≤ g' → Takes gates O q' g' s t
  | ⟨C, calls, length, h⟩, hq, hg => ⟨C, calls.trans hq, length.trans hg, h⟩

theorem trans : Takes gates O q g s t → Takes gates O q' g' t u → Takes gates O (q + q') (g + g') s u
  | ⟨C, calls, length, h⟩, ⟨C', calls', length', h'⟩ =>
    ⟨C ++ C', by rw [C.queries_append]; omega, by rw [List.length_append]; omega,
      fun p => by rw [run, QOracleCircuit.op_append, ← mulVec_mulVec, h, h']⟩

theorem comp {P' : Type} (h : Takes gates O q g s t) (f : P' → P) :
    Takes gates (fun p => O (f p)) q g (fun p => s (f p)) fun p => t (f p) :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2 _⟩

/-- A circuit can be run on some of the qubits, which `w` names. It leaves the others alone. -/
theorem embed {s' t' : P → κ → Bool} (h : Takes gates O q g s' t') (w : κ → ι) (distinct : Injective w)
    (hs : ∀ p k, s p (w k) = s' p k) (ht : ∀ p k, t p (w k) = t' p k) (keeps : ∀ p i, (∀ k, w k ≠ i) → t p i = s p i) :
    Takes gates O q g s t := by
  obtain ⟨C, calls, length, h⟩ := h
  let e : κ ↪ ι := ⟨w, distinct⟩
  refine ⟨C.relabel e, by simpa, by simpa, fun p => ?_⟩
  rw [run, QOracleCircuit.op_relabel]
  refine onWires_takes e ?_ (keeps p)
  rw [show s p ∘ e = s' p from funext (hs p), show t p ∘ e = t' p from funext (ht p), h]

/-- Renaming the qubits costs nothing. -/
theorem rename {s' t' : P → κ → Bool} (h : Takes gates O q g s' t') (e : κ ≃ ι) (hs : ∀ p k, s p (e k) = s' p k)
    (ht : ∀ p k, t p (e k) = t' p k) : Takes gates O q g s t :=
  h.embed e e.injective hs ht fun _ i h => (h (e.symm i) (e.apply_symm_apply i)).elim

/-- A call reads `x p` from the qubits `question` and adds the oracle's value to the qubits `answer`. -/
theorem call [Faithful X] (x : P → X) (question : Idx X → ι) (answer : Idx Y → ι)
    (distinct : Injective (Sum.elim question answer)) (reads : ∀ p i, s p (question i) = toBools (x p) i)
    (adds : ∀ p k, t p (answer k) = xor (s p (answer k)) (toBools (O p (x p)) k))
    (keeps : ∀ p j, (∀ k, answer k ≠ j) → t p j = s p j) : Takes gates O 1 1 s t := by
  let w : Idx X ⊕ Idx Y ↪ ι := ⟨_, distinct⟩
  refine ⟨[.query () w], by simp, le_rfl, fun p => ?_⟩
  have before : s p ∘ w = Sum.elim (toBools (x p)) fun k => s p (answer k) := funext fun
    | .inl i => reads p i
    | .inr _ => rfl
  have after : t p ∘ w = Sum.elim (toBools (x p)) fun k => xor (s p (answer k)) (toBools (O p (x p)) k) := funext fun
    | .inl i => (keeps p _ fun k h => Sum.inr_ne_inl (distinct (a₁ := .inr k) (a₂ := .inl i) h)).trans (reads p i)
    | .inr k => adds p k
  simp only [run, QOracleCircuit.op, Matrix.one_mul]
  exact onWires_takes w (by rw [before, after, oracleGate_mulVec_ket]) fun j h => keeps p j fun k => h (.inr k)

/-- A gate that permutes the basis states. -/
theorem gate {k : ℕ} {f : (Fin k → Bool) → Fin k → Bool} (mem : ⟨k, basisMap f⟩ ∈ gates) (w : Fin k → ι)
    (distinct : Injective w) (inside : ∀ p i, f (s p ∘ w) i = t p (w i))
    (outside : ∀ p j, (∀ i, w i ≠ j) → t p j = s p j) : Takes gates O 0 1 s t := by
  refine ⟨[.gate ⟨_, mem, w, distinct⟩], by simp, le_rfl, fun p => ?_⟩
  simp only [run, QOracleCircuit.op, Matrix.one_mul]
  exact onWires_takes ⟨w, distinct⟩ ((basisMap_mulVec_ket _ _).trans (congrArg ket (funext (inside p)))) (outside p)

/-- A NOT and a CNOT suffice to add any function of the qubit `c` to another qubit. -/
theorem addBit (hG : IsGateSet gates) {c j : ι} (ne : c ≠ j) (φ : Bool → Bool) :
    Takes gates O 0 2 s fun p => update (s p) j (xor (s p j) (φ (s p c))) := by
  have flip (s : P → ι → Bool) : ∀ b, Takes gates O 0 1 s fun p => update (s p) j (xor (s p j) b)
    | false => .of_eq (by simp)
    | true => gate (hG.contains (.inl rfl)) (fun _ => j) (fun _ _ _ => Subsingleton.elim _ _) (by simp)
        fun p i h => update_of_ne (h 0).symm _ _
  have copy (s : P → ι → Bool) : ∀ b, Takes gates O 0 1 s fun p => update (s p) j (xor (s p j) (b && s p c))
    | false => .of_eq (by simp)
    | true => gate (hG.contains (.inr (.inl rfl))) ![c, j] (by simp [Injective, Fin.forall_fin_two, ne, ne.symm])
        (by simp [Fin.forall_fin_two, ne]) fun p i h => update_of_ne (h 1).symm _ _
  refine ((copy s (xor (φ false) (φ true))).trans (flip _ (φ false))).trans (.of_eq (q := 0) (g := 0) (funext fun p => ?_))
  cases s p c <;> cases h : φ false <;> simp [h]

/-- To every qubit, add a function of one qubit that does not change. -/
theorem layer (hG : IsGateSet gates)
    (h : ∀ j, ∃ (c : ι) (φ : Bool → Bool), ∀ p, t p c = s p c ∧ t p j = xor (s p j) (φ (s p c))) :
    Takes gates O 0 (2 * Fintype.card ι) s t := by
  suffices ∀ done : Finset ι, Takes gates O 0 (2 * #done) s fun p j => if j ∈ done then t p j else s p j by
    simpa using this univ
  intro done
  induction done using Finset.cons_induction with
  | empty => exact .of_eq (by simp)
  | cons j done new ih =>
    obtain ⟨c, φ, h⟩ := h j
    rw [card_cons]
    refine ih.trans (q' := 0) (g' := 2) ?_
    by_cases same : c = j
    · exact .of_eq (funext₂ fun p i => by by_cases e : i = j <;> simp [e, same ▸ (h p).1])
    · refine (addBit hG same φ).trans (.of_eq (q := 0) (g := 0) (funext₂ fun p i => ?_))
      by_cases e : i = j <;> simp [e, new, h p]

end Takes
end QuantumLubyRackoff.Reduction
