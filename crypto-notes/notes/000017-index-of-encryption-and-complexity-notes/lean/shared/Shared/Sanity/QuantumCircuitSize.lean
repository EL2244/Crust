import Shared.Quantum.Circuits.Indist
import Shared.Quantum.Circuits.Attackers
import Shared.Quantum.Circuits.Control
import Shared.Quantum.Circuits.Phases
import Shared.Probability.Bernoulli

/-! # Tests of the size of quantum circuits and of quantum attackers

This file tests `HasQCircuit`, `HasQCirc`, `QIndist` and `QUnpredictable`. The size bounds how many bits a circuit reads and writes,
provided that the number of qubits of a gate is bounded. Every circuit of unitary gates counts as an attacker, easy cases are
broken, and small circuits fail on parity. `QUnpredictable` asks nothing when the answer is too long, and `HasQCirc` asks
nothing when the output has no bits. -/

noncomputable section
namespace Shared.Quantum.Sanity.QuantumCircuitSize
open Matrix Function Complexity Cryptography
variable {G : Set QGate} {advice : Advice} {ι In Out : Type}

/-! ## The size bounds what a circuit can read and write -/

section Size
variable [Fintype In] [DecidableEq In] [Fintype Out] {f : (In → Bool) → Law (Out → Bool)} {s k : ℕ}

/-- A circuit commutes with flipping a qubit that none of its gates touches. -/
theorem op_flip [Fintype ι] [DecidableEq ι] (i : ι) (e : Equiv.Perm (ι → Bool)) (he : ∀ z, e z = update z i (!z i)) :
    ∀ C : QCircuit G ι, (∀ g ∈ C, i ∉ Set.range g.wires) → C.op.submatrix e e = C.op
  | [], _ => submatrix_one_equiv e
  | g :: C, h => by
    rw [QCircuit.op_cons, ← submatrix_mul_equiv _ _ _ e, op_flip i e he C fun g hg => h g (List.mem_cons_of_mem _ hg)]
    have hi := h g List.mem_cons_self
    have same (z : ι → Bool) : e z ∘ g.wires = z ∘ g.wires :=
      funext fun a => by rw [he]; exact update_of_ne (fun e => hi ⟨a, e⟩) ..
    congr 1
    ext y x
    simp only [submatrix_apply, PlacedGate.op, onWires, of_apply, same]
    congr 1
    refine propext (forall₂_congr fun j _ => ?_)
    rw [he, he]
    by_cases e : j = i
    · subst e; simp
    · simp [update_of_ne e]

/-- A circuit of size `s` with gates on at most `k` qubits ignores an input bit, whatever its advice, if the input bits
outnumber `k s` plus the number of outputs. -/
theorem exists_ignored_bit (arity : ∀ g ∈ G, g.arity ≤ k) (h : HasQCircuit G advice f s)
    (small : k * s + Fintype.card Out < Fintype.card In) : ∃ i, ∀ x E, (f (update x i (!x i))).pr E = (f x).pr E := by
  classical
  obtain ⟨A, σ, size, -, hf⟩ := h
  have touched : ∀ C : QCircuit G (In ⊕ Fin A.ancillas), ∃ T : Finset (In ⊕ Fin A.ancillas),
      T.card ≤ k * C.length ∧ ∀ g ∈ C, ∀ a, g.wires a ∈ T := by
    intro C
    induction C with
    | nil => exact ⟨∅, by simp, by simp⟩
    | cons g C ih =>
      obtain ⟨T, card, mem⟩ := ih
      refine ⟨Finset.univ.image g.wires ∪ T, (Finset.card_union_le ..).trans ?_, ?_⟩
      · have := (Finset.card_image_le (s := Finset.univ) (f := g.wires)).trans_eq (Finset.card_fin _)
        have := arity _ g.mem
        rw [List.length_cons, mul_add]; omega
      · intro g' hg a
        obtain rfl | hg := List.mem_cons.1 hg
        · simp
        · exact Finset.mem_union_right _ (mem g' hg a)
  obtain ⟨T, card, mem⟩ := touched A.circuit
  have lt : (T ∪ Finset.univ.image A.output).card < (Finset.univ.image (Sum.inl : In → In ⊕ Fin A.ancillas)).card := by
    have h₁ := Finset.card_union_le T (Finset.univ.image A.output)
    have h₂ := (Finset.card_image_le (s := Finset.univ) (f := A.output)).trans_eq Finset.card_univ
    have h₃ : k * A.circuit.length ≤ k * s := Nat.mul_le_mul_left k ((Nat.le_add_right _ _).trans size)
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ]; omega
  obtain ⟨j, hj, free⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
  refine ⟨i, fun x E => ?_⟩
  have inv : Involutive fun z : In ⊕ Fin A.ancillas → Bool => update z (.inl i) (!z (.inl i)) := fun z => by simp
  let e : Equiv.Perm (In ⊕ Fin A.ancillas → Bool) := inv.toPerm _
  have comm := op_flip (.inl i) e (fun _ => rfl) A.circuit fun g hg ⟨a, ha⟩ =>
    free (Finset.mem_union_left _ (ha ▸ mem g hg a))
  have start : inputState (update x i (!x i)) σ = inputState x σ ∘ e := by
    ext z
    have left : e z ∘ Sum.inl = update (z ∘ Sum.inl) i (!z (.inl i)) := update_comp_eq_of_injective _ Sum.inl_injective ..
    have right : e z ∘ Sum.inr = z ∘ Sum.inr := funext fun a => by simp [e]
    simp only [inputState, Function.comp_apply, left, right]
    congr 1
    refine ket_apply_congr ⟨fun h => ?_, fun h => ?_⟩
    · have := congrFun h i
      simp only [Function.comp_apply, update_self] at this
      rw [h, this]; simp
    · subst h; simp
  have out (z : In ⊕ Fin A.ancillas → Bool) : e z ∘ A.output = z ∘ A.output := funext fun o =>
    update_of_ne (fun h => free (Finset.mem_union_right _ (Finset.mem_image.2 ⟨o, Finset.mem_univ _, h⟩))) ..
  rw [hf, hf, CircuitAlgorithm.probWithAdvice, CircuitAlgorithm.probWithAdvice, start, ← comm, submatrix_mulVec_equiv, comm,
    comp_assoc, Equiv.self_comp_symm, comp_id, ← outcomeProb_comp_equiv (A.circuit.op *ᵥ inputState x σ) _ e]
  simp only [out]

/-- With gates on at most `k` qubits, a function of `n` bits that changes with every bit at every input, as parity does, takes
size at least `(n − 1) / k`, even with error 1/3 and quantum advice. -/
theorem sensitive_function_needs_gates {f : (In → Bool) → Law (Unit → Bool)} (h : HasQCircuit (gatesOn k) advice f s)
    {p : (In → Bool) → Bool} (sensitive : ∀ x i, p (update x i (!x i)) = !p x)
    (correct : ∀ x, 2 / 3 ≤ (f x).pr (· () = p x)) : Fintype.card In ≤ k * s + 1 := by
  by_contra lt
  obtain ⟨i, same⟩ := exists_ignored_bit (fun _ hg => hg.1) h (by simpa using lt)
  let x : In → Bool := fun _ => false
  have h₁ := correct (update x i (!x i))
  have h₂ := (f x).pr_not (· () = p x)
  rw [same, sensitive] at h₁
  have h₃ : ((f x).pr fun y => y () = !p x) = (f x).pr fun y => ¬y () = p x := Law.pr_congr _ fun y => by
    cases y () <;> cases p x <;> simp
  linarith [correct x]

/-- If gates may act on all the qubits, then one gate, with an ancilla for each output, computes any function. So a set of
gates has to be fixed before the length of the input. -/
theorem one_large_gate_computes_anything [DecidableEq Out] (g : (In → Bool) → Out → Bool) :
    HasQCircuit (gatesOn (Fintype.card In + Fintype.card Out)) advice (fun x => .pure (g x)) (1 + Fintype.card Out) := by
  classical
  refine (implementable_gatesOn (a := 0) (isUnitary_xorOracle g) (by simp)).hasQCircuit Advice.permits_zeros Embedding.inr
    (fun x E => ?_) (by omega)
  rw [inputState_zeros, xorOracle, basisMap_mulVec_ket, outcomeProb_ket, Law.pr_pure]
  exact if_congr (iff_of_eq (congrArg E (funext fun k => (Bool.false_xor _).symm))) rfl rfl

/-- The outputs are distinct qubits, so there are at most as many as the inputs and the size together. -/
theorem card_output_le (h : HasQCircuit G advice f s) : Fintype.card Out ≤ Fintype.card In + s := by
  obtain ⟨A, -, size, -⟩ := h
  have := Fintype.card_le_of_embedding A.output
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  unfold CircuitAlgorithm.size at size
  omega

end Size

/-- A circuit writes an output only through its bits. If the output has no bits, every function has a circuit of size 0. So the
types in a statement need bits that determine the element. -/
theorem hasQCirc_of_no_bits (G : Set QGate) (advice : Advice) {X Y : Type} [Bits X] [Bits Y] [IsEmpty (Idx Y)]
    (f : X → Law Y) : HasQCirc G advice f 0 := by
  classical
  letI := Fintype.ofFinite (Idx X)
  refine hasQCirc_iff.2 ⟨_, (hasQCircuit_id (In := Idx X)).select (Embedding.ofIsEmpty (α := Idx Y)), fun x => ?_⟩
  exact Law.ext' fun φ => by
    simp [Subsingleton.elim (toBools _ : Idx Y → Bool) isEmptyElim, Subsingleton.elim (_ ∘ _ : Idx Y → Bool) isEmptyElim]

/-! ## Attackers -/

section Attackers
variable {X Y : Type} [Bits X] [Bits Y] {s : ℕ}

/-- An attacker of size 0 tells 0 from 1, over any set of gates. -/
theorem not_qIndist_zero_one {ε : ℝ} (lt : ε < 1) : ¬QIndist G advice 0 ε (.pure (1 : F2)) (.pure 0) := fun h => by
  have := h Law.pure hasQCirc_id
  simp [advantage, Law.pr_pure] at this
  linarith

/-- Whatever a Boolean circuit tells apart with certainty, a quantum circuit of proportional size tells apart too. -/
theorem not_qIndist_of_hasCirc (hG : toffoliHadamard ⊆ G) {D : X → F2} (hD : HasCirc D s) {μ ν : Law X}
    (yes : μ.pr (D · = 1) = 1) (no : ν.pr (D · = 1) = 0) {ε : ℝ} (hε : ε < 1) : ¬QIndist G advice (9 * s + 2) ε μ ν := fun h => by
  have := h.indist hG le_rfl D hD
  rw [yes, no] at this
  norm_num at this
  linarith

open Classical in
/-- Indistinguishability bounds the advantage of every circuit of unitary gates with one output bit. -/
theorem qIndist_covers_every_circuit (unitary : ∀ g ∈ G, IsUnitary g.matrix) {S : ℕ} {ε : ℝ} {μ ν : Law X}
    (h : QIndist G advice S ε μ ν) (A : CircuitAlgorithm G (Idx X) Unit) (size : A.size ≤ S)
    {σ : Ket (Fin A.ancillas → Bool)} (allowed : advice.Allows σ) :
    |(μ.ex fun x => A.probWithAdvice σ (toBools x) (· () = true)) -
      ν.ex fun x => A.probWithAdvice σ (toBools x) (· () = true)| ≤ ε := by
  have permits := Advice.allows_iff.1 allowed
  let g := A.lawWithAdvice unitary permits.1
  have back (y : Unit → Bool) : toBools (if y () then 1 else 0 : F2) = y := by
    ext ⟨⟩; cases y () <;> simp [toBools, bit]
  have accept (x) : ((g (toBools x)).map fun y => (if y () then 1 else 0 : F2)).pr (· = 1) =
      A.probWithAdvice σ (toBools x) (· () = true) :=
    (Law.pr_congr (g (toBools x)) fun y => by simp).trans (A.pr_lawWithAdvice ..)
  have := h (fun x => (g (toBools x)).map fun y => if y () then 1 else 0)
    (hasQCirc_iff.2 ⟨g, (A.hasQCircuit_lawWithAdvice unitary permits).mono size, fun x => by
      rw [Law.map_map]; exact congrArg (g (toBools x)).map (funext back).symm⟩)
  simpa only [advantage, Law.pr_bind, accept] using this

/-- A uniform string of `n + 1` bits with the parity `b`. -/
def withParity (n : ℕ) (b : F2) : Law (Str (n + 1)) := law fun x : Str (n + 1) => x + Pi.single 0 (∑ i, x i + b)

/-- A string drawn from `withParity n b` has the parity `b`, so the laws for 0 and 1 have disjoint supports. -/
theorem parity_withParity (n : ℕ) (b : F2) : ((withParity n b).pr fun x => ∑ i, x i = b) = 1 := by
  refine (Law.pr_congr (unif (Str (n + 1))) fun x => iff_true_intro ?_).trans (Law.pr_true _)
  simp [Finset.sum_add_distrib, ← add_assoc, CharTwo.add_self_eq_zero]

/-- Circuits that are too small to read all bits have advantage 0 between even and odd strings, even with quantum advice. -/
theorem qIndist_withParity {k n S : ℕ} (small : k * S < n) :
    QIndist (gatesOn k) advice S 0 (withParity n 0) (withParity n 1) := fun D hD => by
  classical
  obtain ⟨g, hg, e⟩ := hasQCirc_iff.1 hD
  obtain ⟨⟨i, ⟨⟩⟩, same⟩ := exists_ignored_bit (fun _ hg => hg.1) hg (by
    simpa [card_idx] using small)
  have accept (x) : (D x).pr (· = 1) = (g (toBools x)).pr (· () = true) := by
    rw [e]; exact Law.pr_congr _ fun b => decide_eq_true_iff.symm
  have flip (x) : (D (x + Pi.single i 1)).pr (· = 1) = (D x).pr (· = 1) := by
    rw [accept, accept, ← same (toBools x)]
    congr 2
    ext ⟨j, ⟨⟩⟩
    have : ∀ c : F2, decide (c + 1 = 1) = !decide (c = 1) := by decide
    by_cases h : j = i
    · subst h; rw [update_self]; simpa [toBools, bit] using this (x j)
    · rw [update_apply]
      split
      · exact absurd (congrArg Sigma.fst ‹_›) h
      · simp [toBools, bit, h]
  have shifted := (law_equiv (Equiv.addRight (Pi.single i 1 : Str (n + 1))) fun x => x + Pi.single 0 (∑ i, x i + 1)).symm
  rw [advantage, withParity, withParity, shifted]
  refine (abs_eq_zero.2 (sub_eq_zero.2 (congrArg (unif _).ex (funext fun x => ?_)))).le
  refine (flip _).symm.trans (congrArg (fun y => (D y).pr (· = 1)) ?_)
  simp [Finset.sum_add_distrib, add_assoc, CharTwo.add_self_eq_zero, add_comm (Pi.single i 1 : Str (n + 1))]

/-- A value that is part of the input is predicted at size 0. -/
theorem not_qUnpredictable_shown (μ : Law X) {ε : ℝ} (hε : ε < 1) :
    ¬QUnpredictable G advice (μ.map fun x => (x, x)) 0 ε := fun h => by
  have := h.success_le hasQCirc_id
  simp [Law.pr] at this
  linarith

/-- A fair bit that is independent of the input is guessed with probability at most one half. -/
theorem qUnpredictable_fair_bit (μ : Law X) : QUnpredictable G advice (μ.prod (unif F2)) s (1 / 2) := fun A _ => by
  change (μ.ex fun x => (unif F2).ex fun b => (A x).pr fun v => ∀ j, v j = b) ≤ 1 / 2
  refine Law.ex_le_const _ fun x => ?_
  have disjoint := (A x).pr_not fun v => v () = 0
  have zero : ((A x).pr fun v => ∀ j, v j = 0) = (A x).pr fun v => v () = 0 := Law.pr_congr _ fun _ => ⟨(· ()), fun h _ => h⟩
  have one : ((A x).pr fun v => ∀ j, v j = 1) = (A x).pr fun v => ¬v () = 0 :=
    Law.pr_congr _ fun v => ⟨fun h => by rw [h ()]; decide, fun h _ => by revert h; generalize v () = c; revert c; decide⟩
  rw [ex_unif_F2, zero, one]
  linarith

/-- Unpredictability holds for want of attackers if the answer is longer than the input and the size together. -/
theorem qUnpredictable_of_long_answer (μ : Law (X × Y)) {S : ℕ} (long : len X + S < len Y) (ε : ℝ) :
    QUnpredictable G advice μ S ε := fun A hA => by
  classical
  obtain ⟨g, hg, -⟩ := hasQCirc_iff.1 hA
  have := card_output_le hg
  simp only [card_idx, len_pi, len_F2] at this
  simp [card_idx] at this
  omega

end Attackers

end Shared.Quantum.Sanity.QuantumCircuitSize
