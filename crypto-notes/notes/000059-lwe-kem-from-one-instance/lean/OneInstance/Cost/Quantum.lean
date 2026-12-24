import OneInstance.Definitions.Quantum
import OneInstance.Cost.Programs
import Shared.Quantum.Circuits.Implementable

/-!
# The costs of quantum programs add

A subroutine gets its own memories as before, and now also its own qubits. They stay in a product state with the other
qubits, so the probabilities of the outcomes multiply.
-/

noncomputable section
namespace OneInstance
open Complexity Matrix Shared.Quantum

/-! ## Two registers side by side -/

section
variable {k k' K : ℕ} (e : Fin k ⊕ Fin k' ≃ Fin K) (φ : Ket (Fin k → Bool)) (χ : Ket (Fin k' → Bool))

/-- The product of the states `φ` and `χ`, on qubits that are numbered by `e`. -/
def beside : Ket (Fin K → Bool) := fun z => φ (fun i => z (e (.inl i))) * χ fun i => z (e (.inr i))

theorem beside_comm : beside e φ χ = beside ((Equiv.sumComm _ _).trans e) χ φ := funext fun _ => mul_comm _ _

theorem beside_zeros : beside e zeros zeros = zeros :=
  funext fun z => (congrFun sideBySide_zeros (z ∘ e)).trans (zeros_comp_equiv e z)

theorem normSq_beside : normSq (beside e φ χ) = normSq φ * normSq χ :=
  (normSq_comp_equiv (sideBySide φ χ) (e.symm.arrowCongr (.refl Bool))).trans (normSq_sideBySide φ χ)

theorem gate_beside {G : Set QGate} (g : PlacedGate G (Fin k)) :
    (g.relabel (Function.Embedding.inl.trans e.toEmbedding)).op *ᵥ beside e φ χ = beside e (g.op *ᵥ φ) χ := by
  rw [PlacedGate.op_relabel]
  refine onWires_mulVec_mul (Function.Embedding.inl.trans e.toEmbedding) g.op φ
    (χ := fun z => χ fun i => z (e (.inr i))) fun v z => congrArg χ ?_
  exact overwrite_comp_of_disjoint _ v z (u := fun i => e (.inr i)) fun _ _ same => Sum.inl_ne_inr (e.injective same)

theorem measure_beside (i : Fin k) (b : Bool) :
    proj (· (e (.inl i)) = b) *ᵥ beside e φ χ = beside e (proj (· i = b) *ᵥ φ) χ := by
  funext z
  simp only [beside, proj_mulVec, ite_mul, zero_mul]

end

/-! ## The classical state after a measurement -/

variable {X Q R Y : Type} {s : State X}

theorem State.mem_withOutcome {w : X → F2} (mem : w ∈ s.wires) : (fun x : X × Bool => w x.1) ∈ s.withOutcome.wires :=
  .inr ⟨w, mem, rfl⟩

theorem State.Ready.withOutcome (ready : s.Ready) : s.withOutcome.Ready :=
  ⟨fun c => State.mem_withOutcome (ready.constants c), ready.unused.imp fun _ empty x => empty x.1⟩

theorem State.Contains.withOutcome {sub : State Q} {input : X → Q} {first : ℕ} (inside : s.Contains sub input first) :
    s.withOutcome.Contains sub.withOutcome (fun x => (input x.1, x.2)) first := by
  refine ⟨?_, fun x => inside.memories x.1⟩
  rintro _ (rfl | ⟨w, mem, rfl⟩)
  exacts [.inl rfl, State.mem_withOutcome (inside.wires w mem)]

/-! ## Subroutines -/

variable [Bits R] [Bits Y] {G : Set QGate} {price k k' K c d : ℕ}

theorem QuantumReaches.add {ψ : X → Ket (Fin k → Bool)} {p : X → Y → ℝ} (h : QuantumReaches G price k s ψ c p) (d : ℕ) :
    QuantumReaches G price k s ψ (c + d) p := by
  induction h with
  | stop holds => exact .stop holds
  | step step _ rest => rw [Nat.add_assoc]; exact .step step rest
  | gate g mem _ rest => rw [Nat.add_assoc]; exact .gate g mem rest
  | measure i _ rest => rw [Nat.add_assoc]; exact .measure i rest

variable (G price) in
/-- What the caller does after a subroutine. It has kept the wires `kept` and its own qubits, in the state `χ x`. Whatever
outcomes the subroutine has added to the input `x`, and in whatever state `φ` it has left its qubits, the caller goes on from
the answer `a` at a cost of `d`, and outputs `y` with probability `next x a y`. -/
def GoesOn (e : Fin k ⊕ Fin k' ≃ Fin K) (kept : Set (X → F2)) (χ : X → Ket (Fin k' → Bool)) (d : ℕ)
    (next : X → R → Y → ℝ) : Prop :=
  ∀ (X' : Type) (old : X' → X) (t : State X') (a : X' → R) (φ : X' → Ket (Fin k → Bool)),
    t.Ready → (∀ w ∈ kept, (fun x => w (old x)) ∈ t.wires) → t.Holds a →
    QuantumReaches G price K t (fun x => beside e (φ x) (χ (old x))) d fun x y => normSq (φ x) * next (old x) (a x) y

variable {e : Fin k ⊕ Fin k' ≃ Fin K} {χ : X → Ket (Fin k' → Bool)} {next : X → R → Y → ℝ}

/-- The caller carries out the rest of a subroutine, and goes on. The probability of an output is a sum over the answers. -/
theorem QuantumReaches.simulate {sub : State Q} {ψ : Q → Ket (Fin k → Bool)} {p : Q → R → ℝ} {kept : Set (X → F2)}
    {first : ℕ} (subroutine : QuantumReaches G price k sub ψ c p) (rest : GoesOn G price e kept χ d next) :
    ∀ (X' : Type) (old : X' → X) (t : State X') (input : X' → Q),
      t.Ready → (∀ w ∈ kept, (fun x => w (old x)) ∈ t.wires) → t.Contains sub input first →
      ∃ p' : X' → Y → ℝ, QuantumReaches G price K t (fun x => beside e (ψ (input x)) (χ (old x))) (c + d) p' ∧
        ∀ x, ∃ answers : Finset R, ∀ T, answers ⊆ T → ∀ y, p' x y = ∑ a ∈ T, p (input x) a * next (old x) a y := by
  classical
  induction subroutine with intro X' old t input ready keeps inside
  | @stop _ _ ψ c f done =>
    rw [Nat.add_comm]
    refine ⟨_, (rest X' old t (fun x => f (input x)) _ ready keeps fun j => inside.wires _ (done j)).add c,
      fun x => ⟨{f (input x)}, fun T mem y => ?_⟩⟩
    simp [Finset.singleton_subset_iff.1 mem]
  | step step _ goOn =>
    obtain ⟨u, step, inside⟩ := step.simulate inside
    obtain ⟨p', runs, sums⟩ := goOn X' old u input (step.ready ready) (fun w mem => step.wires_subset (keeps w mem)) inside
    rw [Nat.add_assoc]
    exact ⟨p', .step step runs, sums⟩
  | gate g mem _ goOn =>
    obtain ⟨p', runs, sums⟩ := goOn X' old t input ready keeps inside
    rw [Nat.add_assoc]
    refine ⟨p', .gate (g.relabel (Function.Embedding.inl.trans e.toEmbedding)) (inside.wires _ mem) ?_, sums⟩
    convert runs using 2 with x
    beta_reduce
    split_ifs
    exacts [gate_beside .., rfl]
  | measure i _ goOn =>
    obtain ⟨p', runs, sums⟩ := goOn (X' × Bool) (fun x => old x.1) _ _ ready.withOutcome
      (fun w mem => State.mem_withOutcome (keeps w mem)) inside.withOutcome
    rw [Nat.add_assoc]
    refine ⟨_, .measure (p := p') (e (.inl i)) (by simpa only [measure_beside] using runs), fun x => ?_⟩
    obtain ⟨answers₀, sum₀⟩ := sums (x, false)
    obtain ⟨answers₁, sum₁⟩ := sums (x, true)
    refine ⟨answers₀ ∪ answers₁, fun T both y => ?_⟩
    rw [Finset.union_subset_iff] at both
    simp only [sum₀ T both.1, sum₁ T both.2, add_mul, Finset.sum_add_distrib]

/-- Calling a subroutine `A`, whose qubits start at zero. -/
theorem QuantumReaches.call [Bits Q] {A : Q → Law R} {input : X → Q}
    (subroutine : QuantumReaches G price k (.start Q) (fun _ => zeros) c fun q => (A q).mass) (ready : s.Ready)
    (holds : s.Holds input) (rest : GoesOn G price e s.wires χ d next) :
    QuantumReaches G price K s (fun x => beside e zeros (χ x)) (c + d) fun x y => (A (input x)).ex fun a => next x a y := by
  classical
  obtain ⟨first, inside⟩ := ready.contains_start holds
  obtain ⟨p, runs, sums⟩ := subroutine.simulate rest X (fun x => x) s input ready (fun _ mem => mem) inside
  suffices (fun x y => (A (input x)).ex fun a => next x a y) = p by rwa [this]
  funext x y
  obtain ⟨answers, sum⟩ := sums x
  exact ((A (input x)).ex_eq_sum_of_subset (Finset.subset_union_right (s₁ := answers)) _).trans
    (sum _ Finset.subset_union_left y).symm

/-- Every program is a quantum program of the same cost, with no qubits. -/
theorem HasProgram.quantum [Bits X] {f : X → Y} (program : HasProgram f c) :
    HasQuantumProgram G price (fun x => .pure (f x)) c := by
  classical
  refine ⟨0, ?_⟩
  unfold HasProgram at program
  generalize State.start X = s at program
  induction program with
  | stop holds =>
    have certain : (fun x => (Law.pure (f x)).mass) = fun x y => if f x = y then normSq (zeros (ι := Fin 0)) else 0 := by
      funext x y
      rw [Law.mass_pure, isState_zeros.normSq_eq]
    exact certain ▸ .stop holds
  | step step _ rest => exact .step step rest

theorem quantumPrograms_composable : Algorithms.Composable ⟨HasQuantumProgram G price⟩ where
  circuit small := (HasProgram.of_hasCirc small).quantum
  sequence := by
    classical
    rintro X Q R S Y _ _ _ _ _ query next A B c d wired wired' ⟨k, first⟩ ⟨k', second⟩
    refine ⟨k + k', ?_⟩
    -- Call `A` on the first `k` qubits.
    rw [← beside_zeros finSumFinEquiv]
    refine first.call (next := fun x a => (B (next (x, a))).mass) State.start_ready wired ?_
    intro X' old t a φ ready keeps answer
    -- Call `B` on the other qubits, and output its answer.
    have input : t.Holds old := fun j => keeps _ (bit_mem_inputs j)
    have runs := second.call (e := (Equiv.sumComm _ _).trans finSumFinEquiv) (χ := φ) (d := 0)
      (next := fun x b y => normSq (φ x) * if b = y then 1 else 0) ready ((input.prodMk answer).rewire ready wired')
      fun X'' older u b φ' _ _ done => by
        convert QuantumReaches.stop done using 3
        simp [normSq_beside]
    simpa only [← beside_comm, Law.ex_const_mul, ← Law.pr_eq, ← Law.mass_def, Nat.add_zero] using runs

/-- **The costs of quantum programs add.** -/
theorem quantumPrograms_costsAdd (G : Set QGate) (price : ℕ) : (quantumPrograms G price).CostsAdd :=
  (quantumPrograms_composable (G := G) (price := price)).costsAdd

end OneInstance
