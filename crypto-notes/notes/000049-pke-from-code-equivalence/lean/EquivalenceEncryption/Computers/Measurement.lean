import EquivalenceEncryption.Computers.UniversalCircuit
import Shared.Cryptography.Sampling

/-! # Composing quantum algorithms

A quantum algorithm of the library writes one circuit, runs it, and measures at the end. We show that nothing is gained by running
many such algorithms side by side, by running one on the output of another, or by measuring in the middle. `QSample` is the
quantum counterpart of the library's `PSample`. -/

noncomputable section
namespace EquivalenceEncryption.Circuits
open Matrix Function Complexity Cryptography Shared.Quantum

/-! ## Facts about states -/

section States
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Idle qubits do not change the outcome. -/
theorem outcomeProb_onWires (w : ι ↪ κ) (U : Op (ι → Bool)) (E : (ι → Bool) → Prop) :
    (outcomeProb (onWires w U *ᵥ zeros) fun z => E (z ∘ w)) = outcomeProb (U *ᵥ zeros) E := by
  have start : (zeros : Ket (κ → Bool)) = embedKet w (fun _ => false) zeros := by
    simp only [zeros, ket_def]
    exact funext fun z => (congrFun₂ (onWires_one w) z fun _ => false).symm
  rw [start, onWires_mulVec_embedKet, outcomeProb_embedKet]

theorem selectedBy_sideBySide (V : (κ → Bool) → Op (ι → Bool)) (φ : Ket (κ → Bool)) (ψ : Ket (ι → Bool)) :
    selectedBy V *ᵥ sideBySide φ ψ = fun z => φ (z ∘ Sum.inl) * (V (z ∘ Sum.inl) *ᵥ ψ) (z ∘ Sum.inr) :=
  funext fun z => (selectedBy_mulVec ..).trans (congrFun (mulVec_smul _ (φ (z ∘ Sum.inl)) ψ) _)

theorem blockwise_eq_prod [Coded κ] (U : κ → Op (ι → Bool)) :
    blockwise U = ((allOf κ).map fun k => onWires (Embedding.sectR k ι) (U k)).prod := by
  suffices ∀ l : List κ, l.Nodup → (l.map fun k => onWires (Embedding.sectR k ι) (U k)).prod =
      blockwise fun k => if k ∈ l then U k else 1 by simp [this _ nodup_allOf]
  intro l distinct
  induction l with
  | nil => simp [blockwise_one]
  | cons k l ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    rw [List.map_cons, List.prod_cons, ih distinct, onWires_block, blockwise_mul]
    exact congrArg blockwise (funext fun j => by by_cases h : j = k <;> simp [h, new])

theorem blockwise_zeros (U : κ → Op (ι → Bool)) : blockwise U *ᵥ zeros = fun z => ∏ k, (U k *ᵥ zeros) (curry z k) := by
  rw [← blockwise_mulVec_prod]
  congr 1
  ext z
  simp [zeros, ket_def, Finset.prod_boole, funext_iff]

/-- CNOT gates that copy the qubits `w k` of the second register to the qubits `k` of the first. -/
def copying (w : κ → ι) (l : List κ) : List (Gate (κ ⊕ ι)) := l.map fun k => (1, [.inr (w k), .inl k])

theorem copying_mulVec (w : κ → ι) {l : List κ} (distinct : l.Nodup) (ψ : Ket (κ ⊕ ι → Bool)) (u : κ → Bool) (z : ι → Bool) :
    (circuitOp (copying w l) *ᵥ ψ) (Sum.elim u z) = ψ (Sum.elim (fun k => if k ∈ l then u k ^^ z (w k) else u k) z) := by
  unfold copying
  induction l generalizing u with
  | nil => simp
  | cons k l ih =>
    obtain ⟨new, distinct⟩ := List.nodup_cons.1 distinct
    rw [List.map_cons, circuitOp_cons, ← mulVec_mulVec, gateOp_cnot Sum.inr_ne_inl,
      basisMap_mulVec_of_involutive fun y => by simp, Function.comp_apply, ← Sum.elim_update_left, ih distinct]
    congr 2
    funext j
    by_cases h : j = k <;> simp [h, new]

/-- **Deferred measurement.** After the copying, the part of the state in which the copy holds `u` is what a measurement with the
outcome `u` would have left. -/
theorem copying_eq_measuring [Coded κ] (w : κ → ι) (ψ : Ket (ι → Bool)) (u : κ → Bool) (z : ι → Bool) :
    (circuitOp (copying w (allOf κ)) *ᵥ sideBySide zeros ψ) (Sum.elim u z) = (proj (fun z => z ∘ w = u) *ᵥ ψ) z := by
  have same : (fun k => u k ^^ z (w k)) = (fun _ => false) ↔ z ∘ w = u := by simp [funext_iff, eq_comm (a := u _)]
  rw [copying_mulVec w nodup_allOf, proj_mulVec]
  by_cases h : z ∘ w = u <;> simp [sideBySide, zeros, ket_def, same, h]

end States

/-! ## Quantum algorithms -/

variable {α : Type} {e : α → Tree} {ι κ X Y Z : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (Z a)]
  [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Coded (κ a)] [∀ a, Fintype (κ a)] [∀ a, DecidableEq (κ a)] {μ : ∀ a, Law (Y a)}

/-- `μ a` is the distribution of the result when a machine writes a circuit on the qubits `ι a`, the circuit is run on |0…0⟩ and
measured, and a machine reads the outcome. -/
def QSampleOn (e : α → Tree) (ι : α → Type) [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (μ : ∀ a, Law (Y a)) : Prop :=
  ∃ (U : ∀ a, Op (ι a → Bool)) (read : ∀ a, (ι a → Bool) → Y a), Buildable e U ∧
    (PTime (ext e fun a => ι a → Bool) fun x => read x.1 x.2) ∧
    ∀ a E, (μ a).pr E = outcomeProb (U a *ᵥ zeros) fun z => E (read a z)

/-- Given the data `e a`, a quantum computer can draw from `μ a` in polynomial time. -/
def QSample (e : α → Tree) (μ : ∀ a, Law (Y a)) : Prop := ∃ q : α → ℕ, PTime e q ∧ QSampleOn e (fun a => Fin (q a)) μ

/-- This is the library's notion. -/
theorem qSamplable_iff [Coded α] : QSamplable μ ↔ QSample enc μ := by
  constructor
  · rintro ⟨⟨q, code, output⟩, ⟨hq : PolyTime q, hc : PolyTime code, ho : PolyTime fun x : α × List Bool => output x.1 x.2⟩, eq⟩
    refine ⟨q, hq.ptime, _, fun a z => output a (.ofFn z),
      .of_code (code := fun a => (code a).map fun g => (g.1.elim (fun k => k) fun _ => 0, g.2)) hq.ptime (by polytime),
      by polytime, fun a E => (eq a E).trans ?_⟩
    have names (g : ℕ ⊕ Empty) : numberedGate (g.elim (fun k => k) fun _ => 0) = g.elim numberedGate Empty.elim := by
      rcases g with k | ⟨⟨⟩⟩
      rfl
    simp only [QProgram.prob, codeOp_eq_prod, ← List.map_reverse, List.map_map, comp_def, names]
  · rintro ⟨q, hq, U, read, hU, fast, eq⟩
    obtain ⟨code, hc, operator⟩ := hU.exists_code
    have qubits := hq.polyTime
    have output : PTime enc fun x : α × List Bool => read x.1 fun i => x.2.getD i.val false :=
      fast.substAlong Prod.fst PTime.self.fst (by polytime)
    refine ⟨⟨q, fun a => (code a).map fun g => (.inl g.1, g.2), fun a l => read a fun i => l.getD i.val false⟩,
      ⟨qubits, by dsimp only; polytime, output.polyTime⟩, fun a E => (eq a E).trans ?_⟩
    simp [QProgram.prob, ← operator, codeOp_eq_prod, comp_def]

theorem QSampleOn.embed (h : QSampleOn e ι μ) (hι : Listed e ι) (w : ∀ a, ι a ↪ κ a) (hw : PTime (ext e ι) fun x => w x.1 x.2) :
    QSampleOn e κ μ := by
  obtain ⟨U, read, hU, fast, eq⟩ := h
  have restrict (f : ∀ a, ι a → κ a) (hf : PTime (ext e ι) fun x => f x.1 x.2) :
      PTime (ext e fun a => κ a → Bool) fun x => read x.1 fun i => x.2 (f x.1 i) := by polytime
  exact ⟨_, fun a z => read a (z ∘ w a), hU.onWires w hw, restrict (fun a => w a) hw,
    fun a E => (eq a E).trans (outcomeProb_onWires ..).symm⟩

theorem QSampleOn.qSample (h : QSampleOn e ι μ) (hι : Listed e ι) : QSample e μ :=
  let ⟨number, fast, _⟩ := hι.exists_equivFin
  ⟨_, .fintypeCard hι, h.embed hι (fun a => (number a).toEmbedding) fast.unlam⟩

/-- The circuit may use clean ancillas. -/
theorem Applicable.exists_qSample {U : ∀ a, Op (ι a → Bool)} (h : Applicable e U) (hι : Listed e ι)
    (read : ∀ a, (ι a → Bool) → Y a) (fast : PTime (ext e fun a => ι a → Bool) fun x => read x.1 x.2) :
    ∃ μ : ∀ a, Law (Y a), QSample e μ ∧ ∀ a E, (μ a).pr E = outcomeProb (U a *ᵥ zeros) fun z => E (read a z) := by
  obtain ⟨m, hm, W, hW, implements⟩ := h
  have state (a : α) := (hW.isUnitary a).isState_mulVec isState_zeros
  refine ⟨fun a => (state a).law.map fun z => read a fun i => z (.inl i),
    QSampleOn.qSample ⟨W, fun a z => read a fun i => z (.inl i), hW, by polytime, fun a E => (state a).pr_law _⟩
      (hι.sum (.fin hm)), fun a E => ?_⟩
  rw [Law.pr_map, IsState.pr_law, ← sideBySide_zeros, (implements a).mulVec_eq]
  exact outcomeProb_sideBySide_left _ isState_zeros fun z => E (read a z)

namespace QSample

theorem congr {ν : ∀ a, Law (Y a)} (h : QSample e μ) (eq : ∀ a, ν a = μ a) : QSample e ν := (funext eq : ν = μ) ▸ h

theorem pull {α' : Type} {e' : α' → Tree} (h : QSample e μ) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    QSample e' fun a => μ (φ a) :=
  let ⟨q, hq, _, read, hU, fast, eq⟩ := h
  ⟨_, hq.pull φ hφ, _, fun a => read (φ a), hU.pull φ hφ, fast.pull _ (hφ.ext_map fun a => Fin (q a) → Bool), fun a => eq (φ a)⟩

theorem map {g : ∀ a, Y a → Z a} (h : QSample e μ) (hg : PTime (ext e Y) fun x => g x.1 x.2) :
    QSample e fun a => (μ a).map (g a) :=
  let ⟨q, hq, U, read, hU, fast, eq⟩ := h
  ⟨q, hq, U, fun a z => g a (read a z), hU, hg.substAlong _ ptree_ext fast, fun a E => eq a fun y => E (g a y)⟩

/-- On inputs of polynomial length, the same qubits serve for every input. -/
theorem common {f : ∀ a, X a → Law (Y a)} (h : QSample (ext e X) fun x => f x.1 x.2) (short : Bounded e X) :
    ∃ q : α → ℕ, PTime e q ∧ QSampleOn (ext e X) (fun x => Fin (q x.1)) fun x => f x.1 x.2 := by
  obtain ⟨q, hq, h⟩ := h
  obtain ⟨N, hN, le⟩ := exists_common_bound hq short
  exact ⟨N, hN, h.embed (.fin hq) (fun x => Fin.castLEEmb (le x)) (PTime.var (ι := fun x => Fin (q x)))⟩

/-- **One algorithm may be run on the output of another.** The first is not measured. Its qubits select the second circuit. -/
protected theorem bind {f : ∀ a, Y a → Law (Z a)} (h : QSample e μ) (hf : QSample (ext e Y) fun x => f x.1 x.2) :
    QSample e fun a => (μ a).bind (f a) := by
  obtain ⟨q, hq, U, read, hU, fast, first⟩ := h
  obtain ⟨r, hr, V, read', hV, fast', second⟩ := common (e := e) (f := fun a z => f a (read a z))
    (hf.pull (fun x : Σ a, Fin (q a) → Bool => ⟨x.1, read x.1 x.2⟩) (ptree_ext.node fast)) (by ptime)
  have both := (Buildable.selected (V := fun a z => V ⟨a, z⟩) hV (.fin hq) (.fin hr)).mul
    (hU.applicable.onWires (fun _ => .inl) (.inl .var))
  obtain ⟨ν, hν, eq⟩ := both.exists_qSample (Y := Z) (by ptime)
    (fun a z => read' ⟨a, fun i => z (.inl i)⟩ fun i => z (.inr i))
    (fast'.pull (fun x : Σ a, Fin (q a) ⊕ Fin (r a) → Bool => ⟨⟨x.1, fun i => x.2 (.inl i)⟩, fun i => x.2 (.inr i)⟩) (by ptree))
  refine hν.congr fun a => Law.ext_pr fun y => ?_
  rw [eq, ← mulVec_mulVec, ← sideBySide_zeros, onWires_inl_sideBySide, selectedBy_sideBySide,
    outcomeProb_dependent (κ := Fin (r a)) _ fun z => V ⟨a, z⟩ *ᵥ zeros, Law.pr_bind, ex_eq_of_pr_eq_outcomeProb (first a)]
  exact Finset.sum_congr rfl fun z _ => congrArg _ (second ⟨a, z⟩ _)

/-- **Polynomially many algorithms may be run independently,** each on qubits of its own. -/
theorem pi {f : ∀ a, ι a → Law (Y a)} (hι : Listed e ι) (h : QSample (ext e ι) fun x => f x.1 x.2) :
    QSample e fun a => Law.pi (f a) := by
  obtain ⟨q, hq, U, read, hU, fast, eq⟩ := h.common hι.bounded
  have all : Buildable e fun a => blockwise (ι := Fin (q a)) fun i => U ⟨a, i⟩ := by
    simp only [blockwise_eq_prod]
    exact .prod (.allOf hι) (hU.onWires (fun x => .sectR x.2 _) (PTime.var.weaken.pair .var))
  refine QSampleOn.qSample ⟨_, fun a z i => read ⟨a, i⟩ fun j => z (i, j), all, ?_, fun a E => ?_⟩ (hι.prod (.fin hq))
  · exact .lam (hι.pull _ ptree_ext)
      (fast.pull (fun x : Σ x : Σ a, ι a × Fin (q a) → Bool, ι x.1 => ⟨⟨x.1.1, x.2⟩, fun j => x.1.2 (x.2, j)⟩) (by ptree))
  have state (i : ι a) := (hU.isUnitary ⟨a, i⟩).isState_mulVec isState_zeros
  have single : f a = fun i => (state i).law.map (read ⟨a, i⟩) :=
    funext fun i => Law.ext_pr fun y => (eq ⟨a, i⟩ _).trans ((state i).pr_law _).symm
  dsimp only
  rw [single, Law.pi_map, Law.pr_map, Law.pr, Law.ex_eq_sum_mass, ← (Equiv.curry (ι a) (Fin (q a)) Bool).sum_comp, blockwise_zeros]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Law.mass_pi]
  simp only [Law.mass_def, IsState.pr_law, outcomeProb_single, norm_prod, Finset.prod_pow, mul_ite, mul_one, mul_zero]
  rfl

/-- **An algorithm may measure in the middle.** It applies `U`, measures the qubits `w`, and goes on with a circuit `V u` that
depends on the outcome `u`. -/
theorem exists_of_measurement {U : ∀ a, Op (ι a → Bool)} {w : ∀ a, κ a → ι a} {V : ∀ a, (κ a → Bool) → Op (ι a → Bool)}
    {read : ∀ a, (κ a → Bool) → (ι a → Bool) → Y a} (hκ : Listed e κ) (hι : Listed e ι) (hU : Buildable e U)
    (hw : PTime (ext e κ) fun x => w x.1 x.2) (hV : Buildable (ext e fun a => κ a → Bool) fun x => V x.1 x.2)
    (fast : PTime (ext e fun a => (κ a → Bool) × (ι a → Bool)) fun x => read x.1 x.2.1 x.2.2) :
    ∃ μ : ∀ a, Law (Y a), QSample e μ ∧ ∀ a E, (μ a).pr E =
      ∑ u, outcomeProb (V a u *ᵥ proj (fun z => z ∘ w a = u) *ᵥ U a *ᵥ zeros) fun z => E (read a u z) := by
  have copy : Buildable e fun a => circuitOp (copying (w a) (allOf (κ a))) := .of_circuit (by polytime)
  obtain ⟨μ, hμ, eq⟩ := ((hV.selected hκ hι).mul (copy.mul (hU.onWires (fun _ => .inr) (.inr .var))).applicable).exists_qSample
    (hκ.sum hι) (fun a z => read a (fun k => z (.inl k)) fun i => z (.inr i)) (by polytime)
  refine ⟨μ, hμ, fun a E => ?_⟩
  rw [eq, ← mulVec_mulVec, ← mulVec_mulVec, ← sideBySide_zeros, onWires_inr_sideBySide, outcomeProb, sum_sumElim]
  simp only [selectedBy_mulVec, copying_eq_measuring]
  rfl

end QSample
end EquivalenceEncryption.Circuits
