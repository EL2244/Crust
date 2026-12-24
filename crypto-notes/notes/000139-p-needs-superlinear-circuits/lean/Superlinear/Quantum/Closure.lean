import Superlinear.Quantum.Registers

/-! # Putting quantum circuits together

With gates on three qubits, a Boolean circuit is a quantum circuit of the same size, and circuits of both kinds can be
composed. A quantum circuit may change its input, so it is given a copy, at the price of one gate for each bit. -/

noncomputable section
namespace Superlinear
open Complexity

variable {α β γ : Type} [Bits α] [Bits β] [Bits γ] {k k' s t : ℕ}

theorem HasQuantumCirc.mono {f : α → Law β} (h : HasQuantumCirc k f s) (hs : s ≤ t) : HasQuantumCirc k f t := by
  obtain ⟨a, advice, C, output, isState, size, outcome⟩ := h
  exact ⟨a, advice, C, output, isState, size.trans hs, outcome⟩

theorem HasQuantumCirc.mono_arity {f : α → Law β} (h : HasQuantumCirc k f s) (hk : k ≤ k') : HasQuantumCirc k' f s := by
  classical
  obtain ⟨a, advice, C, output, isState, size, outcome⟩ := h
  obtain ⟨C', size', same⟩ := Quantum.hasGates_op (Shared.Quantum.gatesOn_mono hk) C
  exact ⟨a, advice, C', output, isState, size'.trans size, fun x E => (outcome x E).trans (by rw [← same])⟩

theorem HasQuantumCirc.congr {f g : α → Law β} (h : HasQuantumCirc k f s) (same : ∀ x, g x = f x) :
    HasQuantumCirc k g s := by
  rwa [funext same]

/-- The empty circuit outputs its input. -/
theorem HasQuantumCirc.input : HasQuantumCirc k (fun x : α => Law.pure x) 0 := by
  classical
  refine ⟨0, Shared.Quantum.zeros, [], Sum.inl, Shared.Quantum.isState_ket _, le_rfl,
    fun x => Quantum.measures_iff.1 fun φ => ?_⟩
  have start := Shared.Quantum.sideBySide_ket (bitsOf x) fun _ : Fin 0 => false
  rw [Shared.Quantum.QCircuit.op, Matrix.one_mulVec]
  exact ((congrArg (Quantum.born · fun z => φ (z ∘ Sum.inl)) start).trans (Quantum.born_ket _ _)).symm

/-- Outputs can be dropped, repeated and reordered. -/
theorem HasQuantumCirc.rewire {Ω : Type} {μ : α → Law Ω} {g : Ω → β} {g' : Ω → γ}
    (h : HasQuantumCirc k (fun x => (μ x).map g) s) (among : ∀ j, ∃ i, ∀ ω, bit j (g' ω) = bit i (g ω)) :
    HasQuantumCirc k (fun x => (μ x).map g') s := by
  obtain ⟨a, advice, C, output, isState, size, outcome⟩ := h
  choose source same using among
  refine ⟨a, advice, C, output ∘ source, isState, size, fun x E => Eq.trans ?_ (outcome x fun b => E (b ∘ source))⟩
  have sameBits (ω : Ω) : bitsOf (g' ω) = bitsOf (g ω) ∘ source :=
    funext fun j => congrArg (fun b : F2 => decide (b = 1)) (same j ω)
  simp only [Law.pr_map, sameBits]

/-- A Boolean circuit reads the output of a quantum circuit. Its gates are appended one at a time. -/
theorem HasQuantumCirc.map_output {f : α → Law β} {g : β → γ} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s)
    (hg : HasCirc g t) : HasQuantumCirc k (fun x => (f x).map g) (s + t) := by
  classical
  obtain ⟨n, size, S, circuit, wires⟩ := hg
  refine HasQuantumCirc.mono (s := s + n) ?_ (by omega)
  clear size
  induction circuit generalizing γ with
  | start =>
    have withConstants : HasQuantumCirc k (fun x => (f x).map fun y => (y, fun c : F2 => c)) (s + 0) :=
      (Quantum.appendable_const fun c : F2 => c).append hf
    refine withConstants.rewire fun j => ?_
    obtain ⟨i, hi⟩ | ⟨c, hc⟩ := wires j
    · exact ⟨.inl i, fun y => (congrFun hi y).symm⟩
    · exact ⟨.inr ⟨c, ()⟩, fun y => (congrFun hc y).symm⟩
  | @gate n S a b op _ ha hb ih =>
    -- Before the last gate, keep its two arguments and all outputs that exist already.
    let earlier (y : β) : F2 × F2 × (Idx γ → F2) :=
      (a y, b y, fun j => if (fun y => bit j (g y)) ∈ S then bit j (g y) else a y)
    have before : HasQuantumCirc k (fun x => (f x).map earlier) (s + n) := by
      refine ih ?_
      rintro (_ | _ | ⟨j, _⟩)
      · exact ha
      · exact hb
      · show (fun y => if (fun y => bit j (g y)) ∈ S then bit j (g y) else a y) ∈ S
        by_cases old : (fun y => bit j (g y)) ∈ S
        · simpa only [ite_eq_left old] using old
        · simpa only [ite_eq_right old] using ha
    have after : HasQuantumCirc k (fun x => (f x).map fun y => (earlier y, op (a y) (b y))) (s + n + 1) :=
      (Quantum.appendable_gate (β := F2 × F2 × (Idx γ → F2)) hk op (Sum.inl ()) (Sum.inr (Sum.inl ()))).append before
    refine after.rewire fun j => ?_
    obtain new | old := wires j
    · exact ⟨Sum.inr (), congrFun new⟩
    · exact ⟨Sum.inl (Sum.inr (Sum.inr ⟨j, ()⟩)), fun y => (ite_eq_left old).symm⟩

/-- A Boolean circuit is a quantum circuit of the same size. -/
theorem HasQuantumCirc.of_hasCirc {g : α → β} (hk : 3 ≤ k) (h : HasCirc g s) :
    HasQuantumCirc k (fun x => Law.pure (g x)) s :=
  (HasQuantumCirc.input.map_output hk h).mono (Nat.zero_add s).le

/-- A second quantum circuit reads the output of the first, and both outputs are kept. -/
theorem HasQuantumCirc.bind_pair {f : α → Law β} {g : β → Law γ} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s)
    (hg : HasQuantumCirc k g t) :
    HasQuantumCirc k (fun x => (f x).bind fun y => (g y).map fun z => (y, z)) (s + t + len β) :=
  ((Quantum.appendable_circuit hk hg).append hf).mono (by omega)

/-- The same, with only the second output. -/
theorem HasQuantumCirc.bind_output {f : α → Law β} {g : β → Law γ} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s)
    (hg : HasQuantumCirc k g t) : HasQuantumCirc k (fun x => (f x).bind g) (s + t + len β) :=
  (hf.bind_pair hk hg).map_output (g := Prod.snd) (t := 0) hk IsProj.id.snd.hasCirc

/-- A quantum circuit that also outputs its input. -/
theorem HasQuantumCirc.keep_input {f : α → Law β} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s) :
    HasQuantumCirc k (fun x => (f x).map fun y => (x, y)) (s + len α) :=
  (HasQuantumCirc.input.bind_pair hk hf).mono (by omega)

/-- A Boolean circuit before a quantum circuit. -/
theorem HasQuantumCirc.comp {f : β → Law γ} {g : α → β} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s) (hg : HasCirc g t) :
    HasQuantumCirc k (fun x => f (g x)) (s + t + len β) :=
  ((HasQuantumCirc.of_hasCirc hk hg).bind_output hk hf).mono (by omega)

/-- A Boolean circuit after a quantum circuit. It may read the input too. -/
theorem HasQuantumCirc.map {f : α → Law β} {g : α × β → γ} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s) (hg : HasCirc g t) :
    HasQuantumCirc k (fun x => (f x).map fun y => g (x, y)) (s + t + len α) :=
  ((hf.keep_input hk).map_output hk hg).mono (by omega)

/-- A second quantum circuit, with its own advice, reads the input and the output of the first. -/
theorem HasQuantumCirc.bind {f : α → Law β} {g : α × β → Law γ} (hk : 3 ≤ k) (hf : HasQuantumCirc k f s)
    (hg : HasQuantumCirc k g t) :
    HasQuantumCirc k (fun x => (f x).bind fun y => g (x, y)) (s + t + 2 * len α + len β) :=
  ((hf.keep_input hk).bind_output hk hg).mono (by rw [len_prod]; omega)

end Superlinear
