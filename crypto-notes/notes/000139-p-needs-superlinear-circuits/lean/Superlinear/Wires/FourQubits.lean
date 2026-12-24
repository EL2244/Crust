import Superlinear.Wires.History

/-! # A wired circuit is a circuit of channels on four qubits

Give each wire a qubit. A gate copies the two wires that it reads to the two that it writes, resets those of the former
that are quantum, and applies its channel to the latter. So a quantum wire is moved, whereas a classical wire stays
behind for its other readers. Its qubit is only ever copied, and its measurement can wait until the end. -/

noncomputable section
namespace Superlinear
open Shared.Quantum Wires Matrix Function Finset

namespace Wires
variable {ι κ μ : Type}

open Classical in
/-- The string `y`, with the bits in `S` set to zero. -/
def reset (S : ι → Prop) (y : ι → Bool) (i : ι) : Bool := if S i then false else y i

theorem reset_eq_true {S : ι → Prop} {y : ι → Bool} {i : ι} : reset S y i = true ↔ ¬S i ∧ y i = true := by
  by_cases h : S i <;> simp [reset, h]

theorem reset_eq_iff {S : ι → Prop} {y z : ι → Bool} {i : ι} : reset S y i = reset S z i ↔ (¬S i → y i = z i) := by
  by_cases h : S i <;> simp [reset, h]

theorem overwrite_trans_comp (o : μ ↪ κ) (w : κ ↪ ι) (p : μ → Bool) (y : ι → Bool) :
    overwrite (o.trans w) p y ∘ w = overwrite o p (y ∘ w) :=
  (eq_overwrite_iff ..).2
    ⟨fun _ outside => overwrite_of_notMem (o.trans w) p y fun ⟨j, same⟩ => outside ⟨j, w.injective same⟩,
      overwrite_comp (o.trans w) p y⟩

variable [Fintype ι] [DecidableEq ι] {Φ : Op (Fin 2 → Bool) → Op (Fin 2 → Bool)}

/-- `gate` applies `Φ` to the qubits `r`, writes the result on the qubits `o`, and resets the qubits in `used`. -/
def ReadsAndWrites (gate : Op (ι → Bool) → Op (ι → Bool)) (Φ : Op (Fin 2 → Bool) → Op (Fin 2 → Bool)) (r : Fin 2 → ι)
    (o : Fin 2 ↪ ι) (used : ι → Prop) : Prop :=
  ∀ a b, a ∘ o = b ∘ o → gate (dyad a b) = written o (Φ (dyad (a ∘ r) (b ∘ r))) (reset used a) (reset used b)

/-- A channel can do this, because what is reset has been copied first. -/
theorem exists_readsAndWrites (channel : IsChannel Φ) (r : Fin 2 → ι) (o : Fin 2 ↪ ι) {used : ι → Prop}
    (read : ∀ i, used i → ∃ j, r j = i) : ∃ gate, IsChannel gate ∧ ReadsAndWrites gate Φ r o used := by
  obtain ⟨load, isChannel, loads⟩ := exists_classical_channel (fun a : ι → Bool => overwrite o (a ∘ r) (reset used a))
    (· ∘ o) fun a b same old => funext fun i => by
      obtain ⟨outside, copies⟩ := (overwrite_eq_iff ..).1 same
      by_cases moved : used i
      · obtain ⟨j, rfl⟩ := read i moved
        exact congrFun (copies.trans (overwrite_comp ..)) j
      by_cases output : i ∈ Set.range o
      · obtain ⟨j, rfl⟩ := output
        exact congrFun old j
      · simpa only [overwrite_of_notMem _ _ _ output, reset, ite_eq_right moved] using outside i output
  refine ⟨_, (Sanity.isChannel_gate ⟨2, le_rfl, o, Φ, channel, rfl⟩).comp isChannel, fun a b same => ?_⟩
  simp only [loads a b same, onQubits_dyad o channel, written, overwrite_comp, overwrite_overwrite]

/-- It needs to touch only the qubits `r` and `o`. -/
theorem exists_local_readsAndWrites (channel : IsChannel Φ) (r : Fin 2 → ι) (o : Fin 2 ↪ ι) {used : ι → Prop}
    (read : ∀ i, used i → ∃ j, r j = i) : ∃ gate, IsChannelOn 4 gate ∧ ReadsAndWrites gate Φ r o used := by
  obtain ⟨m, few, w, r, o, rfl, rfl⟩ :
      ∃ m ≤ 4, ∃ (w : Fin m ↪ ι) (r' : Fin 2 → Fin m) (o' : Fin 2 ↪ Fin m), w ∘ r' = r ∧ o'.trans w = o := by
    let S := univ.image (Sum.elim r o)
    let number (j) := S.equivFin ⟨Sum.elim r o j, mem_image_of_mem _ (mem_univ j)⟩
    let w := S.equivFin.symm.toEmbedding.trans (Embedding.subtype _)
    have back (j) : w (number j) = Sum.elim r o j := congrArg Subtype.val (S.equivFin.symm_apply_apply _)
    exact ⟨_, card_image_le, w, number ∘ .inl,
      ⟨number ∘ .inr, fun i j same => o.injective ((back (.inr i)).symm.trans ((congrArg w same).trans (back _)))⟩,
      funext fun j => back (.inl j), Embedding.ext fun j => back (.inr j)⟩
  obtain ⟨gate, isChannel, acts⟩ := exists_readsAndWrites channel r o (used := used ∘ w)
    fun i moved => (read _ moved).imp fun _ same => w.injective same
  refine ⟨onQubits w gate, ⟨m, few, w, gate, isChannel, rfl⟩, fun a b same => ?_⟩
  have inside (p a) :
      overwrite w (overwrite o p (reset (used ∘ w) (a ∘ w))) a = overwrite (o.trans w) p (reset used a) := by
    refine (overwrite_eq_iff ..).2 ⟨fun i outside => ?_, (overwrite_trans_comp o w p (reset used a)).symm⟩
    rw [overwrite_of_notMem _ _ _ fun ⟨j, same⟩ => outside ⟨o j, same⟩, reset,
      ite_eq_right fun moved => (read i moved).elim fun j same => outside ⟨r j, same⟩]
  rw [onQubits_dyad w isChannel, acts _ _ same]
  simp only [written, expand_expand, dyad_expand, inside]
  rfl

end Wires

namespace WiredCircuit
variable {In Out : Type} (C : WiredCircuit In Out)

/-- The wire is quantum, and gate `g` reads it. -/
def UsesUp (g : Fin C.size) (w : C.Wire) : Prop := ¬C.IsClassical w ∧ ∃ i, C.reads g i = w

/-- The wires, with zeros on those that the first `t` gates have used up. -/
def remaining (t : ℕ) : (C.Wire → Bool) → C.Wire → Bool := reset fun w => ∃ g : Fin C.size, g < t ∧ C.UsesUp g w

theorem remaining_zero (y : C.Wire → Bool) : C.remaining 0 y = y :=
  funext fun _ => ite_eq_right fun ⟨_, negative, _⟩ => Nat.not_lt_zero _ negative

theorem remaining_succ (g : Fin C.size) (p y) : C.remaining (g + 1) (overwrite (C.writes g) p y) =
    overwrite (C.writes g) p (reset (C.UsesUp g) (C.remaining g y)) := by
  refine (eq_overwrite_iff ..).2 ⟨fun w outside => ?_, funext fun j => ?_⟩
  · have cases : (∃ g' : Fin C.size, g'.val < g + 1 ∧ C.UsesUp g' w) ↔
        C.UsesUp g w ∨ ∃ g' : Fin C.size, g'.val < g ∧ C.UsesUp g' w := by
      simp only [Nat.lt_succ_iff_lt_or_eq, Fin.val_inj, or_and_right, exists_or, exists_eq_left]
      exact or_comm
    rw [Bool.eq_iff_iff]
    simp only [remaining, reset_eq_true, overwrite_of_notMem _ _ _ outside, cases, not_or, and_assoc]
  · refine (ite_eq_right fun ⟨g', early, _, i, read⟩ => ?_).trans (overwrite_apply ..)
    have : g.val < g'.val := C.reads_earlier _ _ _ _ read
    omega

/-- A quantum wire is read only once, so a gate finds its two wires intact. -/
theorem remaining_reads (g : Fin C.size) (y) : C.remaining g y ∘ C.reads g = y ∘ C.reads g :=
  funext fun i => ite_eq_right fun ⟨g', earlier, quantum, j, same⟩ =>
    Nat.ne_of_gt earlier (congrArg Fin.val (C.reads_once g i g' j same.symm quantum).1)

/-- The wires that remain at the end are those that are measured or discarded. -/
theorem remaining_eq_iff (y z : C.Wire → Bool) : C.remaining C.size y = C.remaining C.size z ↔ C.Agree y z := by
  refine funext_iff.trans (forall_congr' fun w => reset_eq_iff.trans (imp_congr_left ?_))
  simp only [UsesUp, Fin.is_lt, true_and, exists_and_left, not_and, not_exists, or_iff_not_imp_left]

/-- The wires are the inputs and the rest. -/
def splitWires : C.Wire ≃ In ⊕ Bool ⊕ Fin C.adviceQubits ⊕ Fin C.size × Fin 2 where
  toFun
    | .input i => .inl i
    | .constant b => .inr (.inl b)
    | .advice j => .inr (.inr (.inl j))
    | .gate g j => .inr (.inr (.inr (g, j)))
  invFun := Sum.elim .input (Sum.elim .constant (Sum.elim .advice fun p => .gate p.1 p.2))
  left_inv w := by cases w <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

/-- Number the qubits. All but the inputs count as advice. -/
theorem exists_register : ∃ (a : ℕ) (qubit : C.Wire ≃ In ⊕ Fin a) (rest : _ → Fin a → Bool),
    Injective rest ∧ ∀ x u, Sum.elim x (rest u) = C.initial x u ∘ qubit.symm := by
  let number := Fintype.equivFin (Bool ⊕ Fin C.adviceQubits ⊕ Fin C.size × Fin 2)
  refine ⟨_, C.splitWires.trans ((Equiv.refl In).sumCongr number),
    fun u => Sum.elim id (Sum.elim u fun _ => false) ∘ number.symm,
    fun u v same => funext fun j => by simpa using congrFun same (number (.inr (.inl j))), fun x u => funext ?_⟩
  rintro (i | j)
  · rfl
  · change Sum.elim _ _ (number.symm j) = C.initial x u (C.splitWires.symm (.inr (number.symm j)))
    rcases number.symm j with _ | _ | _ <;> rfl

/-- One channel on four qubits keeps a register that holds the remaining wires in step with one gate. -/
theorem exists_channel {ι : Type} [Fintype ι] [DecidableEq ι] (qubit : C.Wire ≃ ι) (g : Fin C.size) :
    ∃ gate, IsChannelOn 4 gate ∧ C.KeepsStep (fun t y => C.remaining t y ∘ qubit.symm) g gate := by
  obtain ⟨gate, small, acts⟩ := exists_local_readsAndWrites (C.isChannel g) (qubit ∘ C.reads g)
    ((C.writes g).trans qubit.toEmbedding) (used := C.UsesUp g ∘ qubit.symm)
    fun i used => used.2.imp fun _ read => qubit.eq_symm_apply.1 read
  have back {μ : Type} (y : C.Wire → Bool) (u : μ → C.Wire) : (y ∘ qubit.symm) ∘ qubit ∘ u = y ∘ u :=
    funext fun _ => congrArg y (qubit.symm_apply_apply _)
  have next (p y) : C.remaining (g + 1) (overwrite (C.writes g) p y) ∘ qubit.symm =
      overwrite ((C.writes g).trans qubit.toEmbedding) p
        (reset (C.UsesUp g ∘ qubit.symm) (C.remaining g y ∘ qubit.symm)) := by
    refine qubit.surjective.injective_comp_right ((back _ id).trans ((C.remaining_succ g p y).trans ?_))
    exact ((overwrite_trans_comp _ qubit.toEmbedding p _).trans
      (congrArg _ (back (reset (C.UsesUp g) (C.remaining g y)) id))).symm
  refine ⟨gate, small, fun y z blank => ?_⟩
  rw [acts, back, back, remaining_reads, remaining_reads]
  · simp only [written, next]
  · refine (back _ _).trans (Eq.trans (funext fun j => ?_) (back _ _).symm)
    rw [Function.comp_apply, Function.comp_apply, remaining, reset_eq_iff]
    exact fun _ => congrFun blank j

/-- **Every wired circuit has the probabilities of a circuit of as many channels, each on at most four qubits.** -/
theorem exists_channels [Fintype In] [DecidableEq In] :
    ∃ (a : ℕ) (advice : Op (Fin a → Bool)) (gates : List _) (output : Out → In ⊕ Fin a),
      IsDensity advice ∧ (∀ gate ∈ gates, IsChannelOn 4 gate) ∧ gates.length = C.size ∧ ∀ x E, C.prob x E =
        expectation (proj fun z => E (z ∘ output)) (gates.foldl (fun ρ gate => gate ρ) (inputDensity x advice)) := by
  obtain ⟨a, qubit, rest, injective, starts⟩ := C.exists_register
  choose gate small step using C.exists_channel qubit
  have simulates :
      C.Simulates (relabel rest C.advice) gate (qubit ∘ C.output) fun t y => C.remaining t y ∘ qubit.symm :=
    { start := fun x => by simp only [relabel_relabel, comp_def, remaining_zero, starts]
      isChannel := fun g => Sanity.isChannel_gate (small g)
      step
      measured := fun _ y z _ => qubit.symm.surjective.injective_comp_right.eq_iff.trans (C.remaining_eq_iff y z)
      output := fun y => funext fun o => (congrArg (C.remaining _ y) (qubit.symm_apply_apply _)).trans
        (ite_eq_right fun ⟨_, _, quantum, _⟩ => quantum (C.output_classical o)) }
  exact ⟨a, _, List.ofFn gate, _, isDensity_relabel injective C.isDensity,
    fun _ mem => (List.mem_ofFn.1 mem).elim fun g same => same ▸ small g, List.length_ofFn, simulates.prob_eq⟩

end WiredCircuit
end Superlinear
