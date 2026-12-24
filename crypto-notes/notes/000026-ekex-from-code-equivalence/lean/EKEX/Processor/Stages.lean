import EKEX.Processor.Plays
import EKEX.Processor.Control

/-! # Doing something only if a classical bit says so

The machine has to run the processor's circuit, and to query, at fixed places. When the processor is waiting, the machine does so on a
*dummy* register. The state of that register changes, but it never becomes entangled with the rest. -/

noncomputable section
namespace EKEX.Unrolling
open Complexity Function Matrix Shared.Quantum
open scoped Kronecker
variable {G : EKEX.GateSet} {n k k' L a q g w a' q' g' w' s s' : ℕ} {addressing : Addressing} {α β γ P S D O K W X : Type} [Bits α] [Bits β] [Bits γ]
  [Bits K] [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

/-- Circuits in both directions give a reversible computation. -/
theorem rewrites_both [Model] {I : Type} {F : α → β} {F' : β → α} (hF : HasCirc F s) (hF' : HasCirc F' s') {x : I → α} {y : I → β} (rest : I → γ)
    (both : ∀ p, F (x p) = y p ∧ F' (y p) = x p) :
    Rewrites (2 * s + 2 * s' + len α + len β : ℕ) (fun p => (x p, rest p)) fun p => (y p, rest p) := by
  have there := Rewrites.append hF x
  have back := (Rewrites.append hF' y).symm
  simp only [both] at there back
  exact (((there.trans (.shuffle fun _ => by simp only [tally_pair]; omega)).trans back).within rest fun _ => by simp only [tally_pair, and_self]).mono
    (by push_cast; linarith)

theorem rewrites_prepend [Model] {I : Type} {F : α → β} (hF : HasCirc F s) (x : I → α) : Rewrites (2 * s + len β : ℕ) x fun p => (F (x p), x p) :=
  ((Rewrites.append hF x).trans (.shuffle fun _ => by simp only [tally_pair]; omega)).mono (by simp)

theorem Plays.shuffle {x : P → S → α} {y : P → S → β} {m : P → S → Memory k} {r : Hash → Keys n → P → Ket S → ℝ}
    (h : Plays G addressing a q g w (fun p s => (y p s, m p s)) r) (fits : len α + len β ≤ w)
    (same : ∀ weight, tally (fun i : P × S => x i.1 i.2) weight = tally (fun i : P × S => y i.1 i.2) weight := by
      intro _; simp only [tally_pair]; omega) :
    Plays G addressing a q g w (fun p s => (x p s, m p s)) r :=
  letI := shortModel G; h.rewrite (c := 0) ((Rewrites.shuffle same).mono (by simp)) (by omega)

/-- A step on the first register, which may permute the basis of the second if that leaves its state alone. -/
theorem push_tensor (F : S → S) (turn : S → D → D) (Ψ : Ket S) (χ : Ket D) (inv : ∀ s, Involutive (turn s)) (kept : ∀ s d, χ (turn s d) = χ d) :
    basisMap (fun y : S × D => (F y.1, turn y.1 y.2)) *ᵥ tensor Ψ χ = tensor (basisMap F *ᵥ Ψ) χ := by
  ext ⟨s', d⟩
  simp only [RAM.basisMap_mulVec_eq, tensor_apply, Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases e : s' = F s <;> simp [ket_apply, e, ← (inv s).eq_iff, kept]

theorem proj_tensor (E : S → Prop) (Ψ : Ket S) (χ : Ket D) : proj (fun y : S × D => E y.1) *ᵥ tensor Ψ χ = tensor (proj E *ᵥ Ψ) χ := by
  classical
  ext y; simp [proj_mulVec]

/-- The basis states: the registers, the store, the dummy register and a spare cell. -/
abbrev Frame (k : ℕ) (W Slot : Type) : Type := ((W → Bool) × Store k Slot) × (W → Bool) × Cell

/-- All that the machine holds on wires, other than what the keeper of the store needs. -/
abbrev Small (K W : Type) : Type := K × (W → Bool) × (W → Bool) × Cell

/-- The machine's wires and memory. -/
abbrev Keeper.layout (κ : Keeper n k L k' X β) (c : X × K) (s : Frame k W (Fin n × Fin L)) : (Small K W × β) × Memory k' :=
  (((c.2, s.1.1, s.2.1, s.2.2), κ.wires c.1 s.1.2), κ.memory c.1 s.1.2)

/-- The wires of the machine's own access. -/
def portOf (address : Address k) (exchange : Bool) (v : Cell) : Port k → Bool := Sum.elim address (Sum.elim (fun _ => exchange) v)

theorem accessAt_portOf (address : Address k) (exchange : Bool) (v : Cell) (m : Memory k) : accessAt (.refl _) (portOf address exchange v, m) =
    (portOf address exchange (if exchange then m address else addCells v (m address)), if exchange then update m address v else m) := by
  have set (v' : Cell) : setData (.refl _) (portOf address exchange v) v' = portOf address exchange v' := by
    rw [setData, eq_comm, eq_overwrite_iff]
    exact ⟨fun | .inl _, _ | .inr (.inl _), _ => rfl | .inr (.inr i), no => (no ⟨i, rfl⟩).elim, rfl⟩
  cases exchange <;> exact Prod.ext (set _) rfl

/-- The spare cell is in uniform superposition, so that adding a cell of the memory to it has no effect. -/
def beside (χ : Ket (W → Bool)) : Ket ((W → Bool) × Cell) := fun d => χ d.1

/-- The machine measures the address, or a constant if no access is due. What it does to the spare cell has no effect. -/
theorem measureThen_beside {Slot : Type} [Fintype Slot] [DecidableEq Slot] {χ : Ket (W → Bool)} {r : Ket (Frame k W Slot) → ℝ}
    {V : Ket ((W → Bool) × Store k Slot) → ℝ} (same : ∀ Ψ, r (tensor Ψ (beside χ)) = V Ψ) (zero : r 0 = 0) (port : Port k ↪ W) (due : Bool)
    (F : (W → Bool) × Store k Slot → (W → Bool) × Store k Slot) (turn : (W → Bool) × Store k Slot → (W → Bool) × Cell → (W → Bool) × Cell)
    (inv : ∀ s, Involutive (turn s)) (kept : ∀ s d, beside χ (turn s d) = beside χ d) (Ψ : Ket ((W → Bool) × Store k Slot)) :
    (measureThen (fun s : Frame k W Slot => addressing.outcome fun i => due && addressOf port s.1.1 i)
        (fun s => ((if due then F else id) s.1, turn s.1 s.2)) (tensor Ψ (beside χ)) fun _ => r) =
      if due then measureThen (fun s => addressing.outcome (addressOf port s.1)) F Ψ fun _ => V else V Ψ := by
  have measured (seen) :=
    proj_tensor (fun s : (W → Bool) × Store k Slot => (addressing.outcome fun i => due && addressOf port s.1 i) = seen) Ψ (beside χ)
  simp only [measureThen, measured, fun Ψ => push_tensor (if due then F else id) turn Ψ (beside χ) inv kept, same]
  cases due
  · refine (Finset.sum_eq_single_of_mem (addressing.outcome fun _ => false) (Finset.mem_univ _) fun z _ other => ?_).trans (by simp [proj])
    rw [← same, ← zero]
    exact congrArg _ (funext fun _ => by simp [proj, other.symm])
  · rfl

variable (G addressing) in
/-- From the classical data `c` and the state `Ψ` of the registers and the store, a machine outputs 1 with probability `V H c Ψ`. -/
def Simulates (κ : Keeper n k L k' X β) (a q g w : ℕ) (V : Hash → X × K → Ket ((W → Bool) × Store k (Fin n × Fin L)) → ℝ) : Prop :=
  ∃ r, Plays (n := n) G addressing a q g w κ.layout r ∧
    ∀ H keys c Ψ χ, normSq (beside χ) = 1 → r H keys c (tensor Ψ (beside χ)) = V H c Ψ

variable (G addressing) in
/-- The machine carries out an access of the processor, if one is due, with `cost` operations. -/
def Keeper.Serves (κ : Keeper n k L k' X β) (port : Port k ↪ W) (cost : ℕ) : Prop :=
  ∀ {a q g w} {V : Hash → X × Control n k → Ket ((W → Bool) × Store k (Fin n × Fin L)) → ℝ},
    Simulates G addressing κ a q g w V → 2 ^ 73 + 10 * cost ≤ w →
    Simulates G addressing κ (a + 1) q (g + cost) (w + 2 ^ 43) fun H (c : X × Control n k) (Ψ : Ket ((W → Bool) × _)) =>
      if c.2.1 then
        measureThen (fun s => addressing.outcome (addressOf port s.1)) (accessVia port (home (κ.present c.1) c.2.2.2.2)) Ψ fun _ => V H c
      else V H c Ψ

/-- Compares lengths and gate counts. -/
scoped macro "lengths" : tactic => `(tactic| (
  simp only [len_prod, len_fun, len_bool, Fintype.card_fin, Fintype.card_sum, Fintype.card_unit]
  omega))

namespace Simulates
variable {κ : Keeper n k L k' X β} {V : Hash → X × K → Ket ((W → Bool) × Store k (Fin n × Fin L)) → ℝ} {flag : K → Bool}
  (h : Simulates G addressing κ a q g w V) (few : Fintype.card W ≤ 2 ^ 40) (short : len K ≤ 2 ^ 41) (room : 2 ^ 73 + 2 * len β ≤ w)

include h in
theorem mono (le : a ≤ a' ∧ q ≤ q' ∧ g ≤ g' ∧ w ≤ w') : Simulates G addressing κ a' q' g' w' V :=
  h.imp fun _ h => ⟨h.1.mono le, h.2⟩

include few short room

theorem output (out : W) :
    Simulates G addressing κ 0 0 0 w fun _ (_ : X × K) (Ψ : Ket ((W → Bool) × Store k (Fin n × Fin L))) => outcomeProb Ψ (·.1 out) := by
  have last := Plays.output (G := G) (n := n) (addressing := addressing) (z := fun (_ : X × K) (s : Frame k W (Fin n × Fin L)) => s.1.1)
    (x := fun c s => (c.2, s.2, κ.wires c.1 s.1.2)) (m := fun c s => κ.memory c.1 s.1.2) out fun c s s' e => by
      obtain ⟨wires, memory⟩ := Prod.ext_iff.1 e
      have registers : s.1.1 = s'.1.1 := qubits_injective (funext fun j => congrFun wires (.inl j))
      have others : s.2 = s'.2 := qubits_injective (funext fun j => congrFun wires (.inr (.inr (.inl j))))
      exact Prod.ext (Prod.ext registers (κ.faithful c.1 (Prod.ext (funext fun j => congrFun wires (.inr (.inr (.inr j)))) memory))) others
  refine ⟨_, (last.mono (by omega)).shuffle (by lengths), fun _ _ _ Ψ χ one => ?_⟩
  simpa only [and_true, outcomeProb_true, one, mul_one] using outcomeProb_tensor Ψ (beside χ) (·.1 out) fun _ => True

include h

/-- A unitary on the registers, if the flag is set. -/
theorem when (cheap : HasCirc flag (2 ^ 10)) {A : Hash → Op (W → Bool)} (applies : Applies G n k' q' g' A) (unitary : ∀ H, IsUnitary (A H)) :
    Simulates G addressing κ a (q + q') (g + 2 ^ 47 + g' + 2 ^ 47) w fun H c Ψ => V H c (if flag c.2 then (A H ⊗ₖ 1) *ᵥ Ψ else Ψ) := by
  obtain ⟨r, plays, same⟩ := h
  letI := shortModel G
  -- The register that is acted on comes first.
  let e (c : X × K) : Frame k W (Fin n × Fin L) ≃ (W → Bool) × (W → Bool) × Store k (Fin n × Fin L) × Cell :=
    ⟨fun s => (if flag c.2 then s.1.1 else s.2.1, if flag c.2 then s.2.1 else s.1.1, s.1.2, s.2.2),
      fun s => ((if flag c.2 then s.1 else s.2.1, s.2.2.1), if flag c.2 then s.2.1 else s.1, s.2.2.2),
      fun _ => by cases flag c.2 <;> rfl, fun _ => by cases flag c.2 <;> rfl⟩
  have swap : HasCirc (fun y : Small K W => (y.1, if flag y.1 then y.2.1 else y.2.2.1, if flag y.1 then y.2.2.1 else y.2.1, y.2.2.2)) (2 ^ 44) := by
    circuit
  have swaps : Rewrites (2 ^ 47 : ℕ) (fun i : (X × K) × Frame k W (Fin n × Fin L) => ((i.1.2, i.2.1.1, i.2.2.1, i.2.2.2), κ.wires i.1.1 i.2.1.2))
      fun i => ((e i.1 i.2).1, i.1.2, (e i.1 i.2).2.1, (e i.1 i.2).2.2.2, κ.wires i.1.1 (e i.1 i.2).2.2.1) := by
    refine ((rewrites_both swap swap (y := fun i : (X × K) × Frame k W (Fin n × Fin L) => (i.1.2, (e i.1 i.2).1, (e i.1 i.2).2.1, (e i.1 i.2).2.2.2))
      (fun i => κ.wires i.1.1 (e i.1 i.2).2.2.1) fun i => ⟨rfl, ?_⟩).trans (.shuffle fun _ => ?_)).mono ?_
    · cases h : flag i.1.2 <;> simp [e, h]
    · simp only [tally_pair]; omega
    · rw [add_zero, Nat.cast_le]; lengths
  have back := (swaps.comp fun i : (X × K) × _ => (i.1, (e i.1).symm i.2)).symm
  simp only [Equiv.apply_symm_apply] at back
  have middle := Plays.unitary (x := fun (c : X × K) (s : (W → Bool) × Store k (Fin n × Fin L) × Cell) => (c.2, s.1, s.2.2, κ.wires c.1 s.2.1))
    (m := fun c s => κ.memory c.1 s.2.1) ((plays.comap id (fun c => (e c).symm) fun _ _ => rfl).rewrite back (by lengths)) applies
  refine ⟨_, (middle.comap id (fun c => e c) fun _ _ => rfl).rewrite swaps (by lengths), fun H keys c Ψ χ one => ?_⟩
  simp only [basisMap_equiv_mulVec, Equiv.symm_symm, id]
  cases set : flag c.2
  · rw [← same H keys c _ (A H *ᵥ χ) (by
      rw [← one, normSq_eq_sum_snd, normSq_eq_sum_snd]; exact Finset.sum_congr rfl fun _ _ => (unitary H).normSq_mulVec χ)]
    refine congrArg _ (funext fun s => (kronecker_one_mulVec ..).trans ?_)
    simp [e, set, beside, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
  · rw [← same H keys c _ χ one]
    refine congrArg _ (funext fun s => (kronecker_one_mulVec ..).trans ?_)
    rw [ite_eq_left rfl, tensor_apply, kronecker_one_mulVec]
    simp [e, set, beside, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- If the flag is set, the scratch qubits are measured and reset. In any case the classical data are updated. -/
theorem measure (cheap : HasCirc flag (2 ^ 10)) (scratch : W → Bool) {next : K → (W → Bool) → K}
    (updates : HasCirc (fun x : K × (W → Bool) => next x.1 x.2) s) (small : s ≤ 2 ^ 68) :
    Simulates G addressing κ a q (g + (2 * s + 2 ^ 56)) (w + 2 ^ 43) fun H (c : X × K) Ψ =>
      if flag c.2 then measureThen (masked scratch ·.1) (Prod.map (masked (!scratch ·)) id) Ψ fun z => V H (c.1, next c.2 z)
      else V H (c.1, next c.2 fun _ => false) Ψ := by
  obtain ⟨r, plays, same⟩ := h
  letI := shortModel G
  have split : HasCirc (fun y : Small K W => ((y.1, fun w => flag y.1 && scratch w && y.2.1 w), fun w => !(flag y.1 && scratch w) && y.2.1 w, y.2.2))
    (2 ^ 54) := by circuit
  have join : HasCirc (fun y : Small K W × K × (W → Bool) => (y.2.1, fun w => y.1.2.1 w || y.2.2 w, y.1.2.2)) (2 ^ 45) := by circuit
  have all := IsProj.id (α := (K × (W → Bool)) × (W → Bool) × (W → Bool) × Cell)
  have splits := rewrites_both (Circuit.after (Circuit.pair (Circuit.pair (updates.comp_proj all.fst) (all.snd.hasCirc (s := 0)))
    (all.fst.hasCirc (s := 0))) _ split)
    join (x := fun i : (X × K) × Frame k W (Fin n × Fin L) => (i.1.2, i.2.1.1, i.2.2.1, i.2.2.2)) (fun i => κ.wires i.1.1 i.2.1.2) fun i =>
      ⟨rfl, congrArg _ (congrArg (·, _) (funext fun w => by dsimp only; cases flag i.1.2 && scratch w <;> simp))⟩
  have measured := plays.discard (fun (c : X × K) s => masked (flag c.2 && scratch ·) s.1.1) (fun c z => (c.1, next c.2 z))
    (fun c s => ((masked (fun w => !(flag c.2 && scratch w)) s.1.1, s.1.2), s.2)) (fun c z => (c.2, z))
    (fun _ _ _ e => qubits_injective (funext fun j => congrFun e (Sum.inr j))) fun _ _ => rfl
  refine ⟨_, (measured.mono (w' := w + 2 ^ 43) ⟨le_rfl, le_rfl, le_rfl, by lengths⟩).rewrite
    ((splits.trans (.shuffle fun _ => ?_)).mono (by rw [add_zero, Nat.cast_le]; lengths)) (by lengths), fun H keys ⟨x, c⟩ Ψ χ one => ?_⟩
  · unfold masked; simp only [tally_pair]; omega
  have moved (Ψ) := push_tensor (fun s : (W → Bool) × Store k (Fin n × Fin L) => (masked (fun w => !(flag c && scratch w)) s.1, s.2))
    (fun _ d => d) Ψ (beside χ) (fun _ _ => rfl) fun _ _ => rfl
  simp only [measureThen, fun z => proj_tensor (fun s : (W → Bool) × Store k (Fin n × Fin L) => masked (flag c && scratch ·) s.1 = z) Ψ (beside χ),
    moved, same _ _ _ _ χ one]
  cases flag c
  · refine (Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _) fun z _ other => ?_).trans ?_ <;> unfold masked
    · rw [← same H keys _ _ χ one, ← plays.zero H keys (x, next c z)]
      exact congrArg _ (funext fun _ => by simp [proj, other.symm])
    · simp [proj, show basisMap (fun s : (W → Bool) × Store k (Fin n × Fin L) => s) = 1 from basisMap_id]
  · rfl

end Simulates
end EKEX.Unrolling
