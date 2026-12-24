import PathHiding.Encoding.Construction
import Shared.Complexity.PolyTime.Bits.Renaming

/-!
# The circuits of the encoding are written in polynomial time (Theorem 11.1(c))

The time is polynomial in the plan, the obfuscator and the length of the truth table.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

variable {α : Type} {e : α → Tree}

attribute [local irreducible] expand prf combine evaluate wiringWord describe Plan.labels Plan.slotCircuit Plan.nodeCircuit

private theorem exists_strings (Y : α → Type) [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))]
    [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] (h : PSpace e Y) :
    ∃ (n : α → ℕ) (φ : ∀ a, Y a ≃ Str (n a)), PTime e n ∧ URenaming e φ ∧ ∀ a, n a = len (Y a) :=
  let ⟨φ, hφ⟩ := h.exists_uRenaming fun _ => rfl
  ⟨_, φ, .len h.idx, hφ, fun _ => rfl⟩

namespace Encoder

/-- The plan and the obfuscator are known, and there is time to read a truth table. -/
structure Known (e : α → Tree) (I : α → Encoder) : Prop where
  plan : PTime e fun a => (I a).toPlan
  s : PTime e fun a => (I a).s
  O : PTime e fun a => (I a).O
  table : PBound e fun a => 2 ^ (I a).l

namespace Known
variable {I : α → Encoder} (h : Known e I)
include h

theorem gates : Listed e fun a => (I a).Gate :=
  .cube (Plan.ptime_gateBits h.plan) (h.table.two_pow_of_le fun _ => Nat.sub_le ..)

theorem addresses : Listed e fun a => (I a).Address :=
  have := h.plan
  .cube (by ptime) (((Plan.pbound_layers h.plan).mul (h.table.two_pow_of_le fun a => Nat.sub_le _ (I a).layerBits)).of_le
    fun _ => (pow_add ..).le)

theorem nodeObfuscator : PTime e fun a => (I a).nodeObfuscator := by
  obtain ⟨plan, s, O, -⟩ := h
  unfold Encoder.nodeObfuscator
  ptime

theorem slot : PTime (ext e fun a => (I a).Slots × (I a).Address) fun p => (I p.1).slot p.2.1 p.2.2 := by
  have := h.plan
  have := h.O
  have := h.gates
  have := h.nodeObfuscator
  unfold Encoder.slot
  ptime

theorem knownLabels : PTime (ext e fun a => (I a).Slots × Str (I a).N) fun p =>
    (I p.1).knownLabels p.2.1 ((I p.1).labels p.2.2) := by
  have := h.plan
  have := h.addresses
  have := h.slot
  unfold Encoder.knownLabels
  ptime

theorem description : PTime (ext e fun a => (I a).Node) fun p => (I p.1).description p.2 := by
  obtain ⟨plan, s, -, -⟩ := h
  unfold Encoder.description Description.ofCircuit
  ptime

theorem encode : PTime (ext e fun a => Str (I a).P.stateLength × (I a).Coins) fun p => (I p.1).encode p.2.1 p.2.2 := by
  have := h.plan
  have := h.O
  have := h.knownLabels
  have := h.description
  unfold Encoder.encode foothold CircuitObfuscator.obf
  ptime

theorem entry : PTime (ext e fun a => Str (I a).O.length × (I a).Address) fun p => (I p.1).entry p.2.1 p.2.2 := by
  obtain ⟨plan, s, O, -⟩ := h
  unfold Encoder.entry CircuitObfuscator.eval
  ptime

theorem unlock : PTime (ext e fun a => (I a).Slots × (I a).Foothold × (I a).Address × (I a).Cell × F2) fun p =>
    (I p.1).unlock p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have := h.plan
  have := h.slot
  have := h.entry
  simp only [Encoder.unlock, Pi.add_apply]
  ptime

theorem descend : PTime (ext e fun a => (I a).Slots × ℕ × F2 × (I a).Foothold) fun p =>
    (I p.1).descend p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have := h.plan
  have := h.O
  have := h.gates
  have := h.addresses
  have := h.nodeObfuscator
  have := h.unlock
  unfold Encoder.descend
  ptime

theorem read : PTime (ext e fun a => ((I a).Slots × (I a).Foothold) × Str (I a).d) fun p => (I p.1).read p.2.1 p.2.2 := by
  have := h.plan
  have := h.O
  have := h.addresses
  have := h.entry
  have := h.descend
  unfold Encoder.read
  ptime

/-- The encoding as two circuits, once its coins and its output are renamed as strings. -/
theorem exists_circuits : ∃ E : ∀ a, EncodingCircuits (I a).P.stateLength (I a).d (I a).m, PTime e E ∧
    (∀ a, (E a).coins = len (I a).Coins ∧ (E a).length = len ((I a).Slots × (I a).Foothold)) ∧
    ∀ a, ∃ (coins : Str (E a).coins ≃ (I a).Coins) (text : (I a).Slots × (I a).Foothold → Str (E a).length), IsProj text ∧
      (∀ x ρ, (E a).encoding.enc x ρ = text ((I a).encode x (coins ρ))) ∧
      ∀ v z, (E a).encoding.read (text v) z = (I a).read v z := by
  have := h.plan
  have := h.O
  have := h.addresses
  have : PTime e fun a => 2 ^ (I a).l := .powNat (.const 2) (Plan.ptime_l h.plan) h.table
  obtain ⟨r, coins, hr, hcoins, r_eq⟩ := exists_strings (e := e) (fun a => (I a).Coins) (by ptime)
  obtain ⟨b, text, hb, htext, b_eq⟩ := exists_strings (e := e) (fun a => (I a).Slots × (I a).Foothold) (by ptime)
  obtain ⟨C, hC, runC⟩ := exists_netlist (e := e) (fun a (v : Fin (I a).P.stateLength ⊕ Fin (r a) → F2) =>
    text a ((I a).encode (fun i => v (.inl i)) ((coins a).symm fun i => v (.inr i))))
    (by ptime [htext.fwd, h.encode, hcoins.bwd]) (by ptime) (by ptime)
  obtain ⟨D, hD, runD⟩ := exists_netlist (e := e) (fun a (v : Fin (b a) ⊕ Fin (I a).d → F2) =>
    (I a).read ((text a).symm fun i => v (.inl i)) fun i => v (.inr i)) (by ptime [htext.bwd, h.read]) (by ptime) (by ptime)
  exact ⟨fun a => ⟨r a, b a, C a, D a⟩, EncodingCircuits.ptime_mk hr hb hC hD, fun a => ⟨r_eq a, b_eq a⟩, fun a =>
    ⟨(coins a).symm, text a, (htext.isRenaming a).proj, fun x ρ => congrFun (runC a) (Sum.elim x ρ), fun v z =>
      (congrFun (runD a) (Sum.elim (text a v) z)).trans (congrArg ((I a).read · z) ((text a).symm_apply_apply v))⟩⟩

end Known
end Encoder
end PathHiding
