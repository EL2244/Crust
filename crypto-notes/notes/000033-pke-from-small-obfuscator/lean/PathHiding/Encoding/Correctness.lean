import PathHiding.Encoding.Construction

/-!
# The reader reaches the right leaf (Theorem 11.1(a))

At each node she holds the node's labels for the actual contents of the slots, and an obfuscation of its program.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

namespace Encoder
variable {I : Encoder}

/-- A function from addresses to entries, in the shape that the obfuscator expects. -/
def asTable (I : Encoder) (f : I.Address → I.Entry) (x : Str I.l) : Str I.s := Padding.write I.s (bits (f (resize _ _ x)))

/-- The large garbling, which evaluates to an obfuscation of the program of `child`. -/
def largeGarbling (I : Encoder) (child : I.Node) (key : Str I.N) (j : I.Gate) : GarbledGate I.N :=
  garbledGate I.G (bits child) key j (wiringWord I.nodeObfuscator j)

theorem follow_garbling (child : I.Node) (key : Str I.N) (e : I.Slots) (i : I.Layer) (j : I.Gate) :
    I.follow (I.garbling child key j) (I.slot e (Fin.append i j)) = I.largeGarbling child key j := by
  simp only [Plan.follow, Plan.garbling, slot, right_append, ite_true, largeGarbling]

theorem run_nodeObfuscator (node : I.Node) (ρ : Str I.O.coins) :
    I.nodeObfuscator.run (Sum.elim (bits node) ρ) = I.O.obf (I.description node) ρ := by
  simp only [nodeObfuscator, CircuitObfuscator.obf, Netlist.run, run_rewire]
  refine congrArg I.O.obfCircuit.2.run (funext ?_)
  rintro (p | r)
  · simp only [Sum.elim_inl, description, Description.ofCircuit]
    cases describe I.s I.nodeCircuit p <;> rfl
  · rfl

namespace HasRoom
variable (room : I.HasRoom)
include room

theorem description_long : I.s + 2 ≤ 4 * (I.l + I.s + I.s) ^ 2 := by
  have := Nat.le_self_pow two_ne_zero (I.l + I.s + I.s)
  have := room.pos
  omega

private theorem layers_fit : I.O.work * 2 ^ I.layerBits ≤ 2 ^ I.l :=
  le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by have := I.few_layers; omega)) room.table

theorem coins_le : I.O.coins ≤ 2 ^ I.l := by
  have := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans room.layers_fit
  have := I.O.le_work
  omega

theorem address_length : I.layerBits + I.gateBits = I.l := by
  have pos : 0 < I.O.work := by have := room.description_long; unfold CircuitObfuscator.work; omega
  exact Nat.add_sub_cancel' ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ pos).trans room.layers_fit))

theorem inputs_pos : 0 < I.l := by
  have := room.address_length
  unfold Plan.layerBits at this
  omega

/-- **Where compression is used.** One layer of the truth table has an entry for each gate of the obfuscator. -/
theorem fits : Fits I.nodeObfuscator I.gateBits := by
  have work : I.O.work ≤ 2 ^ I.gateBits := Nat.le_of_mul_le_mul_right
    (by rw [← pow_add, add_comm, room.address_length]; exact room.layers_fit) (Nat.two_pow_pos I.layerBits)
  have := room.description_long
  have := room.program
  show len I.Node + I.O.coins + I.O.obfCircuit.1 + Nat.card (Fin I.O.length) + 2 ≤ _
  rw [Nat.card_fin]
  unfold CircuitObfuscator.work at work
  omega

theorem run_description (node : I.Node) : (I.description node).run = I.asTable (I.nodeProgram node) :=
  funext fun x => (Description.run_ofCircuit room.inputs_pos ((Nat.le_add_right _ _).trans room.program) _ x).trans
    (congrArg _ (Plan.exists_nodeCircuit.choose_spec.2 _ node x))

end HasRoom

variable (room : I.HasRoom) (correct : I.O.Correct)
include room correct

theorem entry_obf (node : I.Node) (ρ : Str I.O.coins) (g : I.Address) :
    I.entry (I.O.obf (I.description node) ρ) g = I.nodeProgram node g := by
  rw [entry, correct, room.run_description, asTable, resize_resize room.address_length.le,
    Padding.read_write ((Nat.le_add_left _ _).trans room.program), ofBits_bits]

/-- One step leads from a node to its child. -/
theorem descend_foothold (e : I.Slots) {i : ℕ} (inner : i < I.d) (b : F2) (a : Str I.P.stateLength)
    (keys : Str I.N × Str I.N) (ρ : Str I.O.coins) : ∃ keys' ρ',
    I.descend e i b (I.foothold e (bin _ i, a, keys) ρ) = I.foothold e (bin _ (i + 1), I.P.program.next a b, keys') ρ' := by
  have not_leaf := I.layer_ne inner le_rfl
  have combined (recipe : I.Recipe) (key : Str I.N) (slot : I.Slot) :
      (combine I.G I.slotCircuit fun ξ => share I.G I.slotCircuit (bits recipe) key ξ (bit ξ slot)) =
        bits (I.follow recipe slot) := (combine_share (x := bits slot)).trans (I.run_slotCircuit recipe slot)
  let child := expand I.G (F2 → I.ChildKeys) keys.2 b
  obtain ⟨ρ', evaluated⟩ := evaluate_garbledGate (G := I.G) room.fits
    (bits ((bin _ (i + 1), I.P.program.next a b, child.1) : I.Node)) child.2.1
  refine ⟨child.1, ρ', ?_⟩
  simp only [descend, unlock, foothold, entry_obf room correct, Plan.nodeProgram, ite_eq_right not_leaf, Plan.lock, knownLabels,
    LinearBits.add_add_cancel_right, Plan.realMessages, Plan.messages, Plan.shares, left_append, right_append, ite_true,
    combined, ofBits_bits, follow_garbling, I.num_layer inner.le]
  exact Prod.ext rfl (evaluated.trans (run_nodeObfuscator _ _))

theorem read_encode (a : Str I.P.stateLength) (coins : I.Coins) (z : Str I.d) :
    I.read (I.encode a coins) z = I.P.program.value a z := by
  have reaches (i : ℕ) (le : i ≤ I.d) : ∃ keys ρ,
      (List.range i).foldl (fun here i => I.descend coins.1 i ((List.ofFn z).getD i 0) here) (I.encode a coins).2 =
        I.foothold coins.1 (bin _ i, I.P.program.walk a ((List.ofFn z).take i), keys) ρ := by
    induction i with
    | zero => exact ⟨coins.2.1, resize _ _ coins.2.2, rfl⟩
    | succ i ih =>
      obtain ⟨keys, ρ, eq⟩ := ih (by omega)
      have lt : i < (List.ofFn z).length := by simpa using le
      rw [List.range_succ, List.foldl_append, eq, List.take_succ_eq_append_getElem lt, TreeProgram.walk_append,
        List.getElem_eq_getD 0]
      exact descend_foothold room correct _ le _ _ keys ρ
  obtain ⟨keys, ρ, eq⟩ := reaches I.d le_rfl
  refine (congrArg (fun here : I.Foothold => (I.entry here.2 0).1) eq).trans ?_
  simp only [foothold, entry_obf room correct, Plan.nodeProgram, ite_true, TreeProgram.value,
    List.take_of_length_le (l := List.ofFn z) List.length_ofFn.le]

end Encoder
end PathHiding
