import ShannonKEM.GeneralForm.Circuits
import ShannonKEM.Background.Circuits.HashCalls
import ShannonKEM.Specification.DecoderCircuit.WholeDecoder
import ShannonKEM.Specification.Fields.NoZeroDivisors
import ShannonKEM.Specification.DecoderCircuit.Interface
/-! This file gives circuits for a message code `D` in the parameter set that `parametersOf` builds
from it, under side conditions on the code and the gate count. The theorem `written` gives a circuit
that computes the slots selected by a message, and the main result `decoded` gives one that returns
the message whenever `MessageCode.Decodable` holds for it. -/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Slots
open Classical Scheme Gates Sum Transform ReedSolomon
variable {D : MessageCode} {k ta tb lm kc e : ℕ} {K : OverlapBounds} {C : Coding}
/-- The strings that the message code reads are bits of the hash blocks, so they cost no gates. -/
theorem has_streams {X : Type} {W : Wires X} {g : X → Fin (2 ^ D.b * (D.n * D.G) + D.n) → Block} (hg : HasM W g) : HasM W fun x => streams D (g x) :=
  fun s j => has_flat (z := fun x (s : Fin (2 ^ D.b * (D.n * D.G) + D.n)) (j : Fin 128) => flat (g x) ((if s < 2 ^ D.b * (D.n * D.G) then maskAt s else s * 1088) + j)) (fun _ _ => has_flat hg _) (s * 128 + j)
theorem has_lines {X : Type} {W : Wires X} {n l : ℕ} {T : X → Table (Fin n) (Fin l)} (hT : HasM W T) : HasM W fun x => tableLines (T x) := fun s j => has_flat hT (s * l + j)
/-- The number of a selected slot is in range. -/
theorem sent_in (W) (μ : Fin lm → Bit) (j : Fin (D.n * D.G)) : D.selectedSlot W μ j < 2 ^ D.b * (D.n * D.G) := slot_lt (Basic.rp j).1 (Basic.rp j).2 _
/-- All blocks hashed from the tag, given only those for the inner blocks. The masks are set to zero. -/
def full (R : Scheme.Parameters) (o : Fin (R.maskBlocks - R.slots) → Block) (s : Fin R.maskBlocks) : Block := fun j => if q : R.slots ≤ s then o ⟨s - R.slots, by omega⟩ j else 0
theorem own_full (R : Scheme.Parameters) (o) : R.codeBlocks (full R o) = o := funext fun _ => funext fun j => (dite_eq_left (Nat.le_add_right ..)).trans (congrArg (o · j) (Fin.ext (Nat.add_sub_cancel_left ..)))
theorem has_full {X : Type} {W : Wires X} (R : Scheme.Parameters) {o : X → Fin (R.maskBlocks - R.slots) → Block} (q : HasM W o) : HasM W fun x => full R (o x) := fun s j => by
  simp only [full]; split; exact q _ j; exact .const _
attribute [local irreducible] MessageCode.selectedSlot MessageCode.Decodable MessageCode.sentG MessageCode.readG streams tableLines full
/-- A circuit of at most `D.sentG + 2` gates computes the slots that a message selects. -/
theorem written (u : Admissible D k ta tb lm kc K C) (ok : 0 < lm ∧ (0 < D.first.h ∧ 0 < D.second.h) ∧ D.sentG + 2 ≤ e) : @Parameters.Writes (parametersOf D k ta tb lm kc K) C e := by
  let R := parametersOf D k ta tb lm kc K
  have a (o μ j) : C.slot R o μ j = D.selectedSlot (streams D (full R o)) μ j := (congrArg (C.slot R · μ j) (own_full R o).symm).trans (u.1 (full R o) μ j)
  let w (x : (Fin (R.maskBlocks - R.slots) → Block) × (Fin lm → Bit)) : Fin (R.maskBlocks - R.slots) × Fin 1088 ⊕ Fin lm → Bit := Sum.elim (fun p => x.1 p.1 p.2) x.2
  have o : HasM (vec w) fun x => x.1 := fun s j => .inl ⟨inl (s, j), rfl⟩
  have o := has_streams (D := D) (has_full R o)
  have d := sentCost (W := vec w) D ok.2.1 (μ := fun x => x.2) o fun i => .inl ⟨inr i, rfl⟩
  obtain ⟨M, p, c, q⟩ := Comp.top (D := Empty) (H := fun _ => id) (h := 1) (w := w) (y := fun x (p : Fin (D.n * D.G) × Fin 21) => bit ((D.selectedSlot (streams D (full R x.1)) x.2 p.1).testBit p.2 = true)) (inr ⟨0, ok.1⟩)
    (.gates d fun V _ s => .out fun p => hasM s p.1 p.2.1)
  exact ⟨fun g μ j => Nat.lt_of_le_of_lt (Nat.le_of_eq (a g μ j)) (sent_in ..), M, p, Nat.le_trans c (by rw [Nat.zero_add]; exact ok.2.2), fun g μ m p =>
    (iff_of_eq (congrArg (· = 1) (congrFun (q (g, μ) m) p))).trans (bit_one.trans (iff_of_eq (congrArg (fun z : ℕ => z.testBit p.2 = true) (a g μ p.1).symm)))⟩
/-- There is a decoder, computed by a circuit of at most `e` gates, that returns the message `μ`
whenever `MessageCode.Decodable` holds for its inputs and `μ`. -/
def Decoded (D : MessageCode) (k ta tb lm kc : ℕ) (K : OverlapBounds) (e : ℕ) : Prop := ∃ dec : (parametersOf D k ta tb lm kc K).Decoder, (∀ T g y μ, D.Decodable (streams D g) (tableLines T) (flat y) μ → dec T g y = μ) ∧ Parameters.Computes _ dec e
/-- Such a decoder exists, with `D.readG + 2` gates. -/
theorem decoded (fit : D.Fit) (ok : D.first.Small D.n (D.G * D.l) (D.n - D.first.k) ∧ D.second.Small D.n (D.G * D.l) (D.n - D.second.k) ∧
    lm ≤ D.first.h * D.first.k + D.second.h * D.second.k ∧ D.readG + 2 ≤ e) : Decoded D k ta tb lm kc K e := by
  obtain ⟨oU, oL, o, c⟩ := ok
  have l {L : Level} {n m e} (q : Whole L.h L.poly) (a : L.Apart n) (o : L.Small n m e) : Lin e (L.codeword (n := n)) := by obtain ⟨⟨rfl, -⟩, -⟩ := o; exact lin L q a
  let R := parametersOf D k ta tb lm kc K
  let w (x : Table (Fin R.slots) (Fin R.la) × (Fin R.maskBlocks → Block) × Table (Fin R.lb) (Fin R.la)) : Fin R.maskBlocks × Fin 1088 ⊕ (Fin R.slots ⊕ Fin R.lb) × Fin R.la → Bit :=
    Sum.elim (fun p => x.2.1 p.1 p.2) fun p => Sum.elim x.1 x.2.2 p.1 p.2
  have g : HasM (vec w) fun x => x.2.1 := fun s j => .inl ⟨inl (s, j), rfl⟩
  have T : HasM (vec w) fun x => x.1 := fun s j => .inl ⟨inr (inl s, j), rfl⟩
  have y : HasM (vec w) fun x => x.2.2 := fun s j => .inl ⟨inr (inr s, j), rfl⟩
  have g := has_streams (D := D) g
  have T := has_lines T
  have y : HasV (vec w) fun x => flat x.2.2 := has_flat y
  obtain ⟨Q, s, d⟩ := readCost D oU oL o (l fit.2.2.1 fit.2.1.1 oU) (l fit.2.2.2.1 fit.2.1.2 oL) fit.2.2.2.1 g T y
  obtain ⟨M, p, a, z⟩ := Comp.top (D := Empty) (H := fun _ => id) (h := 1) (w := w) (y := Q) (inl (⟨0, Nat.add_pos_right _ (by have := oU.1; omega)⟩, 0)) (.gates d fun V _ t => .out (hasV t))
  exact ⟨fun T g y => Q (T, g, y), fun T g y => s (T, g, y), M, p, Nat.le_trans a (by rw [Nat.zero_add]; exact c), fun T g y => z (T, g, y)⟩
end ShannonKEM.Slots
