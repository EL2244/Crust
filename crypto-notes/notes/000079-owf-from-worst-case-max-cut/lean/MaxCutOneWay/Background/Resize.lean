import MaxCutOneWay.Background.Bits
import MaxCutOneWay.Definitions.Hardness
import Shared.Complexity.Circuit.Bool
import Shared.Probability.Part

/-!
# Cutting off and padding

A function on tuples becomes a function on strings if it reads its input from a prefix and pads its output with zeros.
When both fit, inverting the one is the same task as inverting the other.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography

/-! ## A string is written as its bits -/

theorem length_str (n : ℕ) : Written.length (Str n) = n := (congrArg (n * ·) length_bit).trans (mul_one n)

theorem bitAt_bit (b : ZMod 2) : bitAt (wires b) 0 = decide (b = 1) := by
  refine (bitAt_of_lt _ (one_pos.trans_eq length_bit.symm)).trans ((wires_zmod b _).trans ?_)
  show b.val.testBit 0 = _
  revert b
  decide

theorem bitAt_str {n : ℕ} (s : Str n) (i : ℕ) : bitAt (wires s) i = bitAt (fun j => decide (s j = 1)) i := by
  rcases lt_or_ge i n with lt | ge
  · rw [bitAt_of_lt _ lt, ← bitAt_bit, bitAt_of_lt _ (one_pos.trans_eq length_bit.symm), ← bitAt_entry s]
    exact congrArg (bitAt (wires s)) (by show i = Written.length (ZMod 2) * i + 0; rw [length_bit]; omega)
  · exact (bitAt_of_le _ ((length_str n).trans_le ge)).trans (bitAt_of_le _ ge).symm

/-! ## Reading the bits of one type as another -/

section
variable {X Y Z : Type} [Written X] [Written Y] [Written Z]

variable (Y) in
/-- The element of `Y` whose bits are those of `x`, cut off or continued by zeros. -/
def resize [AllBits Y] (x : X) : Y := ofWires Y fun i => bitAt (wires x) i

theorem wires_resize [AllBits Y] (x : X) : wires (resize Y x) = fun i => bitAt (wires x) i.val := wires_ofWires _

theorem bitAt_resize [AllBits Y] (x : X) {i : ℕ} (lt : i < Written.length Y) :
    bitAt (wires (resize Y x)) i = bitAt (wires x) i := by
  rw [wires_resize, bitAt_of_lt _ lt]

@[simp] theorem resize_self [AllBits X] (x : X) : resize X x = x := by simp [resize]

theorem resize_str {n : ℕ} (x : X) (i : Fin n) : resize (Str n) x i = if bitAt (wires x) i then 1 else 0 := by
  rw [← bitAt_resize (Y := Str n) x (i.2.trans_eq (length_str n).symm), bitAt_str, bitAt_fin]
  generalize resize (Str n) x i = b
  revert b
  decide

/-- Padding loses nothing. -/
theorem resize_injective [AllBits Y] (faithful : WrittenFaithfully X) (le : Written.length X ≤ Written.length Y) :
    Function.Injective fun x : X => resize Y x := by
  intro x x' (same : resize Y x = resize Y x')
  refine faithful (funext fun i => ?_)
  have fits := i.2.trans_le le
  rw [← bitAt_fin (wires x), ← bitAt_fin (wires x'), ← bitAt_resize x fits, ← bitAt_resize x' fits, same]

variable [Finite X] [Nonempty X] [AllBits X] [Finite Z] [Nonempty Z] [AllBits Z]

/-- A prefix of a uniform string is uniform. -/
theorem law_resize (le : Written.length X ≤ Written.length Z) : (law fun z : Z => resize X z) = unif X :=
  let read (s : BitString (Written.length Z)) : X := ofWires X fun i => s (Fin.castLE le i)
  calc _ = law fun z : Z => read (wires z) :=
        law_congr fun _ => congrArg (ofWires X) (funext fun i => bitAt_of_lt _ (i.2.trans_le le))
    _ = law read := law_comp (law_bijective AllBits.bijective) read
    _ = law (ofWires X) := law_comp (law_restrict (Fin.castLE_injective le)) (ofWires X)
    _ = _ := law_bijective (Function.bijective_iff_has_inverse.2 ⟨wires, wires_ofWires, ofWires_wires⟩)

/-- An attacker on the padded function inverts `f` with the same probability. -/
theorem inversion_resize (f : X → Y) (faithful : WrittenFaithfully Y) (input : Written.length X ≤ Written.length Z)
    (output : Written.length Y ≤ Written.length Z) (A : Z → Law Z) :
    inversion (fun z : Z => resize Z (f (resize X z))) A =
      inversion f fun y => (A (resize Z y)).map fun z => resize X z := by
  rw [inversion, inversion, ← ex_unif_comp (law_resize input)]
  exact Law.ex_congr _ fun z => Law.pr_congr _ fun z' => (resize_injective faithful output).eq_iff

end

/-! ## The cost -/

open Complexity in
/-- Padding and cutting off take no gates. -/
theorem inSize_resize {X Y : Type} [Written X] [Written Y] [AllBits X] {n S : ℕ} {S' : ℝ} {A : Str n → Str n}
    (circuit : HasCirc A S) (le : S ≤ S') : InSize (fun y : Y => Law.pure (resize X (A (resize (Str n) y)))) S' := by
  have wire {m : ℕ} (i : ℕ) : IsProj fun s : BitString m => bitAt s i := by
    rcases lt_or_ge i m with lt | ge
    · simpa only [bitAt_of_lt _ lt] using IsProj.apply (δ := fun _ : Fin m => Bool) ⟨i, lt⟩
    · simpa only [bitAt_of_le _ ge] using IsProj.const (α := BitString m) false
  let pad (p : BitString (Written.length Y) × Str 0) : Str n := fun j => F2.ofBool (bitAt p.1 j)
  let cut (z : Str n) : BitString (Written.length X) := fun i => bitAt (fun j => F2.toBool (z j)) i
  have padding : IsProj pad := .pi fun j : Fin n => ((wire j).comp IsProj.id.fst).ofBool
  have cutting : IsProj cut := .pi fun i : Fin (Written.length X) =>
    (wire i).comp (.pi fun j => (IsProj.apply (δ := fun _ : Fin n => ZMod 2) j).toBool)
  have rewired := (cutting.comp_circ (circuit.comp_proj padding)).mono (Nat.le_floor le)
  refine ⟨_, ⟨0, Nat.zero_le _, _, rewired, fun _ => rfl⟩, fun y => (law_congr fun coins => ?_).trans (law_const _)⟩
  have padded : pad (wires y, coins) = resize (Str n) y := (funext (resize_str y)).symm
  simp only [padded, cut, wires_resize, bitAt_str, F2.toBool]

theorem local_resize [Scale] [Model] {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)]
    [∀ N, Written (Y N)] [∀ N, AllBits (Y N)] {a b : ℝ} (hX : Readable X a) (hY : Readable Y b) :
    Local fun N (x : X N) => resize (Y N) x := by
  have := hX.known.param
  have := hY.known.param
  have := hX.write
  exact hY.of_bits (fun N x i => bitAt (wires x) i.val) fun N x i => by rw [wires_resize]

end MaxCutOneWay
