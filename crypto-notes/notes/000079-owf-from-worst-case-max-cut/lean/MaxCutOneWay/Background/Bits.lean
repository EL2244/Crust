import MaxCutOneWay.Background.Costs
import MaxCutOneWay.Definitions.Function
import MerklePuzzles.Models.Solvable
import MerklePuzzles.Sanity.Faithful

/-!
# Inputs and outputs as strings of bits

The output of the function is a tuple of residues, which a reduction can write out for the attacker. Its input is a
tuple of bits, so whatever the attacker answers can be read back as an input.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles

section
variable {q : ℕ} {X Y : Type} [Written X] [Written Y]

theorem integer_eq_sum {ℓ : ℕ} (s : Fin ℓ → ZMod 2) : integer s = ∑ i, (s i).val * 2 ^ i.val := by
  simp [integer, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn]

theorem wires_zmod (z : ZMod q) (i : Fin (Nat.clog 2 q)) : wires z i = z.val.testBit i := Vector.getElem_ofFn ..

theorem sum_wires_zmod [NeZero q] (z : ZMod q) : ∑ i : Fin (Nat.clog 2 q), (wires z i).toNat * 2 ^ i.val = z.val := by
  simp only [wires_zmod, Nat.toNat_testBit]
  rw [sum_digits, Nat.mod_eq_of_lt ((ZMod.val_lt z).trans_le (Nat.le_pow_clog one_lt_two q))]

theorem faithful_zmod (q : ℕ) [NeZero q] : WrittenFaithfully (ZMod q) := fun y z same =>
  ZMod.val_injective q (by rw [← sum_wires_zmod, ← sum_wires_zmod, same])

variable (X) in
/-- The elements of `X` are written as all the strings of their length. -/
class AllBits : Prop where
  faithful : WrittenFaithfully X
  card : Nat.card X = 2 ^ Written.length X

theorem AllBits.bijective [h : AllBits X] : Function.Bijective (wires : X → _) :=
  h.faithful.bijective_of_nat_card_le (by simp [h.card])

theorem length_bit : Written.length (ZMod 2) = 1 := Nat.clog_eq_one le_rfl le_rfl

instance : AllBits (ZMod 2) := ⟨faithful_zmod 2, by simp [length_bit]⟩

instance [hX : AllBits X] [hY : AllBits Y] : AllBits (X × Y) :=
  ⟨faithful_prod hX.faithful hY.faithful, by rw [Nat.card_prod, hX.card, hY.card, ← pow_add]; rfl⟩

instance [h : AllBits X] {m : ℕ} : AllBits (Fin m → X) :=
  ⟨faithful_array h.faithful m, by rw [Nat.card_fun, h.card, Nat.card_fin, ← pow_mul']; rfl⟩

variable (X) in
/-- The element that is written as the given string. -/
def ofWires [AllBits X] (s : BitString (Written.length X)) : X := Function.surjInv AllBits.bijective.2 s

@[simp] theorem wires_ofWires [AllBits X] (s : BitString (Written.length X)) : wires (ofWires X s) = s :=
  Function.surjInv_eq ..

@[simp] theorem ofWires_wires [h : AllBits X] (x : X) : ofWires X (wires x) = x := h.faithful (wires_ofWires _)

end

variable [Scale] [Model] {X Y : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Written (X N)] [∀ N, Stored (Y N)]
  [∀ N, Written (Y N)] {a : ℝ}

instance {q : ℕ → ℕ} [param : Param q] [∀ N, NeZero (q N)] : Readable (fun N => ZMod (q N)) 0 := by
  have := small_clog_two param.poly
  have shift : Local fun N (p : ZMod (q N) × Fin (Nat.clog 2 (q N))) => p.1.val / 2 ^ p.2.val :=
    .div_pow (fun N => Nat.clog 2 (q N)) param.poly (fun _ p => (ZMod.val_lt p.1).le) fun _ p => p.2.2.le
  have digits : Local fun N (z : ZMod (q N)) (i : Fin (Nat.clog 2 (q N))) => decide (z.val / 2 ^ i.val % 2 = 1) := by
    locality
  have value : Local fun N (s : BitString (Nat.clog 2 (q N))) =>
    ∑ i, ((s i).toNat : ZMod (q N)) * ((2 : ℕ) : ZMod (q N)) ^ i.val := by locality
  refine ⟨KnownLength.infer (m := fun N => Nat.clog 2 (q N)), digits.of_eq fun N z => funext fun i => ?_,
    (value.comp (Local.spelling (X := fun N => ZMod (q N)))).of_eq fun N z => ?_⟩
  · exact Nat.testBit_eq_decide_div_mod_eq.symm.trans (wires_zmod z i).symm
  · refine .trans ?_ ((congrArg Nat.cast (sum_wires_zmod z.val)).trans (ZMod.natCast_zmod_val _))
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

theorem local_ofWires [∀ N, AllBits (X N)] (h : Readable X a) : Local fun N => ofWires (X N) :=
  h.of_bits (fun _ s => s) (fun _ s i => by rw [wires_ofWires]) .id

variable (X a) in
/-- An element of `X` has the size `n ^ (a + o(1))`, both as an array and as a string of bits. -/
structure Passable : Prop where
  sized : Sized X a
  readable : Readable X a

/-- An algorithm on bits can be called by a reduction. -/
theorem samples_of_realized [∀ N, AllBits (Y N)] {A : ∀ N, X N → Law (Y N)} (h : Realized a A) (input : Passable X a)
    (output : Passable Y a) : Samples a A :=
  have bits := h.samples (input.readable.write.fast input.sized input.readable.known.sized) output.readable.known
  have read := bits.step (hZ := output.sized) (fun N _ s => ofWires (Y N) s)
    ((local_ofWires output.readable).comp Local.id.snd) le_rfl
  read.of_eq fun N x => Law.ext' fun φ => by simp only [Law.ex_map, ofWires_wires]

end MaxCutOneWay
