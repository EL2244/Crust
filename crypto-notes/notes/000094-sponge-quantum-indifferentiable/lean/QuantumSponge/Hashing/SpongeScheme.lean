import QuantumSponge.Hashing.Scheme
import Shared.Quantum.Permutation.Oracles

/-! # The sponge as an iterated construction -/

noncomputable section
namespace QuantumSponge
open Shared.Quantum
variable {Φ Z Msg : Type} {b r c : ℕ}

/-! ## The two primitives -/

@[reducible] def Primitive.permutation (X : Type) [DecidableEq X] : Primitive (Equiv.Perm X) (Bool × X) X X where
  toIdealOracle := .permutation X
  point z := if z.1 then .inr z.2 else .inl z.2
  forward x := (false, x)
  point_forward _ := rfl
  back := id
  entry_forward := by rintro ⟨_ | _, x⟩ _ h a <;> cases h; rfl
  entry_inverse := by
    rintro ⟨_ | _, x⟩ _ h a e <;> cases h
    exact Prod.ext_iff.trans and_comm
  exists_extension {J x w} hJ new := by
    obtain ⟨φ, h⟩ := (IdealOracle.isDatabase_permutation_insert (x := x) (w := w)).2
      ⟨hJ, fun e he => iff_of_false (new e he).1 (new e he).2⟩
    exact ⟨φ, (IdealOracle.contains_insert.1 h).symm⟩

@[reducible] def Primitive.function (Ω : Type) [DecidableEq Ω] (b : ℕ) : Primitive (Ω → Word b) Ω Ω (Word b) where
  toIdealOracle := .function Ω (Word b)
  point := .inl
  forward := id
  point_forward _ := rfl
  back _ := 0
  entry_forward h _ := by cases h; rfl
  entry_inverse := nofun
  exists_extension {J x w} hJ new := by
    obtain ⟨φ, h⟩ := hJ
    exact ⟨Function.update φ x w, fun e he => (Function.update_of_ne (new e he).1 _ _).trans (h e he),
      (Function.update_self x w φ :)⟩

/-! ## Parts of a string -/

namespace Word

@[simp] theorem bit_val (s : Word b) (i : Fin b) : s.bit i = s i := dite_eq_left i.2

theorem bit_of_lt (s : Word b) {i : ℕ} (h : i < b) : s.bit i = s ⟨i, h⟩ := dite_eq_left h

theorem bit_of_le (s : Word b) {i : ℕ} (h : b ≤ i) : s.bit i = 0 := dite_eq_right (not_lt.2 h)

theorem affine_bit (i : ℕ) : Affine fun s : Word b => s.bit i := fun _ _ _ => by by_cases h : i < b <;> simp [bit, h]

/-- The first `r` bits, continued by zeros if there are fewer. -/
def resize (r : ℕ) (s : Word b) : Word r := fun i => s.bit i

/-- The `c` bits after the first `r`. -/
def part (r c : ℕ) (s : Word b) : Word c := fun i => s.bit (r + i)

def setPart (r : ℕ) (s : Word b) (g : Word c) : Word b := fun i => if r ≤ i ∧ i < r + c then g.bit (i - r) else s i

theorem part_setPart (h : r + c ≤ b) (s : Word b) (g : Word c) : part r c (setPart r s g) = g := by
  funext i
  rw [part, bit_of_lt _ (by omega)]
  simp [setPart]

theorem setPart_part (s : Word b) : setPart r s (part r c s) = s := by
  funext i
  unfold setPart
  split_ifs with h
  · rw [bit_of_lt _ (by omega), part, Nat.add_sub_cancel' h.1, bit_val]
  · rfl

theorem setPart_setPart (s : Word b) (g g' : Word c) : setPart r (setPart r s g) g' = setPart r s g' := by
  funext i; unfold setPart; split_ifs <;> rfl

theorem setPart_of_lt {i : Fin b} (h : i < r) (s : Word b) (g : Word c) : setPart r s g i = s i := ite_eq_right (by omega)

theorem affine_setPart (g : Word c) : Affine fun s : Word b => setPart r s g := fun _ _ _ => by
  funext i
  simp only [setPart, Pi.add_apply, Pi.sub_apply]
  split_ifs
  exacts [(add_sub_cancel_right _ _).symm, rfl]

end Word

/-! ## The sponge -/

theorem SpongeCompliant.injective {pad : Msg → List (Word r)} (h : SpongeCompliant pad) {m m' : Msg} {j j' : ℕ}
    (e : pad m ++ List.replicate j 0 = pad m' ++ List.replicate j' 0) : m = m' ∧ j = j' := by
  have half {m m' : Msg} {j j' : ℕ} (le : j ≤ j') (e : pad m ++ List.replicate j 0 = pad m' ++ List.replicate j' 0) : m = m' := by
    rw [← Nat.sub_add_cancel le, ← List.replicate_append_replicate, ← List.append_assoc] at e
    exact h.eq_of_append _ _ _ (List.append_cancel_right e)
  obtain rfl : m = m' := (le_total j j').elim (half · e) fun le => (half le e.symm).symm
  exact ⟨rfl, by simpa using congrArg List.length e⟩

/-- A sponge that reads `rate m ≤ r` bits of each output block of the message `m`. -/
@[reducible] def Scheme.sponge (fits : r + c ≤ b) (iv : Word b) (prim : Primitive Φ Z (Word b) (Word b)) (back : Affine prim.back)
    {pad : Msg → List (Word r)} (compliant : SpongeCompliant pad) (rate : Msg → ℕ) (hrate : ∀ m, 0 < rate m ∧ rate m ≤ r)
    (length : Msg → ℕ∞) : Scheme Φ Z (Word r) (Word b) (Word c) Msg b where
  iv := iv
  input := addBlock
  input_injective s m m' e := funext fun i => by simpa [addBlock] using congrFun e ⟨i, by omega⟩
  inner := Word.part r c
  setInner := Word.setPart r
  inner_setInner := Word.part_setPart fits
  setInner_inner := Word.setPart_part
  setInner_setInner := Word.setPart_setPart
  innerOfInput := Word.part r c
  innerOfInput_input s m := funext fun i => by
    have inside : r + i < b := by omega
    simp only [Word.part, Word.bit_of_lt _ inside, addBlock, m.bit_of_le (Nat.le_add_right r i), add_zero]
  Terminal _ := False
  not_terminal_nil := id
  prim := prim
  of_inverse _ := ⟨fun _ => id, by simpa [Nat.card_eq_fintype_card, ← pow_add] using Nat.pow_le_pow_right two_pos fits⟩
  length := length
  rate := rate
  rate_pos m _ := (hrate m).1
  rate_le m := by have := hrate m; omega
  path m j := pad m ++ List.replicate j 0
  path_ne_nil m _ := List.append_ne_nil_of_left_ne_nil (compliant.ne_nil m) _
  path_prefix _ _ _ le := by simpa [List.prefix_replicate_iff] using le
  path_injective _ _ := compliant.injective
  not_terminal _ := id
  outer {m _ _} _ h := Word.setPart_of_lt (h.trans_le (hrate m).2)
  affine_setInner := Word.affine_setPart
  affine_input _ := back.comp fun _ _ _ => funext fun i => by simp only [addBlock, Pi.add_apply, Pi.sub_apply]; ring

/-- The sponge of Theorem 1.1. -/
abbrev Scheme.permutationSponge (pos : 0 < r) (iv : Word (r + c)) {pad : Msg → List (Word r)} (compliant : SpongeCompliant pad)
    (d : ℕ∞) : Scheme (Equiv.Perm (Word (r + c))) (Bool × Word (r + c)) (Word r) (Word (r + c)) (Word c) Msg (r + c) :=
  .sponge le_rfl iv (.permutation _) affine_id compliant (fun _ => r) (fun _ => ⟨pos, le_rfl⟩) fun _ => d

end QuantumSponge
