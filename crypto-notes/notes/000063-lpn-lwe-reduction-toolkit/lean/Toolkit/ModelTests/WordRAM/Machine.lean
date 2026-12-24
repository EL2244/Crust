import Toolkit.ModelTests.WordRAM.Simulation
import Toolkit.Statements.ModelTests
/-! # The ordinary operations on the word RAM, and its input and output -/
namespace Toolkit.RAM
open Complexity.WordRAM
variable {q w c : ℕ} [NeZero q] {X Y A : Type} [Layout X] [Layout Y]

/-! ## Arithmetic -/

theorem ofNat_mod {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : BitVec.ofNat w a % .ofNat w b = .ofNat w (a % b) :=
  BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ((a.mod_le b).trans_lt ha)])

theorem ofNat_div {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : BitVec.ofNat w a / .ofNat w b = .ofNat w (a / b) :=
  BitVec.eq_of_toNat_eq <| by
    simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ((a.div_le_self b).trans_lt ha)]

/-- An operation whose result is one cell may take 13 instructions, since storing the result takes two. -/
theorem Simulated.of_code {g : X → A} (code : (Cell X → ℕ) → Code) (short : ∀ place, (code place).length ≤ 13)
    (yields : ∀ place input top x (M : Memory w), Holds q M place x → Yields input (code place) [] top M (number q (g x))) :
    Simulated q w (fun x => pure (g x)) 1 :=
  .of_cells 13 (fun _ => ⟨le_rfl, le_rfl⟩) fun _ place _ _ _ _ =>
    ⟨code place, short place, fun input => yields place input _⟩

/-- Load the two arguments of an operation into the registers 0 and 1. -/
def arguments (place : Cell (ZMod q × ZMod q) → ℕ) : Code :=
  [.const 0 (place (.inl ())), .load 0 0, .const 1 (place (.inr ())), .load 1 1]

/-- The word RAM carries out each ordinary operation, if a word has room for a product. -/
theorem simulated_ordinary (room : 2 * q ^ 2 < 2 ^ w) {f : X → Law Y} (offered : ordinary q X Y f c) :
    Simulated q w f c := by
  have square : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have product {a b : ℕ} (ha : a < q) (hb : b < q) : a * b < q ^ 2 := sq q ▸ Nat.mul_lt_mul'' ha hb
  have reduce {a : ℕ} {z : ZMod q} (ha : a < 2 * q ^ 2) (hz : (a : ZMod q) = z) :
      BitVec.ofNat w a % .ofNat w q = .ofNat w z.val := by
    rw [ofNat_mod (by omega) (by omega), ← hz, ZMod.val_natCast]
  induction offered with
  | add =>
    refine .of_code (arguments · ++ [.op .add 0 0 1, .const 1 q, .op .mod 0 0 1]) (by simp [arguments])
      fun _ _ _ x _ holds => ?_
    have sum := reduce (a := x.1.val + x.2.val) (z := x.1 + x.2) (by linarith [x.1.val_lt, x.2.val_lt]) (by simp)
    execute [arguments, holds (.inl ()), holds (.inr ()), word, ← sum, BitVec.ofNat_add]
  | sub =>
    refine .of_code (arguments · ++ [.const 2 (-1 : ZMod q).val, .op .mul 1 2 1, .op .add 0 0 1, .const 1 q, .op .mod 0 0 1])
      (by simp [arguments]) fun _ _ _ x _ holds => ?_
    have difference := reduce (a := x.1.val + (-1 : ZMod q).val * x.2.val) (z := x.1 - x.2)
      (by linarith [x.1.val_lt, product (-1 : ZMod q).val_lt x.2.val_lt]) (by simp [sub_eq_add_neg])
    execute [arguments, holds (.inl ()), holds (.inr ()), word, ← difference, BitVec.ofNat_add, BitVec.ofNat_mul]
  | mul =>
    refine .of_code (arguments · ++ [.op .mul 0 0 1, .const 1 q, .op .mod 0 0 1]) (by simp [arguments])
      fun _ _ _ x _ holds => ?_
    have times :=
      reduce (a := x.1.val * x.2.val) (z := x.1 * x.2) (by have := product x.1.val_lt x.2.val_lt; omega) (by simp)
    execute [arguments, holds (.inl ()), holds (.inr ()), word, ← times, BitVec.ofNat_mul]
  | eq =>
    obtain ⟨flip, numbering⟩ := number_bool q
    refine .of_code (arguments · ++ [.op .less 2 0 1, .op .less 0 1 0, .op .or 0 0 2, .const 1 1, .op .xor 0 0 1,
      .const 1 flip, .op .xor 0 0 1]) (by simp [arguments]) fun _ _ _ x _ holds => ?_
    have small (z : ZMod q) : z.val % 2 ^ w = z.val := Nat.mod_eq_of_lt (by have := z.val_lt; omega)
    rw [numbering, show decide (x.1 = x.2) = decide (x.1.val = x.2.val) by simp [(ZMod.val_injective q).eq_iff]]
    rcases lt_trichotomy x.1.val x.2.val with h | h | h
    · execute [arguments, holds (.inl ()), holds (.inr ()), word, small, h, h.ne, h.not_gt]
    · execute [arguments, holds (.inl ()), holds (.inr ()), word, h]
    · execute [arguments, holds (.inl ()), holds (.inr ()), word, small, h, h.ne', h.not_gt]
  | digit a b =>
    refine .of_code (fun place => [.const 0 (place ()), .load 0 0, .const 1 (min a q), .op .div 0 0 1, .const 1 (min b q),
      .op .mod 0 0 1]) (by simp) fun _ _ _ x _ holds => ?_
    have below := x.val_lt
    have quotient := x.val.div_le_self a
    have divide : x.val / min a q = x.val / a := by
      rcases le_total a q with h | h
      · rw [min_eq_left h]
      · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    have remainder : x.val / a % min b q = x.val / a % b := by
      rcases le_total b q with h | h
      · rw [min_eq_left h]
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have digit : BitVec.ofNat w x.val / .ofNat w (min a q) % .ofNat w (min b q) = .ofNat w (x.val / a % b) := by
      rw [ofNat_div (by omega) (by omega), divide, ofNat_mod (by omega) (by omega), remainder]
    rw [number_residue, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.mod_le _ b).trans_lt (by omega))]
    execute [holds (), word, digit]
  | bit =>
    obtain ⟨flip, numbering⟩ := number_zmod_two q
    refine .of_code (fun place => [.const 0 (place ()), .load 0 0, .const 1 flip, .op .xor 0 0 1, .const 1 q,
      .op .mod 0 0 1]) (by simp) fun _ _ _ x _ holds => ?_
    have residue := reduce (a := x.val) (by have := x.val_lt; have := NeZero.pos q; omega) rfl
    generalize (x.val : ZMod q) = z at residue ⊢
    execute [holds (), word, numbering, BitVec.xor_assoc, residue]
  | draw μ => exact .draw μ

/-! ## Input and output -/

/-- The written form of a value lists the words in its cells, except that a bit may be flipped. -/
theorem listing {words : X → List ℕ} (written : Written q X words) :
    ∃ list : List (Cell X × ℕ), list.length = cells X ∧ (∀ j, ∃ flip, (j, flip) ∈ list) ∧
      ∀ x, words x = list.map fun j => word q x j.1 ^^^ j.2 := by
  induction written with
  | residue => exact ⟨[((), 0)], rfl, by simp, by simp [word]⟩
  | bit =>
    obtain ⟨flip, numbering⟩ := number_zmod_two q
    exact ⟨[((), flip)], rfl, by simp, by simp [word, numbering, Nat.xor_assoc]⟩
  | bool =>
    obtain ⟨flip, numbering⟩ := number_bool q
    exact ⟨[((), flip)], rfl, by simp, fun x => by simp [word, numbering, Nat.xor_assoc]⟩
  | position => exact ⟨[((), 0)], rfl, by simp, by simp [word]⟩
  | pair _ _ left right =>
    obtain ⟨l, length, all, lists⟩ := left
    obtain ⟨l', length', all', lists'⟩ := right
    refine ⟨l.map (fun j => (.inl j.1, j.2)) ++ l'.map fun j => (.inr j.1, j.2), by simp [length, length'], ?_, fun x => ?_⟩
    · rintro (j | j)
      · exact (all j).imp fun _ h => List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)
      · exact (all' j).imp fun _ h => List.mem_append_right _ (List.mem_map.2 ⟨_, h, rfl⟩)
    · simp only [lists, lists', List.map_append, List.map_map]; rfl
  | array n _ entry =>
    obtain ⟨l, length, all, lists⟩ := entry
    refine ⟨(List.finRange n).flatMap fun i => l.map fun j => ((i, j.1), j.2), by simp [length], fun j => ?_, fun x => ?_⟩
    · exact (all j.2).imp fun _ h => List.mem_flatMap.2 ⟨j.1, List.mem_finRange _, List.mem_map.2 ⟨_, h, rfl⟩⟩
    · simp only [Function.comp_def, lists, List.map_flatMap, List.map_map]; rfl
  | blocks n k _ entry =>
    obtain ⟨l, length, all, lists⟩ := entry
    refine ⟨(List.finRange n ×ˢ List.finRange k).flatMap fun i => l.map fun j => ((i, j.1), j.2),
      by simp [length, List.length_product], fun j => ?_, fun x => ?_⟩
    · exact (all j.2).imp fun _ h => List.mem_flatMap.2
        ⟨j.1, List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, List.mem_map.2 ⟨_, h, rfl⟩⟩
    · simp only [Function.comp_def, lists, List.map_flatMap, List.map_map]; rfl

theorem written_le {words : X → List ℕ} (written : Written q X words) : ∀ x, ∀ v ∈ words x, v ≤ q ^ 2 := by
  have := NeZero.pos q
  have := Nat.le_self_pow two_ne_zero q
  induction written with
  | residue => exact fun x => by have := x.val_lt; simp; omega
  | bit => exact fun x => by have := x.val_lt; simp; omega
  | bool => exact fun x => by have := x.toNat_lt; simp; omega
  | position small => exact fun x => by have := x.isLt; simp; omega
  | pair _ _ left right => exact fun x v h => (List.mem_append.1 h).elim (left _ v) (right _ v)
  | array n _ entry => exact fun x v h => let ⟨i, _, h⟩ := List.mem_flatMap.1 h; entry (x i) v h
  | blocks n k _ entry => exact fun x v h => let ⟨i, _, h⟩ := List.mem_flatMap.1 h; entry (x i) v h

/-- A value that is written at the position `start` of the input is copied to the same position of the memory. -/
theorem read_input {words : X → List ℕ} (written : Written q X words) (start : ℕ) (room : start + cells X ≤ 2 ^ w) :
    ∃ code : Code, code.length ≤ 6 * cells X ∧ ∀ (before : List ℕ) (x : X) (M : Memory w), before.length = start →
      Runs (before ++ words x) code [] start M fun _ M' => Holds q M' (start + offset q ·) x := by
  obtain ⟨list, length, all, lists⟩ := listing written
  choose flip listed using all
  choose position found using fun j => List.mem_iff_getElem?.1 (listed j)
  refine ⟨fill (fun j => [.const 0 (start + position j), .input 0 0, .const 1 (flip j), .op .xor 0 0 1]) start (offset q),
    (length_fill (L := 4) (fun _ => le_rfl) _ _).trans (by rw [card_cell]; omega), fun before x M skip => ?_⟩
  refine Runs.fill_pure (word q x) (offset_injective q) (offset_lt q) room fun j M' _ => ?_
  have inside : (start + position j) % 2 ^ w = start + position j :=
    Nat.mod_eq_of_lt (by have := (List.getElem?_eq_some_iff.1 (found j)).1; omega)
  subst skip
  execute [inside, lists, found, BitVec.xor_assoc, List.getElem?_append_right]

/-- The output is printed word by word, and the memory stays as it is. -/
theorem print_output {words : Y → List ℕ} (written : Written q Y words) (room : q ^ 2 < 2 ^ w) (place : Cell Y → ℕ) :
    ∃ code : Code, code.length ≤ 5 * cells Y ∧ ∀ input y (c : Config w), Holds q c.mem place y →
      Ends input code c fun c' => c'.output = c.output ++ words y ∧ c'.mem = c.mem := by
  obtain ⟨list, length, -, lists⟩ := listing written
  refine ⟨list.flatMap fun j => [.const 0 (place j.1), .load 0 0, .const 1 j.2, .op .xor 0 0 1, .print 0],
    (length_flatMap_le (L := 5) (fun _ => le_rfl) _).trans (by omega), fun input y c holds => ?_⟩
  have small := written_le written y
  rw [lists] at small ⊢
  clear length lists
  induction list generalizing c with
  | nil => exact ⟨(List.append_nil _).symm, rfl⟩
  | cons j list ih =>
    refine ⟨rfl, rfl, rfl, rfl, rfl,
      (ih _ (by exact holds) fun v h => small v (.tail _ h)).mono fun c' ⟨printed, kept⟩ => ⟨?_, kept⟩⟩
    have word : (BitVec.ofNat w (word q y j.1) ^^^ .ofNat w j.2).toNat = word q y j.1 ^^^ j.2 := by
      rw [← BitVec.ofNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((small _ (.head _)).trans_lt room)]
    simp [printed, Instr.exec, Config.assign, Op.eval, holds j.1, word, -BitVec.toNat_xor]

end Toolkit.RAM
