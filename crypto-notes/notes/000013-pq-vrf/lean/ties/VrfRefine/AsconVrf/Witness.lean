import VrfRefine.AsconVrf.Proof.BitsWords
import VrfRefine.Vole.Lists
/-! # Witnesses -/
noncomputable section
namespace VrfRefine.AsconVrf.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded VrfRefine.Vole
open Vrf.Math (bit)
open Cipher (Blk Dg num)

/-! ## Outside calls that compute any tables -/
def word (x : Blk) : U128 := ⟨.ofNat 128 (Nat.ofBits fun i => x i = 1)⟩
def out (N : Usize) {n : ℕ} (v : Bits (Fin n)) : Array U8 N := arr N (fix _ (str v))
/-- The state of a cipher holds the key in its first words. -/
def key (c : Array U128 15#usize) : Dg := fun i => bit c.val[i.val / 128]!.val (i % 128)
@[reducible] def ext {s : Size} (H : Tables s) : ascon_vrf.Ext where
  oracle_key_point a := ok (out _ (shake H .point (text a)))
  oracle_first_matrix a := ok (out _ (shake H .first (text a)))
  oracle_second_matrix a := ok (out _ (shake H .second (text a)))
  oracle_input_point k x := ok (out _ (shake H .input (bytes k.val ++ text x)))
  oracle_output k x y := ok (out _ (shake H .output (bytes k.val ++ text x ++ bytes y.val)))
  oracle_salt a k x y := ok (out _ (shake H .salt (text a ++ bytes k.val ++ text x ++ bytes y.val)))
  oracle_coins a δ := ok (out _ (shake H .coins (bytes a.val ++ bytes δ.val)))
  oracle_first_message a d m := ok (out _ (shake H .one (bytes a.val ++ bytes d.val ++ text m)))
  oracle_second_message h m := ok (out _ (shake H .two (bytes h.val ++ text m)))
  oracle_third_message h m := ok (out _ (shake H .three (bytes h.val ++ text m)))
  oracle_challenge h i := ok (out _ (shake H .delta (bytes h.val ++ bytes i.val)))
  oracle_digest x := ok (arr _ (fix _ (weave fun i => H (.inl (.inr (lane (text x) i))))))
  oracle_aes128 k := ok (.repeat _ k)
  oracle_encrypt128 c x := ok (word (aes128 H (blk c.val[0]!) (blk x)))
  oracle_encrypt128_all c x := ok (.from (x.val.map fun b => word (aes128 H (blk c.val[0]!) (blk b))) (by simp))
  oracle_aes256 k := ok (.from ((List.range 15).map fun j => word fun i => bitAt (bytes k.val) (128 * j + i)) (by simp))
  oracle_encrypt256 c x := ok (word (aes256 H (key c) (blk x)))
  oracle_encrypt256_counters c a := ok (.from ((List.range 8).map fun i => word (aes256 H (key c) (num (a.val ^^^ i)))) (by simp))
  oracle_keystream c a n := ok (.from ((List.range n.val).map fun i => word (aes256 H (key c) (num (a.val ^^^ i)))) (by simp; scalar_tac))
theorem blk_word (x : Blk) : blk (word x) = x := funext (bit_ofBits x)
theorem bits_out (N : Usize) {n : ℕ} (v : Bits (Fin n)) (h : n ≤ 8 * N.val) : bits n (out N v) = v := by
  funext i
  have := i.2
  rw [← congrFun (get_str v) i, bits, out, bytes_arr, Coded.get, Coded.get, bitAt, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  rfl
/-- **The laws of the outside calls can be met at all tables.** -/
theorem computes_met (s : Size) (H : Tables s) : ∃ X, Nonempty (@Computes X s H) := ⟨ext H, ⟨letI := ext H; {
  Keyed128 c k := blk c.val[0]! = k
  Keyed256 c k := key c = k
  point _ := (spec_ok _).2 (bits_out _ _ (by simp))
  first _ := (spec_ok _).2 (bits_out _ _ (by simp))
  second _ := (spec_ok _).2 (bits_out _ _ (by simp))
  input _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  output _ _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  salt _ _ _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  coins _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  one _ _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  two _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  three _ _ := (spec_ok _).2 (bits_out _ _ (by simp))
  delta _ _ := (spec_ok _).2 (bits_out _ _ (by cases s <;> decide))
  digest _ _ := (spec_ok _).2 (by rw [bytes_arr]; exact ofFn_fix _ _ (by simp [weave]))
  key128 k := (spec_ok _).2 rfl
  one128 _ _ _ h := (spec_ok _).2 (h ▸ blk_word _)
  all128 _ _ _ h := (spec_ok _).2 (by simp only [Slice.from_val, List.map_map, Function.comp_def, blk_word, h])
  key256 k := (spec_ok _).2 (funext fun i => by
    have := i.2
    rw [key, Array.from_val, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    refine (congrFun (blk_word _) ⟨i % 128, by omega⟩).trans ?_
    exact congrArg (bitAt _) (by dsimp only; omega))
  one256 _ _ _ h := (spec_ok _).2 (h ▸ blk_word _)
  eight256 _ _ _ h := (spec_ok _).2 (by simp only [Array.from_val, List.map_map, Function.comp_def, blk_word, h])
  stream _ _ _ _ _ h := (spec_ok _).2 (by simp only [alloc.vec.Vec.from_val, List.map_map, Function.comp_def, blk_word, h]) }⟩⟩
end VrfRefine.AsconVrf.Witness
