import VrfRefine.TableVrfHash.Statement
import VrfRefine.TableVrfHash.Proof.Sha256
import VrfRefine.TableVrf.Proof.Words
/-! # SHA-256 of a message whose padding is given as words -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash
open Common (Bytes)
open TableVrf (spell be_length spell_cons spell_append spell_length)

theorem be_four (a : ℕ) : be 4 a = [.ofNat 256 (a / 256 ^ 3), .ofNat 256 (a / 256 ^ 2), .ofNat 256 (a / 256 ^ 1), .ofNat 256 (a / 256 ^ 0)] := rfl
theorem be_eight (a : ℕ) : be 8 a = be 4 (a / 2 ^ 32) ++ be 4 a := by
  simp only [be_four, Nat.div_div_eq_div_mul]; rfl
theorem be_mod (a : ℕ) : be 4 (a % 2 ^ 32) = be 4 a := by
  simp only [be_four, List.cons.injEq, Fin.ext_iff, Fin.val_ofNat, and_true]; omega
theorem spell_one (x : U32) : spell [x] = be 4 x.val := List.append_nil _
theorem spell_zeros (n : ℕ) : spell (List.replicate n 0#u32) = List.replicate (4 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, spell_cons, ih, show 4 * (n + 1) = 4 + 4 * n by omega, List.replicate_add]; rfl
theorem word_spell (l : List U32) (k : ℕ) (h : k < l.length) : Sha256.word (spell l) (4 * k) = l[k].bv := by
  induction l generalizing k with
  | nil => simp at h
  | cons x l ih =>
    cases k with
    | zero =>
      have : x.val < 2 ^ 32 := x.bv.isLt
      refine BitVec.eq_of_toNat_eq (Eq.trans ?_ (show x.val = _ from rfl))
      simp only [Sha256.word, spell_cons, be_four, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ, Fin.val_ofNat,
        BitVec.toNat_ofNat, Nat.mul_zero, Nat.zero_add]
      omega
    | succ k =>
      rw [List.getElem_cons_succ, ← ih k (by simpa using h), show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega]
      simp only [Sha256.word, spell_cons, be_four, List.cons_append, List.nil_append, Nat.add_right_comm _ 1 2,
        List.getElem!_cons_succ]
theorem block_spell (l : List U32) (i : ℕ) (h : 16 * i + 16 ≤ l.length) :
    Sha256.block (spell l) i = bits ((l.drop (16 * i)).take 16) := by
  refine List.ext_getElem (by simp [Sha256.block, bits]; omega) fun t h1 h2 => ?_
  have : t < 16 := by simpa [Sha256.block] using h1
  simp only [Sha256.block, bits, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
  rw [← word_spell l _ (by omega)]; congr 1; omega

/-- The chaining value after the whole blocks of l. -/
def chain (l : List U32) : List Sha256.W :=
  (List.range (l.length / 16)).foldl (fun h i => Sha256.compress h (bits ((l.drop (16 * i)).take 16))) Sha256.H0
theorem chain_push (l : List U32) (x : U32) : chain (l ++ [x]) =
    if l.length % 16 = 15 then Sha256.compress (chain l) (bits (l.drop (16 * (l.length / 16)) ++ [x])) else chain l := by
  have k : (List.range (l.length / 16)).foldl (fun h i => Sha256.compress h (bits (((l ++ [x]).drop (16 * i)).take 16))) Sha256.H0 =
      chain l := List.foldl_ext _ _ _ fun h i hi => by
    have := List.mem_range.1 hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
  rw [chain, List.length_append, List.length_singleton]
  split
  · rw [show (l.length + 1) / 16 = l.length / 16 + 1 by omega, List.range_succ, List.foldl_concat, k,
      List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega)]
  · rw [show (l.length + 1) / 16 = l.length / 16 by omega, k]
theorem sha256_of_pad {m : Bytes} {l y : List U32} (h : Sha256.pad m = spell l) (hy : bits y = chain l) :
    spell y = Sha256.sha256 m := by
  have : spell y = (bits y).flatMap fun x => be 4 x.toNat := by rw [bits, List.flatMap_map]; rfl
  rw [this, hy, Sha256.sha256_eq, Sha256.plain, h, spell_length, show 4 * l.length / 64 = l.length / 16 by omega, chain]
  refine congrArg (List.flatMap _) (List.foldl_ext _ _ _ fun h i hi => ?_)
  have := List.mem_range.1 hi
  rw [block_spell _ _ (by omega)]
/-- The words that close writes end the padding. -/
theorem pad_words {m : Bytes} {l : List U32} {hi lo : U32} (h : spell l = m ++ [0x80] ++ List.replicate (3 - m.length % 4) 0)
    (h1 : hi.val = 8 * m.length / 2 ^ 32 % 2 ^ 32) (h2 : lo.val = 8 * m.length % 2 ^ 32) :
    Sha256.pad m = spell (l ++ List.replicate ((30 - l.length % 16) % 16) 0#u32 ++ [hi, lo]) := by
  have := congrArg List.length h
  simp only [spell_length, List.length_append, List.length_singleton, List.length_replicate] at this
  rw [spell_append, spell_append, h, spell_zeros, spell_cons, spell_one, h1, h2, be_mod, be_mod, ← be_eight, Sha256.pad,
    List.append_assoc _ (List.replicate _ _) (List.replicate _ _), ← List.replicate_add]
  congr 3; omega
theorem compress_length (h b : List Sha256.W) (hh : h.length = 8) : (Sha256.compress h b).length = 8 := by
  rw [Sha256.compress, List.length_zipWith, hh, List.range_succ, List.foldl_concat]; rfl
theorem sha256_length (m : Bytes) : (Sha256.sha256 m).length = 32 := by
  have (l : List ℕ) (f : ℕ → List Sha256.W) (h : List Sha256.W) (hh : h.length = 8) :
      (l.foldl (fun h i => Sha256.compress h (f i)) h).length = 8 := by
    induction l generalizing h with
    | nil => exact hh
    | cons i l ih => exact ih _ (compress_length _ _ hh)
  simp [Sha256.sha256_eq, Sha256.plain, List.length_flatMap, this _ _ Sha256.H0 rfl]
end VrfRefine.TableVrfHash
