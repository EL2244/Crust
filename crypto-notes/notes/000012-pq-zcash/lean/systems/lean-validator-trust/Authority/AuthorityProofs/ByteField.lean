import Authority.AuthorityProofs.CellWeightAdjoint
import Authority.AuthorityProofs.AesTranscription
/-! Bytes in F: products, inverses, the box. -/
open Finset
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 100000
namespace ByteValidator.ApprovalWords
open Fast
attribute [local irreducible] tab ByteValidator.sum S8 ZE sbox inv8 gm Fast.inv8 Fast.gm
theorem sy_s8 {n} (h : n < 256) : sy n = s8 n := by
  rw [sy, s8, span_eq, span_eq, sum_range_add _ 8 8, sum_eq_zero (s := range 8) (f := fun x => b2 (n.testBit (8 + x)) • _) fun i _ => by
    rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)))]; simp [b2], add_zero]
theorem S8_b (a : Byte) : S8[a.1]! = s8 a := (S8_get a.2).trans (sy_s8 a.2)
theorem s8_xor (a b : Byte) : s8 (a ^^^ b).1 = s8 a + s8 b :=
  (congrArg s8 (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) a.2 b.2))).trans (span_xor _ _ _ _)
theorem s8_xt (a : Byte) : s8 (xt a) = s8 2 * s8 a := F.toNat_inj (by rw [F.toNat_mul, s8_nat, s8_nat, s8_nat, xt_eq_fast]; revert a; decide +kernel)
theorem s8_one : s8 (1 : Byte) = 1 := (sy_s8 (by decide)).symm.trans sy_one
theorem s8_gm (a b : Byte) : s8 (gm a b) = s8 a * s8 b := by
  have : ∀ l : List ℕ, s8 (l.foldr (fun i r => xt r ^^^ if b.1.testBit i then a else 0) 0).1 =
      s8 a * s8 (l.foldr (fun i r => xt r ^^^ if b.1.testBit i then 1 else 0) 0).1 := fun l => by
    induction l with
    | nil => exact s8_zero.trans (by rw [List.foldr_nil, s8_zero, mul_zero])
    | cons i l ih => rw [List.foldr_cons, List.foldr_cons, s8_xor, s8_xor, s8_xt, s8_xt, ih]; split <;> simp only [s8_zero, s8_one] <;> ring
  rw [xt_eq_fast] at this
  rw [gm_eq_fast, Fast.gm, this, ← Fast.gm, (by decide +kernel : ∀ b, Fast.gm 1 b = b) b]
theorem s8_inv' (a : Byte) : (s8 a)⁻¹ = s8 (inv8 a) := by
  by_cases z : a = 0
  · rw [z, (by rw [inv8_eq_fast]; decide +kernel : inv8 0 = 0), s8_zero, inv_zero]
  · exact inv_eq_of_mul_eq_one_right (s8_inv a z)
def sq (a : Byte) : ℕ → Byte
  | 0 => a
  | j + 1 => sq (Fast.gm a a) j
theorem s8_sq : ∀ j (a : Byte), (s8 a).frob j = s8 (sq a j)
  | 0, _ => rfl
  | j + 1, a => by rw [F.frob, ← s8_gm, s8_sq j, sq, gm_eq_fast]
def xs (f : ℕ → Byte) : ℕ → Byte
  | 0 => 0
  | n + 1 => xs f n ^^^ f n
theorem s8_xs (f : ℕ → Byte) : ∀ n, ∑ i ∈ range n, s8 (f i) = s8 (xs f n)
  | 0 => s8_zero.symm
  | n + 1 => by rw [sum_range_succ, s8_xs f n, xs, s8_xor]
def LA : Str := [5, 254, 127, 90, 120, 89, 219, 110]
def rl (v : ℕ) : ℕ := let r := fun (v k : ℕ) => (v <<< k ||| v >>> (8 - k)) % 256; r v 1 ^^^ r v 3 ^^^ r v 6
theorem la_chk : ∀ j < 8, xs (fun v => gm (Fin.ofNat 256 (rl v)) (sq (inv8 (Fin.ofNat 256 v)) j)) 256 = LA[j]! := by
  rw [gm_eq_fast, inv8_eq_fast]; decide +kernel
theorem la_eq {j} (h : j < 8) : la[j]! = s8 (LA[j]!).1 := by
  rw [la, tab_get _ h, sum_eq, ← la_chk j h, ← s8_xs]
  refine sum_congr rfl fun v m => ?_
  have m := mem_range.1 m
  have : rl v < 256 := by revert v; decide +kernel
  rw [s8_gm, ← s8_sq, ← s8_inv', Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt m, Nat.mod_eq_of_lt this, ← sy_s8 this, sy_s8 m]; rfl
def li (w : Byte) : Byte := xs (fun j => gm LA[j]! (sq w j)) 8
theorem li_chk : ∀ w : Byte, li (aff8 w ^^^ 0x63) = w ∧ aff8 (li w) ^^^ 0x63 = w := by
  unfold li; rw [gm_eq_fast]; decide +kernel
theorem linv_s8 (w : Byte) : linv (s8 w) = s8 (li w) := by
  rw [linv, sum_eq, li, ← s8_xs]
  exact sum_congr rfl fun j m => by rw [s8_gm, la_eq (mem_range.1 m), s8_sq]
theorem gate_iff (w x : Byte) : linv (s8 w) = (s8 x)⁻¹ ↔ w = sbox x ^^^ 0x63 := by
  rw [linv_s8, s8_inv', sbox_eq]
  exact ⟨fun e => by rw [← s8_inj e, (li_chk w).2], fun e => by rw [e, (li_chk _).1]⟩
end ByteValidator.ApprovalWords
