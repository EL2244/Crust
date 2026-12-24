import Standards.Basic.Lemmas
import Standards.Rfc9861Second

/-! The loops of the second text in closed form. -/
namespace Standards.Rfc9861Second

section
variable {α : Type} {c : Prop} [Decidable c]
theorem ite_yes {a b : α} (h : c) : ite c a b = a := by simp [h]
theorem ite_no {a b : α} (h : ¬ c) : ite c a b = b := by simp [h]
theorem dite_yes {a : c → α} {b} (h : c) : dite c a b = a h := by simp [h]
theorem dite_no {a : c → α} {b} (h : ¬ c) : dite c a b = b h := by simp [h]
end

theorem repeat_succ' {α} (f : α → α) (n : Nat) (a : α) : Nat.repeat f n (f a) = Nat.repeat f (n + 1) a := by
  induction n <;> simp_all [Nat.repeat]

theorem getElem_squeeze (r : Nat) [NeZero r] (h s L) (i : Nat) (hi : i < L) :
    (squeeze r h s L)[i] = (Nat.repeat KP (i / r) s)[i % r]'(by
      have := Nat.mod_lt i (Nat.pos_of_neZero r); omega) := by
  fun_induction squeeze r h s L generalizing i with
  | case1 s L hL =>
    have : i < r := by omega
    simp [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.repeat]
  | case2 s L hL ih =>
    rw [Vector.getElem_cast, Vector.getElem_append]
    split
    next h' => simp [Nat.div_eq_of_lt h', Nat.mod_eq_of_lt h', Nat.repeat]
    next h' =>
      obtain ⟨j, rfl⟩ : ∃ j, i = j + r := ⟨i - r, by omega⟩
      simp [ih, repeat_succ', Nat.add_div_right _ (Nat.pos_of_neZero r)]

/-- The digits of `x` in base 256, the most significant first. -/
def digits (x : Nat) : Bytes := if x = 0 then [] else digits (x / 256) ++ [.ofNat 8 x]
decreasing_by omega

theorem loop_eq (x S h) : Pseudocode.loop x S h =
    digits x ++ S ++ [.ofNat 8 ((digits x).length + S.length)] := by
  fun_induction Pseudocode.loop x S h with
  | case1 x S h hx ih =>
    rw [ih, digits.eq_1 x, ite_no (show ¬ x = 0 by omega)]
    have : BitVec.ofFin (x mod 256) = BitVec.ofNat 8 x := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    simp [this]; congr 1; omega
  | case2 x S h hx =>
    obtain rfl : x = 0 := by omega
    simp [digits, BitVec.ofNatLT_eq_ofNat]

theorem digits_spec (n x : Nat) (h : x < 2 ^ (8 * n)) (hmin : ∀ m < n, ¬ x < 256 ^ m) :
    digits x = (bytesBE (BitVec.ofNatLT x h)).toList := by
  induction n generalizing x with
  | zero => obtain rfl : x = 0 := by simpa using h
            simp [digits]
  | succ n ih =>
    have hx : x ≠ 0 := fun e => hmin 0 (by omega) (by simp [e])
    rw [digits, ite_no hx, ih (x / 256) (by rw [Nat.mul_succ, Nat.pow_add] at h; omega) fun m hm e =>
      hmin (m + 1) (by omega) (by rw [Nat.pow_succ]; omega)]
    simp only [bytesBE, bytesLE, Vector.toList_reverse, Vector.toList_ofFn, List.ofFn_succ, List.reverse_cons]
    refine congr (congrArg _ (congrArg _ (congrArg _ (funext fun i => ?_)))) (congrArg (· :: _) ?_) <;>
      apply BitVec.eq_of_toNat_eq
    · simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNatLT, Fin.val_succ, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul]
      rw [Nat.mul_succ 8 i, Nat.pow_add, Nat.mul_comm 256]
    · simp

theorem length_encode_eq (x h) : length_encode x h = digits x ++ [.ofNat 8 (digits x).length] := by
  unfold length_encode
  extract_lets n hn hx
  rw [digits_spec n x hx fun m hm => by
    simpa using List.not_of_lt_findIdx (p := fun n => x < 256 ^ n) (xs := List.range 256) hm]
  simp [BitVec.ofNatLT_eq_ofNat]

/-- 3.3: the pseudocode computes the function that the text describes. -/
theorem Pseudocode.length_encode_eq (x h) : Pseudocode.length_encode x h = Rfc9861Second.length_encode x h := by
  simp [Pseudocode.length_encode, loop_eq, Rfc9861Second.length_encode_eq]

end Standards.Rfc9861Second
