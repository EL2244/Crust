import Forms.KeccakLanes
import Standards.Rfc9861.Lemmas

/-! TurboSHAKE over any representation of the state. -/
namespace Agree.TurboShake
open Standards Standards.Fips202 Standards.Rfc9861

theorem getElem_bytes {n : Nat} (S : Vector Bool (8 * n)) (i j : Nat) (hi : i < n) (hj : j < 8) :
    (bytesOfBitsLsb S)[i].getLsbD j = S[8 * i + j] := by
  simp [bytesOfBitsLsb, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb, hj, -BitVec.getLsbD_eq_getElem]

theorem KP_bytes (S : Vector Bool 1600) :
    KP (bytesOfBitsLsb (n := 200) S) = bytesOfBitsLsb (n := 200) (KECCAK_p 1600 12 S) := by
  refine congrArg (fun T => bytesOfBitsLsb (n := 200) (KECCAK_p 1600 12 T)) (Vector.ext fun i hi => ?_)
  rw [getElem_first, List.getElem_eq_getD false, Keccak.getD_bits, ← List.getElem_eq_getD (h := by simp; omega),
    Vector.getElem_toList, getElem_bytes (n := 200) _ _ _ (by omega) (by omega)]
  simp only [Nat.div_add_mod]

/-- Bit `j` of byte `i` of the output is bit `8 (i mod r) + j` of the state after the blocks of the padded message and
`⌊i / r⌋` more calls. `add s k` adds block `k`. -/
theorem turbo_eq {σ : Type} {r : Nat} [NeZero r] (hr : 0 < r ∧ r < 200) (string : σ → Vector Bool 1600) (I : σ → Prop)
    {f : σ → σ} {add : σ → Nat → σ} {zero : σ} (M : Bytes) (D : Byte)
    (hzero : I zero ∧ string zero = zeros 1600)
    (hf : ∀ s, I s → I (f s) ∧ string (f s) = KECCAK_p 1600 12 (string s))
    (hadd : ∀ s, I s → ∀ k, I (add s k) ∧ ∀ i (h : i < 1600), (string (add s k))[i] =
      ((string s)[i] ^^ (decide (i / 8 < r) && ((pad r M D).getD (r * k + i / 8) 0).getLsbD (i % 8))))
    {L i j : Nat} (hi : i < L) (hj : j < 8) :
    (TurboSHAKE r M D L hr)[i].getLsbD j = (string (Nat.repeat f (i / r) ((List.range (M.length / r + 1)).foldl
      (fun s k => f (add s k)) zero)))[8 * (i % r) + j]'(by have := Nat.mod_lt i hr.1; omega) := by
  have len : (pad r M D).length / r = M.length / r + 1 := by
    have := Nat.div_add_mod M.length r
    have := Nat.mod_lt M.length hr.1
    have e : (-(M.length + 1) : Int) = (r - 1 - M.length % r : Nat) + (r : Int) * (-(M.length / r : Nat) - 1) := by
      simp only [Int.mul_sub, Int.mul_neg]; rw [← Int.natCast_mul]; omega
    rw [pad_eq, List.length_append, length_ending, val_mod, e, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast,
      show M.length + (r - 1 - M.length % r + 1) = r * (M.length / r + 1) by rw [Nat.mul_succ]; omega,
      Nat.mul_div_cancel_left _ hr.1]
  have blocks (K : List Nat) (s : σ) (hs : I s) : I (K.foldl (fun s k => f (add s k)) s) ∧
      bytesOfBitsLsb (n := 200) (string (K.foldl (fun s k => f (add s k)) s)) =
        K.foldl (fun S i => KP (S ^^^ extend (((pad r M D).drop (r * i)).take r))) (bytesOfBitsLsb (string s)) := by
    induction K generalizing s with
    | nil => exact ⟨hs, rfl⟩
    | cons k K ih =>
      obtain ⟨h1, h2⟩ := hadd s hs k
      have e : bytesOfBitsLsb (n := 200) (string s) ^^^ extend (((pad r M D).drop (r * k)).take r) =
          bytesOfBitsLsb (n := 200) (string (add s k)) := by
        ext1 i hi
        refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
        rw [Rfc9861.getElem_xor, BitVec.getLsbD_xor, getElem_bytes _ _ _ hi hj, getElem_bytes _ _ _ hi hj, h2,
          getElem_extend, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]
        by_cases c : i < r <;> simp [c, List.getElem?_take]
      rw [List.foldl_cons, List.foldl_cons, e, KP_bytes, ← (hf _ h1).2]; exact ih _ (hf _ h1).1
  have calls (k : Nat) (s : σ) (hs : I s) : I (Nat.repeat f k s) ∧ bytesOfBitsLsb (n := 200) (string (Nat.repeat f k s)) =
      Nat.repeat KP k (bytesOfBitsLsb (n := 200) (string s)) := by
    induction k with
    | zero => exact ⟨hs, rfl⟩
    | succ k ih => exact ⟨(hf _ ih.1).1, by rw [Nat.repeat, Nat.repeat, ← ih.2, KP_bytes, (hf _ ih.1).2]⟩
  have z : bytesOfBitsLsb (n := 200) (string zero) = zeroBytes 200 := by
    ext1 i hi
    refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
    rw [getElem_bytes _ _ _ hi hj, hzero.2]; simp
  have := Nat.mod_lt i hr.1
  obtain ⟨h1, h2⟩ := blocks (List.range (M.length / r + 1)) zero hzero.1
  rw [getElem_TurboSHAKE, absorb_eq, len, ← z, ← h2, stream, ← (calls _ _ h1).2,
    ← getElem_bytes (n := 200) _ _ _ (by omega) hj]
  simp [show i % r < 200 by omega]

/-- If `S` is the padded message, one block, the first block of output is that of one call. -/
theorem one_block {r : Nat} [NeZero r] (hr : 0 < r ∧ r < 200) {M : Bytes} (hM : M.length < r) (D : Byte)
    {S : Vector Bool 1600} (hS : ∀ i (h : i < 1600), S[i] =
      (decide (i / 8 < r) && ((pad r M D).getD (i / 8) 0).getLsbD (i % 8)))
    {L i j : Nat} (hi : i < L) (hi' : i < r) (hj : j < 8) :
    (TurboSHAKE r M D L hr)[i].getLsbD j = (KECCAK_p 1600 12 S)[8 * i + j] := by
  rw [turbo_eq hr id (fun _ => True) (f := KECCAK_p 1600 12) (zero := zeros 1600) M D
    (add := fun S k => .ofFn fun i => S[i] ^^ (decide (i / 8 < r) && ((pad r M D).getD (r * k + i / 8) 0).getLsbD (i % 8)))
    ⟨trivial, rfl⟩ (fun _ _ => ⟨trivial, rfl⟩) (fun _ _ _ => ⟨trivial, fun _ _ => by simp⟩) hi hj]
  simp only [Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', Nat.div_eq_of_lt hM, Nat.repeat, id, Nat.zero_add,
    List.range_one, List.foldl, Nat.mul_zero]
  refine congrArg (fun S => (KECCAK_p 1600 12 S)[8 * i + j]) (Vector.ext fun i hi => ?_)
  rw [hS]; simp

end Agree.TurboShake
