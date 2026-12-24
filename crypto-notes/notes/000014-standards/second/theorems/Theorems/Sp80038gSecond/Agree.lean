import Theorems.Sp80038g
import Theorems.Sp80038gSecond

/-!
# SP 800-38G: the two texts agree

The library represents byte strings in bits. `toBits` and `bytesOfBitsMsb` are inverse, so each statement covers
every input of either text.
-/
namespace Standards.Sp80038gSecond.Agree
open Sp80038g (Base)
variable {radix m n s t : Nat}

def toBits (X : Vector Byte s) : Vector Bool (8 * s) := first _ (bitsOfBytesMsb X)

@[simp] theorem toList_toBits (X : Vector Byte s) : (toBits X).toList = bitsOfBytesMsb X := by
  simp [toBits, List.take_of_length_le]

theorem toBits_bytesOfBitsMsb (X : Vector Bool (8 * s)) : toBits (bytesOfBitsMsb X) = X :=
  Vector.toList_inj.1 (by simp [bitsOfBytesMsb_bytesOfBitsMsb])

theorem bytesOfBitsMsb_toBits (X : Vector Byte s) : bytesOfBitsMsb (toBits X) = X :=
  Vector.toList_inj.1 (bitsOfBytesMsb_inj (by simp [bitsOfBytesMsb_bytesOfBitsMsb]))

theorem toBits_xor (X Y : Vector Byte s) : toBits (X ^^^ Y) = toBits X ^^^ toBits Y := by
  ext k hk; simp [toBits, getElem_bitsOfBytesMsb, getElem_xor_bytes]

/-- A cipher on blocks of bits, applied to blocks of bytes. -/
def onBytes (f : Vector Bool 128 → Vector Bool 128) (X : Block) : Block := bytesOfBitsMsb (f (toBits X))

theorem toBits_onBytes (f) (X : Block) : toBits (onBytes f X) = f (toBits X) := toBits_bytesOfBitsMsb _

theorem onBytes_onBits (f : Block → Block) : onBytes (onBits f) = f := by
  funext X; exact (bytesOfBitsMsb_toBits _).trans (congrArg f (bytesOfBitsMsb_toBits X))

/-! ## The component functions -/

theorem numerals : Sp80038g.Numerals = Numerals := rfl

theorem num_radix (X : Numerals radix m) : Sp80038g.NUM_radix X = NUM_radix X := by
  rw [Sp80038g.NUM_radix_eq_ofDigits, NUM_radix_eq, ← List.foldr_reverse]
  induction X.toList.reverse <;> simp_all [Nat.ofDigits_cons, add_comm, mul_comm]

theorem num (X : Vector Byte s) : Sp80038g.NUM (toBits X) = NUM X := by
  simp [Sp80038g.NUM_eq_int, int, NUM_eq_bytes, natOfBitsMsb_bitsOfBytesMsb]

theorem str [Base radix] (x : Fin (radix ^ m)) : Sp80038g.STR radix m x x.isLt = STR m x := by
  ext j; simp [Sp80038g.getElem_STR, STR, Order.numerals, Order.place, Nat.sub_sub, Nat.add_comm 1]

theorem bytes (x s h) : Sp80038g.bytes x s h = toBits (Order.decreasing.bytes s ⟨x, h⟩) :=
  Vector.toList_inj.1 (by
    rw [toList_toBits, bits_bytes, ← str]; simp [Sp80038g.bytes, beq_eq_decide, Vector.toList_map])

theorem toList_bytes (x s h) : (Sp80038g.bytes x s h).toList = bitsOfBytesMsb (octets x s h) := by
  rw [bytes, toList_toBits, octets]

theorem rev (X : Numerals radix m) : Sp80038g.REV X = REV X := Sp80038g.REV_eq_reverse X

theorem revb (X : Vector Byte s) : Sp80038g.REVB (toBits X) = toBits (REVB X) := by
  rw [← toBits_bytesOfBitsMsb (Sp80038g.REVB _), Sp80038g.bytes_REVB, bytesOfBitsMsb_toBits, REVB]

theorem toList_flatten (X : Vector Block m) :
    (X.map toBits).flatten.toList = bitsOfBytesMsb (X.toList.flatMap (·.toList)) := by
  have : (X.map toBits).flatten.toList = (X.toList.map fun x => (toBits x).toList).flatten := by
    simp [Vector.flatten, Vector.toList, Function.comp_def, Array.toList_flatten]
  rw [this]
  induction X.toList <;> simp_all

theorem prf (CIPH_K) (X : List Block) (bits : Bits) (h) (e : bits = bitsOfBytesMsb (X.flatMap (·.toList))) :
    Sp80038g.PRF CIPH_K bits h = toBits (PRF (onBytes CIPH_K) X) := by
  subst e
  have length : len(bitsOfBytesMsb (X.flatMap (·.toList))) / 128 = X.length := by simp; omega
  simp only [Sp80038g.PRF, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine (foldl_between (fun j Y => Y = toBits (PRF (onBytes CIPH_K) (X.take (j - 1)))) _ (by omega)
    (by simp [PRF]; decide +kernel) fun j hj Y ih => ?_).trans (by rw [length]; simp)
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [ih, Nat.add_sub_cancel, Nat.add_sub_cancel, List.take_succ_eq_append_getElem (by omega), (PRF_eq ..).2,
    toBits_onBytes, toBits_xor]
  congr 2; ext k hk
  simp only [Sp80038a.term, Sp80038a.getElem_segments]
  refine (List.getElem_of_eq (toList_flatten ⟨X.toArray, rfl⟩).symm _).trans ?_
  rw [Vector.getElem_toList, Vector.getElem_flatten]
  simp [Nat.add_comm (j * 128), Nat.add_mul_div_right, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]

/-! ## The rounds -/

section
variable [NeZero radix] (S : Feistel radix n)

abbrev Parts (i : Nat) := Numerals radix (S.len i) × Numerals radix (S.len (i + 1))

def state {i : Nat} (x : Parts S i) : S.State i := ⟨S.order.number x.1, S.order.number x.2⟩

theorem join_state {i : Nat} (x : Parts S i) : S.join (state S x) = (x.1 ++ x.2).cast (S.len_add i) := by
  simp [Feistel.join, state, Order.numerals_number]

theorem forward_dfold (x : Parts S 0) (r : Nat) (hr : r ≤ S.rounds) (f : ∀ i, i < r → Parts S i → Parts S (i + 1))
    (round : ∀ i h x, S.Round i (by omega) (state S x) (state S (f i h x))) :
    S.forward (state S x) r hr = state S (Nat.dfold r (α := fun i _ => Parts S i) f x) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.dfold_succ, Feistel.forward, ih _ _ fun i _ => round i _, (S.round_iff_forward ..).1 (round r _ _)]

/-- A loop whose turns are the rounds of `S` encrypts as `S` does. -/
theorem encrypt_dfold (X) (x : Parts S 0) (start : (x.1 ++ x.2).cast (S.len_add 0) = X)
    (f : ∀ i, i < S.rounds → Parts S i → Parts S (i + 1))
    (round : ∀ i h x, S.Round i h (state S x) (state S (f i h x))) :
    let y := Nat.dfold S.rounds (α := fun i _ => Parts S i) f x
    (y.1 ++ y.2).cast (S.len_add _) = S.encrypt X := by
  rw [Feistel.encrypt, ← start, ← join_state, S.split_join, forward_dfold S x _ _ f round, join_state]

end

/-- The modular addition in a round. -/
theorem add [Base radix] {m' : Nat} (e : m = m') (x y : Nat) {x' y' : Nat} (ex : x = x') (ey : y = y') :
    (NUM_radix ((Sp80038g.STR radix m ((x + y) mod radix ^ m) (Fin.isLt _)).cast e)).val =
      ((x' + y') mod radix ^ m').val := by
  subst e ex ey; rw [← num_radix, Vector.cast_rfl, Sp80038g.NUM_radix_STR]

attribute [local irreducible] Nat.dfold Nat.dfoldRev
variable (radix minlen maxlen maxTlen : Nat) [Base radix]

theorem recommended (f : Format) : Sp80038g.SuggestedMinimum f.radix f.minlen ↔ f.Recommended := .rfl

namespace FF1

theorem parameters : Sp80038g.FF1.Parameters radix minlen maxlen ↔
    ∃ p : FF1.Parameters, p.radix = radix ∧ p.minlen = minlen ∧ p.maxlen = maxlen ∧ p.maxTlen = maxTlen :=
  ⟨fun h => ⟨⟨⟨_, _, _, ⟨Base.ge, h.base⟩, h.size, h.lengths.1, h.lengths.2.1⟩, maxTlen, h.lengths.2.2⟩, by simp⟩,
    fun ⟨p, e₁, e₂, e₃, _⟩ => e₁ ▸ e₂ ▸ e₃ ▸ ⟨p.base.2, p.domain, ⟨p.range.1, p.range.2, p.short⟩⟩⟩

theorem step3 {v : Nat} (hv : 1 ≤ v) (h) : ceilDiv (Sp80038g.ceilLOG (radix ^ v) h) 8 = FF1.b radix v := by
  have two : 2 ≤ radix ^ v := Base.ge.trans (Nat.le_self_pow (by omega) _)
  rw [Sp80038g.ceilLOG, Nat.log2_def, if_yes (by omega), show (2 * radix ^ v - 1) / 2 = radix ^ v - 1 by omega]
  unfold ceilDiv FF1.b; omega

theorem steps6iii_6iv (CIPH_K) (R : Vector Bool 128) (d : Nat) (fits : ∀ j, _ → j < 256 ^ 16) (enough whole)
    {R' d' h} (eR : R = toBits R') (ed : d = d') (hd : 0 < d) :
    Sp80038g.NUM (MSB (8 * d) (R.toList ++ (Sp80038a.sequence (ceilDiv d 16 - 1) fun j hj =>
      CIPH_K (R ^^^ Sp80038g.bytes j 16 (fits j hj))).flatten.toList) enough) whole =
      FF1.y (onBytes CIPH_K) R' d' h := by
  subst eR ed
  have : 1 ≤ ceilDiv d 16 := by unfold ceilDiv; omega
  let rest : Vector Block (ceilDiv d 16 - 1) :=
    .ofFn fun j => onBytes CIPH_K (R' ^^^ Order.decreasing.bytes 16 ⟨j + 1, by omega⟩)
  rw [FF1.y_eq _ _ _ _ (R' :: rest.toList) (by simp; omega) fun j _ => by cases j <;> simp [rest],
    ← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_take, List.flatMap_cons, bitsOfBytesMsb_append, ← toList_flatten,
    Sp80038g.NUM_eq_int]
  simp only [int, MSB, toList_first, toList_toBits]
  congr 5
  ext1 j; simp [rest, Sp80038a.sequence, toBits_onBytes, toBits_xor, bytes]

variable (CIPH_K : Vector Bool 128 → Vector Bool 128) (p : FF1.Parameters) [Base p.radix]
  [Sp80038g.FF1.Parameters p.radix p.minlen p.maxlen] (T : Vector Byte t)
  (X : Numerals p.radix n) (h : p.Accepts n t)

theorem encrypt : Sp80038g.FF1.Encrypt p.radix p.minlen p.maxlen p.maxTlen CIPH_K (toBits T) X h =
    FF1.Encrypt (onBytes CIPH_K) p T X h := by
  have : 1 ≤ n / 2 ∧ n / 2 < n := by have := p.range; have := h.1.1; omega
  refine encrypt_dfold (FF1.feistel (onBytes CIPH_K) p T n h) X _ (Sp80038g.join_split X this) _
    fun i hi (A, B) => (Feistel.round_iff_forward ..).2 (congrArg _ (Fin.ext ?_))
  have b := step3 p.radix (v := n - n / 2) (by omega) (Nat.pos_of_neZero _)
  refine add (Feistel.len_add_two ..).symm _ _ (num_radix A) (steps6iii_6iv _ _ _ _ _ _ (prf _ _ _ _ ?_) (by rw [b, FF1.d_eq]) (by omega))
  have zeros (s h) : octets 0 s h = List.replicate s 0 := (eq_octets h (by simp) (natOfBytesBE_zeros s)).symm
  have u : ((n / 2 : Nat) mod 256).val = n / 2 % 256 := by simp; omega
  simp only [List.flatMap_cons, FF1.P_eq, FF1.Q_eq, Vector.toList_append, toList_bytes, toList_toBits,
    bitsOfBytesMsb_append, zeros, b, u]
  congr 4
  exact num_radix B

theorem decrypt : Sp80038g.FF1.Decrypt p.radix p.minlen p.maxlen p.maxTlen CIPH_K (toBits T) X h =
    FF1.Decrypt (onBytes CIPH_K) p T X h := by
  conv_lhs => rw [← FF1.Encrypt_Decrypt (onBytes CIPH_K) p T X h, ← encrypt]
  exact Sp80038g.FF1.Decrypt_Encrypt ..

end FF1

namespace FF3

theorem parameters : Sp80038g.FF3.Parameters radix minlen maxlen ↔
    ∃ p : FF3.Parameters, p.radix = radix ∧ p.minlen = minlen ∧ p.maxlen = maxlen := by
  have log : Sp80038g.FF3.floorLog radix (2 ^ 96) = ⌊Real.logb radix (2 ^ 96)⌋₊ := by
    have := Sp80038g.FF3.floorLog_eq radix (2 ^ 96) (by decide)
    rw [← Int.floor_toNat, show (2 : ℝ) ^ 96 = (2 ^ 96 : Nat) by norm_num, ← this, Int.toNat_natCast]
  refine ⟨fun h => ⟨⟨⟨_, _, _, ⟨Base.ge, h.base⟩, h.size, h.lengths.1, h.lengths.2.1⟩, ?_⟩, by simp⟩, ?_⟩
  · exact (FF3.short_iff Base.ge).2 (log ▸ h.lengths.2.2)
  · rintro ⟨p, rfl, rfl, rfl⟩
    exact ⟨p.base.2, p.domain, p.range.1, p.range.2, log ▸ (FF3.short_iff p.base.1).1 p.short⟩

theorem step3 (T : Vector Byte 8) (i : Nat) :
    (if i % 2 = 0 then Sp80038g.substring (toBits T) 33 64 else Sp80038g.substring (toBits T) 1 32 : Vector Bool 32) =
      toBits (Order.decreasing.bytes 4 (FF3.W T i)) := by
  have : octets (FF3.W T i) 4 = if i % 2 = 0 then T.toList.drop 4 else T.toList.take 4 :=
    (eq_octets _ (by split <;> simp) (FF3.W_eq T i).symm).symm
  refine Vector.toList_inj.1 ?_
  rw [toList_toBits, show (Order.decreasing.bytes 4 (FF3.W T i)).toList = _ from this]
  have get (i j h) (k : Nat) (hk hk') : (Sp80038g.substring (toBits T) i j h).toList[k]'hk =
      (bitsOfBytesMsb T)[i - 1 + k]'hk' := by
    rw [Vector.getElem_toList, Sp80038g.getElem_substring]; exact getElem_first ..
  split <;> refine List.ext_getElem (by simp) fun j hj _ => (get _ _ _ j hj (by simp at hj ⊢; omega)).trans ?_
  · simp [bitsOfBytesMsb_drop]
  · simp [bitsOfBytesMsb_take]

theorem steps4ii_4iv (CIPH : Vector Bool (8 * s) → Vector Bool 128 → Vector Bool 128) (K : Vector Byte s)
    {W x hx} (W' i : Fin (2 ^ 32)) (x' : Fin (2 ^ 96)) (eW : W = toBits (Order.decreasing.bytes 4 W')) (ex : x = x'.val) :
    Sp80038g.NUM (Sp80038g.REVB (CIPH (Sp80038g.REVB (toBits K))
      (Sp80038g.REVB ((W ^^^ Sp80038g.bytes i 4) ++ Sp80038g.bytes x 12 hx)))) =
    Order.increasing.ofBytes (onBytes (CIPH (toBits (REVB K))) (Order.increasing.bytes 16 (FF3.P W' i x'))) := by
  subst eW ex
  rw [increasing_ofBytes, increasing_bytes, ← num, ← revb, toBits_onBytes, ← revb, ← revb]
  congr 4
  refine Vector.toList_inj.1 ?_
  rw [toList_toBits, FF3.P_eq, bitsOfBytesMsb_append, ← toList_toBits, toBits_xor, ← toList_bytes, bytes _ 4]
  exact Vector.toList_append

omit [Base radix] in
theorem number (X : Numerals radix m) : Sp80038g.NUM_radix (Sp80038g.REV X) = Order.increasing.number X := by
  rw [num_radix, rev, increasing_number]

omit [Base radix] in
theorem number_REV {m' : Nat} (e : m = m') (X : Numerals radix m) :
    Order.increasing.number ((Sp80038g.REV X).cast e) = NUM_radix (X.cast e) := by
  subst e; simp [increasing_number, rev, REV]

variable (CIPH : Vector Bool (8 * s) → Vector Bool 128 → Vector Bool 128) (K : Vector Byte s) (p : FF3.Parameters)
  [Base p.radix] [Sp80038g.FF3.Parameters p.radix p.minlen p.maxlen] (T : Vector Byte 8) (X : Numerals p.radix n)
  (h : p.Supports n)

theorem encrypt : Sp80038g.FF3.Encrypt p.radix p.minlen p.maxlen CIPH (toBits K) (toBits T) X h =
    FF3.Encrypt (fun K => onBytes (CIPH (toBits K))) K p T X h := by
  have : 1 ≤ ceilDiv n 2 ∧ ceilDiv n 2 < n := by have := p.range; have := h.1; unfold ceilDiv; omega
  refine encrypt_dfold (FF3.feistel (fun K => onBytes (CIPH (toBits K))) K p T n h) X _ (Sp80038g.join_split X this) _
    fun i hi (A, B) => (Feistel.round_iff_forward ..).2 (congrArg _ (Fin.ext ?_))
  exact (congrArg Fin.val (number_REV _ (Feistel.len_add_two ..).symm _)).trans (add _ _ _ (number _ A)
    (steps4ii_4iv CIPH K _ ⟨i, hi.trans (show 8 < _ by decide)⟩ _ (step3 T i) (number _ B)))

theorem decrypt : Sp80038g.FF3.Decrypt p.radix p.minlen p.maxlen CIPH (toBits K) (toBits T) X h =
    FF3.Decrypt (fun K => onBytes (CIPH (toBits K))) K p T X h := by
  conv_lhs => rw [← FF3.Encrypt_Decrypt (fun K => onBytes (CIPH (toBits K))) K p T X h, ← encrypt]
  exact Sp80038g.FF3.Decrypt_Encrypt ..

end FF3
end Standards.Sp80038gSecond.Agree
