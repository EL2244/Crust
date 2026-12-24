import Vrf.Transparency.Proof.AesBox
import Faest.Proof.IdealOwShape
/-! # The AES rotation circuit is right, and has the stated shape -/
noncomputable section
namespace Vrf.Transparency.Nets
open Wire Faest Function Finset
variable {I T : Type}

/-! ## Bytes on wires -/
/-- The wires carry the byte. -/
def Has (x : I → ZMod 2) (v : T → ZMod 2) (s : Fin 8 → Wire I T) (b : B8) : Prop := ∀ j, (s j).eval x v = byteBits b j
variable {x : I → ZMod 2} {v : T → ZMod 2}
theorem byteBits_add (a b : B8) (j) : byteBits (a + b) j = byteBits a j + byteBits b j := by
  have : (a + b).val.getLsbD j = (a.val.getLsbD j ^^ b.val.getLsbD j) := BitVec.getLsbD_xor
  unfold byteBits; rw [this]; cases a.val.getLsbD j <;> cases b.val.getLsbD j <;> rfl
theorem Has.add {s t a b} (h : Has x v s a) (h' : Has x v t b) : Has x v (s + t) (a + b) :=
  fun j => by rw [byteBits_add, ← h, ← h']; rfl
theorem eval_cols {n : ℕ} (c) (s : Fin n → Wire I T) (o) : (cols c s o).eval x v = cols c (fun i => (s i).eval x v) o := by
  rw [cols, eval_sum, cols, List.sum_eq_foldr]
theorem depth_cols {n : ℕ} (c) (s : Fin n → Wire I T) (o) {din lv d} (h : ∀ i, (s i).depth din lv ≤ d) :
    (cols c s o).depth din lv ≤ d := depth_sum _ _ _ _ h
theorem doubles : ∀ a < 256, cols [2, 4, 8, 16, 32, 64, 128, 0x1b] (byteBits (byte a)) = byteBits (byte 2 * byte a) ∧
    cols [4, 8, 16, 32, 64, 128, 0x1b, 0x36] (byteBits (byte a)) = byteBits (byte 2 * byte 2 * byte a) := by decide +kernel
theorem Has.two {s a} (h : Has x v s a) : Has x v (cols [2, 4, 8, 16, 32, 64, 128, 0x1b] s) (byte 2 * a) := fun j => by
  obtain ⟨a, ha, rfl⟩ := Enc.byte_surj a
  rw [eval_cols, funext h, (doubles a ha).1]
theorem Has.four {s a} (h : Has x v s a) : Has x v (cols [4, 8, 16, 32, 64, 128, 0x1b, 0x36] s) (byte 2 * byte 2 * a) :=
  fun j => by
  obtain ⟨a, ha, rfl⟩ := Enc.byte_surj a
  rw [eval_cols, funext h, (doubles a ha).2]
/-- The circuit's two maps undo MixColumns. -/
theorem unmix {b : Bytes (Wire I T)} {s : List B8} (h : ∀ i : Fin 16, Has x v (b i) ((mixColumns 4 s).getD i 0)) (i : Fin 16) :
    Has x v (mix (premix b) i) (s.getD i 0) := by
  have p := fun i => (h i).add ((h i).add (h (below i 2))).four
  have m := (((p i).add (p (below i 1))).two.add (p (below i 1))).add ((p (below i 2)).add (p (below i 3)))
  have three : byte 3 = byte 2 + 1 := by decide
  refine (congrArg (Has x v _) ?_).mp m
  have g (i : Fin 16) (f : ℕ → B8) : (tab (4 * 4) f).getD i 0 = f i := Enc.tab_getD _ _ i.2
  simp only [mixColumns, g, three]
  generalize byte 2 = w
  fin_cases i <;> simp only [below, Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul] <;> grind
theorem getD_addBytes {a b : List B8} (ha : a.length = 16) (hb : b.length = 16) (i : Fin 16) :
    (addBytes a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  simp [addBytes, List.getD_eq_getElem?_getD, ha, hb]
theorem getD_roundKey (K : List B8) (r : ℕ) (i : Fin 16) : (Faest.roundKey 4 K r).getD i 0 = K.getD (16 * r + i) 0 := by
  simp [Faest.roundKey, List.getD_eq_getElem?_getD, List.getElem?_take]
theorem getD_subShift {s : List B8} (hs : s.length = 16) (i : Fin 16) :
    (subShift 4 s).getD (13 * i : Fin 16) 0 = sbox (s.getD i 0) := by
  have : 4 * (((13 * i : Fin 16) / 4 + rowShift 4 ((13 * i : Fin 16) % 4)) % 4) + (13 * i : Fin 16) % 4 = i := by
    revert i; decide
  rw [subShift, shiftRows, Enc.tab_getD _ _ (Fin.isLt _), this]
  simp [List.getD_eq_getElem?_getD, hs]
theorem length_roundState {K m : List B8} (hK : K.length = 176) (hm : m.length = 16) {r : ℕ} (hr : r < 11) :
    (roundState 4 K m r).length = 16 := by
  cases r <;> simp [roundState, addBytes_length, mixColumns_length, roundKey_length (N := 4) (m := 11) hK hr, hm]

/-! ## Decryption -/
theorem decrypt_maps {K m : List B8} (hK : K.length = 176) (hm : m.length = 16) {x : DecIn → ZMod 2} {v}
    (hx : ∀ p, x (.inl p) = byteBits ((encrypt 4 10 K m).getD p.1 0) p.2)
    (hk : ∀ p, x (.inr p) = byteBits (K.getD (16 * p.1 + p.2.1) 0) p.2.2) (s : decrypt.Solves x v) (o : Place) :
    (decrypt.out o).eval x v = byteBits (m.getD o.1 0) o.2 := by
  have len := fun r hr => roundKey_length (N := 4) (m := 11) (j := r) hK hr
  have key (r) (hr : r < 11) (i) : Has x v (Nets.roundKey r i) ((Faest.roundKey 4 K r).getD i 0) := fun j => by
    rw [getD_roundKey]; exact (hk (Fin.ofNat 11 r, i, j)).trans (by simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hr])
  have strip {r a s} (hr : r < 11) (ha : a.length = 16) (h : ∀ i : Fin 16, Has x v (s i) ((addBytes a (Faest.roundKey 4 K r)).getD i 0)) (i) :
      Has x v ((s + Nets.roundKey r) i) (a.getD i 0) := by
    have := (h i).add (key r hr i)
    rwa [getD_addBytes ha (len r hr), GF.add_assoc, GF.add_self, GF.add_zero] at this
  have box (n) (hn : n < 10) (i b) (h : Has x v (feedBox n (undone n) i) (sbox b)) : Has x v (undone (n + 1) i) b := fun j => by
    have := Net.Solves.of_place (N := unbox) fun τ => by
      simpa only [decrypt, Fin.val_ofNat, Nat.mod_eq_of_lt hn] using s (Fin.ofNat 10 n, i, τ)
    rw [funext h] at this
    exact (eval_feed ..).trans ((congrArg (eval · _ _) (funext h)).trans (unbox_maps b this j))
  have main (n) (hn : n < 10) (i) : Has x v (undone (n + 1) i) ((roundState 4 K m (9 - n)).getD i 0) := by
    induction n generalizing i with
    | zero =>
      refine box 0 hn i _ ?_
      rw [← getD_subShift (length_roundState hK hm (by decide))]
      exact strip (r := 10) (s := undone 0) (by decide) (subShift_length _ _) (fun i j => hx (i, j)) _
    | succ n ih =>
      refine box _ hn i _ ?_
      rw [← getD_subShift (length_roundState hK hm (by omega))]
      have e : 9 - n = 9 - (n + 1) + 1 := by omega
      refine unmix (strip (by omega) (mixColumns_length _ _) fun i => ?_) _
      simpa only [e, roundState, show 10 - (n + 1) = 9 - (n + 1) + 1 by omega] using ih (by omega) i
  exact strip (by decide) hm (main 9 (by decide)) o.1 o.2

/-! ## Depths -/
def decLevel (τ : DecTag) : ℕ := 4 * τ.1 + boxLevel τ.2.2
theorem boxLevel_le : ∀ τ, boxLevel τ ≤ 4 := by decide
theorem feedBox_depth {n d} {s : Bytes (Wire DecIn DecTag)} (h : ∀ i j, (s i j).depth 0 decLevel ≤ d) (i j) :
    (feedBox n s i j).depth 0 decLevel ≤ d := by
  have b (i j) : ((s + Nets.roundKey (10 - n)) i j).depth 0 decLevel ≤ d := max_le (h i j) (Nat.zero_le _)
  have p (i j) : (premix (s + Nets.roundKey (10 - n)) i j).depth 0 decLevel ≤ d :=
    max_le (b i j) (depth_cols _ _ _ fun _ => max_le (b _ _) (b _ _))
  simp only [feedBox]
  split
  · exact b _ _
  · exact max_le (max_le (depth_cols _ _ _ fun _ => max_le (p _ _) (p _ _)) (p _ _)) (max_le (p _ _) (p _ _))
theorem undone_depth (n) (hn : n ≤ 10) (i j) : (undone n i j).depth 0 decLevel ≤ 4 * n := by
  induction n generalizing i j with
  | zero => exact le_rfl
  | succ n ih =>
    refine unbox.depth_use (fun j => (feedBox_depth (ih (by omega)) i j).trans (by omega)) (fun τ => ?_) j
    have := boxLevel_le τ
    simp only [decLevel, Fin.val_ofNat, Nat.mod_eq_of_lt hn]; omega
theorem decrypt_layered : decrypt.Layered 0 decLevel := fun ⟨n, i, τ⟩ =>
  (unbox_layered.shift (4 * n)).place (level := decLevel) (ι := (n, i, ·)) (feedBox_depth (undone_depth n n.2.le) i) (fun _ => rfl) τ
theorem aes_layered (δ) : (aesRotation δ).Layered 0 aesLevel := fun ⟨c, τ⟩ =>
  decrypt_layered.place (level := aesLevel) (ι := (c, ·)) (fun i => by cases i <;> exact le_rfl) (fun _ => rfl) τ

/-! ## AES on blocks -/
theorem blockBits_bytes (x : BitVec 128) (p : Place) : blockBits x p = byteBits ((bytesOf x).getD p.1 0) p.2 := by
  rw [bytesOf, Enc.tab_getD _ _ p.1.2]; simp [blockBits, byteBits]
theorem blockBits_ofBytes (l : List B8) (p : Place) : blockBits (ofBytes 128 l) p = byteBits (l.getD p.1 0) p.2 := by
  have h1 : (8 * p.1 + p.2 : ℕ) / 8 = p.1 := by omega
  have h2 : (8 * p.1 + p.2 : ℕ) % 8 = p.2 := by omega
  simp [blockBits, byteBits, ofBytes, getLsbD_bvOfFn, h1, h2, show (8 * p.1 + p.2 : ℕ) < 128 by omega]
theorem blockBits_bijective : blockBits.Bijective := by
  have : Fintype (BitVec 128) := .ofEquiv _ BitVec.equivFin.symm.toEquiv
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => BitVec.eq_of_getLsbD_eq fun i hi => ?_, ?_⟩
  · have := congrFun h (⟨i / 8, by omega⟩, ⟨i % 8, by omega⟩)
    simp only [blockBits, Nat.div_add_mod] at this
    revert this; cases a.getLsbD i <;> cases b.getLsbD i <;> decide
  · rw [Fintype.card_congr BitVec.equivFin.toEquiv, Fintype.card_fin, Fintype.card_fun, ZMod.card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
theorem expanded_eq (k : BitVec 128) : expanded k = keyExpansion 4 4 10 (bytesOf k) :=
  ((congrArg _ (AESForm.bytesOf_eq (n := 4 * 4) k)).trans (AESForm.keyExpansion_eq _)).symm
theorem length_schedule (k : BitVec 128) : (expanded k).length = 176 := by simp [expanded]
theorem aes_expanded (k m : BitVec 128) : aes 128 k m = ofBytes 128 (encrypt 4 10 (expanded k) (bytesOf m)) :=
  expanded_eq k ▸ aes_eq_encrypt (by decide) k m
theorem decrypt_aes (k m : BitVec 128) {x : DecIn → ZMod 2} {v} (hx : ∀ p, x (.inl p) = blockBits (aes 128 k m) p)
    (hk : ∀ p, x (.inr p) = roundBits k p) (s : decrypt.Solves x v) (o : Place) : (decrypt.out o).eval x v = blockBits m o := by
  rw [aes_expanded] at hx
  rw [blockBits_bytes]
  exact decrypt_maps (length_schedule k) (Enc.tab_length _ _) (fun p => (hx p).trans (blockBits_ofBytes _ p)) hk s o
attribute [local irreducible] aes decrypt
/-- The bits of a block. -/
def spelled : BitVec 128 ≃ Block := .ofBijective _ blockBits_bijective
theorem aes_injective (k) : Injective (aes 128 k) := fun a b h => blockBits_bijective.1 (funext fun o => by
  have s := decrypt_layered.solves (Sum.elim (blockBits (aes 128 k a)) (roundBits k))
  rw [← decrypt_aes k a (fun _ => rfl) (fun _ => rfl) s, decrypt_aes k b (fun _ => h ▸ rfl) (fun _ => rfl) s])
/-- AES-128 as a permutation of blocks. -/
def aesPerm (k : BitVec 128) : Equiv.Perm Block :=
  have : Finite (BitVec 128) := .of_equiv _ spelled.symm
  spelled.permCongr (.ofBijective _ (aes_injective k).bijective_of_finite)
theorem aesPerm_apply (k x) : aesPerm k (blockBits x) = blockBits (aes 128 k x) :=
  congrArg (fun y => blockBits (aes 128 k y)) (spelled.symm_apply_apply x)
theorem aes_accepts (δ) (k : Bool → _) (y : Bool → Block) :
    (Net.circuit _ _ aes_layered δ).Accepts (fun j => roundBits (k j.1) j.2) (uncurry y) ↔
      (aesPerm (k false)).symm (y false) + (aesPerm (k true)).symm (y true) + δ = 0 := by
  refine Net.accepts_of _ _ fun v s o => ?_
  have (c : Bool) : (decrypt.use (c, ·) (Sum.elim (fun p => input (.inl (c, p))) fun p => input (.inr (c, p))) o).eval
      (Sum.elim (uncurry y) fun j : Bool × _ => roundBits (k j.1) j.2) v = (aesPerm (k c)).symm (y c) o := by
    obtain ⟨m, hm⟩ := blockBits_bijective.2 ((aesPerm (k c)).symm (y c))
    have s' := Net.Solves.of_place (N := decrypt) (ι := (c, ·)) (v := v) (x := Sum.elim _ _)
      (y := Sum.elim (fun p => input (.inl (c, p))) fun p => input (.inr (c, p))) fun τ => s (c, τ)
    have := decrypt_aes (k c) m (fun p => by rw [← aesPerm_apply, hm, Equiv.apply_symm_apply]; rfl) (fun _ => rfl) s' o
    rw [hm, ← eval_feed] at this
    exact this
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (this false) (this true)) (eval_bit _ _ _)
theorem aes_shape (δ) : (Net.circuit _ _ aes_layered δ).Shape (List.replicate 10 [288, 96, 192, 576]).flatten := by
  refine Net.shape _ _ (by decide) fun n => ?_
  have : #{τ | aesLevel τ = n} = 2 * ∑ r : Fin 10, 16 * #{τ | 4 * r + boxLevel τ = n} := by
    show #{τ : Bool × DecTag | 4 * τ.2.1 + boxLevel τ.2.2.2 = n} = _
    have c (r : Fin 10) : ∑ _i : Fin 16, ∑ τ, (if 4 * r + boxLevel τ = n then 1 else 0) = 16 * #{τ | 4 * r + boxLevel τ = n} := by
      rw [sum_const, card_filter]; rfl
    rw [card_filter, two_mul, ← sum_congr rfl fun r _ => c r]
    simp only [Fintype.sum_prod_type (α₁ := Bool), Fintype.sum_prod_type (α₁ := Fin 10), Fintype.sum_prod_type (α₁ := Fin 16),
      Fintype.sum_bool]
  rw [this]; clear this
  rcases lt_or_ge n 41 with h | h
  · revert n; decide +kernel
  · rw [List.getD_eq_default _ _ (by simpa using h), sum_eq_zero fun r _ => by
      rw [filter_eq_empty_iff.2 fun τ _ => by have := boxLevel_le τ; omega]; rfl, mul_zero]
theorem aesRotation_ok : AesRotation := ⟨blockBits_bijective, aesPerm, aesPerm_apply, aes_layered, aes_accepts,
  fun g g' y y' => aes_accepts _ (cond · g'.k g.k) (cond · y' y), fun δ =>
    ⟨aes_shape δ, (aes_shape δ).total.trans (by decide), ((aes_shape δ).messages 18).trans (by decide +kernel)⟩⟩

end Vrf.Transparency.Nets
