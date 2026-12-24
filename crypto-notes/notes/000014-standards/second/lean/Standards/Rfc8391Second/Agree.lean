import Standards.Rfc8391
import Standards.Rfc8391Second
import Standards.Basic.Lemmas

/-! The two texts of RFC 8391 define the same functions. Each theorem has the name of the definitions that it
equates, with the first text on the left. The first text keeps an address as eight words and the second as
32 bytes, and `Address.bytes` is a bijection between them. The parameters and keys of the first text are
mapped to those of the second. -/
namespace Standards.Rfc8391Second.Agree
open Rfc8391 (word)
attribute [local implicit_reducible] len len_1 len_2 Rfc8391.len_1 Rfc8391.len_2

/-! ## 2 Notation -/

theorem Str : Rfc8391.𝔹 = Rfc8391Second.Str := rfl
theorem part : @Rfc8391.part = @Rfc8391Second.part := rfl
theorem strings : @Rfc8391.array = @Rfc8391Second.strings := rfl
theorem toByte : @Rfc8391.toByte = @Rfc8391Second.toByte := rfl

theorem toInt {l : Nat} (X : Rfc8391.𝔹 l) : (Rfc8391.toInt X).toFin = natOfBytesBE X mod (2 ^ (8 * l)) := by
  apply Fin.ext; simp only [Rfc8391.toInt, BitVec.val_toFin, BitVec.toNat_ofNat, val_mod]; omega

theorem natOfBytesBE_bytesBE {k : Nat} (x : BitVec (8 * k)) : natOfBytesBE (bytesBE x) = x.toNat := by
  rw [← natOfBitsMsb_bitsOfBytesMsb, bitsOfBytesMsb_bytesBE, ← natOfBitsLsb_bitsLsb]; simp [natOfBitsMsb, bitsMsb]

theorem getElem_bytesBE {m : Nat} (x : BitVec (8 * m)) (j k : Nat) (hj : j < m) (hk : k < 8) :
    (bytesBE x)[j][k] = x.getLsbD (8 * (m - 1 - j) + k) := by
  simp [bytesBE, bytesLE, ← BitVec.getLsbD_eq_getElem, hk]

namespace Address
variable (A : Rfc8391.Address)

theorem getElem_bytes (j : Nat) (hj : j < 32) : A.bytes[j] = (bytesBE (n := 4) A.word[j / 4])[j % 4] :=
  Vector.getElem_flatMap ..

theorem getWord (i : Fin 8) : A.word[i].toFin = Rfc8391Second.Address.getWord A.bytes i := by
  have : Rfc8391Second.part A.bytes (4 * i.val) 4 = bytesBE (n := 4) A.word[i] := by
    ext1 j hj
    simp [Rfc8391Second.part, getElem_bytes, show (4 * i.val + j) / 4 = i by omega, Nat.mod_eq_of_lt hj]
  apply Fin.ext; rw [Rfc8391Second.Address.getWord, this, natOfBytesBE_bytesBE, val_mod]
  have := A.word[i].isLt; simp only [BitVec.val_toFin]; omega

theorem bytes_injective {A B : Rfc8391.Address} (h : A.bytes = B.bytes) : A = B := by
  obtain ⟨A⟩ := A; obtain ⟨B⟩ := B; congr 1; ext1 i hi
  exact BitVec.eq_of_toFin_eq ((getWord ⟨A⟩ ⟨i, hi⟩).trans (h ▸ (getWord ⟨B⟩ ⟨i, hi⟩).symm))

theorem bytes_surjective (X : Address) : ∃ A : Rfc8391.Address, A.bytes = X := by
  refine ⟨⟨.ofFn fun i => X[4 * i.val] ++ X[4 * i.val + 1] ++ X[4 * i.val + 2] ++ X[4 * i.val + 3]⟩, ?_⟩
  ext j hj k hk
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ j = 4 * q + r := ⟨j / 4, j % 4, by omega, by omega⟩
  simp only [getElem_bytes, show (4 * q + r) / 4 = q by omega, show (4 * q + r) % 4 = r by omega]
  rw [getElem_bytesBE, Vector.getElem_ofFn, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_append]
  obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  all_goals (repeat' split) <;> first | omega | (congr 1; omega)

theorem zero : Rfc8391.Address.zero.bytes = Rfc8391Second.toByte 0 32 := by
  ext j hj k hk; simp [getElem_bytes, Rfc8391.Address.zero, Rfc8391Second.toByte, getElem_bytesBE]

theorem set (i : Fin 8) (x h) : (A.set i (word x h)).bytes = Rfc8391Second.Address.setField A.bytes i 1 x h := by
  ext1 j hj
  simp only [getElem_bytes, Rfc8391.Address.set, Rfc8391Second.Address.setField, Vector.getElem_ofFn, Vector.getElem_set, Fin.getElem_fin]
  split <;> split <;> first | omega | rfl | skip
  simp only [Rfc8391Second.toByte, show j - 4 * i.val = j % 4 by omega]

variable (x : Nat) (h : x < 2 ^ 32)

theorem setLayerAddress : (A.setLayerAddress (word x h)).bytes = Rfc8391Second.Address.setLayerAddress A.bytes x h := set A 0 x h
theorem setOTSAddress : (A.setOTSAddress (word x h)).bytes = Rfc8391Second.Address.setOTSAddress A.bytes x h := set A 4 x h
theorem setChainAddress : (A.setChainAddress (word x h)).bytes = Rfc8391Second.Address.setChainAddress A.bytes x h := set A 5 x h
theorem setHashAddress : (A.setHashAddress (word x h)).bytes = Rfc8391Second.Address.setHashAddress A.bytes x h := set A 6 x h
theorem setLTreeAddress : (A.setLTreeAddress (word x h)).bytes = Rfc8391Second.Address.setLTreeAddress A.bytes x h := set A 4 x h
theorem setTreeHeight : (A.setTreeHeight (word x h)).bytes = Rfc8391Second.Address.setTreeHeight A.bytes x h := set A 5 x h
theorem setTreeIndex : (A.setTreeIndex (word x h)).bytes = Rfc8391Second.Address.setTreeIndex A.bytes x h := set A 6 x h
theorem setKeyAndMask : (A.setKeyAndMask (word x h)).bytes = Rfc8391Second.Address.setKeyAndMask A.bytes x h := set A 7 x h
theorem getTreeHeight : A.getTreeHeight.toFin = Rfc8391Second.Address.getTreeHeight A.bytes := getWord A 5
theorem getTreeIndex : A.getTreeIndex.toFin = Rfc8391Second.Address.getTreeIndex A.bytes := getWord A 6

theorem setType : (A.setType (word x h)).bytes = Rfc8391Second.Address.setType A.bytes x h := by
  rw [Rfc8391Second.Address.setType, ← show _ = Rfc8391Second.Address.setField A.bytes 3 1 x h from set A 3 x h]
  ext j hj k hk
  simp only [getElem_bytes, Rfc8391.Address.setType, Rfc8391.Address.set, Rfc8391Second.Address.setField, Vector.getElem_ofFn,
    Vector.getElem_set, Fin.getElem_fin, Rfc8391Second.toByte]
  (repeat' split) <;> first | omega | simp [getElem_bytesBE]

theorem setTreeAddress (x : BitVec 64) :
    (A.setTreeAddress x).bytes = Rfc8391Second.Address.setTreeAddress A.bytes x.toNat x.isLt := by
  ext j hj k hk
  simp only [getElem_bytes, Rfc8391.Address.setTreeAddress, Rfc8391.Address.set, Rfc8391Second.Address.setTreeAddress,
    Rfc8391Second.Address.setField, Vector.getElem_ofFn, Vector.getElem_set, Fin.getElem_fin, Rfc8391Second.toByte,
    BitVec.ofNatLT_toNat]
  (repeat' split) <;> first | omega | with_reducible rfl | skip
  all_goals
    rw [getElem_bytesBE, getElem_bytesBE, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and]; congr 1; omega

end Address

theorem base_w.loop (X w) [Rfc8391.Winternitz w] (l hX) (basew : Vector (Fin w) l) (i out total bits h₁)
    (done : Vector (Fin w) out) (h₂) (e : ∀ j (hj : j < out), basew[j]'(by omega) = done[j]) :
    Rfc8391.base_w.for X w basew i out total bits out h₁ = base_w.loop X w l hX i out total bits done h₂ := by
  fun_induction Rfc8391Second.base_w.loop X w l hX i out total bits done h₂ generalizing basew with
  | case1 i out total done hc h₂ lg next ih =>
    rw [Rfc8391.base_w.for, dif_yes hc]; simp only [dite_true, ite_true]
    exact ih _ _ 8 ⟨by omega, by rcases lg with e | e <;> simp [e], by omega⟩ _ _ fun j hj => by simp only [Vector.getElem_set, Vector.getElem_push]; grind
  | case2 i out total bits done h₂ hc lg next hb ih =>
    rw [Rfc8391.base_w.for, dif_yes hc]; simp only [dif_no hb, if_no hb]
    exact ih _ _ bits (by omega) _ _ fun j hj => by simp only [Vector.getElem_set, Vector.getElem_push]; grind
  | case3 i out total bits done h₂ hc =>
    rw [Rfc8391.base_w.for, dif_no hc]; ext1 j hj; simpa using e j (by omega)

theorem base_w (X w) [Rfc8391.Winternitz w] (l h₁ h₂) : Rfc8391.base_w X w l h₁ = Rfc8391Second.base_w X w l h₂ :=
  base_w.loop _ _ _ _ _ _ _ _ _ _ _ _ (by omega)

/-- The two preconditions of `base_w` say the same. -/
theorem base_w.domain (X : Bytes) (w l : Nat) : (Rfc8391.Winternitz w ∧ Rfc8391.lg w * l ≤ 8 * X.length) ↔
    (w = 4 ∨ w = 16) ∧ l ≤ 8 * X.length / w.log2 := by
  have : Rfc8391.Winternitz w ↔ w = 4 ∨ w = 16 := ⟨fun h => by simpa using h.mem, fun h => ⟨by simpa using h⟩⟩
  rw [this]
  refine and_congr_right fun h => ?_
  rw [Nat.le_div_iff_mul_le (by rcases h with rfl | rfl <;> decide), Nat.mul_comm]

/-! ## 3 WOTS+ -/

/-- The parameters of the first text as those of the second. -/
scoped instance wots [P : Rfc8391.WOTS] : WOTS where
  n := P.n
  w := P.w
  n_pos := P.range.1
  w_mem := by simpa using P.winternitz.mem
  F := P.F
  PRF := P.PRF
  len_le := P.range.2.1
  len_2_bits := P.range.2.2

theorem wots_surjective (Q : WOTS) : ∃ P, @wots P = Q :=
  ⟨@Rfc8391.WOTS.mk n w ⟨by simpa using w_mem⟩ F PRF ⟨n_pos, len_le, len_2_bits⟩, rfl⟩

section
variable [P : Rfc8391.WOTS] (A : Rfc8391.Address)

theorem len_1 : Rfc8391.len_1 P.n P.w = Rfc8391Second.len_1 := rfl
theorem len_2 : Rfc8391.len_2 P.n P.w = Rfc8391Second.len_2 := rfl
theorem len : Rfc8391.len = Rfc8391Second.len := rfl
theorem Chains : Rfc8391.WOTS.Array = Rfc8391Second.Chains := rfl

theorem chain (X i s SEED) : Rfc8391.chain X i s SEED A = Rfc8391Second.chain X i s SEED A.bytes := by
  induction s with
  | zero => rw [Rfc8391Second.chain]; rfl
  | succ s ih =>
    rw [Rfc8391Second.chain, Rfc8391.chain, dif_no s.succ_ne_zero, ih]
    simp only [← Address.setHashAddress, ← Address.setKeyAndMask]; rfl

theorem WOTS_genSK (random : Nat → RBG P.n) : Rfc8391.WOTS_genSK (random ·) = Rfc8391Second.WOTS_genSK random := rfl

theorem WOTS_genPK (sk SEED) : Rfc8391.WOTS_genPK sk SEED A = Rfc8391Second.WOTS_genPK sk SEED A.bytes := by
  simp only [Rfc8391.WOTS_genPK, Rfc8391Second.WOTS_genPK, chain, Address.setChainAddress]; rfl

theorem checksum : Rfc8391.checksum = Rfc8391Second.checksum := rfl

theorem digits (M) : Rfc8391.baseWithChecksum M = Rfc8391Second.digits M := by
  have := fun X l h => base_w X P.w l h ((base_w.domain X _ l).1 ⟨inferInstance, h⟩)
  simp only [Rfc8391.baseWithChecksum, this]; rfl

theorem WOTS_sign (sk M SEED) : Rfc8391.WOTS_sign sk M SEED A = Rfc8391Second.WOTS_sign sk M SEED A.bytes := by
  simp only [Rfc8391.WOTS_sign, Rfc8391Second.WOTS_sign, chain, Address.setChainAddress, digits]; rfl

theorem WOTS_pkFromSig (M sig SEED) :
    Rfc8391.WOTS_pkFromSig M sig A SEED = Rfc8391Second.WOTS_pkFromSig M sig A.bytes SEED := by
  simp only [Rfc8391.WOTS_pkFromSig, Rfc8391Second.WOTS_pkFromSig, chain, Address.setChainAddress, digits]; rfl

theorem WOTS_verify (M sig pk SEED) :
    Rfc8391.WOTS.verify M sig pk A SEED = Rfc8391Second.WOTS_verify M sig pk A.bytes SEED := by
  rw [Rfc8391.WOTS.verify, WOTS_pkFromSig]; rfl

theorem WOTS_expandSK : Rfc8391.WOTS.sk = Rfc8391Second.WOTS_expandSK := rfl

end

/-! ## 4.1 XMSS -/

scoped instance functions [P : Rfc8391.Functions] : Functions where
  toWOTS := wots
  H := P.H
  Fits M := P.fits M.length
  H_msg KEY M h := P.H_msg KEY M h
  four_le := Nat.le_trans (by decide) P.size

scoped instance height {h : Nat} [H : Rfc8391.Height h] : Height h := ⟨H.le⟩

theorem Height (h : Nat) : Rfc8391.Height h ↔ Rfc8391Second.Height h := ⟨fun H => ⟨H.le⟩, fun H => ⟨H.le⟩⟩

section
variable [P : Rfc8391.Functions] {h : Nat} [Rfc8391.Height h] (A : Rfc8391.Address)

/-- A private key of the first text as one of the second. -/
abbrev key (SK : Rfc8391.PrivateKey h) : PrivateKey h := ⟨SK.idx, SK.wots_sk, SK.SK_PRF, SK.root, SK.SEED⟩

omit [Rfc8391.Height h] in
theorem key_surjective (SK : PrivateKey h) : ∃ SK', key SK' = SK := ⟨⟨SK.1, SK.2, SK.3, SK.4, SK.5⟩, rfl⟩

theorem RAND_HASH (L R SEED) : Rfc8391.RAND_HASH L R SEED A = Rfc8391Second.RAND_HASH L R SEED A.bytes := by
  simp only [Rfc8391Second.RAND_HASH, ← Address.setKeyAndMask]; rfl

omit P in
theorem index_index (x) : (A.setTreeIndex x).getTreeIndex = x := Vector.getElem_set_self ..
omit P in
theorem index_height (x) : (A.setTreeHeight x).getTreeIndex = A.getTreeIndex :=
  Vector.getElem_set_ne (by decide) _ (by decide)

omit P in
/-- Both texts reduce the height modulo 2^32. -/
theorem raise (hx) : (A.setTreeHeight (A.getTreeHeight + 1)).bytes =
    Rfc8391Second.Address.setTreeHeight A.bytes ((Rfc8391Second.Address.getTreeHeight A.bytes + 1) mod (2 ^ 32)) hx := by
  rw [← Address.setTreeHeight]; congr 2; apply BitVec.eq_of_toNat_eq
  simp [← Address.getTreeHeight, BitVec.toNat_add]; omega

omit P in
/-- At index 0 the first text wraps and the second cuts off. No algorithm reaches that case. -/
theorem parent (hx) (h0 : A.getTreeIndex.toNat ≠ 0) : (A.setTreeIndex ((A.getTreeIndex - 1) / 2)).bytes =
    Rfc8391Second.Address.setTreeIndex A.bytes (((Rfc8391Second.Address.getTreeIndex A.bytes).val - 1) / 2) hx := by
  rw [← Address.setTreeIndex]; congr 2; apply BitVec.eq_of_toNat_eq
  have := A.getTreeIndex.isLt
  simp [← Address.getTreeIndex, BitVec.toNat_sub]; omega

omit P in
/-- Two loops over one list keep a relation between their states, which may depend on the number of the pass. -/
theorem foldl_rel {α β ι : Type} {f : α → ι → α} {g : β → ι → β} {l : List ι} {a a' b b'}
    (e₁ : l.foldl f a = a') (e₂ : l.foldl g b = b') (r : Nat → α → β → Prop) (k : Nat) (h : r k a b)
    (step : ∀ i (hi : i < l.length) a b, r (k + i) a b → r (k + i + 1) (f a l[i]) (g b l[i])) :
    r (k + l.length) a' b' := by
  subst e₁ e₂
  induction l generalizing k a b with
  | nil => exact h
  | cons x l ih =>
    have := ih (k + 1) (step 0 (by simp) _ _ h) fun i hi a b => by
      have := step (i + 1) (by simpa) a b
      rwa [← Nat.add_assoc, Nat.add_right_comm k i 1] at this
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

theorem ltree.loop (pk l SEED h₁ h₂) :
    (Rfc8391.ltree.while pk l SEED A h₁)[0]'Rfc8391.len_range.1 = Rfc8391Second.ltree.loop pk SEED A.bytes l h₂ := by
  induction l using Nat.strongRecOn generalizing pk A with | _ l ih =>
  rw [Rfc8391.ltree.while, Rfc8391Second.ltree.loop.eq_def]
  split
  · simp only [List.forIn_pure_yield_eq_foldl, pure_bind]
    refine (ih _ (by unfold ceilDiv; omega) _ _ _ (by unfold ceilDiv; omega)).trans ?_
    generalize e₁ : List.foldl _ (pk, A) _ = r₁
    generalize e₂ : List.foldl _ (pk, A.bytes) _ = r₂
    obtain rfl : r₂ = (r₁.1, r₁.2.bytes) := by
      refine foldl_rel e₁ e₂ (fun _ a b => b = (a.1, a.2.bytes)) 0 rfl fun i _ a b e => ?_
      subst e; simp only [RAND_HASH, Address.setTreeIndex]
    split <;> simp only [Id.run_pure, ← raise]
  · rfl

theorem ltree (pk SEED) : Rfc8391.ltree pk SEED A = Rfc8391Second.ltree pk SEED A.bytes := by
  rw [Rfc8391Second.ltree, ← Address.setTreeHeight]; exact ltree.loop ..

/-- A stack of the first text as one of the second. -/
abbrev stack (S : List Rfc8391.StackNode) : Stack := S.map fun x => (x.value, x.height)

omit P in
/-- The heights on the stack after `j` nodes of height `t`: the places of the ones in `j`, from `t`. -/
def heights (j t : Nat) : List Nat :=
  if j = 0 then [] else if j % 2 = 1 then t :: heights (j / 2) (t + 1) else heights (j / 2) (t + 1)

omit P in
theorem le_of_mem_heights {j t x : Nat} (h : x ∈ heights j t) : t ≤ x := by
  fun_induction heights j t <;> grind

omit P in
theorem setType_index (x y) : (A.setTreeIndex x).setType y = A.setType y := by
  simp only [Rfc8391.Address.setType, Rfc8391.Address.setTreeIndex, Rfc8391.Address.set]
  congr 1; ext1 i hi; simp only [Vector.getElem_set]; (repeat' split) <;> first | omega | rfl

omit P in
theorem setType_height (x y) : (A.setTreeHeight x).setType y = A.setType y := by
  simp only [Rfc8391.Address.setType, Rfc8391.Address.setTreeHeight, Rfc8391.Address.set]
  congr 1; ext1 i hi; simp only [Vector.getElem_set]; (repeat' split) <;> first | omega | rfl

/-- The index is at least `j`, which is odd if a node is popped. The second text returns the address, and the first
keeps the one from before the loop. They differ only in words that `setType` overwrites. -/
theorem treeHash.combine (SEED S node j) (hS : S.map (·.height) = heights j node.height)
    (hj : j ≤ A.getTreeIndex.toNat) :
    (Rfc8391.treeHash.while SEED S node A).map (·.height) = heights (j + 1) node.height ∧
    ∃ A' : Rfc8391.Address, A'.setType 0 = A.setType 0 ∧
      treeHash.combine SEED A.bytes node.value node.height (stack S) =
        (A'.bytes, stack (Rfc8391.treeHash.while SEED S node A)) := by
  fun_induction Rfc8391.treeHash.while SEED S node A generalizing j with
  | case1 top S node A e A₁ node' A₂ ih =>
    have odd : j % 2 = 1 ∧ S.map (·.height) = heights (j / 2) (node.height + 1) := by
      rw [heights] at hS
      split at hS; · simp at hS
      split at hS; · simp_all
      have := le_of_mem_heights (x := top.height) (by rw [← hS]; exact List.mem_cons_self); omega
    have idx : A₂.getTreeIndex.toNat = (A.getTreeIndex.toNat - 1) / 2 := by
      have := A.getTreeIndex.isLt
      simp [A₂, A₁, index_index, index_height, BitVec.toNat_sub]; omega
    obtain ⟨h₁, A', h₂, h₃⟩ := ih (j / 2) odd.2 (by omega)
    refine ⟨?_, A', ?_, ?_⟩
    · rw [h₁, heights.eq_1 (j + 1), if_no (by omega), if_no (by omega), show (j + 1) / 2 = j / 2 + 1 by omega]
    · rw [h₂, setType_height, setType_index]
    · rw [← h₃]; simp only [stack, List.map_cons, Rfc8391Second.treeHash.combine, e, ite_true]
      simp only [← parent A _ (by omega), ← raise, ← RAND_HASH]; rfl
  | case2 top S node A e =>
    refine ⟨?_, A, rfl, by simp [Rfc8391Second.treeHash.combine, e]⟩
    rw [heights] at hS
    split at hS; · simp at hS
    split at hS; · simp_all
    rw [heights, if_no (by omega), if_yes (by omega), show (j + 1) / 2 = j / 2 by omega, ← hS]; rfl
  | case3 A node =>
    refine ⟨?_, A, rfl, rfl⟩
    rw [heights] at hS
    rw [heights, if_no (by omega)]
    split at hS
    · subst j; simp [heights]
    split at hS; · simp at hS
    rw [if_yes (by omega), show (j + 1) / 2 = j / 2 by omega, ← hS]; rfl

theorem treeHash (SK : Rfc8391.PrivateKey h) (s t hs) :
    Rfc8391.treeHash SK s t A hs = Rfc8391Second.treeHash (key SK) s t A.bytes hs := by
  simp only [Rfc8391.treeHash, Rfc8391Second.treeHash]
  split; · rfl
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  generalize e₁ : List.foldl _ (A, _) _ = r₁
  generalize e₂ : List.foldl _ (A.bytes, _) _ = r₂
  suffices r₂.2 = stack r₁.2 by rw [this]; cases r₁.2 <;> rfl
  refine (foldl_rel e₁ e₂ (fun i a b => a.2.map (·.height) = heights i 0 ∧
    ∃ A' : Rfc8391.Address, A'.setType 0 = a.1.setType 0 ∧ b = (A'.bytes, stack a.2)) 0
    ⟨by simp [heights], A, rfl, rfl⟩ ?_).2.elim fun _ e => congrArg (·.2) e.2
  rintro i hi ⟨A₁, S⟩ _ ⟨hS, A', e, rfl⟩
  simp only [← Address.setType, ← Address.setOTSAddress, ← Address.setLTreeAddress, ← Address.setTreeHeight,
    ← Address.setTreeIndex, ← WOTS_genPK, ← ltree]
  rw [show A'.setType (word 0) = A₁.setType 0 from e]
  refine treeHash.combine _ _ S ⟨_, 0⟩ _ hS ?_
  simp [index_index]

theorem PublicKey : Rfc8391.PublicKey = Rfc8391Second.PublicKey := rfl
theorem getOID (PK : Rfc8391.PublicKey) (h) : Rfc8391.getOID PK h = Rfc8391.toInt (PublicKey.getOID PK) := by
  rw [Rfc8391.getOID]; congr 1; ext1; simp [PublicKey.getOID, Rfc8391Second.part]
theorem getRoot : Rfc8391.getRoot = PublicKey.getRoot := rfl
theorem getSEED : Rfc8391.getSEED = PublicKey.getSEED := rfl
omit [Rfc8391.Height h] in
theorem Reduced : Rfc8391.ReducedSignature h = Rfc8391Second.Reduced h := rfl
omit [Rfc8391.Height h] in
theorem getSig_ots : Rfc8391.getSig_ots (h := h) = Reduced.getSig_ots := rfl
omit [Rfc8391.Height h] in
theorem getAuth : Rfc8391.getAuth (h := h) = Reduced.getAuth := rfl

theorem buildAuth (SK : Rfc8391.PrivateKey h) (i) :
    Rfc8391.buildAuth SK i A = Rfc8391Second.buildAuth (key SK) i A.bytes := by
  simp only [Rfc8391.buildAuth, Rfc8391Second.buildAuth, treeHash]

theorem treeSig (M) (SK : Rfc8391.PrivateKey h) (i) :
    Rfc8391.treeSig M SK i A = Rfc8391Second.treeSig M (key SK) i A.bytes := by
  simp only [Rfc8391.treeSig, Rfc8391Second.treeSig, ← buildAuth, ← Address.setType, ← Address.setOTSAddress,
    ← WOTS_sign]; rfl

omit P in
theorem half (hx) : (A.setTreeIndex (A.getTreeIndex / 2)).bytes =
    Rfc8391Second.Address.setTreeIndex A.bytes ((Rfc8391Second.Address.getTreeIndex A.bytes).val / 2) hx := by
  rw [← Address.setTreeIndex]; congr 2; apply BitVec.eq_of_toNat_eq; simp [← Address.getTreeIndex]

theorem XMSS_rootFromSig (i hi sig) (auth : Vector _ h) (M SEED) :
    Rfc8391.XMSS_rootFromSig (word i hi) sig auth M SEED A =
      Rfc8391Second.XMSS_rootFromSig i sig auth M SEED A.bytes hi := by
  simp only [Rfc8391.XMSS_rootFromSig, Rfc8391Second.XMSS_rootFromSig, ite_pure_yield, ← Address.setType,
    ← Address.setOTSAddress, ← Address.setLTreeAddress, ← Address.setTreeIndex, ← WOTS_pkFromSig, ← ltree,
    List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  generalize e₁ : List.foldl _ (_, _) _ = r₁
  generalize e₂ : List.foldl (β := Fin h) _ (Rfc8391.Address.bytes _, _) _ = r₂
  refine (foldl_rel e₁ e₂ (fun k a b => a.1.getTreeIndex.toNat = i / 2 ^ k ∧ b = (a.1.bytes, a.2)) 0
    ⟨by simp [index_index], rfl⟩ ?_).2 ▸ rfl
  rintro k hk ⟨A, node⟩ _ ⟨e, rfl⟩
  have := A.getTreeIndex.isLt
  simp only [List.getElem_finRange, Fin.cast_mk, Nat.zero_add, BitVec.toNat_ofNatLT, ← Address.setTreeHeight,
    Nat.pow_succ, ← Nat.div_div_eq_div_mul] at *
  split
  · refine ⟨by simp [index_index, index_height, e], ?_⟩
    simp only [RAND_HASH, ← half]
  · refine ⟨by simp [index_index, index_height, BitVec.toNat_sub]; omega, ?_⟩
    simp only [RAND_HASH]; rw [parent _ _ (by rw [index_height]; omega)]

theorem S_ots : Rfc8391.S_ots (h := h) = Rfc8391Second.S_ots := rfl
theorem XMSS_expandSK : Rfc8391.XMSS.wots_sk (h := h) = Rfc8391Second.XMSS_expandSK := rfl

end

section
variable [P : Rfc8391.XMSS]

theorem Signature : Rfc8391.XMSS.Signature = Rfc8391Second.Signature P.h := rfl

theorem XMSS_keyGen (random : Nat → Nat → RBG Rfc8391.n) (SK_PRF SEED) :
    (Rfc8391.XMSS_keyGen (random · ·) SK_PRF SEED).map (·.map key id) =
      Rfc8391Second.XMSS_keyGen P.h (bytesBE P.OID) random SK_PRF SEED := by
  simp only [Rfc8391.XMSS_keyGen, Rfc8391.XMSS_keyGen.delayed, Rfc8391Second.XMSS_keyGen, WOTS_genSK, treeHash,
    Address.zero, Option.bind_eq_bind, Option.map_bind]
  cases SK_PRF <;> cases SEED <;> rfl

theorem XMSS_sign (M SK hM hi) :
    (Rfc8391.XMSS_sign M SK hM hi).map key id = Rfc8391Second.XMSS_sign M (key SK) ⟨hM, hi⟩ := by
  simp only [Rfc8391.XMSS_sign, Rfc8391Second.XMSS_sign, treeSig, Address.zero]; rfl

theorem XMSS_verify (Sig M PK hM) : Rfc8391.XMSS_verify Sig M PK hM = Rfc8391Second.XMSS_verify Sig M PK hM := by
  have e : Signature.getIdx Sig = (Rfc8391.toInt (Rfc8391.part Sig 0 4)).toFin := (toInt _).symm
  simp only [Rfc8391.XMSS_verify, Rfc8391Second.XMSS_verify, e, ← Address.zero, ← XMSS_rootFromSig]; rfl

end

/-! ## 4.2 XMSS^MT -/

section
variable [P : Rfc8391.XMSSMT]
open Rfc8391.XMSSMT (h d d_range)

scoped instance layers : Layers h d := by
  have ⟨h₀, h₁, h₂, h₃⟩ := P.layers; have : 8 ≤ n := P.size; have := Nat.zero_le (h / d)
  exact ⟨h₀, h₂, h₃, by unfold ceilDiv; omega, by unfold ceilDiv; omega⟩

/-- The keys agree on the trees that exist. -/
structure Same (SK₁ : Rfc8391.XMSSMT.PrivateKey) (SK₂ : PrivateKeyMT h d) : Prop where
  idx : SK₁.idx = SK₂.idx_MT
  keys : ∀ (y : Fin d) (x : BitVec 64), x.toNat < trees h d y → SK₁.xmss_sk x y = SK₂.getXMSS_SK x.toNat y
  SK_PRF : SK₁.SK_PRF = SK₂.SK_PRF
  root : SK₁.root = SK₂.root
  SEED : SK₁.SEED = SK₂.SEED

theorem Same.left_total (SK₁) : ∃ SK₂, Same SK₁ SK₂ :=
  ⟨⟨SK₁.idx, fun x y => SK₁.xmss_sk (.ofNat _ x) ⟨y % d, Nat.mod_lt _ d_range.1⟩, SK₁.SK_PRF, SK₁.root, SK₁.SEED⟩,
    rfl, fun y x _ => by simp [Nat.mod_eq_of_lt y.isLt], rfl, rfl, rfl⟩

theorem Same.right_total (SK₂) : ∃ SK₁, Same SK₁ SK₂ :=
  ⟨⟨SK₂.idx_MT, fun x y => SK₂.getXMSS_SK x.toNat y, SK₂.SK_PRF, SK₂.root, SK₂.SEED⟩, rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

omit P in
/-- Two loops that can fail keep a relation between their states. -/
theorem foldlM_rel {α β ι : Type} {f : α → ι → Option α} {g : β → ι → Option β} {l : List ι} {r : α → β → Prop} {a b}
    (h : r a b) (step : ∀ i a b, r a b → Option.Rel r (f a i) (g b i)) : Option.Rel r (l.foldlM f a) (l.foldlM g b) := by
  induction l generalizing a b with
  | nil => exact .some h
  | cons i l ih =>
    have := step i a b h
    simp only [List.foldlM_cons]
    generalize f a i = x, g b i = y at this
    cases this with
    | some h => exact ih h
    | none => exact .none

theorem setXMSS_SK {SK₁ SK₂} (same : Same SK₁ SK₂) (wots_sk x y) {t} (e : x.toNat = t) :
    Same (SK₁.setXMSS_SK wots_sk x y) (SK₂.setXMSS_SK wots_sk t y) :=
  e ▸ ⟨same.idx, fun y' x' hx => by
    simp only [Rfc8391.XMSSMT.PrivateKey.setXMSS_SK, PrivateKeyMT.setXMSS_SK, BitVec.toNat_inj, Fin.val_inj,
      same.keys y' x' hx], same.SK_PRF, same.root, same.SEED⟩

theorem XMSSMT_keyGen.root {SK₁ SK₂} (same : Same SK₁ SK₂) (e₁ : SK₁.idx = 0) (e₂ : SK₁.root = Rfc8391.toByte 0 n)
    (A : Rfc8391.Address) : (Rfc8391.XMSSMT_keyGen.root SK₁ A).1.root = (Rfc8391Second.treeHash (h := h / d)
      ⟨0, SK₂.getXMSS_SK 0 (d - 1), SK₁.SK_PRF, Rfc8391Second.toByte 0 n, SK₁.SEED⟩ 0 (h / d) A.bytes).get
        (treeHash_isSome (by simp)) := by
  have top : _ = SK₂.getXMSS_SK 0 (d - 1) := same.keys ⟨d - 1, by have := d_range; omega⟩ 0 (by simp [trees])
  simp only [Rfc8391.XMSSMT_keyGen.root, treeHash, key, e₁, e₂, top, toByte]

theorem XMSSMT_keyGen (SK_PRF SEED) (random : Nat → Nat → Nat → Nat → RBG Rfc8391.n) :
    Option.Rel (fun a b => Same a.1 b.1 ∧ a.2 = b.2) (Rfc8391.XMSSMT_keyGen SK_PRF SEED (random · ·.toNat · ·))
      (Rfc8391Second.XMSSMT_keyGen h d (bytesBE P.OID) SK_PRF SEED random) := by
  have tree (A : Rfc8391.Address) {x t} (e : x.toNat = t) (ht) :
      Rfc8391Second.Address.setTreeAddress A.bytes t ht = (A.setTreeAddress x).bytes := by
    subst e; exact (Address.setTreeAddress ..).symm
  rcases SK_PRF with _ | SK_PRF; · exact .none
  rcases SEED with _ | SEED; · exact .none
  simp only [Rfc8391.XMSSMT_keyGen, Rfc8391Second.XMSSMT_keyGen, Option.bind_eq_bind, Option.bind_some, bind_pure_comp,
    List.forIn_yield_eq_foldlM, Prod.eta, id_map']
  generalize e₁ : List.foldlM (m := Option) _ _ _ = r₁
  generalize e₂ : List.foldlM (m := Option) _ _ _ = r₂
  have : Option.Rel (fun a b => Same a.1 b.1 ∧ a.1.SK_PRF = SK_PRF ∧ a.1.SEED = SEED ∧ a.1.idx = 0 ∧
      a.1.root = Rfc8391.toByte 0 n ∧ b.2 = a.2.bytes) r₁ r₂ := by
    subst e₁ e₂
    refine foldlM_rel ⟨⟨rfl, fun _ _ _ => ?_, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, Address.zero.symm⟩ ?_
    · ext; simp [Rfc8391Second.toByte, getElem_bytesBE]
    rintro y ⟨SK₁, A⟩ ⟨SK₂, _⟩ ⟨same, e₁, e₂, e₃, e₄, rfl⟩
    refine foldlM_rel ⟨same, e₁, e₂, e₃, e₄, (Address.setLayerAddress ..).symm⟩ ?_
    rintro x ⟨SK₁, A⟩ ⟨SK₂, _⟩ ⟨same, e₁, e₂, e₃, e₄, rfl⟩
    have e (hx) : (BitVec.ofNatLT x.val hx : BitVec 64).toNat = x := BitVec.toNat_ofNatLT ..
    simp only [e, WOTS_genSK]
    cases Vector.ofFnM (m := Option) _
    · exact .none
    · exact .some ⟨setXMSS_SK same _ _ _ (e _), e₁, e₂, e₃, e₄, tree A (e _) _⟩
  cases this with
  | none => exact .none
  | @some a b h =>
    obtain ⟨same, rfl, rfl, e₁, e₂, e⟩ := h
    have root := XMSSMT_keyGen.root same e₁ e₂ a.2
    refine .some ⟨⟨same.idx, same.keys, same.SK_PRF, ?_, same.SEED⟩, ?_⟩ <;> simp only [e, ← root]
    rw [Rfc8391.XMSSMT_keyGen.root]

theorem length_Signature : ceilDiv h 8 + n + d * ((Rfc8391Second.len + h / d) * n) =
    ceilDiv h 8 + Rfc8391.n + (h + d * Rfc8391.len) * Rfc8391.n := congrArg _ Rfc8391.XMSSMT.length_reduced

theorem leafBits (x : BitVec 64) : Rfc8391.leastSignificant (h / d) x = Rfc8391Second.leafBits h d x.toNat := rfl

theorem treeBits (x : BitVec 64) (j : Nat) (hj : j < d) (hx) :
    (Rfc8391.mostSignificant (h - (j + 1) * (h / d)) (h - j * (h / d)) x).toFin = treeBits h d x.toNat hx := by
  have := d_range; have := Nat.mul_le_mul_right (h / d) hj; have := Nat.zero_le (h / d)
  rw [Rfc8391.mostSignificant, show h - j * (h / d) - (h - (j + 1) * (h / d)) = h / d by
    rw [Nat.succ_mul] at *; omega]
  rfl

theorem treeBits_lt {x j hx} (hj : j < d) (hlt : x < 2 ^ ((d - j) * (h / d))) :
    (Rfc8391Second.treeBits h d x hx).val < trees h d j := by
  rw [show d - j = d - 1 - j + 1 by omega, Nat.succ_mul, Nat.pow_add] at hlt
  simp only [Rfc8391Second.treeBits, trees, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 hlt

theorem XMSSMT_sign (M) {SK₁ SK₂} (same : Same SK₁ SK₂) (hM hi) :
    let (SK₁', Sig₁) := Rfc8391.XMSSMT_sign M SK₁ hM hi
    let (SK₂', Sig₂) := Rfc8391Second.XMSSMT_sign M SK₂ ⟨hM, same.idx ▸ hi⟩
    Same SK₁' SK₂' ∧ Sig₁ = Sig₂.cast length_Signature := by
  have := d_range
  obtain ⟨idx, keys₁, SK_PRF, root, SEED⟩ := SK₁
  obtain ⟨_, keys₂, _, _, _⟩ := SK₂
  obtain ⟨⟨⟩, keys, ⟨⟩, ⟨⟩, ⟨⟩⟩ := same
  dsimp only at keys hi
  simp only [Rfc8391.XMSSMT_sign, Rfc8391Second.XMSSMT_sign, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  refine ⟨⟨rfl, keys, rfl, rfl, rfl⟩, ?_⟩
  generalize e₁ : List.foldl _ (Rfc8391.Address.setTreeAddress _ _, _) _ = r₁
  generalize e₂ : List.foldl _ (Rfc8391Second.Address.setTreeAddress _ _ _, _) _ = r₂
  have := foldl_rel e₁ e₂ (fun j a b => a.2.1.toNat < trees h d j ∧
    b = (a.1.bytes, a.2.1.toFin, a.2.2.1, key a.2.2.2.1, a.2.2.2.2)) 0 ?_ ?_
  · rw [this.2]; apply Vector.toList_inj.1; simp [Vector.toList_cast]; rfl
  · have e := treeBits (.ofNatLT idx (lt_pow hi P.layers.2.1)) 0 (by omega)
      (lt_pow hi (Nat.le_add_right_of_le P.layers.2.1))
    have lt := treeBits_lt (x := idx) (hx := lt_pow hi (Nat.le_add_right_of_le P.layers.2.1)) (j := 0) (by omega) (by simpa [this.2.2] using hi)
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.sub_zero, BitVec.toNat_ofNatLT] at e
    rw [← e, BitVec.val_toFin] at lt
    simp only [← e, BitVec.val_toFin, ← Address.zero, ← Address.setLayerAddress, ← Address.setTreeAddress, treeSig,
      keys ⟨0, _⟩ _ lt, leafBits, BitVec.toNat_ofNatLT]
    exact ⟨lt, rfl⟩
  clear e₁ e₂
  rintro j hj ⟨A, x, leaf, SK, Sig⟩ _ ⟨hx, rfl⟩
  simp only [between, List.length_map, List.length_finRange, Nat.zero_add] at hj hx
  have lt := treeBits_lt (x := x.toNat) (hx := lt_pow x.isLt (Nat.le_add_right ..)) (j := 1 + j) (by omega)
    (by simpa [trees, Nat.one_shiftLeft, Nat.sub_sub] using hx)
  simp only [← treeBits x (1 + j) (by omega) (lt_pow x.isLt (Nat.le_add_right ..)), BitVec.val_toFin] at lt
  simp only [between, List.getElem_map, List.getElem_finRange, Fin.cast_mk, BitVec.val_toFin,
    ← treeBits x (1 + j) (by omega) (lt_pow x.isLt (Nat.le_add_right ..)), ← Address.setLayerAddress, ← Address.setTreeAddress, treeSig, treeHash,
    keys ⟨1 + j, _⟩ _ lt]
  exact ⟨by rw [Nat.zero_add, Nat.add_comm j]; exact lt, rfl⟩

theorem getIdx (Sig) : (Rfc8391.getIdx Sig).toNat = SignatureMT.getIdx (Sig.cast length_Signature.symm) := by
  rw [Rfc8391.getIdx, BitVec.toNat_setWidth', ← BitVec.val_toFin, toInt]; rfl

theorem getR (Sig) : Rfc8391.getR Sig = SignatureMT.getR (Sig.cast length_Signature.symm) := rfl

theorem getXMSSSignature (Sig i hi) :
    Rfc8391.getXMSSSignature Sig i hi = SignatureMT.getXMSSSignature (Sig.cast length_Signature.symm) i hi := by
  simp only [Rfc8391.getXMSSSignature, SignatureMT.getXMSSSignature]
  congr 2; ext1; simp [Rfc8391.part, Rfc8391Second.part]; rfl

theorem XMSSMT_verify (Sig M PK hM) :
    Rfc8391.XMSSMT_verify Sig M PK hM = Rfc8391Second.XMSSMT_verify (Sig.cast length_Signature.symm) M PK hM := by
  have := d_range
  simp only [Rfc8391.XMSSMT_verify, Rfc8391Second.XMSSMT_verify, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, ← getIdx, ← getR, ← getXMSSSignature]
  generalize e₁ : List.foldl _ (Rfc8391.Address.setTreeAddress _ _, _) _ = r₁
  generalize e₂ : List.foldl _ (Rfc8391Second.Address.setTreeAddress _ _ _, _) _ = r₂
  have := foldl_rel e₁ e₂ (fun _ a b => b = (a.1.bytes, a.2.1, a.2.2.1.toFin, a.2.2.2.2)) 0 ?_ ?_
  · rw [this]; rfl
  · have e := treeBits (Rfc8391.getIdx Sig) 0 (by omega) (lt_pow (BitVec.isLt _) (Nat.le_add_right ..))
    simp only [Nat.zero_add, Nat.one_mul, Nat.zero_mul, Nat.sub_zero] at e
    simp only [← e, BitVec.val_toFin, ← Address.zero, ← Address.setLayerAddress, ← Address.setTreeAddress,
      XMSS_rootFromSig]
    rfl
  clear e₁ e₂
  rintro j hj ⟨A, leaf, x, Sig', node⟩ _ rfl
  simp only [between, List.length_map, List.length_finRange] at hj
  simp only [between, List.getElem_map, List.getElem_finRange, Fin.cast_mk, BitVec.val_toFin,
    ← treeBits x (1 + j) (by omega) (lt_pow x.isLt (Nat.le_add_right ..)), ← Address.setLayerAddress, ← Address.setTreeAddress, XMSS_rootFromSig]
  rfl

theorem S_XMSS (S x y hxy) : Rfc8391.XMSSMT.S S x y = Rfc8391Second.S_XMSS S x.toNat y hxy := rfl

theorem XMSSMT_expandSK (S x y hxy) :
    Rfc8391.XMSSMT.xmss_sk S x y = Rfc8391Second.XMSSMT_expandSK (h := h) (d := d) S x.toNat y hxy := rfl

end

/-! ## 5 Parameter sets, 8 IANA considerations -/

theorem SHA256 (M h) : Rfc8391.SHA256 M h = Family.SHA2_256.hash M h := rfl
theorem SHA512 (M h) : Rfc8391.SHA512 M h = Family.SHA2_512.hash M h := rfl
theorem SHAKE128 (M) : Rfc8391.SHAKE128 M 256 rfl = Family.SHAKE128.hash M trivial :=
  congrArg (bytesOfBitsLsb (n := 32)) Vector.cast_rfl
theorem SHAKE256 (M) : Rfc8391.SHAKE256 M 512 rfl = Family.SHAKE256.hash M trivial :=
  congrArg (bytesOfBitsLsb (n := 64)) Vector.cast_rfl

theorem functions_ext {W F F' PRF PRF' a a' b b' H H' Fits H_msg H_msg' c c'} (e₁ : ∀ K M, F K M = F' K M)
    (e₂ : ∀ K M, PRF K M = PRF' K M) (e₃ : ∀ K M, H K M = H' K M) (e₄ : ∀ K M h, H_msg K M h = H_msg' K M h) :
    @Functions.mk (@WOTS.mk W F PRF a b) H Fits H_msg c = @Functions.mk (@WOTS.mk W F' PRF' a' b') H' Fits H_msg' c' := by
  obtain rfl : F = F' := by funext K M; exact e₁ K M
  obtain rfl : PRF = PRF' := by funext K M; exact e₂ K M
  obtain rfl : H = H' := by funext K M; exact e₃ K M
  obtain rfl : H_msg = H_msg' := by funext K M h; exact e₄ K M h
  rfl

theorem SHA2_256 : @functions Rfc8391.SHA2_256 = Family.SHA2_256.functions := rfl
theorem SHA2_512 : @functions Rfc8391.SHA2_512 = Family.SHA2_512.functions := rfl
theorem SHAKE_256 : @functions Rfc8391.SHAKE_256 = Family.SHAKE128.functions :=
  functions_ext (fun _ _ => SHAKE128 _) (fun _ _ => SHAKE128 _) (fun _ _ => SHAKE128 _) fun _ _ _ => SHAKE128 _
theorem SHAKE_512 : @functions Rfc8391.SHAKE_512 = Family.SHAKE256.functions :=
  functions_ext (fun _ _ => SHAKE256 _) (fun _ _ => SHAKE256 _) (fun _ _ => SHAKE256 _) fun _ _ _ => SHAKE256 _

theorem WOTSP.registry : Rfc8391.WOTS.registry.map (fun (i, P) => (i.toNat, @wots P)) =
    WOTSP.registry.map fun (i, f) => (i, f.functions.toWOTS) := by
  show _ = [(_, Family.SHA2_256.functions.toWOTS), (_, Family.SHA2_512.functions.toWOTS),
    (_, Family.SHAKE128.functions.toWOTS), (_, Family.SHAKE256.functions.toWOTS)]
  rw [← SHA2_256, ← SHA2_512, ← SHAKE_256, ← SHAKE_512]; rfl

theorem XMSS.registry : Rfc8391.XMSS.registry.map (fun P => (P.OID.toNat, @functions P.toFunctions, P.h)) =
    XMSS.registry.map fun (i, f, h) => (i, f.functions, h) := by
  simp only [Rfc8391Second.XMSS.registry, List.map, ← SHA2_256, ← SHA2_512, ← SHAKE_256, ← SHAKE_512]; rfl

theorem XMSSMT.registry : Rfc8391.XMSSMT.registry.map (fun P => (P.OID.toNat, @functions P.toFunctions, P.h, P.d)) =
    XMSSMT.registry.map fun (i, f, h, d) => (i, f.functions, h, d) := by
  simp only [Rfc8391Second.XMSSMT.registry, List.map, ← SHA2_256, ← SHA2_512, ← SHAKE_256, ← SHAKE_512]; rfl

/-- The second text allows every set of functions that the first does, and also those with `4 ≤ n < 8`. -/
theorem functions_onto (Q : Functions) (fits : Nat → Prop) (e : Fits = fun M => fits M.length) (size : 8 ≤ n) :
    ∃ P, @functions P = Q := by
  obtain ⟨H, Fits, H_msg, _⟩ := Q
  rename_i W _
  obtain ⟨P, rfl⟩ := wots_surjective W
  subst e
  exact ⟨{P with H, fits, H_msg := fun KEY M h => H_msg KEY M h, size}, rfl⟩

end Standards.Rfc8391Second.Agree
