import Standards.Rfc9861Second.Lemmas
import Standards.Rfc9861Second.Permutation

/-! The pseudocode of A.2 to A.5 computes the functions of the body. -/
namespace Standards.Rfc9861Second
attribute [local irreducible] KP A.KP
set_option maxRecDepth 4000

theorem getElem_xorBytes {n} (X Y : Vector Byte n) (i : Nat) (h : i < n) : (X ^^^ Y)[i] = X[i] ^^^ Y[i] :=
  Vector.getElem_zipWith ..

/-- The absorbing phase from any state. -/
def absorbAll (r c : Nat) (h : r + c = 200) (P : Bytes) (s : Vector Byte 200) : Vector Byte 200 :=
  (List.finRange (P.length / r)).foldl (fun s i => KP (s ^^^ (block r P i ++ zeroBytes c).cast h)) s

theorem TurboSHAKE_eq (r c) [NeZero r] (M D L h) : TurboSHAKE r c M D L h =
    squeeze r (by omega) (absorbAll r c h (pad r (M ++ [D]) (by simp)) (zeroBytes 200)) L := by
  simp only [TurboSHAKE, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, absorbAll]

theorem absorbAll_step (r c h) [NeZero r] (P : Bytes) (s) (hP : r ≤ P.length) :
    absorbAll r c h P s = absorbAll r c h (P.drop r) (KP (s ^^^ (first r P ++ zeroBytes c).cast h)) := by
  have aux (n) (e : P.length / r = n + 1) (e' : (P.drop r).length / r = n) (g : Vector Byte 200 → Vector Byte r → Vector Byte 200) :
      (List.finRange _).foldl (fun s i => g s (block r P i)) s =
      (List.finRange _).foldl (fun s i => g s (block r (P.drop r) i)) (g s (first r P)) := by
    have cast {a b} (e : a = b) : List.finRange a = (List.finRange b).map (Fin.cast e.symm) := by subst e; simp
    rw [cast e, cast e', List.finRange_succ]
    simp [List.foldl_map, block, Nat.mul_succ, Nat.add_comm]
  refine aux _ ?_ rfl fun s B => KP (s ^^^ (B ++ zeroBytes c).cast h)
  rw [List.length_drop, ← Nat.div_eq_sub_div (Nat.pos_of_neZero r) hP]

theorem getElem?_pad (r) [NeZero r] (X : Bytes) (h i) : (pad r X h)[i]? =
    if i < X.length + (-X.length mod r) then
      some (X[i]?.getD 0 ^^^ if i + 1 = X.length + (-X.length mod r) then 0x80 else 0) else none := by
  simp only [pad, List.getElem?_set, List.length_append, Vector.length_toList]
  have (i) (hi : i < X.length + (-X.length mod r)) :
      (X ++ (zeroBytes (-X.length mod r)).toList)[i]? = some (X[i]?.getD 0) := by
    rw [List.getElem?_append]; split
    · simp [*]
    · rw [List.getElem?_eq_none (l := X) (by omega)]; simp [List.getElem?_replicate, -val_mod]; omega
  split
  next e =>
    subst e
    have := this (X.length + (-X.length mod r) - 1) (by omega)
    rw [List.getElem?_eq_some_iff] at this
    rw [ite_yes (by omega), ite_yes (by omega), ite_yes (by omega), this.2]
  next e =>
    split
    · rw [this _ ‹_›, ite_no (by omega)]; simp
    · rw [List.getElem?_eq_none]; simp [-val_mod]; omega

theorem absorbAll_long (r c h) [NeZero r] (X : Bytes) (s) (hX : r < X.length) :
    absorbAll r c h (pad r X (by omega)) s =
      absorbAll r c h (pad r (X.drop r) (by simp; omega)) (KP (s ^^^ (first r X ++ zeroBytes c).cast h)) := by
  have e : (-(X.drop r).length mod r) = (-X.length mod r) := by
    ext; rw [val_mod, val_mod, List.length_drop, Int.natCast_sub (by omega), Int.neg_sub, Int.sub_eq_add_neg,
      Int.add_comm, Int.add_emod_right]
  rw [absorbAll_step r c h _ s (by simp [pad, -val_mod]; omega)]
  refine congr (congrArg _ ?_) (congrArg (fun B : Vector Byte r => KP (s ^^^ (B ++ zeroBytes c).cast h)) ?_)
  · apply List.ext_getElem?; intro i
    rw [List.getElem?_drop, getElem?_pad, getElem?_pad, e]
    simp only [List.getElem?_drop, List.length_drop]
    repeat' split
    all_goals first | rfl | omega
  · ext1 i hi
    have := getElem?_pad r X (by omega) i
    rw [ite_yes (by omega), ite_no (by omega), List.getElem?_eq_some_iff] at this
    simp [this.2, show i < X.length by omega]

theorem absorbAll_short (r c h) [NeZero r] (X : Bytes) (s) (hX : 0 < X.length ∧ X.length ≤ r) :
    absorbAll r c h (pad r X hX.1) s =
      KP (s ^^^ .ofFn (fun i => X[i.val]?.getD 0) ^^^ .ofFn fun i => if i.val + 1 = r then 0x80 else 0) := by
  have e : X.length + (-X.length mod r) = r := by
    rw [val_mod, ← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
  have len : (pad r X hX.1).length = r := by simpa [pad, -val_mod] using e
  rw [absorbAll_step r c h _ s (by omega), List.drop_of_length_le (by omega)]
  rw [absorbAll, List.eq_nil_of_length_eq_zero (l := List.finRange _) (by simp), List.foldl_nil]
  congr 1; ext1 i hi
  have := getElem?_pad r X hX.1 i
  simp only [getElem_xorBytes, Vector.getElem_cast, Vector.getElem_append, Vector.getElem_ofFn, BitVec.xor_assoc]
  congr 1; split
  · rw [e, ite_yes ‹_›, List.getElem?_eq_some_iff] at this; simp [this.2]
  · rw [List.getElem?_eq_none (by omega), ite_no (by omega)]; simp

/-- The chaining values of `m` chunks, from chunk `k` on. -/
def chain (f : (M : Bytes) → (D : Byte) → (L : Nat) → IsDomain D → Vector Byte L) (cv : Nat)
    (S : Bytes) (k m : Nat) : Bytes :=
  (List.range' k m).flatMap fun i => f ((S.drop (8192 * i)).take (min (8192 * (i + 1)) S.length - 8192 * i)) 0x0B cv (by decide)

theorem KT_eq (f cv M C L h) : KT f cv M C L h =
    let S := M ++ C ++ length_encode C.length
    if S.length ≤ 8192 then f S 0x07 L (by decide) else
      f (S.take 8192 ++ [0x03, 0, 0, 0, 0, 0, 0, 0] ++ chain f cv S 1 (ceilDiv S.length 8192 - 1)
        ++ length_encode (ceilDiv S.length 8192 - 1) (by
          have := length_encode_le C.length (by omega); simp +zetaDelta [ceilDiv] at *; omega)
        ++ [0xFF, 0xFF]) 0x06 L (by decide) := by
  unfold KT
  dsimp only
  split
  · rfl
  · have range (n) : List.range' 1 n = (List.finRange n).map (·.val + 1) :=
      List.ext_getElem (by simp) (by simp [Nat.add_comm])
    rw [chain, range, List.flatMap_map]
    simp only [slice, toList_first, Nat.mul_zero, List.drop_zero, Nat.zero_add, Nat.sub_zero, Nat.mul_one,
      show min 8192 (M ++ C ++ length_encode C.length).length = 8192 by omega]

namespace A

theorem absorb128 (s : Bytes) (o st h) (ho : o < s.length) : TurboSHAKE128.absorb s o st h =
    absorbAll 168 32 rfl (pad 168 (s.drop o) (by simp; omega)) st := by
  fun_induction TurboSHAKE128.absorb s o st h with
  | case1 o st h hw st' ih =>
    rw [ih (by omega), absorbAll_long 168 32 rfl (s.drop o) _ (by simp; omega), KP_eq]
    simp only [List.drop_drop]
    refine congrArg (fun B => absorbAll _ _ _ _ (Rfc9861Second.KP (st ^^^ B))) (Vector.toList_inj.1 ?_)
    simp only [slice, Vector.toList_cast, Vector.toList_append, toList_first, Nat.add_sub_cancel_left]
  | case2 o st h hw n st' st'' =>
    rw [absorbAll_short 168 32 rfl (s.drop o) _ (by simp; omega), KP_eq]
    have e : (zeroBytes 167 ++ #v[(0x80 : Byte)] ++ zeroBytes 32 : Vector Byte 200) =
        .ofFn fun i : Fin 200 => if i.val + 1 = 168 then 0x80 else 0 := by decide +kernel
    rw [← e]
    refine congrArg (fun B : Vector Byte 200 => Rfc9861Second.KP (st ^^^ B ^^^ _)) ?_
    ext1 i hi
    simp only [Vector.getElem_cast, Vector.getElem_append, Vector.getElem_ofFn, sliceFrom, slice, getElem_first]
    split
    · rw [List.getElem?_eq_getElem]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), Vector.getElem_replicate]; rfl

theorem squeeze128 {k} (out : Vector Byte k) (L st) : (TurboSHAKE128.squeeze out L st).toList =
    out.toList ++ (squeeze 168 (by omega) st L).toList := by
  fun_induction TurboSHAKE128.squeeze out L st <;> rw [squeeze] <;> split <;>
    first | omega | simp only [*, Vector.toList_cast, Vector.toList_append]
  all_goals simp [slice, KP_eq]

/-- The pseudocode agrees with 2.2. -/
theorem TurboSHAKE128_eq (M D L h) : A.TurboSHAKE128 M D L = Rfc9861Second.TurboSHAKE128 M D L h := by
  apply Vector.toList_inj.1
  simp only [A.TurboSHAKE128, Vector.toList_cast, squeeze128, absorb128 (M ++ [D]) 0 _ _ (by simp),
    Rfc9861Second.TurboSHAKE128, TurboSHAKE_eq, List.drop_zero]
  simp

theorem hop128 (S F : Bytes) (k h) : KT128.hop S F (min (8192 * (k + 1)) S.length) k h =
    F ++ chain @Rfc9861Second.TurboSHAKE128 32 S (k + 1) (ceilDiv S.length 8192 - 1 - k)
      ++ length_encode (max k (ceilDiv S.length 8192 - 1)) (by simp only [ceilDiv]; omega) ++ [0xFF, 0xFF] := by
  generalize hm : ceilDiv S.length 8192 - 1 - k = m
  simp only [ceilDiv] at hm
  induction m generalizing F k with
  | zero =>
    rw [KT128.hop, dite_no (by omega)]
    simp [chain, show max k (ceilDiv S.length 8192 - 1) = k by simp only [ceilDiv]; omega]
  | succ m ih =>
    have e : min (8192 * (k + 1)) S.length = 8192 * (k + 1) := by omega
    have e' : 8192 * (k + 1) + min (S.length - 8192 * (k + 1)) 8192 = min (8192 * (k + 1 + 1)) S.length := by omega
    rw [KT128.hop, dite_yes (by omega)]
    simp only [e, e']
    rw [ih _ _ _ (by omega), TurboSHAKE128_eq _ _ _ (by decide)]
    simp [chain, slice, List.range'_succ, e, show min (S.length - 8192 * (k + 1)) 8192 =
      min (8192 * (k + 1 + 1)) S.length - 8192 * (k + 1) by omega, show max (k + 1) (ceilDiv S.length 8192 - 1) =
      max k (ceilDiv S.length 8192 - 1) by simp only [ceilDiv]; omega]

/-- The pseudocode agrees with 3.2 and 3.4. -/
theorem KT128_eq (M C L h) : A.KT128 M C L h = Rfc9861Second.KT128 M C L h := by
  rw [Rfc9861Second.KT128, KT_eq, A.KT128]
  dsimp only
  split
  next hS => rw [TurboSHAKE128_eq _ _ _ (by decide)]
  next hS =>
    have hl : (M ++ C ++ length_encode C.length).length < 256 ^ 255 + 8192 := by
      have := length_encode_le C.length (by omega); simp; omega
    have := hop128 (M ++ C ++ length_encode C.length) ((M ++ C ++ length_encode C.length).take 8192 ++ [0x03, 0, 0, 0, 0, 0, 0, 0]) 0 (by omega)
    simp only [Nat.zero_max, Nat.sub_zero, Nat.zero_add, Nat.mul_one,
      show min 8192 (M ++ C ++ length_encode C.length).length = 8192 by omega] at this
    rw [TurboSHAKE128_eq _ _ _ (by decide), ← this]
    simp only [slice, Vector.toList_append, toList_first, List.append_assoc]; rfl

theorem absorb256 (s : Bytes) (o st h) (ho : o < s.length) : TurboSHAKE256.absorb s o st h =
    absorbAll 136 64 rfl (pad 136 (s.drop o) (by simp; omega)) st := by
  fun_induction TurboSHAKE256.absorb s o st h with
  | case1 o st h hw st' ih =>
    rw [ih (by omega), absorbAll_long 136 64 rfl (s.drop o) _ (by simp; omega), KP_eq]
    simp only [List.drop_drop]
    refine congrArg (fun B => absorbAll _ _ _ _ (Rfc9861Second.KP (st ^^^ B))) (Vector.toList_inj.1 ?_)
    simp only [slice, Vector.toList_cast, Vector.toList_append, toList_first, Nat.add_sub_cancel_left]
  | case2 o st h hw n st' st'' =>
    rw [absorbAll_short 136 64 rfl (s.drop o) _ (by simp; omega), KP_eq]
    have e : (zeroBytes 135 ++ #v[(0x80 : Byte)] ++ zeroBytes 64 : Vector Byte 200) =
        .ofFn fun i : Fin 200 => if i.val + 1 = 136 then 0x80 else 0 := by decide +kernel
    rw [← e]
    refine congrArg (fun B : Vector Byte 200 => Rfc9861Second.KP (st ^^^ B ^^^ _)) ?_
    ext1 i hi
    simp only [Vector.getElem_cast, Vector.getElem_append, Vector.getElem_ofFn, sliceFrom, slice, getElem_first]
    split
    · rw [List.getElem?_eq_getElem]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), Vector.getElem_replicate]; rfl

theorem squeeze256 {k} (out : Vector Byte k) (L st) : (TurboSHAKE256.squeeze out L st).toList =
    out.toList ++ (squeeze 136 (by omega) st L).toList := by
  fun_induction TurboSHAKE256.squeeze out L st <;> rw [squeeze] <;> split <;>
    first | omega | simp only [*, Vector.toList_cast, Vector.toList_append]
  all_goals simp [slice, KP_eq]

/-- The pseudocode agrees with 2.2. -/
theorem TurboSHAKE256_eq (M D L h) : A.TurboSHAKE256 M D L = Rfc9861Second.TurboSHAKE256 M D L h := by
  apply Vector.toList_inj.1
  simp only [A.TurboSHAKE256, Vector.toList_cast, squeeze256, absorb256 (M ++ [D]) 0 _ _ (by simp),
    Rfc9861Second.TurboSHAKE256, TurboSHAKE_eq, List.drop_zero]
  simp

theorem hop256 (S F : Bytes) (k h) : KT256.hop S F (min (8192 * (k + 1)) S.length) k h =
    F ++ chain @Rfc9861Second.TurboSHAKE256 64 S (k + 1) (ceilDiv S.length 8192 - 1 - k)
      ++ length_encode (max k (ceilDiv S.length 8192 - 1)) (by simp only [ceilDiv]; omega) ++ [0xFF, 0xFF] := by
  generalize hm : ceilDiv S.length 8192 - 1 - k = m
  simp only [ceilDiv] at hm
  induction m generalizing F k with
  | zero =>
    rw [KT256.hop, dite_no (by omega)]
    simp [chain, show max k (ceilDiv S.length 8192 - 1) = k by simp only [ceilDiv]; omega]
  | succ m ih =>
    have e : min (8192 * (k + 1)) S.length = 8192 * (k + 1) := by omega
    have e' : 8192 * (k + 1) + min (S.length - 8192 * (k + 1)) 8192 = min (8192 * (k + 1 + 1)) S.length := by omega
    rw [KT256.hop, dite_yes (by omega)]
    simp only [e, e']
    rw [ih _ _ _ (by omega), TurboSHAKE256_eq _ _ _ (by decide)]
    simp [chain, slice, List.range'_succ, e, show min (S.length - 8192 * (k + 1)) 8192 =
      min (8192 * (k + 1 + 1)) S.length - 8192 * (k + 1) by omega, show max (k + 1) (ceilDiv S.length 8192 - 1) =
      max k (ceilDiv S.length 8192 - 1) by simp only [ceilDiv]; omega]

/-- The pseudocode agrees with 3.2 and 3.4. -/
theorem KT256_eq (M C L h) : A.KT256 M C L h = Rfc9861Second.KT256 M C L h := by
  rw [Rfc9861Second.KT256, KT_eq, A.KT256]
  dsimp only
  split
  next hS => rw [TurboSHAKE256_eq _ _ _ (by decide)]
  next hS =>
    have hl : (M ++ C ++ length_encode C.length).length < 256 ^ 255 + 8192 := by
      have := length_encode_le C.length (by omega); simp; omega
    have := hop256 (M ++ C ++ length_encode C.length) ((M ++ C ++ length_encode C.length).take 8192 ++ [0x03, 0, 0, 0, 0, 0, 0, 0]) 0 (by omega)
    simp only [Nat.zero_max, Nat.sub_zero, Nat.zero_add, Nat.mul_one,
      show min 8192 (M ++ C ++ length_encode C.length).length = 8192 by omega] at this
    rw [TurboSHAKE256_eq _ _ _ (by decide), ← this]
    simp only [slice, Vector.toList_append, toList_first, List.append_assoc]; rfl

end A
end Standards.Rfc9861Second
