import Forms.Sha2
import Standards.Fips198.Lemmas
import Standards.Fips205.Lemmas

/-! Verification of SLH-DSA for the 128f parameter sets in closed form, over any type of words. -/
namespace Agree.Slh
open Standards Standards.Fips205

/-- The hash functions under one seed, by the six numbers of an address, and the digits of a word. -/
structure Family (V : Type) where
  F : (l t Y x y z : Nat) → V → V
  H : (l t Y x y z : Nat) → V → V → V
  T : (l t Y x y z : Nat) → List V → V
  digit : V → Nat → Nat

namespace Family
variable {V : Type} (S : Family V)

def chain (l t kp i : Nat) (x : V) (s n : Nat) : V := (List.range' s n).foldl (fun y j => S.F l t 0 kp i j y) x

def climb (l t Y kp i : Nat) (x : V) (au : Nat → V) (h : Nat) : V :=
  (List.range h).foldl (fun y k => if i / 2 ^ k % 2 = 0 then S.H l t Y kp (k + 1) (i / 2 ^ (k + 1)) y (au k)
    else S.H l t Y kp (k + 1) (i / 2 ^ (k + 1)) (au k) y) x

def layer (l t lf : Nat) (x : V) (g : Nat → V) : V :=
  S.climb l t 2 0 lf (S.T l t 1 lf 0 0 ((List.range 35).map fun i =>
    S.chain l t lf i (g i) (S.digit x i) (15 - S.digit x i))) (fun j => g (35 + j)) 3

def fors (t lf : Nat) (ix : Nat → Nat) (g : Nat → V) : V :=
  S.T 0 t 4 lf 0 0 ((List.range 33).map fun i =>
    S.climb 0 t 3 lf (64 * i + ix i) (S.F 0 t 3 lf 0 (64 * i + ix i) (g (7 * i))) (fun j => g (7 * i + 1 + j)) 6)

/-- The root that the words `σ` of a signature give, for the indices `ix`, the tree `t` and the leaf `lf`. -/
def root (ix : Nat → Nat) (t lf : Nat) (σ : Nat → V) : V :=
  ((List.range 22).foldl (fun s l => (S.layer l s.2.1 s.2.2 s.1 fun j => σ (232 + 38 * l + j), s.2.1 / 8, s.2.1 % 8))
    (S.fors t lf ix fun j => σ (1 + j), t, lf)).1

theorem root_map {V' : Type} {S : Family V} {S' : Family V'} (φ : V → V')
    (hF : ∀ l t Y x y z a, S'.F l t Y x y z (φ a) = φ (S.F l t Y x y z a))
    (hH : ∀ l t Y x y z a b, S'.H l t Y x y z (φ a) (φ b) = φ (S.H l t Y x y z a b))
    (hT : ∀ l t Y x y z as, as.length ≤ 35 → S'.T l t Y x y z (as.map φ) = φ (S.T l t Y x y z as))
    (hd : ∀ a, ∀ i < 35, S'.digit (φ a) i = S.digit a i) (ix t lf) {σ : Nat → V} {σ' : Nat → V'} (hσ : ∀ j < 1068, σ' j = φ (σ j)) :
    S'.root ix t lf σ' = φ (S.root ix t lf σ) := by
  have ch (l t kp i x s n) : S'.chain l t kp i (φ x) s n = φ (S.chain l t kp i x s n) :=
    List.foldl_hom φ fun _ _ => hF ..
  have cl (l t Y kp i x au au' h) (e : ∀ j < h, au' j = φ (au j)) :
      S'.climb l t Y kp i (φ x) au' h = φ (S.climb l t Y kp i x au h) := by
    induction h with
    | zero => rfl
    | succ h ih =>
      simp only [climb, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
      rw [ih fun j _ => e j (by omega), e h (by omega), hH, hH, apply_ite φ]
  have la (l t lf x g g') (e : ∀ j < 38, g' j = φ (g j)) : S'.layer l t lf (φ x) g' = φ (S.layer l t lf x g) := by
    rw [layer, layer, ← cl _ _ _ _ _ _ _ _ _ fun j _ => e (35 + j) (by omega), ← hT _ _ _ _ _ _ _ (by simp), List.map_map]
    congr 2
    exact List.map_congr_left fun i hi => by
      have := List.mem_range.1 hi
      rw [hd _ _ this, e i (by omega), ch]; rfl
  have fo : S'.fors t lf ix (fun j => σ' (1 + j)) = φ (S.fors t lf ix fun j => σ (1 + j)) := by
    rw [fors, fors, ← hT _ _ _ _ _ _ _ (by simp), List.map_map]
    congr 1
    exact List.map_congr_left fun i hi => by
      have := List.mem_range.1 hi
      rw [hσ _ (by omega), hF, cl _ _ _ _ _ _ _ _ _ fun j _ => hσ _ (by omega)]; rfl
  have loop (L : List Nat) (hL : ∀ l ∈ L, l < 22) (x t lf) : (L.foldl (fun (s : V' × Nat × Nat) l =>
      (S'.layer l s.2.1 s.2.2 s.1 fun j => σ' (232 + 38 * l + j), s.2.1 / 8, s.2.1 % 8)) (φ x, t, lf)).1 =
      φ (L.foldl (fun (s : V × Nat × Nat) l => (S.layer l s.2.1 s.2.2 s.1 fun j => σ (232 + 38 * l + j), s.2.1 / 8,
        s.2.1 % 8)) (x, t, lf)).1 := by
    induction L generalizing x t lf with
    | nil => rfl
    | cons l L ih =>
      obtain ⟨hl, hL⟩ := List.forall_mem_cons.1 hL
      rw [List.foldl_cons, List.foldl_cons, la _ _ _ _ _ _ fun j _ => hσ _ (by omega), ih hL]
  rw [root, root, fo, loop _ fun _ => List.mem_range.1]

end Family

/-- Digit `i` of the 35 for the word whose number is `x`. -/
def digit (x i : Nat) : Nat :=
  if i < 32 then x >>> (124 - 4 * i) % 16
  else ((List.range 32).map fun j => 15 - x >>> (124 - 4 * j) % 16).sum / 16 ^ (34 - i) % 16

/-- What the 34 bytes of the digest select. -/
def index (D : Bytes) (i : Nat) : Nat := natOfBytesBE (D.take 25) >>> (194 - 6 * i) % 64
def tree (D : Bytes) : Nat := natOfBytesBE ((D.drop 25).take 8) % 2 ^ 63
def leaf (D : Bytes) : Nat := (D.getD 33 0).toNat % 8

section
variable [P : ParameterSet]

/-- The family of a parameter set. -/
def family (seed : 𝔹 n) : Family (𝔹 n) where
  F l t Y x y z := F seed (address l t Y x y z)
  H l t Y x y z a b := H seed (address l t Y x y z) (a ++ b)
  T l t Y x y z as := if h : as.length ≤ 2 ^ 32 then T _ seed (address l t Y x y z) (Vector.mk as.toArray rfl).flatten h else 0
  digit a := digit (natOfBytesBE a)

/-- Word `j` of a string. -/
def word (S : Bytes) (j : Nat) : 𝔹 n := .ofFn fun i => S.getD (n * j + i) 0

theorem numbers (hP : P.toParameters = row128f) : n = 16 ∧ d = 22 ∧ a = 6 ∧ k = 33 ∧ h = 66 ∧ lg_w = 4 ∧ h' = 3 ∧
    len₁ = 32 ∧ len₂ = 3 ∧ len = 35 := by
  rw [hP]; decide +kernel

theorem wots_msg_eq (hP : P.toParameters = row128f) (X : 𝔹 n) (c : Fin len) :
    (wots_msg X)[c].val = digit (natOfBytesBE X) c := by
  obtain ⟨hn, -, -, -, -, hw, -, h1, h2, hlen⟩ := numbers hP
  have d1 (j pre) (hj : j < len₁) : (base_2b X lg_w len₁ pre)[j].val = natOfBytesBE X >>> (124 - 4 * j) % 16 := by
    rw [getElem_base_2b, toInt_eq, show 8 * n - (j + 1) * lg_w = 124 - 4 * j by rw [hn, hw]; omega, hw]
  have sum (L : List (Fin len₁)) (s pre) : L.foldl (fun s i => s + w - 1 - (base_2b X lg_w len₁ pre)[i].val) s =
      s + ((L.map Fin.val).map fun j => 15 - natOfBytesBE X >>> (124 - 4 * j) % 16).sum := by
    induction L generalizing s with
    | nil => rfl
    | cons i L ih =>
      rw [List.foldl_cons, ih, Fin.getElem_fin, d1, show w = 16 by rw [w, hw], List.map_cons, List.map_cons,
        List.sum_cons]; omega
  have range : (List.finRange len₁).map Fin.val = List.range 32 := List.ext_getElem (by simp [h1]) (by simp)
  have := c.isLt
  have pre : ceilDiv (len₁ * lg_w) 8 ≤ n := by rw [h1, hw, hn]; decide
  have e : wots_msg X = base_2b X lg_w len₁ pre ++ base_2b (toByte (((List.finRange len₁).foldl (fun s i =>
      s + w - 1 - (base_2b X lg_w len₁ pre)[i].val) 0) <<< ((8 - len₂ * lg_w % 8) % 8)) _) lg_w len₂ (Nat.le_refl _) := by
    simp only [wots_msg, List.forIn_pure_yield_eq_foldl]; rfl
  rw [Fin.getElem_fin, e, sum, range, digit]
  refine (congrArg Fin.val (Vector.getElem_append (n := len₁) (m := len₂) this)).trans ?_
  split
  · rw [if_pos (by omega), d1]
  · rw [if_neg (by omega), getElem_base_2b, toInt_toByte]
    simp only [h1, h2, hw]
    generalize List.sum (α := Nat) _ = s
    have : c.val = 32 ∨ c.val = 33 ∨ c.val = 34 := by omega
    rcases this with e | e | e <;> simp [e, ceilDiv, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] <;> omega

theorem split_eq (hP : P.toParameters = row128f) (D : 𝔹 m) :
    (∀ c : Fin k, Fips205.leaf (split D).1 c = 64 * c + index D.toList c) ∧
      (split D).2.1.val = tree D.toList ∧ (split D).2.2.val = leaf D.toList := by
  obtain ⟨-, hd, ha, hk, hh, -⟩ := numbers hP
  have hm : m = 34 := by rw [hP]; decide
  have e1 : (split D).1.toList = D.toList.take 25 := by simp [split, toList_slice, hk, ha, ceilDiv]
  have e2 : (split D).2.1.val = tree D.toList := by
    simp only [split, val_mod, toInt_eq, toList_slice, tree]
    simp [hk, ha, hh, hd, ceilDiv, List.drop_take]; omega
  have e3 : (split D).2.2.val = leaf D.toList := by
    simp only [split, val_mod, toInt_eq, toList_slice, leaf]
    simp only [hk, ha, hh, hd, ceilDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, List.drop_take]
    rw [List.drop_eq_getElem_cons (by simp [hm])]
    simp [natOfBytesBE, natOfBytesLE, hm]; omega
  refine ⟨fun c => ?_, e2, e3⟩
  rw [Fips205.leaf, Fin.getElem_fin, getElem_base_2b, toInt_eq, e1, index,
    show 8 * ceilDiv (k * a) 8 - (c + 1) * a = 194 - 6 * c by simp [hk, ha, ceilDiv]; omega, ha]
  omega

theorem verify_eq (hP : P.toParameters = row128f) (M SIG : Bytes) (PK : PublicKey) (pre) :
    slh_verify_internal M SIG PK pre = decide (SIG.length = 17088 ∧
      let D := (H_msg (word SIG 0) PK.seed PK.root M pre).toList
      (family PK.seed).root (index D) (tree D) (leaf D) (word SIG) = PK.root) := by
  have t (seed A ℓ) (g : Fin ℓ → 𝔹 n) (g' : Nat → 𝔹 n) (e : ∀ i : Fin ℓ, g i = g' i) (h) (l t Y x y z)
      (hA : A = address l t Y x y z) :
      T ℓ seed A (Vector.ofFn g).flatten h = (family seed).T l t Y x y z ((List.range ℓ).map g') := by
    have : (List.range ℓ).map g' = (Vector.ofFn g).toList := List.ext_getElem (by simp) (by simp [e])
    rw [this, hA]
    generalize Vector.ofFn g = v
    obtain ⟨⟨v⟩, rfl⟩ := v
    exact (dif_pos h).symm
  have st (seed l t x c i X s) : steps seed l t 0 x c i X s = (family seed).chain l t x c X i s := by
    induction s with
    | zero => rfl
    | succ s ih => rw [steps, ih, Family.chain, Family.chain, List.range'_concat, List.foldl_append, Nat.one_mul]; rfl
  have cl (seed l t Y x) {k} (auth : Vector (𝔹 n) k) (au : Nat → 𝔹 n) (e : ∀ j (h : j < k), auth[j] = au j) (i X j hj) :
      climb seed l t Y x auth i X j hj = (family seed).climb l t Y x i X au j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [climb, ih, e, Family.climb, Family.climb, List.range_succ, List.foldl_append, apply_ite (H seed _)]; rfl
  obtain ⟨hn, hd, ha, hk, hh, hw, hh', h1, h2, hlen⟩ := numbers hP
  have size : (1 + k * (1 + a) + h + d * len) * n = 17088 := by rw [hk, ha, hh, hd, hlen, hn]
  by_cases hl : SIG.length = 17088
  case neg => rw [slh_verify_internal, dif_pos (by rwa [size])]; simp [hl]
  obtain ⟨σ, rfl⟩ : ∃ σ : Signature, SIG = σ.toList := ⟨⟨SIG.toArray, hl.trans size.symm⟩, rfl⟩
  have get (i j) (hi) (e : i = j) : σ[i]'hi = σ.toList.getD j 0 := by simp [← e, hi]
  have dg := wots_msg_eq hP
  have la (l t') (lf : Fin (2 ^ h')) (X) (hl : l < d) : xmss_pkFromSig lf (σ.getSIG_HT.getXMSSSignature l) X PK.seed
      (address l t' 0 0 0 0) = (family PK.seed).layer l t' lf X fun j => word σ.toList (232 + 38 * l + j) := by
    rw [xmss_pkFromSig_eq, wots_pkFromSig_eq, compress, Family.layer,
      cl (au := fun j => word σ.toList (232 + 38 * l + (35 + j))), t (hA := rfl) (g' := fun i =>
        (family PK.seed).chain l t' lf i (word σ.toList (232 + 38 * l + i)) ((family PK.seed).digit X i)
          (15 - (family PK.seed).digit X i))]
    · simp only [hh', hlen]; rfl
    · intro c
      rw [WOTS_HASH, st, dg, show w - 1 = 15 by rw [w, hw]]
      congr 1
      ext1 i hi
      simp only [word, strings, XMSSSignature.getWOTSSig, HTSignature.getXMSSSignature, Signature.getSIG_HT,
        Fin.getElem_fin, Vector.getElem_ofFn, getElem_slice]
      exact get _ _ _ (by simp only [hk, ha, hh', hlen, hn]; omega)
    · intro j hj
      ext1 i hi
      simp only [word, strings, XMSSSignature.getXMSSAUTH, HTSignature.getXMSSSignature, Signature.getSIG_HT,
        Vector.getElem_ofFn, getElem_slice]
      exact get _ _ _ (by simp only [hk, ha, hh', hlen, hn]; omega)
  have R : σ.getR = word σ.toList 0 := by
    ext1 i hi; simp only [word, Signature.getR, Vector.getElem_ofFn, getElem_slice]; exact get _ _ _ (by omega)
  rw [slh_verify_internal_eq, R]
  generalize H_msg _ _ _ _ _ = D
  obtain ⟨e1, e2, e3⟩ := split_eq hP D
  have fo : fors_pkFromSig σ.getSIG_FORS (split D).1 PK.seed (address 0 (split D).2.1 FORS_TREE (split D).2.2 0 0) =
      (family PK.seed).fors (tree D.toList) (leaf D.toList) (index D.toList) fun j => word σ.toList (1 + j) := by
    rw [fors_pkFromSig_eq, e2, e3, Family.fors, t (hA := rfl) (g' := fun i => (family PK.seed).climb 0 (tree D.toList) 3
      (leaf D.toList) (64 * i + index D.toList i) ((family PK.seed).F 0 (tree D.toList) 3 (leaf D.toList) 0
        (64 * i + index D.toList i) (word σ.toList (1 + 7 * i))) (fun j => word σ.toList (1 + (7 * i + 1 + j))) 6)]
    · simp only [hk]; rfl
    · intro c
      have lf := e1 c
      rw [lf, cl (au := fun j => word σ.toList (1 + (7 * c + 1 + j)))]
      · suffices e : σ.getSIG_FORS.getSK c = word σ.toList (1 + 7 * c) by simp only [e, ha]; rfl
        ext1 i hi
        simp only [word, FORSSignature.getSK, Signature.getSIG_FORS, Vector.getElem_ofFn, getElem_slice]
        exact get _ _ _ (by simp only [ha, hn]; omega)
      · intro j hj
        ext1 i hi
        simp only [word, strings, FORSSignature.getAUTH, Signature.getSIG_FORS, Vector.getElem_ofFn, getElem_slice]
        exact get _ _ _ (by simp only [ha, hn]; omega)
  have up (X) (j) (hj : j < d) : (List.range (j + 1)).foldl (fun s l => ((family PK.seed).layer l s.2.1 s.2.2 s.1
      fun j => word σ.toList (232 + 38 * l + j), s.2.1 / 8, s.2.1 % 8)) (X, (split D).2.1.val, (split D).2.2.val) =
      (candidate PK.seed X σ.getSIG_HT (split D).2.1 (split D).2.2 j hj, treeAt (split D).2.1 (j + 1),
        treeAt (split D).2.1 j % 8) := by
    have next (i j) : treeAt i (j + 1) = treeAt i j / 8 := by rw [treeAt_succ, hh', Nat.shiftRight_eq_div_pow]
    induction j with
    | zero => rw [candidate, la, next]; rfl
    | succ j ih =>
      have e : (leafAt (split D).2.1 (split D).2.2 (j + 1)).val = treeAt (split D).2.1 j % 8 := by
        rw [leafAt, val_mod, hh']; omega
      rw [List.range_succ, List.foldl_append, ih (by omega), candidate, la, e, next _ (j + 1)]; rfl
  simp only [ht_verify_eq, fo, hl, true_and, Family.root, ← e2, ← e3]
  rw [show 22 = d - 1 + 1 by omega, up]

end

/-! ## Digits and hash functions on bytes -/

/-- The digits as the halves of the bytes, and three more for the checksum. -/
theorem digit_bytes (x : Bytes) (hx : x.length = 16) (i : Nat) (hi : i < 35) : digit (natOfBytesBE x) i =
    let d := x.flatMap fun b => [b.toNat / 16, b.toNat % 16]
    let c := (d.map (15 - ·)).sum
    (d ++ [c / 256 % 16, c / 16 % 16, c % 16]).getD i 0 := by
  have half (x : Bytes) : (x.flatMap fun b => [b.toNat / 16, b.toNat % 16]) =
      (List.range (2 * x.length)).map fun j => natOfBytesBE x >>> (8 * x.length - 4 - 4 * j) % 16 := by
    rw [← List.reverse_reverse x]
    generalize x.reverse = y
    induction y with
    | nil => rfl
    | cons b y ih =>
      have := b.isLt
      have e : natOfBytesBE (y.reverse ++ [b]) = b.toNat + 256 * natOfBytesBE y.reverse := by simp [natOfBytesBE, natOfBytesLE]
      rw [List.reverse_cons, List.flatMap_append, ih, e, List.length_append, List.length_singleton, Nat.mul_succ 2,
        List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc]
      generalize natOfBytesBE _ = v, y.reverse.length = m
      congr 1
      · refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.1 hj
        rw [show 8 * (m + 1) - 4 - 4 * j = 8 + (8 * m - 4 - 4 * j) by omega, Nat.shiftRight_add,
          show (b.toNat + 256 * v) >>> 8 = v by omega]
      · simp [show 8 * (m + 1) - 4 - 4 * (2 * m) = 4 by omega, show 8 * (m + 1) - 4 - 4 * (2 * m + 1) = 0 by omega]
        omega
  simp only [half, hx, digit, List.map_map, Function.comp_def, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_map, List.length_range]
  split
  · simp [*]
  · have : i = 32 ∨ i = 33 ∨ i = 34 := by omega
    rcases this with rfl | rfl | rfl <;> simp

/-- A part of a string of bits, as a number. -/
theorem natOfBitsMsb_part (X : Bits) (o b : Nat) (h : o + b ≤ X.length) :
    natOfBitsMsb ((X.drop o).take b) = natOfBitsMsb X >>> (X.length - o - b) % 2 ^ b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [natOfBitsMsb, testBit_natOfBitsLsb, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases c : i < b
  · rw [List.getElem?_reverse (by simp; omega), List.getElem?_reverse (by omega), List.getElem?_take_of_lt (by simp; omega),
      List.getElem?_drop, decide_eq_true c, Bool.true_and]
    congr 2; simp; omega
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [c]

abbrev be (k x : Nat) : Bytes := (toByte x k).toList

/-- SHA-256 without the limit on the length. -/
def sha (M : Bytes) : Bytes := Sha2.bytes (n := 4) (Sha2.hash64 Fips180.SHA256.H0 M).toList

theorem length_sha (M : Bytes) : (sha M).length = 32 := by rw [sha, Sha2.toList_eight]; simp [Sha2.bytes]

theorem SHA_256_eq (M : Bytes) (h) : (SHA_256 M h).toList = sha M := Sha2.SHA256_eq M h

/-- `F`, `H`, `T` and `PRF` of SLH-DSA-SHA2-128f on the bytes `M`. -/
def th (seed : Bytes) (l t Y x y z : Nat) (M : Bytes) : Bytes :=
  (sha (seed ++ .replicate 48 0 ++ (be 1 l ++ be 8 t ++ be 1 Y ++ be 4 x ++ be 4 y ++ be 4 z ++ M))).take 16

/-- `H_msg` of SLH-DSA-SHA2-128f, before it is cut to 34 bytes. -/
def hmsg (R seed root M : Bytes) : Bytes :=
  let s := R ++ seed ++ sha (R ++ seed ++ root ++ M)
  sha (s ++ be 4 0) ++ sha (s ++ be 4 1)

theorem toList_c (l t Y x y z : Nat) :
    (address l t Y x y z).c.toList = be 1 l ++ be 8 t ++ be 1 Y ++ be 4 x ++ be 4 y ++ be 4 z := by
  have low (x k m) : (toByte x (k + m)).toList.drop k = be m x :=
    List.ext_getElem (by simp) fun i _ _ => by simp [getElem_toByte, Nat.add_sub_add_left, Nat.sub_sub, Nat.add_comm 1,
      Nat.add_assoc k]
  have one (A : Address) (i) (h : i < 32) : [A[i]] = (A.toList.drop i).take 1 := by
    rw [List.drop_eq_getElem_cons (by simpa using h)]; rfl
  show Vector.toList (n := 1 + 8 + 1 + 12) (_ ++ _) = _
  simp only [Vector.toList_append, toList_slice, Vector.toList_mk, one, toList_address, ← low l 3 1,
    ← low t 4 8, ← low Y 3 1]
  simp [List.take_append, List.drop_append, List.take_of_length_le, List.drop_eq_nil_of_le]

theorem trunc_eq (M : Bytes) (h h') : (Trunc 16 (SHA_256 M h) h').toList = (sha M).take 16 := by
  rw [toList_first, SHA_256_eq]

attribute [local instance] SLH_DSA_SHA2_128f

theorem sha2_F (seed a : 𝔹 16) (l t Y x y z) : ((family seed).F l t Y x y z a).toList = th seed l t Y x y z a := by
  refine (trunc_eq _ _ (by simp)).trans ?_
  simp only [Vector.toList_append, toList_c, toList_toByte_zero, th, List.append_assoc]; rfl

theorem sha2_H (seed a b : 𝔹 16) (l t Y x y z) :
    ((family seed).H l t Y x y z a b).toList = th seed l t Y x y z (a.toList ++ b.toList) := by
  refine (trunc_eq _ _ (by simp)).trans ?_
  simp only [Vector.toList_append, toList_c, toList_toByte_zero, th, List.append_assoc]; rfl

theorem toList_flatten {n : Nat} (as : List (𝔹 n)) :
    (Vector.mk as.toArray rfl).flatten.toList = as.flatMap (·.toList) := by
  simp [Vector.flatten, Vector.toList, List.flatMap_def, Function.comp_def]

theorem sha2_T (seed : 𝔹 16) (as : List (𝔹 16)) (h : as.length ≤ 35) (l t Y x y z) :
    ((family seed).T l t Y x y z as).toList = th seed l t Y x y z (as.flatMap (·.toList)) := by
  rw [family]
  simp only [dif_pos (show as.length ≤ 2 ^ 32 by omega)]
  refine (trunc_eq _ _ (by simp)).trans ?_
  simp only [Vector.toList_append, toList_c, toList_toByte_zero, th, List.append_assoc,
    toList_flatten]; rfl

theorem sha2_PRF_msg (prf rnd : 𝔹 16) (M : Bytes) (pre) : (PRF_msg prf rnd M pre).toList =
    (sha (Rfc2104.padded 64 prf 0x5c ++ sha (Rfc2104.padded 64 prf 0x36 ++ (rnd.toList ++ M)))).take 16 := by
  have fit : 64 + 16 + M.length < 2 ^ 61 := of_decide_eq_true pre
  have (K text : Bytes) (h) (hK : K.length = 16) : (HMAC_SHA_256 K text h).toList =
      sha (Rfc2104.padded 64 K 0x5c ++ sha (Rfc2104.padded 64 K 0x36 ++ text)) := by
    refine bitsOfBytesMsb_inj ((bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _).trans ((Fips198.HMAC_eq_Rfc2104
      (bits := bitsMsb) (fun _ _ => by ext; simp) Fips180.SHA256.bytes _
      (fun _ _ _ => (bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _).symm) K text _ _ h).trans (congrArg _ ?_)))
    rw [Rfc2104.HMAC, dif_neg (by simp [hK]), Rfc2104.HMAC.short_eq, Sha2.SHA256_eq, Sha2.SHA256_eq, sha, sha]
  rw [← this _ _ (by simp; omega) (by simp)]
  exact toList_first 16 _ (by simp)

theorem sha2_H_msg (R seed root : 𝔹 16) (M : Bytes) (pre) :
    (H_msg R seed root M pre).toList = (hmsg R seed root M).take 34 := by
  have (s : Bytes) (h) : (MGF1_SHA_256 s 34 h).toList = (sha (s ++ be 4 0) ++ sha (s ++ be 4 1)).take 34 := by
    have := h.1
    simp only [be, toByte_eq]
    rw [← SHA_256_eq _ (by simp; omega), ← SHA_256_eq _ (by simp; omega)]
    simp [MGF1_SHA_256, Rfc8017.MGF1, this, ceilDiv, Rfc8017.MGF1.T, Rfc8017.I2OSP, SHA_256, BitVec.ofNatLT_eq_ofNat]
    generalize bytesOfBitsMsb _ = u
    generalize bytesOfBitsMsb _ = v
    exact congrArg _ (Vector.toList_append.trans (congrArg (· ++ v.toList) (Vector.toList_append (xs := #v[]))))
  refine (this ..).trans ?_
  simp only [hmsg, Vector.toList_append, SHA_256_eq]

/-- The family of one hash function on strings. -/
def Family.ofHash {β : Type} (th : (l t Y x y z : Nat) → List β → List β) (digit : List β → Nat → Nat) :
    Family (List β) where
  F := th
  H l t Y x y z a b := th l t Y x y z (a ++ b)
  T l t Y x y z as := th l t Y x y z as.flatten
  digit := digit

theorem n_eq : n = 16 := rfl

theorem toList_word (S : Bytes) (j : Nat) (h : 16 * j + 16 ≤ S.length) : (word S j).toList = (S.drop (16 * j)).take 16 :=
  List.ext_getElem (by simp [n_eq]; omega) fun i hi _ => by
    have : i < 16 := by simpa [n_eq] using hi
    simp [word, n_eq, show 16 * j + i < S.length by omega]

/-- Verification over strings of another type, to which `φ` takes each byte. -/
theorem sha2_verify_iff {β : Type} (φ : Byte → List β) (inj : ∀ X Y : Bytes, X.flatMap φ = Y.flatMap φ → X = Y)
    (M SIG : Bytes) (PK : PublicKey) (pre) {th' digit'}
    (hth : ∀ l t Y x y z X, X.length ≤ 560 → th' l t Y x y z (X.flatMap φ) = (th PK.seed l t Y x y z X).flatMap φ)
    (hd : ∀ X : Bytes, X.length = 16 → ∀ i < 35, digit' (X.flatMap φ) i = digit (natOfBytesBE X) i)
    {σ : Nat → List β} (hσ : SIG.length = 17088 → ∀ j < 1068, σ j = ((SIG.drop (16 * j)).take 16).flatMap φ) :
    slh_verify_internal M SIG PK pre = true ↔ SIG.length = 17088 ∧
      let D := hmsg (SIG.take 16) PK.seed PK.root M
      (Family.ofHash th' digit').root (index D) (tree D) (leaf D) σ = PK.root.toList.flatMap φ := by
  rw [verify_eq rfl, decide_eq_true_iff]
  refine and_congr_right fun hl => ?_
  have cut (D : Bytes) : index (D.take 34) = index D ∧ tree (D.take 34) = tree D ∧ leaf (D.take 34) = leaf D :=
    ⟨funext fun _ => by simp [index, List.take_take], by simp [tree, List.drop_take, List.take_take],
      by simp [leaf, List.getElem?_take]⟩
  have len (as : List (𝔹 16)) : (as.flatMap (·.toList)).length = 16 * as.length := by induction as <;> simp_all <;> omega
  simp only [sha2_H_msg, cut, toList_word SIG 0 (by omega), Nat.mul_zero, List.drop_zero]
  rw [Family.root_map (S := family PK.seed) (fun a => a.toList.flatMap φ)
    (fun _ _ _ _ _ _ a => by rw [sha2_F]; exact hth _ _ _ _ _ _ _ (by simp [n_eq]))
    (fun _ _ _ _ _ _ a b => by rw [sha2_H, ← hth _ _ _ _ _ _ _ (by simp), List.flatMap_append]; rfl)
    (fun _ _ _ _ _ _ as h => by
      rw [sha2_T _ _ h, ← hth _ _ _ _ _ _ _ (by rw [len]; omega), List.flatMap_assoc, List.flatMap_def]; rfl)
    (fun a i hi => hd _ (by simp [n_eq]) i hi) (σ := word SIG) _ _ _ fun j hj => by rw [hσ hl j hj, toList_word _ _ (by omega)]]
  exact ⟨fun e => by rw [e], fun e => Vector.toList_inj.1 (inj _ _ e)⟩

end Agree.Slh
