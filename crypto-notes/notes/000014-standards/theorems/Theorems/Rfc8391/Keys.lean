import Standards.Rfc8391.Lemmas
import Theorems.Basic

/-! RFC 8391: key generation, and the life of a key. -/
namespace Standards.Rfc8391

private theorem ofFnM_eq_some {α : Type} {k : ℕ} {f : Fin k → Option α} {v : Vector α k} :
    Vector.ofFnM f = some v ↔ ∀ i, f i = some v[i] := by
  induction k with
  | zero => simp [Vector.ofFnM_zero, Vector.eq_empty (xs := v)]
  | succ k ih =>
    obtain ⟨v, a, rfl⟩ := v.exists_push
    simp only [Vector.ofFnM_succ, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, ih]
    constructor
    · rintro ⟨_, h, _, h', e⟩ i
      rw [← e]
      induction i using Fin.lastCases <;> simp [h, h']
    · exact fun h => ⟨v, fun i => by simpa using h i.castSucc, a, by simpa using h (.last k), rfl⟩

private theorem foldlM_finRange {σ : Type} {k : ℕ} (I : ℕ → Option σ → Prop) (f : σ → Fin k → Option σ) {s}
    (start : I 0 s) (step : ∀ (i : Fin k) o, I i o → I (i + 1) (o.bind (f · i))) :
    I k (s.bind ((List.finRange k).foldlM f)) := by
  have e (l : List (Fin k)) (o : Option σ) : l.foldl (fun o i => o.bind (f · i)) o = o.bind (l.foldlM f) := by
    induction l generalizing o <;> cases o <;> simp [*]
  exact e .. ▸ foldl_finRange I (fun o i => o.bind (f · i)) start step

/-- Algorithm 3 succeeds if and only if every draw does, and the draws are the key. -/
theorem WOTS_genSK_eq_some [WOTS] {random sk} : WOTS_genSK random = some sk ↔ ∀ i, random i = some sk[i] :=
  ofFnM_eq_some

/-- Algorithm 10 succeeds if and only if every draw does. -/
theorem XMSS_keyGen_eq_some [XMSS] {random SK_PRF SEED r} : XMSS_keyGen random SK_PRF SEED = some r ↔
    ∃ wots_sk prf seed, (∀ i j, random i j = some (wots_sk i)[j]) ∧ SK_PRF = some prf ∧ SEED = some seed ∧
      r = XMSS_keyGen.delayed wots_sk prf seed := by
  simp only [XMSS_keyGen, Option.bind_eq_bind, Option.bind_eq_some_iff, ofFnM_eq_some, WOTS_genSK_eq_some,
    Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨_, h, _, a, _, b, e⟩ => ⟨_, _, _, h, a, b, e.symm⟩,
    fun ⟨k, _, _, h, a, b, e⟩ => ⟨.ofFn k, by simpa, _, a, _, b, by simpa using e.symm⟩⟩

/-- 4.1.11: with the strings that `S` stands for, Algorithm 10 gives the key that computes them when needed. -/
theorem XMSS_keyGen_pseudorandom [XMSS] (S SK_PRF SEED : 𝔹 n) :
    XMSS_keyGen (fun i j => some (XMSS.wots_sk S i)[j]) (some SK_PRF) (some SEED) =
      some (XMSS_keyGen.delayed (XMSS.wots_sk S) SK_PRF SEED) :=
  XMSS_keyGen_eq_some.2 ⟨_, _, _, fun _ _ => rfl, rfl, rfl, rfl⟩

private theorem getOID_append [Functions] (OID : BitVec 32) (root SEED : 𝔹 n) (h) :
    getOID (bytesBE (n := 4) OID ++ root ++ SEED).toList h = OID := by
  rw [getOID, show first 4 _ h = bytesBE (n := 4) OID by simp [← Vector.toList_inj, -Vector.append_assoc],
    toInt_bytesBE]

namespace XMSS
variable [P : XMSS] {PK : PublicKey} {SK : PrivateKey P.h} {k : ℕ}

theorem pair_keyGen {random SK_PRF SEED} (e : XMSS_keyGen random SK_PRF SEED = some (SK, PK)) :
    Pair SK PK ∧ SK.idx = 0 ∧ getOID PK = OID := by
  obtain ⟨_, _, _, -, -, -, ⟨⟩⟩ := XMSS_keyGen_eq_some.1 e
  exact ⟨pair_delayed .., rfl, getOID_append ..⟩

/-- The values of the private key for the public key `PK`, after `k` signatures. -/
inductive After (PK : PublicKey) : ℕ → PrivateKey P.h → Prop
  | keyGen {random SK_PRF SEED SK} : XMSS_keyGen random SK_PRF SEED = some (SK, PK) → After PK 0 SK
  | sign {k SK M hM hi} : After PK k SK → After PK (k + 1) (XMSS_sign M SK hM hi).1

/-- 4.1: signature number `k` in the life of a key is valid and has the index `k`, which is less than `2 ^ h`. -/
theorem After.valid (a : After PK k SK) : SK.idx = k ∧ k ≤ 2 ^ P.h ∧ ∀ M hM hi,
    XMSS_verify (XMSS_sign M SK hM hi).2 M PK hM ∧ (toInt (part (XMSS_sign M SK hM hi).2 0 4)).toNat = k := by
  have : Pair SK PK ∧ SK.idx = k ∧ k ≤ 2 ^ P.h := by
    induction a with
    | keyGen e => exact ⟨(pair_keyGen e).1, (pair_keyGen e).2.1, Nat.zero_le _⟩
    | @sign _ _ _ _ hi _ ih => exact ⟨pair_sign ih.1 .., congrArg (· + 1) ih.2.1, ih.2.1 ▸ hi⟩
  exact ⟨this.2.1, this.2.2, fun M hM hi => ⟨XMSS_verify_sign this.1 .., by
    simp only [XMSS_sign, part_three, toInt_toByte, BitVec.toNat_ofNatLT, this.2.1]⟩⟩

/-- 4.1: a key makes `2 ^ h` signatures. -/
theorem After.exists {M : Bytes} (hM : fits M.length) : ∃ PK, ∀ k ≤ 2 ^ P.h, ∃ SK, After PK k SK := by
  refine ⟨(XMSS_keyGen.delayed (wots_sk 0) 0 0).2, fun k hk => ?_⟩
  induction k with
  | zero => exact ⟨_, .keyGen (XMSS_keyGen_pseudorandom ..)⟩
  | succ k ih => obtain ⟨SK, a⟩ := ih (by omega); exact ⟨_, a.sign (hM := hM) (hi := a.valid.1 ▸ hk)⟩

end XMSS

namespace XMSSMT
variable [P : XMSSMT]

/-- 4.2: layer `y` has a tree `x`. -/
abbrev IsTree (x : BitVec 64) (y : Fin d) : Prop := x.toNat < 2 ^ ((d - 1 - y) * (h / d))

private theorem parts_sign (M SK hM hi) : (getIdx (XMSSMT_sign M SK hM hi).2).toNat = SK.idx ∧
    ∀ idx : BitVec 64, idx.toNat = SK.idx → ∃ M', ∀ j hj, getXMSSSignature (XMSSMT_sign M SK hM hi).2 j hj =
      treeSig (signed SK idx M' j hj) (key SK idx j hj) (leaf idx j) (place idx j) := by
  have := two_pow_n
  obtain ⟨idx, Sig, e, all⟩ := sign_eq M SK hM hi
  have lt : SK.idx < 2 ^ 64 := e ▸ idx.isLt
  obtain ⟨s, all⟩ := all (by omega) (by omega) (by omega)
    (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)))
  refine ⟨by simp only [s, parts_signature lt, BitVec.toNat_ofNatLT], fun i e' => ?_⟩
  obtain rfl : i = idx := BitVec.eq_of_toNat_eq (by omega)
  exact ⟨_, fun j hj => by rw [← all]; simp only [s, parts_signature lt]⟩

section
variable (random : Fin d → BitVec 64 → Fin (2 ^ (h / d)) → Fin len → RBG n) (prf seed : 𝔹 n)

/-- The loops have passed the places `p` and left the address `A`. -/
private def Passed (p : BitVec 64 → Fin d → Prop) (A : Address) (o : Option (PrivateKey × Address)) : Prop :=
  ∀ s, o = some s ↔ ∃ K, s = (⟨0, K, prf, toByte 0 n, seed⟩, A) ∧
    (∀ x y, p x y → ∀ i j, random y x i j = some (K x y i)[j]) ∧ ∀ x y, ¬p x y → K x y = 0

variable {random prf seed} {p q : BitVec 64 → Fin d → Prop} {A B : Address} {o : Option (PrivateKey × Address)}

private theorem Passed.congr (e : Passed random prf seed p A o) (hp : ∀ x y, q x y ↔ p x y) (hA : B = A) :
    Passed random prf seed q B o := by simpa only [Passed, hp, hA] using e

private theorem Passed.map (e : Passed random prf seed p A o) (g : Address → Address) :
    Passed random prf seed p (g A) (o.map fun s => (s.1, g s.2)) := fun s => by
  simp only [Option.map_eq_some_iff, e _]; grind

private theorem Passed.pass (e : Passed random prf seed p A o) {x y} (new : ¬p x y) :
    Passed random prf seed (fun x' y' => p x' y' ∨ x' = x ∧ y' = y) (A.setTreeAddress x) (o.bind fun s =>
      (fun c => (s.1.setXMSS_SK c x y, s.2.setTreeAddress x)) <$> Vector.ofFnM fun i => WOTS_genSK (random y x i)) := by
  intro s
  simp only [Option.bind_eq_some_iff, e _, Option.map_eq_map, Option.map_eq_some_iff, ofFnM_eq_some, WOTS_genSK_eq_some]
  constructor
  · rintro ⟨_, ⟨K, rfl, a, b⟩, c, hc, rfl⟩
    refine ⟨_, rfl, fun x' y' _ => ?_, by grind⟩
    split <;> simp_all
  · rintro ⟨K, rfl, a, b⟩
    refine ⟨_, ⟨fun x' y' => if x' = x ∧ y' = y then 0 else K x' y', rfl, by grind, by grind⟩, .ofFn (K x y),
      by simpa using a x y (by simp), ?_⟩
    simp only [PrivateKey.setXMSS_SK, Prod.mk.injEq, PrivateKey.mk.injEq, and_true, true_and]
    funext x' y' i; split <;> simp_all

end

/-- Algorithm 15 succeeds if and only if every draw for a tree does. It gives the key pair of delayed generation. -/
theorem keyGen_eq_some {SK_PRF SEED random r} : XMSSMT_keyGen SK_PRF SEED random = some r ↔
    ∃ prf seed xmss_sk, SK_PRF = some prf ∧ SEED = some seed ∧ r = XMSSMT_keyGen.delayed prf seed xmss_sk ∧
      (∀ x y, IsTree x y → ∀ i j, random y x i j = some (xmss_sk x y i)[j]) ∧
      ∀ x y, ¬IsTree x y → xmss_sk x y = 0 := by
  rcases SK_PRF with _ | prf; · simp [XMSSMT_keyGen]
  rcases SEED with _ | seed; · simp [XMSSMT_keyGen]
  have := d_range
  simp only [XMSSMT_keyGen, Option.bind_eq_bind, Option.bind_some, bind_pure_comp, List.forIn_yield_eq_foldlM,
    Prod.mk.eta, id_map', BitVec.ofNatLT_eq_ofNat]
  let At (y x : ℕ) := (Address.zero.setLayerAddress (.ofNat 32 y)).setTreeAddress (.ofNat 64 x)
  generalize e : List.foldlM (m := Option) _ _ _ = o
  obtain ⟨x, top, all⟩ : ∃ x, (d = d → x = 0) ∧
      Passed random prf seed (fun x y => y.val < d ∧ IsTree x y) (At (d - 1) x) o := by
    rw [← e, ← Option.bind_some _ (List.foldlM _ · _)]
    refine foldlM_finRange (fun k o => ∃ x, (k = d → x = 0) ∧
      Passed random prf seed (fun x y => y.val < k ∧ IsTree x y) (At (k - 1) x) o) _
      ⟨0, fun _ => rfl, fun s => ⟨fun e => ⟨0, by cases e; rfl, by simp⟩, ?_⟩⟩ ?_
    · rintro ⟨K, rfl, -, z⟩
      rw [show K = 0 from funext₂ fun x y => z x y (by simp)]; rfl
    rintro y o ⟨x₀, -, ih⟩
    have le := trees_le y
    refine ⟨1 <<< ((d - 1 - y) * (h / d)) - 1, fun e => by simp [show d - 1 - y = 0 by omega], ?_⟩
    have := foldlM_finRange (k := 1 <<< ((d - 1 - y) * (h / d))) (fun m => Passed random prf seed
      (fun x y' => y'.val < y ∧ IsTree x y' ∨ x.toNat < m ∧ y' = y) (At y (if m = 0 then x₀ else m - 1))) _
      ((ih.map (·.setLayerAddress (.ofNat 32 y))).congr (by simp) (Address.ext (by simp only [At]; address)))
      fun m o ih => (ih.pass (x := .ofNat 64 m) (y := y) (by simp; omega)).congr
        (by simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega) (Address.ext (by simp only [At]; address))
    rw [Option.bind_map] at this
    exact this.congr (by simp only [IsTree, Nat.one_shiftLeft]; grind) (by simp [Nat.one_shiftLeft])
  simp only [Option.map_eq_map, Option.map_eq_some_iff, all _, top rfl, Fin.is_lt, true_and, Option.some.injEq,
    XMSSMT_keyGen.delayed, BitVec.ofNatLT_eq_ofNat]
  grind

/-- 4.2.2, 4.2.6: if the draws are the strings of `xmss_sk`, then Algorithm 15 and delayed generation give the same
public key and the same signatures. -/
theorem keyGen_delayed (SK_PRF SEED xmss_sk) : ∃ SK,
    XMSSMT_keyGen (some SK_PRF) (some SEED) (fun y x i j => some (xmss_sk x y i)[j]) =
      some (SK, (XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk).2) ∧
    ∀ M idx hM hi, (XMSSMT_sign M {SK with idx} hM hi).2 =
      (XMSSMT_sign M {(XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk).1 with idx} hM hi).2 := by
  let K x y := if IsTree x y then xmss_sk x y else 0
  have top (y) : K 0 y = xmss_sk 0 y := if_yes (Nat.two_pow_pos _) ..
  refine ⟨(XMSSMT_keyGen.delayed SK_PRF SEED K).1, keyGen_eq_some.2 ⟨_, _, K, rfl, rfl, ?_, ?_, ?_⟩, fun M idx hM hi =>
    sign_congr M {(XMSSMT_keyGen.delayed SK_PRF SEED xmss_sk).1 with idx} {(XMSSMT_keyGen.delayed SK_PRF SEED K).1 with idx}
      hM _ rfl rfl ?_ rfl
      fun x y => (if_yes · ..)⟩ <;>
  simp +contextual only [XMSSMT_keyGen.delayed, XMSSMT_keyGen.root, top, K, ↓reduceIte, implies_true]

variable {PK : PublicKey} {SK : PrivateKey} {k : ℕ}

theorem pair_keyGen {random SK_PRF SEED} (e : XMSSMT_keyGen SK_PRF SEED random = some (SK, PK)) :
    Pair SK PK ∧ SK.idx = 0 ∧ getOID PK = OID := by
  obtain ⟨_, _, _, -, -, ⟨⟩, -⟩ := keyGen_eq_some.1 e
  exact ⟨pair_delayed .., rfl, getOID_append ..⟩

/-- The values of the private key for the public key `PK`, after `k` signatures. -/
inductive After (PK : PublicKey) : ℕ → PrivateKey → Prop
  | keyGen {random SK_PRF SEED SK} : XMSSMT_keyGen SK_PRF SEED random = some (SK, PK) → After PK 0 SK
  | sign {k SK M hM hi} : After PK k SK → After PK (k + 1) (XMSSMT_sign M SK hM hi).1

/-- 4.2: signature number `k` in the life of a key is valid and has the index `k`, which is less than `2 ^ h`. -/
theorem After.valid (a : After PK k SK) : SK.idx = k ∧ k ≤ 2 ^ h ∧ ∀ M hM hi,
    XMSSMT_verify (XMSSMT_sign M SK hM hi).2 M PK hM ∧ (getIdx (XMSSMT_sign M SK hM hi).2).toNat = k := by
  have : Pair SK PK ∧ SK.idx = k ∧ k ≤ 2 ^ h := by
    induction a with
    | keyGen e => exact ⟨(pair_keyGen e).1, (pair_keyGen e).2.1, Nat.zero_le _⟩
    | @sign _ _ _ _ hi _ ih => exact ⟨pair_sign ih.1 .., congrArg (· + 1) ih.2.1, ih.2.1 ▸ hi⟩
  exact ⟨this.2.1, this.2.2, fun M hM hi => ⟨XMSSMT_verify_sign this.1 .., this.2.1 ▸ (parts_sign M SK hM hi).1⟩⟩

/-- 4.2: a key makes `2 ^ h` signatures. -/
theorem After.exists {M : Bytes} (hM : fits M.length) : ∃ PK, ∀ k ≤ 2 ^ h, ∃ SK, After PK k SK := by
  refine ⟨(XMSSMT_keyGen.delayed 0 0 0).2, fun k hk => ?_⟩
  induction k with
  | zero => exact (keyGen_delayed 0 0 0).imp fun _ e => .keyGen e.1
  | succ k ih => obtain ⟨SK, a⟩ := ih (by omega); exact ⟨_, a.sign (hM := hM) (hi := a.valid.1 ▸ hk)⟩

/-- 4.2: the numbers of trees on the layers `d - 1`, `d - 2` and 0. -/
theorem isTree_iff (x) (y : Fin d) : (y.val + 1 = d → (IsTree x y ↔ x = 0)) ∧
    (y.val + 2 = d → (IsTree x y ↔ x.toNat < 2 ^ (h / d))) ∧ (y.val = 0 → (IsTree x y ↔ x.toNat < 2 ^ (h - h / d))) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · simp [IsTree, show d - 1 - y = 0 by omega, ← BitVec.toNat_inj]
  · simp [IsTree, show d - 1 - y = 1 by omega]
  · simp [IsTree, e, Nat.sub_mul, d_range.2.2]

/-- 3.1, 4.2.4: a WOTS+ key signs one message. Two indices that choose the same key on layer `j` are equal if `j = 0`,
and otherwise their signatures have the same part for that layer. -/
theorem one_time (M M' : Bytes) (SK : PrivateKey) (i i' : BitVec 64) (hM hM' hi hi') (j : Fin d)
    (e : tree i j = tree i' j ∧ leaf i j = leaf i' j) :
    if j.val = 0 then i = i' else getXMSSSignature (XMSSMT_sign M {SK with idx := i.toNat} hM hi).2 j =
      getXMSSSignature (XMSSMT_sign M' {SK with idx := i'.toNat} hM' hi').2 j := by
  have same : i >>> (j * (h / d)) = i' >>> (j * (h / d)) := by
    have parts (x : BitVec 64) : (x >>> (j * (h / d))).toNat = (tree x j).toNat * 2 ^ (h / d) + leaf x j := by
      rw [tree, leaf, leastSignificant, val_mod, Nat.succ_mul, BitVec.shiftRight_add, BitVec.toNat_ushiftRight _ (h / d),
        Nat.shiftRight_eq_div_pow]
      norm_cast; exact (Nat.div_add_mod' ..).symm
    exact BitVec.eq_of_toNat_eq (by rw [parts, parts, e.1, e.2])
  obtain ⟨_ | j, hj⟩ := j
  · simpa using same
  obtain ⟨X, a⟩ := (parts_sign M {SK with idx := i.toNat} hM hi).2 i rfl
  obtain ⟨Y, b⟩ := (parts_sign M' {SK with idx := i'.toNat} hM' hi').2 i' rfl
  have below : tree i j = tree i' j := same
  rw [if_no j.succ_ne_zero, a, b]
  simp only [signed, root, key, place, below, e.1, e.2]
  congr 1; exact Node_key (by rfl) (by rfl) ..

omit P in
/-- The indices 0 and 1 choose the same key on layer 1. -/
example : let _ := XMSSMT_SHA2_20_2_256; tree 0 1 = tree 1 1 ∧ leaf 0 1 = leaf 1 1 := by decide

omit P in
/-- 4.2.2: the index that follows the last signature fits into `ceil(h / 8)` bytes unless 8 divides `h`. -/
theorem last_index_fits (h : ℕ) : 2 ^ h < 2 ^ (8 * ceilDiv h 8) ↔ ¬8 ∣ h := by
  rw [Nat.pow_lt_pow_iff_right (by omega), ceilDiv]; omega

end XMSSMT
end Standards.Rfc8391
