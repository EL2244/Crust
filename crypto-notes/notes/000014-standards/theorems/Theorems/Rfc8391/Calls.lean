import Mathlib.Data.Nat.Log
import Standards.Rfc8391.Lemmas

/-! RFC 8391, 2.5: each address is used with one input. A result depends on `F`, `H` and the keys and bitmasks from
`SEED` only through one call for each address, since it stays the same when all else about them is changed. -/
namespace Standards.Rfc8391
open Address (Agree)

/-- 2.5: calls at different addresses draw their keys and bitmasks from different inputs of `PRF`. -/
theorem Address.setKeyAndMask_inj {A B : Address} (hA : A.word[7] = 0) (hB : B.word[7] = 0) {i j}
    (e : (A.setKeyAndMask i).bytes = (B.setKeyAndMask j).bytes) : A = B ∧ i = j := by
  have := bytes_injective e
  exact ⟨ext (by address), by address⟩

example : Address.zero = .zero ∧ (1 : BitVec 32) = 1 := Address.setKeyAndMask_inj rfl rfl rfl

section
variable [P : Functions]

/-- 4.1.5: the nodes of height `k` in the L-tree with the leaves `l`. -/
def row (SEED : 𝔹 n) (A : Address) (l : List (𝔹 n)) (k : ℕ) : List (𝔹 n) :=
  (List.range k).foldl (fun l x => level SEED A x 0 l) l

private theorem levels_eq (SEED A x l) :
    levels SEED A x l = (List.range' x (Nat.clog 2 l.length)).foldl (fun l x => level SEED A x 0 l) l := by
  fun_induction levels SEED A x l with
  | case1 x l h ih => rw [ih, length_level, Nat.clog_of_two_le (by omega) h]; rfl
  | case2 x l h => rw [Nat.clog_of_right_le_one (by omega)]; rfl

/-- Algorithm 8: the loop hashes the levels of height `0` to `k - 1`, where `k = ⌈log₂ len⌉` is at most 32. -/
theorem ltree_levels (pk : WOTS.Array) (SEED : 𝔹 n) (A : Address) :
    [ltree pk SEED A] = row SEED A pk.toList (Nat.clog 2 len) ∧ Nat.clog 2 len ≤ 32 := by
  refine ⟨?_, (Nat.clog_le_iff_le_pow (by omega)).2 len_range.2⟩
  rw [ltree_congr SEED (B := A.setTreeIndex (.ofNat 32 0)) (by address), ltree_eq, levels_eq, row,
    List.range_eq_range', Vector.length_toList]

/-- 2.5: functions under which the call of `F` or `H` on the input of an address, with the key and bitmasks of that
address, has the value that it has under those of the set. -/
structure Agreeing (SEED : 𝔹 n) (input : Address → Option Bytes) where
  PRF' (KEY : 𝔹 n) (M : 𝔹 32) : 𝔹 n
  F' (KEY M : 𝔹 n) : 𝔹 n
  H' (KEY : 𝔹 n) (M : 𝔹 (2 * n)) : 𝔹 n
  F_eq {A : Address} {X : 𝔹 n} : A.word[3] = 0 → A.word[7] = 0 → input A = some X.toList →
    F' (PRF' SEED A) (X ^^^ PRF' SEED (A.setKeyAndMask 1)) = F (PRF SEED A) (X ^^^ PRF SEED (A.setKeyAndMask 1))
  H_eq {A : Address} {L R : 𝔹 n} : A.word[3] = 1 ∨ A.word[3] = 2 → A.word[7] = 0 → input A = some (L ++ R).toList →
    H' (PRF' SEED A) (.cast (by omega)
      ((L ^^^ PRF' SEED (A.setKeyAndMask 1)) ++ (R ^^^ PRF' SEED (A.setKeyAndMask 2)))) =
    H (PRF SEED A) (.cast (by omega) ((L ^^^ PRF SEED (A.setKeyAndMask 1)) ++ (R ^^^ PRF SEED (A.setKeyAndMask 2))))

/-- The functions of the parameter set, with these in place of its own. -/
@[reducible] def Agreeing.set {SEED input} (o : Agreeing SEED input) : Functions :=
  {P with PRF := o.PRF', F := o.F', H := o.H'}

/-- The same key, as a key for those functions. -/
abbrev Agreeing.key {SEED input} (o : Agreeing SEED input) {h} (SK : PrivateKey h) :=
  @PrivateKey.mk o.set h SK.idx SK.wots_sk SK.SK_PRF SK.root SK.SEED

/-- The address of type `Y` in the tree that `A` names, with the words `x`, `y`, `z` after the type. -/
private def spot (A : Address) (Y : BitVec 32) (x y z : ℕ) : Address :=
  at' ((A.setType Y).setOTSAddress (.ofNat 32 x)) y z

omit P in
private theorem spot_words (A Y x y z) : (spot A Y x y z).word[3] = Y ∧ (spot A Y x y z).word[7] = 0 ∧
    (spot A Y x y z).setKeyAndMask 0 = spot A Y x y z := by unfold spot at'; address

/-- In the tree that `A` names, `f` gives the inputs. -/
private def Reads (input : Address → Option Bytes) (A : Address) (f : BitVec 32 → ℕ → ℕ → ℕ → Bytes) : Prop :=
  ∀ Y, ∀ x < 2 ^ 32, ∀ y < 2 ^ 32, ∀ z < 2 ^ 32, input (spot A Y x y z) = some (f Y x y z)

/-- The inputs given by a function of the six fields of an address. -/
private def inputs (f : ℕ → BitVec 64 → BitVec 32 → ℕ → ℕ → ℕ → Bytes) (A : Address) : Option Bytes :=
  f A.word[0].toNat (A.word[1] ++ A.word[2]) A.word[3] A.word[4].toNat A.word[5].toNat A.word[6].toNat

omit P in
private theorem reads (f) {l : ℕ} (hl : l < 2 ^ 32) (t) :
    Reads (inputs f) ((Address.zero.setLayerAddress (.ofNat 32 l)).setTreeAddress t) (f l t) := by
  intro Y x hx y hy z hz
  have : t.extractLsb' 32 32 ++ t.extractLsb' 0 32 = t := by ext i hi; simp; grind
  change some (f (l % 2 ^ 32) (t.extractLsb' 32 32 ++ t.extractLsb' 0 32) Y (x % 2 ^ 32) (y % 2 ^ 32) (z % 2 ^ 32)) = _
  simp only [Nat.mod_eq_of_lt, *]

section
variable {SEED : 𝔹 n} {input} (o : Agreeing SEED input) {A : Address} {x : ℕ}

/-- The `s` steps from position `i` in chain `c` of key `x`. -/
private abbrev steps (SEED : 𝔹 n) (A : Address) (x c : ℕ) (X : 𝔹 n) (i s : ℕ) : 𝔹 n :=
  (List.range' i s).foldl (step SEED (((A.setType 0).setOTSAddress (.ofNat 32 x)).setChainAddress (.ofNat 32 c))) X

private theorem steps_same {c X i s}
    (e : ∀ j < s, input (spot A 0 x c (i + j)) = some (steps SEED A x c X i j).toList) :
    @steps o.set SEED A x c X i s = steps SEED A x c X i s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [steps, List.range'_concat, List.foldl_append, Nat.one_mul] at ih ⊢
    rw [ih fun j _ => e j (by omega)]
    have := o.F_eq (spot_words ..).1 (spot_words ..).2.1 (e s (by omega))
    rwa [← (spot_words A 0 x c (i + s)).2.2, show ∀ B : Address, (B.setKeyAndMask 0).setKeyAndMask 1 = B.setKeyAndMask 1
      from fun _ => by address] at this

private theorem hash_same {Y y z} {L R : 𝔹 n} (hY : Y = 1 ∨ Y = 2) (e : input (spot A Y x y z) = some (L ++ R).toList) :
    @RAND_HASH o.set L R SEED (spot A Y x y z) = RAND_HASH L R SEED (spot A Y x y z) := by
  have again (B : Address) : (B.setKeyAndMask 1).setKeyAndMask 2 = B.setKeyAndMask 2 := by address
  simp only [RAND_HASH, (spot_words ..).2.2, again]
  exact o.H_eq ((spot_words ..).1.symm ▸ hY) (spot_words ..).2.1 e

/-- Nodes `2 i` and `2 i + 1` of a level. -/
private def pair (l : List (𝔹 n)) (i : ℕ) : Bytes := ((l.drop (2 * i)).take 2).flatMap (·.toList)

private theorem level_same {y z l} (e : ∀ i, 2 * i < l.length → input (spot A 1 x y (z + i)) = some (pair l i)) :
    @level o.set SEED ((A.setType 1).setLTreeAddress (.ofNat 32 x)) y z l =
      level SEED ((A.setType 1).setLTreeAddress (.ofNat 32 x)) y z l := by
  fun_induction level SEED _ y z l with
  | case1 z L R rest ih =>
    rw [@level.eq_1 o.set, ih fun i hi => by
      rw [Nat.add_right_comm]; exact e (i + 1) (by simp; omega)]
    exact congrArg (· :: _) (hash_same o (.inl rfl) (by simpa [pair] using e 0 (by simp)))
  | case2 _ l h => exact @level.eq_2 o.set _ _ _ _ _ h

private theorem ltree_same {pk : WOTS.Array} (e : ∀ y < 2 ^ 32, ∀ z < 2 ^ 32, input (spot A 1 x y z) =
      some (pair (row SEED ((A.setType 1).setLTreeAddress (.ofNat 32 x)) pk.toList y) z)) :
    @ltree o.set pk SEED ((A.setType 1).setLTreeAddress (.ofNat 32 x)) =
      ltree pk SEED ((A.setType 1).setLTreeAddress (.ofNat 32 x)) := by
  generalize hB : (A.setType 1).setLTreeAddress (.ofNat 32 x) = B at *
  have succ [Functions] (S l k) : row S B l (k + 1) = level S B k 0 (row S B l k) := by simp [row, List.range_succ]
  have short (k) : (row SEED B pk.toList k).length ≤ 2 ^ 32 := by
    induction k with
    | zero => simpa [row] using len_range.2
    | succ k ih => rw [succ, length_level]; omega
  have same (k) (hk : k ≤ 32) : @row o.set SEED B pk.toList k = row SEED B pk.toList k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [@succ o.set, succ, ih (by omega)]; subst hB
      exact level_same o fun i hi => by have := short k; rw [Nat.zero_add, e k (by omega) i (by omega)]
  rw [← List.singleton_inj, (@ltree_levels o.set ..).1, (ltree_levels ..).1]
  exact same _ (ltree_levels pk SEED B).2
end
end

/-! ## Key generation and signing -/

section
variable [P : Functions] {h : ℕ} [Height h]

/-- The input at each address in the tree of one key. -/
private def honest (wots_sk : Fin (2 ^ h) → WOTS.Array) (SEED : 𝔹 n) (A : Address) (Y : BitVec 32) (x y z : ℕ) :
    Bytes :=
  if Y = 2 then
    if hz : (z + 1) * 2 ^ (y + 1) ≤ 2 ^ h then
      let SK := ⟨0, wots_sk, SEED, SEED, SEED⟩
      (Node SK A y (2 * z) (children hz).1 ++ Node SK A y (2 * z + 1) (children hz).2).toList
    else []
  else if hx : x < 2 ^ h then
    if Y = 1 then
      let pk := WOTS_genPK (wots_sk ⟨x, hx⟩) SEED ((A.setType 0).setOTSAddress (.ofNat 32 x))
      pair (row SEED ((A.setType 1).setLTreeAddress (.ofNat 32 x)) pk.toList y) z
    else if hy : y < len then steps SEED A x y (wots_sk ⟨x, hx⟩)[y] 0 z else []
  else []

variable {SK : PrivateKey h} {input} (o : Agreeing SK.SEED input) {A : Address}
  (e : Reads input A (honest SK.wots_sk SK.SEED A))
include e

private theorem chain_same (x : Fin (2 ^ h)) (c : Fin len) {s} (hs : s < w) :
    @steps o.set SK.SEED A x c (SK.wots_sk x)[c] 0 s = steps SK.SEED A x c (SK.wots_sk x)[c] 0 s := by
  have := two_pow_height h; have := len_range; have := lg_w w
  exact steps_same o fun j _ => by
    rw [e 0 x (by omega) c (by omega) _ (by omega), honest, if_no (by decide), dif_yes x.isLt, if_no (by decide),
      dif_yes c.isLt, Nat.zero_add]; rfl

private theorem Node_same (y z hz) : @Node o.set h (o.key SK) A y z hz = Node SK A y z hz := by
  have := two_pow_height h
  induction y generalizing z with
  | zero =>
    have pk : @WOTS_genPK o.set.toWOTS (SK.wots_sk ⟨z, by omega⟩) SK.SEED ((A.setType 0).setOTSAddress (.ofNat 32 z)) =
        WOTS_genPK (SK.wots_sk ⟨z, by omega⟩) SK.SEED ((A.setType 0).setOTSAddress (.ofNat 32 z)) := by
      simp only [WOTS_genPK, get_chain, BitVec.ofNatLT_eq_ofNat]
      exact congrArg _ (funext fun c => chain_same o e ⟨z, by omega⟩ c (by have := lg_w w; omega))
    rw [@Node.eq_1 o.set, Node, pk]
    exact ltree_same o fun y hy i hi => by
      rw [e 1 z (by omega) y hy i hi, honest, if_no (by decide), dif_yes (show z < 2 ^ h by omega), if_yes rfl]
  | succ y ih =>
    have := Nat.le_mul_of_pos_right (z + 1) (Nat.two_pow_pos (y + 1))
    have := Nat.le_mul_of_pos_left (2 ^ (y + 1)) (show 0 < z + 1 by omega)
    have := (y + 1).lt_two_pow_self
    rw [@Node.eq_2 o.set, Node, ih, ih, show at' (A.setType 2) y z = spot A 2 0 y z by unfold spot at'; address]
    refine hash_same o (.inr rfl) ?_
    rw [e 2 0 (by omega) y (by omega) z (by omega), honest, if_yes rfl, dif_yes hz]
    simp only [Node_key (SK := SK) (SK' := ⟨0, SK.wots_sk, SK.SEED, SK.SEED, SK.SEED⟩) rfl rfl]

private theorem treeSig_same (M' i) : @treeSig h _ o.set M' (o.key SK) i A = treeSig M' SK i A := by
  have auth : @buildAuth h _ o.set (o.key SK) i A = buildAuth SK i A := Vector.ext fun j hj => by
    rw [@getElem_buildAuth o.set, getElem_buildAuth, Node_same o e]
  simp only [treeSig, auth, WOTS_sign, get_chain, BitVec.ofNatLT_eq_ofNat]
  exact congrArg (fun f => Vector.flatten (Vector.ofFn f ++ buildAuth SK i A))
    (funext fun c => chain_same o e i c (Fin.isLt _))
end

/-- The parameter set of XMSS with these functions in place of its own. -/
@[reducible] def Agreeing.xmss [P : XMSS] {SEED input} (o : Agreeing SEED input) : XMSS :=
  {P with toFunctions := o.set}

/-- 2.5: under one key of XMSS, each address has one input in key generation and in all signatures. Signing also
takes `r` from `PRF`, under the key `SK_PRF`. -/
theorem XMSS.one_input_sign [P : XMSS] (SK : PrivateKey P.h) : ∃ input, ∀ o : Agreeing SK.SEED input,
    let K := XMSS_keyGen.delayed SK.wots_sk SK.SK_PRF SK.SEED
    @XMSS_keyGen.delayed o.xmss SK.wots_sk SK.SK_PRF SK.SEED = (o.key K.1, K.2) ∧
    (o.PRF' SK.SK_PRF = PRF SK.SK_PRF → ∀ idx M hM hi,
      (@XMSS_sign o.xmss M (o.key {SK with idx}) hM hi).2 = (XMSS_sign M {SK with idx} hM hi).2) := by
  refine ⟨inputs fun _ _ => honest SK.wots_sk SK.SEED .zero, fun o => ?_⟩
  have e : Reads _ .zero _ := reads (fun _ _ => honest SK.wots_sk SK.SEED .zero) (l := 0) (by omega) 0
  refine ⟨?_, fun r idx M hM hi => ?_⟩
  · simp only [XMSS_keyGen.delayed, get_treeHash_root]
    exact congrArg (fun root => (o.key {SK with idx := 0, root}, (bytesBE (n := 4) P.OID ++ root ++ SK.SEED :)))
      (Node_same (SK := {SK with idx := 0, root := toByte 0 n}) o e ..)
  · simp only [XMSS_sign, show @PRF o.xmss.toWOTS SK.SK_PRF = PRF SK.SK_PRF from r]
    exact congrArg (_ ++ ·) (treeSig_same (SK := {SK with idx := idx + 1}) o e ..)

section
variable [P : XMSSMT]
open XMSSMT

/-- The parameter set of XMSS^MT with these functions in place of its own, and the same key for it. -/
@[reducible] def Agreeing.xmssmt {SEED input} (o : Agreeing SEED input) : XMSSMT := {P with toFunctions := o.set}
abbrev Agreeing.keyMT {SEED input} (o : Agreeing SEED input) (SK : XMSSMT.PrivateKey) :=
  @XMSSMT.PrivateKey.mk o.xmssmt SK.idx SK.xmss_sk SK.SK_PRF SK.root SK.SEED

/-- 2.5: under one key of XMSS^MT, each address has one input in key generation and in all signatures. -/
theorem XMSSMT.one_input_sign (SK : XMSSMT.PrivateKey) : ∃ input, ∀ o : Agreeing SK.SEED input,
    let K := XMSSMT_keyGen.delayed SK.SK_PRF SK.SEED SK.xmss_sk
    @XMSSMT_keyGen.delayed o.xmssmt SK.SK_PRF SK.SEED SK.xmss_sk = (o.keyMT K.1, K.2) ∧
    (o.PRF' SK.SK_PRF = PRF SK.SK_PRF → ∀ idx M hM hi,
      (@XMSSMT_sign o.xmssmt M (o.keyMT {SK with idx}) hM hi).2 = (XMSSMT_sign M {SK with idx} hM hi).2) := by
  have := d_range
  let f (l t) := if hl : l < d then
    honest (SK.xmss_sk t ⟨l, hl⟩) SK.SEED ((Address.zero.setLayerAddress (.ofNat 32 l)).setTreeAddress t)
    else fun _ _ _ _ => []
  have e (l hl t) := (show f l t = _ from dif_yes hl ..) ▸ reads f (l := l) (by omega) t
  refine ⟨inputs f, fun o => ⟨?_, fun r i M hM hi => ?_⟩⟩
  · simp only [XMSSMT_keyGen.delayed, XMSSMT_keyGen.root, get_treeHash_root, BitVec.ofNatLT_eq_ofNat]
    exact congrArg (fun root => (o.keyMT {SK with idx := 0, root}, (bytesBE (n := 4) P.OID ++ root ++ SK.SEED :)))
      (Node_same (SK := ⟨0, SK.xmss_sk 0 ⟨d - 1, by omega⟩, SK.SK_PRF, toByte 0 n, SK.SEED⟩) o (e _ _ _) ..)
  replace r : @PRF o.xmssmt.toWOTS SK.SK_PRF = PRF SK.SK_PRF := r
  have := two_pow_n
  have : 2 ^ h ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) P.layers.2.1
  have : 2 ^ h ≤ 2 ^ (8 * ceilDiv h 8) := Nat.pow_le_pow_right (by omega) (by unfold ceilDiv; omega)
  obtain ⟨idx, Sig, e₁, all⟩ := sign_eq M {SK with idx := i} hM hi
  obtain ⟨idx', Sig', e₂, all'⟩ := @sign_eq o.xmssmt M (o.keyMT {SK with idx := i}) hM hi
  obtain rfl : idx = idx' := BitVec.eq_of_toNat_eq (e₁.trans e₂.symm)
  replace hi : i < 2 ^ h := hi
  obtain ⟨s, all⟩ := all (show i < _ by omega) (show i < _ by omega) (by omega) (show i < _ by omega)
  obtain ⟨s', all'⟩ := all' (show i < _ by omega) (show i < 2 ^ (8 * n) by omega) (by omega)
    (show i < 2 ^ (8 * ceilDiv h 8) by omega)
  have : Sig' = Sig := Vector.ext fun j hj => by
    rw [all, all']
    refine .trans (congrArg (@treeSig _ _ o.set · _ _ _) ?_) (treeSig_same (SK := key _ idx j hj) o (e j hj _) ..)
    cases j
    · simp only [signed, r]; rfl
    · exact Node_same (SK := key _ idx _ _) o (e _ _ _) ..
  simp only [s, s', this, r]; rfl
end

/-! ## Verification -/

section
variable [P : Functions] {h : ℕ} [Height h]

/-- The node of height `k` on the path from leaf `i`. -/
private def climb (SEED : 𝔹 n) (A : Address) (auth : Vector (𝔹 n) h) (i : ℕ) (leaf : 𝔹 n) : (k : ℕ) → k ≤ h → 𝔹 n
  | 0, _ => leaf
  | k + 1, hk =>
    let node := climb SEED A auth i leaf k (by omega)
    if i / 2 ^ k % 2 = 0 then RAND_HASH node auth[k] SEED (spot A 2 0 k (i / 2 ^ (k + 1)))
    else RAND_HASH auth[k] node SEED (spot A 2 0 k (i / 2 ^ (k + 1)))

private theorem rootFromSig_eq (i sig) (auth : Vector (𝔹 n) h) (M' SEED A) : XMSS_rootFromSig i sig auth M' SEED A =
    climb SEED A auth i.toNat (ltree (WOTS_pkFromSig M' sig ((A.setType 0).setOTSAddress i) SEED) SEED
      ((A.setType 1).setLTreeAddress i)) h le_rfl := by
  simp only [XMSS_rootFromSig, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    BitVec.ofNatLT_eq_ofNat, Address.setType_again]
  generalize ltree _ _ _ = leaf
  refine (foldl_finRange (fun k (r : Address × 𝔹 n) => (∃ x, r.1 = spot A 2 0 x (i.toNat / 2 ^ k)) ∧
    ∀ hk, r.2 = climb SEED A auth i.toNat leaf k hk) _ ⟨⟨0, ?_⟩, fun _ => rfl⟩ ?_).2 le_rfl
  · simp only [spot, at', Nat.pow_zero, Nat.div_one, BitVec.ofNat_toNat, BitVec.setWidth_eq]; address
  rintro k ⟨_, _⟩ ⟨⟨x, rfl⟩, e⟩
  obtain rfl := e (by omega)
  have lt : i.toNat / 2 ^ k.val < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.isLt
  simp only [spot, climb, at'_setHeight, at'_index, Fin.getElem_fin, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  split <;> simp only [half_even lt, half_odd lt, at'_setIndex, ne_eq, not_false_eq_true, *] <;>
    exact ⟨⟨_, rfl⟩, fun _ => trivial⟩

/-- The input at each address in Algorithm 13. -/
private def received (i : BitVec 32) (sig : WOTS.Array) (auth : Vector (𝔹 n) h) (M' SEED : 𝔹 n) (A : Address)
    (Y : BitVec 32) (_ y z : ℕ) : Bytes :=
  let pk := WOTS_pkFromSig M' sig ((A.setType 0).setOTSAddress i) SEED
  if Y = 2 then
    if hy : y < h then
      let node := climb SEED A auth i.toNat (ltree pk SEED ((A.setType 1).setLTreeAddress i)) y (by omega)
      (if i.toNat / 2 ^ y % 2 = 0 then node ++ auth[y] else auth[y] ++ node).toList
    else []
  else if Y = 1 then pair (row SEED ((A.setType 1).setLTreeAddress i) pk.toList y) z
  else if hy : y < len then
    steps SEED A i.toNat y sig[y] (baseWithChecksum M')[y] (z - (baseWithChecksum M')[y]) else []

private theorem rootFromSig_same {SEED input} (o : Agreeing SEED input) {i sig M' A} {auth : Vector (𝔹 n) h}
    (e : Reads input A (received i sig auth M' SEED A)) :
    @XMSS_rootFromSig h _ o.set i sig auth M' SEED A = XMSS_rootFromSig i sig auth M' SEED A := by
  have := len_range; have := lg_w w; have := Height.le (h := h)
  obtain ⟨x, hx, rfl⟩ : ∃ x < 2 ^ 32, i = .ofNat 32 x := ⟨i.toNat, i.isLt, by simp⟩
  have index : (BitVec.ofNat 32 x).toNat = x := Nat.mod_eq_of_lt hx
  have pk : @WOTS_pkFromSig o.set.toWOTS M' sig ((A.setType 0).setOTSAddress (.ofNat 32 x)) SEED =
      WOTS_pkFromSig M' sig ((A.setType 0).setOTSAddress (.ofNat 32 x)) SEED := by
    simp only [WOTS_pkFromSig, get_chain, BitVec.ofNatLT_eq_ofNat]
    refine congrArg _ (funext fun c => steps_same o (i := (baseWithChecksum M')[c]) fun j hj => ?_)
    replace hj : j < w - 1 - (baseWithChecksum M')[c] := hj
    rw [e 0 x hx c (by omega) _ (by omega), received, if_no (by decide), if_no (by decide),
      dif_yes (show c.val < len from c.isLt), index]
    simp only [Fin.getElem_fin, Nat.add_sub_cancel_left]
  rw [@rootFromSig_eq o.set, rootFromSig_eq, pk, ltree_same o fun y hy z hz => by
    rw [e 1 x hx y hy z hz, received, if_no (by decide), if_yes rfl]]
  generalize hl : ltree _ _ _ = leaf
  suffices ∀ k hk, @climb o.set h SEED A auth _ leaf k hk = climb SEED A auth _ leaf k hk from this ..
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have := e 2 0 (by omega) k (by omega) _ ((Nat.div_le_self _ (2 ^ (k + 1))).trans_lt (BitVec.isLt (.ofNat 32 x)))
    rw [received, if_yes rfl, dif_yes (show k < h from hk), hl] at this
    rw [@climb.eq_2 o.set, climb, ih]
    split <;> rename_i odd <;> exact hash_same o (.inr rfl) (by simpa only [odd, ↓reduceIte] using this)
end

/-- 2.5: in each verification of XMSS, each address has one input. -/
theorem XMSS.one_input_verify [P : XMSS] (Sig : XMSS.Signature) (M : Bytes) (PK : PublicKey) (hM : fits M.length) :
    ∃ input, ∀ o : Agreeing (getSEED PK) input, @XMSS_verify o.xmss Sig M PK hM = XMSS_verify Sig M PK hM := by
  have := two_pow_n
  let Sig' := part Sig (4 + n) ((len + P.h) * n)
  let M' := H_msg ((part Sig 4 n ++ getRoot PK ++ toByte (toInt (part Sig 0 4)).toNat n).cast (by omega)) M hM
  let f (_ : ℕ) (_ : BitVec 64) :=
    received (toInt (part Sig 0 4)) (getSig_ots Sig') (getAuth Sig') M' (getSEED PK) .zero
  exact ⟨inputs f, fun o => congrArg (fun node => decide (node = getRoot PK))
    (rootFromSig_same (A := .zero) o (reads f (l := 0) (by omega) 0))⟩

section
variable [P : XMSSMT]
open XMSSMT

/-- What a verifier takes as signed on layer `j`: the digest, or the root that it computed on the layer below. -/
private def candidate (Sig : XMSSMT.Signature) (M' SEED : 𝔹 n) : (j : ℕ) → j ≤ d → 𝔹 n
  | 0, _ => M'
  | j + 1, hj =>
    XMSS_rootFromSig (.ofNat 32 (leaf (getIdx Sig) j)) (getSig_ots (getXMSSSignature Sig j))
      (getAuth (getXMSSSignature Sig j)) (candidate Sig M' SEED j (by omega)) SEED (place (getIdx Sig) j)

private theorem verify_eq (Sig M PK hM h₁ h₂) : XMSSMT_verify Sig M PK hM = decide (candidate Sig
    (H_msg ((getR Sig ++ getRoot PK ++ toByte (getIdx Sig).toNat n h₁).cast h₂) M hM) (getSEED PK) d le_rfl =
      getRoot PK) := by
  have := d_range
  simp only [XMSSMT_verify, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    BitVec.ofNatLT_eq_ofNat]
  generalize H_msg _ M hM = M'
  congr 2
  refine Exists.elim (foldl_between (fun j (s : Address × Fin _ × BitVec 64 × _ × 𝔹 n) =>
    ∃ k, j = k + 1 ∧ s.1 = place (getIdx Sig) k ∧ s.2.2.1 = tree (getIdx Sig) k ∧
      ∀ i hi, i = j → s.2.2.2.2 = candidate Sig M' (getSEED PK) i hi)
    _ (a := 1) (b := d - 1) (by omega) ?_ ?_) fun k h => h.2.2.2 d le_rfl (by omega)
  · simp only [tree_zero, place_zero, leaf_zero]
    exact ⟨0, rfl, rfl, rfl, fun _ _ e => by subst e; rfl⟩
  · rintro _ hj ⟨_, _, _, _, _⟩ ⟨k, rfl, rfl, rfl, e⟩
    obtain rfl := e (k + 1) (by omega) rfl
    simp only [tree_succ _ (show k + 1 < d by omega), place_succ, leaf_succ]
    exact ⟨k + 1, rfl, rfl, rfl, fun _ _ e => by subst e; rfl⟩

/-- 2.5: in each verification of XMSS^MT, each address has one input. -/
theorem XMSSMT.one_input_verify (Sig : XMSSMT.Signature) (M : Bytes) (PK : PublicKey) (hM : fits M.length) :
    ∃ input, ∀ o : Agreeing (getSEED PK) input, @XMSSMT_verify o.xmssmt Sig M PK hM = XMSSMT_verify Sig M PK hM := by
  have := d_range; have := two_pow_n
  let M' := H_msg ((getR Sig ++ getRoot PK ++ toByte (getIdx Sig).toNat n).cast (by omega)) M hM
  let f (l) (_ : BitVec 64) := if hl : l < d then
    received (.ofNat 32 (leaf (getIdx Sig) l)) (getSig_ots (getXMSSSignature Sig l)) (getAuth (getXMSSSignature Sig l))
      (candidate Sig M' (getSEED PK) l (by omega)) (getSEED PK) (place (getIdx Sig) l)
    else fun _ _ _ _ => []
  have e (l hl t) := (show f l t = _ from dif_yes hl ..) ▸ reads f (l := l) (by omega) t
  refine ⟨inputs f, fun o => ?_⟩
  have all (j hj) : @candidate o.xmssmt Sig M' (getSEED PK) j hj = candidate Sig M' (getSEED PK) j hj := by
    induction j with
    | zero => rfl
    | succ j ih => rw [@candidate.eq_2 o.xmssmt, ih]; exact rootFromSig_same o (e j hj _)
  exact (@verify_eq o.xmssmt ..).trans ((congrArg (fun node => decide (node = getRoot PK)) (all d le_rfl)).trans
    (verify_eq ..).symm)
end

/-! ## Witnesses, and chains for which the statement fails -/

/-- The functions of the set agree with themselves, and meet the condition on `SK_PRF`. -/
example [Functions] (SEED input SK_PRF) : ∃ o : Agreeing SEED input, o.PRF' SK_PRF = PRF SK_PRF :=
  ⟨⟨PRF, F, H, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, rfl⟩

/-- There are messages that fit and keys with an index left. -/
example : (∃ (P : XMSS) (M : Bytes) (SK : PrivateKey P.h), fits M.length ∧ SK.idx < 2 ^ P.h) ∧
    ∃ (P : XMSSMT) (M : Bytes) (SK : XMSSMT.PrivateKey), fits M.length ∧ SK.idx < 2 ^ P.h :=
  ⟨let P := XMSS_SHAKE_10_256; ⟨P, [], ⟨0, fun _ => 0, 0, 0, 0⟩, trivial, Nat.two_pow_pos _⟩,
    let P := XMSSMT_SHAKE_20_2_256; ⟨P, [], ⟨0, fun _ _ _ => 0, 0, 0, 0⟩, trivial, Nat.two_pow_pos _⟩⟩

/-- The address of hash `j` in the first chain. -/
private abbrev hash (j : BitVec 32) : Address := Address.zero.setHashAddress j

/-- Two steps of that chain, where the second takes its key from hash address `a` and its bitmask from `b`. -/
private def twoSteps [WOTS] (a b : BitVec 32) (X SEED : 𝔹 n) : 𝔹 n :=
  let tmp := F (PRF SEED (hash 0)) (X ^^^ PRF SEED ((hash 0).setKeyAndMask 1))
  F (PRF SEED (hash a)) (tmp ^^^ PRF SEED ((hash b).setKeyAndMask 1))

/-- With `a = b = 1` this is Algorithm 2, and each address has one input. -/
example [Functions] (X SEED) : chain X 0 2 SEED .zero = some (twoSteps 1 1 X SEED) ∧
    ∃ input, ∀ o : Agreeing SEED input, @twoSteps o.set.toWOTS 1 1 X SEED = twoSteps 1 1 X SEED :=
  ⟨by rw [chain_eq (by have := lg_w w; omega)]; rfl,
    fun A => some (if A.word[6] = 0 then X else step SEED .zero X 0).toList, fun o =>
      (congrArg (fun tmp => o.F' _ (tmp ^^^ _)) (o.F_eq rfl rfl rfl)).trans (o.F_eq rfl rfl rfl)⟩

/-- Functions under which the key of a call is its address and `F` returns the masked input. -/
@[reducible] private def plain : Functions := {SHAKE_256 with PRF _ M := M, F _ M := M}

private theorem xor_cancel {k} (X Y : 𝔹 k) : X ^^^ Y ^^^ Y = X := by
  ext1 i hi
  change (Vector.zipWith _ (Vector.zipWith _ X Y) Y)[i] = _
  simp [BitVec.xor_assoc]

private theorem zero_xor {k} (X : 𝔹 k) : 0 ^^^ X = X := by
  ext1 i hi
  change (Vector.zipWith _ 0 X)[i] = _
  simp

attribute [local instance] plain

/-- A chain that does not set the hash address has two inputs at one address. -/
example : ¬ ∃ input, ∀ o : Agreeing 0 input, @twoSteps o.set.toWOTS 0 0 0 0 = twoSteps 0 0 0 0 := by
  rintro ⟨input, e⟩
  let BM := ((hash 0).setKeyAndMask 1).bytes
  let F' (X K M : 𝔹 32) := if K = (hash 0).bytes ∧ M = X ^^^ BM then .replicate 32 1 else M
  have other (X) (ne : input (hash 0) ≠ some X.toList) :
      @twoSteps {plain.toWOTS with F := F' X} 0 0 0 0 = twoSteps 0 0 0 0 := by
    refine e ⟨fun _ M => M, F' X, H, fun {A Y} _ _ hY => if_no ?_ .., fun _ _ _ => rfl⟩
    rintro ⟨hA, hX⟩
    obtain rfl := Address.bytes_injective hA
    exact ne (by rw [hY, ← xor_cancel X BM, ← hX, xor_cancel])
  by_cases h : input (hash 0) = some (0 : 𝔹 32).toList
  · exact absurd (other BM (by rw [h]; decide +kernel)) (by decide +kernel)
  · exact absurd (other 0 h) (by decide +kernel)

/-- A chain that takes the bitmask of its first step again is changed by a change of the second bitmask. -/
example : ¬ ∃ input, ∀ o : Agreeing 0 input, @twoSteps o.set.toWOTS 1 0 0 0 = twoSteps 1 0 0 0 := by
  rintro ⟨input, e⟩
  let BM := ((hash 1).setKeyAndMask 1).bytes
  have mask {A : Address} (hA : A.word[7] = 0) (i) (h : A = hash 1 → i ≠ 1) : (A.setKeyAndMask i).bytes ≠ BM :=
    fun e => (Address.setKeyAndMask_inj hA rfl e).elim h
  have key {A : Address} (hA : A.word[7] = 0) : A.bytes ≠ BM := fun e => by cases Address.bytes_injective e; cases hA
  let PRF' (X _ M : 𝔹 32) := if M = BM then X else M
  let F' (X K M : 𝔹 32) := if K ≠ (hash 1).bytes then M else if M = 0 then .replicate 32 1 else M ^^^ X ^^^ BM
  have other (X) (ne : input (hash 1) ≠ some X.toList) :
      @twoSteps {plain.toWOTS with PRF := PRF' X, F := F' X} 1 0 0 0 = twoSteps 1 0 0 0 := by
    refine e ⟨PRF' X, F' X, H, fun {A Y} _ hA hY => ?_, fun {A L R} hY hA _ => ?_⟩
    · by_cases h : A = hash 1
      · subst h
        have : Y ^^^ X ≠ 0 := fun e => ne (by rw [hY, ← xor_cancel Y X, e, zero_xor])
        simp only [PRF', F', key hA, BM, this, xor_cancel, ↓reduceIte, ne_eq, not_true]; rfl
      · simp only [PRF', F', key hA, mask hA 1 (absurd · h), mt Address.bytes_injective h, ↓reduceIte, ne_eq,
          not_false_eq_true]; rfl
    · have h : A ≠ hash 1 := by rintro rfl; revert hY; decide
      simp only [PRF', key hA, mask hA _ (absurd · h), ↓reduceIte]; rfl
  by_cases h : input (hash 1) = some (0 : 𝔹 32).toList
  · exact absurd (other (.replicate 32 1) (by rw [h]; decide +kernel)) (by decide +kernel)
  · exact absurd (other 0 h) (by decide +kernel)

end Standards.Rfc8391
