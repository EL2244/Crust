import Standards.Fips180.Fast
import Standards.Fips202.Fast

/-!
# RFC 8391, XMSS: eXtended Merkle Signature Scheme (May 2018), second text

With the verified errata. In the notation of 2.2 and 2.3, `lg` is `Nat.log2`, `floor(a / b)` is `a / b`,
`ceil(a / b)` is `ceilDiv a b`, `||` is `++`, and `<<`, `>>`, `AND`, `XOR` are `<<<`, `>>>`, `&&&`, `^^^`.
An address is passed by value. The parameters that the text includes implicitly are classes, and the height of
a tree is in the type of its key.
-/
namespace Standards.Rfc8391Second

/-! ## 2 Notation -/

/-- 2.1: a string of `n` bytes. -/
abbrev Str (n : Nat) := Vector Byte n

/-- 2.4. -/
def toByte (x y : Nat) (h : x < 2 ^ (8 * y) := by bound) : Str y := bytesBE (.ofNatLT x h)

theorem lt_pow {x a b : Nat} (hx : x < 2 ^ a) (hab : a ≤ b) : x < 2 ^ b :=
  Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hab)

/-- 2.3: the `k` bytes of `X` from position `i`. -/
def part {m : Nat} (X : Str m) (i k : Nat) (h : i + k ≤ m := by bound) : Str k := .ofFn fun j => X[i + j.val]

/-- 2.5. -/
abbrev Address := Str 32

namespace Address

/-- 2.5: writes `x` into the field of `k` words that begins at word `i`. -/
def setField (ADRS : Address) (i k x : Nat) (h : x < 2 ^ (8 * (4 * k))) : Address :=
  let X := toByte x (4 * k)
  .ofFn fun j => if h : 4 * i ≤ j.val ∧ j.val < 4 * i + 4 * k then X[j.val - 4 * i] else ADRS[j]

/-- 2.5: the unsigned integer in word `i`. -/
def getWord (ADRS : Address) (i : Fin 8) : Fin (2 ^ 32) :=
  natOfBytesBE (part ADRS (4 * i.val) 4) mod (2 ^ 32)

variable (ADRS : Address) (x : Nat)

/-- 2.5, 2.7. -/
def setLayerAddress (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 0 1 x h
def setTreeAddress (h : x < 2 ^ 64 := by bound) : Address := setField ADRS 1 2 x h
def setType (h : x < 2 ^ 32 := by bound) : Address := setField (setField ADRS 3 1 x h) 4 4 0 (by decide)
def setOTSAddress (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 4 1 x h
def setChainAddress (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 5 1 x h
def setHashAddress (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 6 1 x h
def setLTreeAddress (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 4 1 x h
def setTreeHeight (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 5 1 x h
def setTreeIndex (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 6 1 x h
def setKeyAndMask (h : x < 2 ^ 32 := by bound) : Address := setField ADRS 7 1 x h
def getTreeHeight : Fin (2 ^ 32) := getWord ADRS 5
def getTreeIndex : Fin (2 ^ 32) := getWord ADRS 6

end Address
open Address

/-- Algorithm 1: the loop, where `consumed` and `out` are always equal and are one variable. The bits read so
far are those consumed and those left in `total`. -/
def base_w.loop (X : Bytes) (w out_len : Nat) (hX : (w = 4 ∨ w = 16) ∧ out_len ≤ 8 * X.length / w.log2)
    («in» out total bits : Nat) (basew : Vector (Fin w) out)
    (h : out ≤ out_len ∧ 8 * «in» = out * w.log2 + bits ∧ w.log2 ∣ bits) : Vector (Fin w) out_len :=
  if _ : out < out_len then
    have lg : w.log2 = 2 ∨ w.log2 = 4 := by rcases hX.1 with rfl | rfl <;> decide
    let next (total «in» bits : Nat) (h : 8 * «in» = out * w.log2 + bits ∧ w.log2 ∣ bits ∧ 0 < bits) :=
      let bits := bits - w.log2
      loop X w out_len hX «in» (out + 1) total bits
        (basew.push ⟨(total >>> bits) &&& (w - 1), Nat.lt_of_le_of_lt Nat.and_le_right (by omega)⟩)
        (by rcases lg with e | e <;> simp +zetaDelta only [e] at h ⊢ <;> omega)
    if _ : bits = 0 then
      next (X[«in»]'(by rcases lg with e | e <;> rw [e] at h hX <;> omega)).toNat («in» + 1) 8
        (by rcases lg with e | e <;> rw [e] at h ⊢ <;> omega)
    else next total «in» bits (by omega)
  else basew.cast (by omega)
termination_by out_len - out

/-- Algorithm 1. -/
def base_w (X : Bytes) (w out_len : Nat) (h : (w = 4 ∨ w = 16) ∧ out_len ≤ 8 * X.length / w.log2 := by bound) :
    Vector (Fin w) out_len :=
  base_w.loop X w out_len h 0 0 0 0 #v[] (by simp)

/-! ## 3 WOTS+ -/

/-- 3.1.1. -/
class Winternitz where
  n : Nat
  w : Nat
  n_pos : 0 < n
  w_mem : w = 4 ∨ w = 16

export Winternitz (n w n_pos w_mem)

instance [Winternitz] : NeZero w.log2 := ⟨by rcases w_mem with e | e <;> rw [e] <;> decide⟩

/-- 3.1.1. -/
def len_1 [Winternitz] : Nat := ceilDiv (8 * n) w.log2
def len_2 [Winternitz] : Nat := (len_1 * (w - 1)).log2 / w.log2 + 1
def len [Winternitz] : Nat := len_1 + len_2

/-- 3.1.1.1. The chains have addresses, and the checksum fits in its bytes (erratum 8534). -/
class WOTS extends Winternitz where
  F : (KEY M : Str n) → Str n
  PRF : (KEY : Str n) → (M : Str 32) → Str n
  len_le : len ≤ 2 ^ 32
  len_2_bits : len_2 * w.log2 % 8 ≠ 0

export WOTS (F PRF len_le len_2_bits)

section
variable [WOTS]

/-- 3.1.3, 3.1.4, 3.1.5: a private key, a public key or a signature of WOTS+. -/
abbrev Chains := Vector (Str n) len

/-- Algorithm 2. NULL is `none`. -/
def chain (X : Str n) (i s : Nat) (SEED : Str n) (ADRS : Address) : Option (Str n) :=
  if _ : s = 0 then some X
  else if _ : i + s > w - 1 then none
  else do
    let tmp ← chain X i (s - 1) SEED ADRS
    let ADRS := ADRS.setHashAddress (i + s - 1) (by have := w_mem; omega)
    let ADRS := ADRS.setKeyAndMask 0
    let KEY := PRF SEED ADRS
    let ADRS := ADRS.setKeyAndMask 1
    let BM := PRF SEED ADRS
    return F KEY (tmp ^^^ BM)
termination_by s

/-- The calls in Algorithms 4, 5 and 6 do not give NULL. -/
theorem chain_isSome {X i s SEED ADRS} (h : i + s ≤ w - 1) : (chain X i s SEED ADRS).isSome := by
  fun_induction chain X i s SEED ADRS with
  | case1 => rfl
  | case2 => omega
  | case3 s _ _ ih => obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 (ih (by omega)); simp [e]

/-- Algorithm 3. Draw `i` is `sk[i]`. -/
def WOTS_genSK (random : Nat → RBG n) : Option Chains :=
  Vector.ofFnM fun i => random i

/-- Algorithm 4. -/
def WOTS_genPK (sk : Chains) (SEED : Str n) (ADRS : Address) : Chains :=
  .ofFn fun i =>
    let ADRS := ADRS.setChainAddress i (by have := len_le; omega)
    (chain sk[i] 0 (w - 1) SEED ADRS).get (chain_isSome (by omega))

theorem len_1_le (M : Str n) : (w = 4 ∨ w = 16) ∧ len_1 ≤ 8 * M.toList.length / w.log2 := by
  refine ⟨w_mem, ?_⟩
  simp only [len_1, ceilDiv, Vector.length_toList]
  rcases w_mem with e | e <;> simp only [e, show Nat.log2 4 = 2 by decide, show Nat.log2 16 = 4 by decide] <;> omega

/-- Algorithm 5, and Algorithm 6: the checksum. -/
def checksum (msg : Vector (Fin w) len_1) : Nat := Id.run do
  let mut csum := 0
  for i in List.finRange len_1 do
    csum := csum + w - 1 - msg[i].val
  return csum

/-- 3.1.5, as erratum 6821 corrects it. -/
theorem checksum_le (msg : Vector (Fin w) len_1) : checksum msg ≤ len_1 * (w - 1) := by
  have (l : List (Fin len_1)) (c : Nat) :
      l.foldl (fun c i => c + w - 1 - msg[i].val) c ≤ c + l.length * (w - 1) := by
    induction l generalizing c with
    | nil => simp
    | cons i l ih => have := ih (c + w - 1 - msg[i].val); have := msg[i].isLt; simp [Nat.succ_mul] at *; omega
  simpa [checksum] using this (List.finRange len_1) 0

theorem checksum_fits (msg : Vector (Fin w) len_1) :
    checksum msg <<< (8 - len_2 * w.log2 % 8) < 2 ^ (8 * ceilDiv (len_2 * w.log2) 8) := by
  have bits : checksum msg < 2 ^ (len_2 * w.log2) := by
    refine Nat.lt_of_le_of_lt (checksum_le msg) (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by omega) ?_))
    exact Nat.succ_mul .. ▸ Nat.lt_div_mul_add (Nat.pos_of_neZero _)
  have := len_2_bits
  rw [show 8 * ceilDiv (len_2 * w.log2) 8 = len_2 * w.log2 + (8 - len_2 * w.log2 % 8) by unfold ceilDiv; omega,
    Nat.pow_add, Nat.shiftLeft_eq]
  exact Nat.mul_lt_mul_of_pos_right bits (Nat.two_pow_pos _)

theorem len_2_le (X : Str (ceilDiv (len_2 * w.log2) 8)) :
    (w = 4 ∨ w = 16) ∧ len_2 ≤ 8 * X.toList.length / w.log2 :=
  ⟨w_mem, (Nat.le_div_iff_mul_le (Nat.pos_of_neZero _)).2 (by simpa [Nat.mul_comm] using le_ceilDiv_mul _ 8)⟩

/-- Algorithm 5, and Algorithm 6: the steps before the last loop, which are the same in both. -/
def digits (M : Str n) : Vector (Fin w) len :=
  let msg := base_w M w len_1 (len_1_le M)
  let csum := checksum msg <<< (8 - len_2 * w.log2 % 8)
  let len_2_bytes := ceilDiv (len_2 * w.log2) 8
  msg ++ base_w (toByte csum len_2_bytes (checksum_fits msg)) w len_2 (len_2_le _)

/-- Algorithm 5. -/
def WOTS_sign (sk : Chains) (M SEED : Str n) (ADRS : Address) : Chains :=
  let msg := digits M
  .ofFn fun i =>
    let ADRS := ADRS.setChainAddress i (by have := len_le; omega)
    (chain sk[i] 0 msg[i] SEED ADRS).get (chain_isSome (by omega))

/-- Algorithm 6. -/
def WOTS_pkFromSig (M : Str n) (sig : Chains) (ADRS : Address) (SEED : Str n) : Chains :=
  let msg := digits M
  .ofFn fun i =>
    let ADRS := ADRS.setChainAddress i (by have := len_le; omega)
    (chain sig[i] msg[i] (w - 1 - msg[i]) SEED ADRS).get (chain_isSome (by omega))

/-- 3.1.6. -/
def WOTS_verify (M : Str n) (sig pk : Chains) (ADRS : Address) (SEED : Str n) : Bool :=
  WOTS_pkFromSig M sig ADRS SEED = pk

/-- 3.1.7. -/
def WOTS_expandSK (S : Str n) : Chains :=
  .ofFn fun i => PRF S (toByte i 32 (by have := len_le; omega))

end

/-! ## 4.1 XMSS -/

/-- 4.1.2. `Fits M` says that `M` is within the limit of the hash function under `H_msg`, if it has one. An index
of 4 bytes fits in `n` bytes. -/
class Functions extends WOTS where
  H : (KEY : Str n) → (M : Str (2 * n)) → Str n
  Fits : Bytes → Prop
  H_msg : (KEY : Str (3 * n)) → (M : Bytes) → Fits M → Str n
  four_le : 4 ≤ n

export Functions (H Fits H_msg four_le)

/-- 4.1.1: the leaves of a tree of height `h` have addresses. -/
class Height (h : Nat) : Prop where
  le : h ≤ 32

theorem Height.pow_le (h : Nat) [Height h] : 2 ^ h ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) le

section
variable [Functions] {h : Nat} [Height h]

/-- 4.1.3. `getWOTS_SK` is the method of that name. -/
structure PrivateKey (h : Nat) where
  idx : Nat
  getWOTS_SK : Fin (2 ^ h) → Chains
  SK_PRF : Str n
  root : Str n
  SEED : Str n

/-- Algorithm 7. -/
def RAND_HASH (LEFT RIGHT SEED : Str n) (ADRS : Address) : Str n :=
  let ADRS := ADRS.setKeyAndMask 0
  let KEY := PRF SEED ADRS
  let ADRS := ADRS.setKeyAndMask 1
  let BM_0 := PRF SEED ADRS
  let ADRS := ADRS.setKeyAndMask 2
  let BM_1 := PRF SEED ADRS
  H KEY (((LEFT ^^^ BM_0) ++ (RIGHT ^^^ BM_1)).cast (by omega))

/-- Algorithm 8: the loop, which ends because `len'` falls. -/
def ltree.loop (pk : Chains) (SEED : Str n) (ADRS : Address) (len' : Nat) (h : 0 < len' ∧ len' ≤ len) : Str n :=
  if _ : len' > 1 then Id.run do
    have := len_le
    let mut pk := pk
    let mut ADRS := ADRS
    for i in List.finRange (len' / 2) do
      ADRS := ADRS.setTreeIndex i
      pk := pk.set i (RAND_HASH pk[2 * i.val] pk[2 * i.val + 1] SEED ADRS)
    if len' % 2 = 1 then
      pk := pk.set (len' / 2) pk[len' - 1]
    ADRS := ADRS.setTreeHeight ((ADRS.getTreeHeight + 1) mod (2 ^ 32))
    return loop pk SEED ADRS (ceilDiv len' 2) (by unfold ceilDiv; omega)
  else pk[0]
termination_by len'
decreasing_by all_goals (unfold ceilDiv; omega)

/-- Algorithm 8. -/
def ltree (pk : Chains) (SEED : Str n) (ADRS : Address) : Str n :=
  ltree.loop pk SEED (ADRS.setTreeHeight 0) len ⟨Nat.succ_pos _, Nat.le_refl _⟩

/-- 4.1.6: nodes with their heights, the top node first. -/
abbrev Stack := List (Str n × Nat)

/-- Algorithm 9: the inner loop, which ends because each pass pops a node, and the push that follows it.
`node` has height `t'`. -/
def treeHash.combine (SEED : Str n) (ADRS : Address) (node : Str n) (t' : Nat) : Stack → Address × Stack
  | [] => (ADRS, [(node, t')])
  | (top, t) :: rest =>
    if t = t' then
      let ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex.val - 1) / 2)
      let node := RAND_HASH top node SEED ADRS
      let ADRS := ADRS.setTreeHeight ((ADRS.getTreeHeight + 1) mod (2 ^ 32))
      combine SEED ADRS node (t' + 1) rest
    else (ADRS, (node, t') :: (top, t) :: rest)

/-- Algorithm 9. The result -1 is `none`. -/
def treeHash (SK : PrivateKey h) (s t : Nat) (ADRS : Address) (hs : s + 2 ^ t ≤ 2 ^ h := by bound) :
    Option (Str n) := Id.run do
  have := Height.pow_le h
  if s % (1 <<< t) ≠ 0 then return none
  let mut ADRS := ADRS
  let mut stack : Stack := []
  for i in List.finRange (2 ^ t) do
    let SEED := SK.SEED
    ADRS := ADRS.setType 0
    ADRS := ADRS.setOTSAddress (s + i)
    let pk := WOTS_genPK (SK.getWOTS_SK ⟨s + i, by omega⟩) SEED ADRS
    ADRS := ADRS.setType 1
    ADRS := ADRS.setLTreeAddress (s + i)
    let node := ltree pk SEED ADRS
    ADRS := ADRS.setType 2
    ADRS := ADRS.setTreeHeight 0
    ADRS := ADRS.setTreeIndex (i + s)
    (ADRS, stack) := treeHash.combine SEED ADRS node 0 stack
  return stack.head?.map (·.1)

/-- The last pass pushes a node, so there is one to pop. -/
theorem treeHash_isSome {SK : PrivateKey h} {s t ADRS hs} (aligned : s % 2 ^ t = 0) :
    (treeHash SK s t ADRS hs).isSome := by
  have push (SEED ADRS node t' S) : (treeHash.combine SEED ADRS node t' S).2 ≠ [] := by
    fun_induction treeHash.combine SEED ADRS node t' S <;> simp [*]
  obtain ⟨l, i, e⟩ : ∃ l i, List.finRange (2 ^ t) = l ++ [i] :=
    ⟨_, _, (List.dropLast_concat_getLast (List.ne_nil_of_length_pos (by simp [Nat.two_pow_pos]))).symm⟩
  simp [treeHash, Nat.one_shiftLeft, aligned, e, push]

/-- 4.1.7, 4.2.2: `OID || root || SEED`. -/
abbrev PublicKey := Str (4 + n + n)

/-- 2.7, 4.1.7. -/
def PublicKey.getOID (PK : PublicKey) : Str 4 := part PK 0 4
def PublicKey.getRoot (PK : PublicKey) : Str n := part PK 4 n
def PublicKey.getSEED (PK : PublicKey) : Str n := part PK (4 + n) n

/-- Algorithm 10. `random i` gives the draws for `wots_sk[i]`. -/
def XMSS_keyGen (h : Nat) [Height h] (OID : Str 4) (random : Nat → Nat → RBG n) (SK_PRF SEED : RBG n) :
    Option (PrivateKey h × PublicKey) := do
  let idx := 0
  let wots_sk ← Vector.ofFnM fun i : Fin (2 ^ h) => WOTS_genSK (random i)
  let SK_PRF ← SK_PRF
  let SEED ← SEED
  let SK : PrivateKey h := ⟨idx, (wots_sk[·]), SK_PRF, toByte 0 n (Nat.two_pow_pos _), SEED⟩
  let ADRS := toByte 0 32
  let root := (treeHash SK 0 h ADRS).get (treeHash_isSome (by simp))
  return ({SK with root}, OID ++ root ++ SEED)

/-- 4.1.8, 4.2.3: `sig_ots || auth` for a tree of height `h`. -/
abbrev Reduced (h : Nat) := Str ((len + h) * n)

/-- 2.7: a string cut into `k` strings of `m` bytes. -/
def strings {k m : Nat} (X : Str (k * m)) : Vector (Str m) k :=
  .ofFn fun i => part X (i * m) m (Nat.succ_mul .. ▸ Nat.mul_le_mul_right m i.isLt)

/-- 2.7, 4.1.8. -/
def Reduced.getSig_ots (Sig : Reduced h) : Chains := strings (part Sig 0 (len * n) (by simp [Nat.add_mul]))
def Reduced.getAuth (Sig : Reduced h) : Vector (Str n) h :=
  strings (part Sig (len * n) (h * n) (by simp [Nat.add_mul]))

/-- 4.1.8. -/
abbrev Signature (h : Nat) := Str (4 + n + (len + h) * n)

/-- 2.7, 4.1.8. -/
def Signature.getIdx (Sig : Signature h) : Fin (2 ^ 32) := natOfBytesBE (part Sig 0 4) mod (2 ^ 32)
def Signature.getR (Sig : Signature h) : Str n := part Sig 4 n
def Signature.getReduced (Sig : Signature h) : Reduced h := part Sig (4 + n) ((len + h) * n)

omit [Functions] [Height h] in
/-- The sibling of a node below the root lies in the tree. -/
theorem sibling_le {i j : Nat} (hi : i < 2 ^ h) (hj : j < h) : (i / 2 ^ j ^^^ 1) * 2 ^ j + 2 ^ j ≤ 2 ^ h := by
  have e : 2 ^ h = 2 ^ (h - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have : i / 2 ^ j ^^^ 1 < 2 ^ (h - j) :=
    Nat.xor_lt_two_pow ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)).2 (e ▸ hi)) (Nat.one_lt_two_pow (by omega))
  rw [e, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ this

/-- 4.1.9, and 4.1.8. -/
def buildAuth (SK : PrivateKey h) (i : Fin (2 ^ h)) (ADRS : Address) : Vector (Str n) h :=
  .ofFn fun j =>
    let k := i.val / 2 ^ j.val ^^^ 1
    (treeHash SK (k * 2 ^ j.val) j ADRS (sibling_le i.isLt j.isLt)).get (treeHash_isSome (by simp))

/-- Algorithm 11. -/
def treeSig (M' : Str n) (SK : PrivateKey h) (idx_sig : Fin (2 ^ h)) (ADRS : Address) : Reduced h :=
  have := Height.pow_le h
  let auth := buildAuth SK idx_sig ADRS
  let ADRS := ADRS.setType 0
  let ADRS := ADRS.setOTSAddress idx_sig
  let sig_ots := WOTS_sign (SK.getWOTS_SK idx_sig) M' SK.SEED ADRS
  (sig_ots ++ auth).flatten

theorem lt_of_four_le {x : Nat} (hx : x < 2 ^ 32) : x < 2 ^ (8 * n) := lt_pow hx (by have := four_le; omega)

/-- Algorithm 12. A WOTS+ key is left. -/
def XMSS_sign (M : Bytes) (SK : PrivateKey h) (hM : Fits M ∧ SK.idx < 2 ^ h) : PrivateKey h × Signature h :=
  have := Height.pow_le h
  let idx_sig : Fin (2 ^ h) := ⟨SK.idx, hM.2⟩
  let SK := {SK with idx := idx_sig + 1}
  let ADRS := toByte 0 32
  let r := PRF SK.SK_PRF (toByte idx_sig 32)
  let M' := H_msg ((r ++ SK.root ++ toByte idx_sig n (lt_of_four_le (by omega))).cast (by omega)) M hM.1
  (SK, toByte idx_sig 4 ++ r ++ treeSig M' SK idx_sig ADRS)

/-- Algorithm 13. `node[0]` is `node`. -/
def XMSS_rootFromSig (idx_sig : Nat) (sig_ots : Chains) (auth : Vector (Str n) h) (M' SEED : Str n)
    (ADRS : Address) (hi : idx_sig < 2 ^ 32 := by bound) : Str n := Id.run do
  have := Height.le (h := h)
  let mut ADRS := ADRS
  ADRS := ADRS.setType 0
  ADRS := ADRS.setOTSAddress idx_sig
  let pk_ots := WOTS_pkFromSig M' sig_ots ADRS SEED
  ADRS := ADRS.setType 1
  ADRS := ADRS.setLTreeAddress idx_sig
  let mut node := ltree pk_ots SEED ADRS
  ADRS := ADRS.setType 2
  ADRS := ADRS.setTreeIndex idx_sig
  for k in List.finRange h do
    ADRS := ADRS.setTreeHeight k
    if idx_sig / 2 ^ k.val % 2 = 0 then
      ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex.val / 2)
      node := RAND_HASH node auth[k] SEED ADRS
    else
      ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex.val - 1) / 2)
      node := RAND_HASH auth[k] node SEED ADRS
  return node

/-- Algorithm 14. -/
def XMSS_verify (Sig : Signature h) (M : Bytes) (PK : PublicKey) (hM : Fits M) : Bool :=
  let idx_sig := Sig.getIdx
  let ADRS := toByte 0 32
  let M' := H_msg ((Sig.getR ++ PK.getRoot ++ toByte idx_sig n (lt_of_four_le idx_sig.isLt)).cast (by omega)) M hM
  let node := XMSS_rootFromSig idx_sig Sig.getReduced.getSig_ots Sig.getReduced.getAuth M' PK.getSEED ADRS
  node = PK.getRoot

/-- 4.1.11. -/
def S_ots (S : Str n) (i : Fin (2 ^ h)) : Str n := PRF S (toByte i 32 (by have := Height.pow_le h; omega))
def XMSS_expandSK (S : Str n) (i : Fin (2 ^ h)) : Chains := WOTS_expandSK (S_ots S i)

end

/-! ## 4.2 XMSS^MT -/

/-- 4.2.1. The index of a signature, of `ceil(h / 8)` bytes, fits in `n` bytes and divides into the address of
a tree and the address of a leaf. -/
class Layers [Winternitz] (h d : Nat) : Prop where
  h_pos : 0 < h
  dvd : d ∣ h
  leaf : h / d ≤ 32
  tree : 8 * ceilDiv h 8 ≤ 64 + h / d
  idx : ceilDiv h 8 ≤ n

section
variable [Functions] {h d : Nat} [Layers h d]

instance : Height (h / d) := ⟨Layers.leaf⟩

theorem Layers.bounds (h d : Nat) [Layers h d] : 0 < d ∧ d ≤ h ∧ h ≤ 8 * ceilDiv h 8 ∧ h ≤ 96 := by
  have := le_ceilDiv_mul h 8; have := leaf (h := h) (d := d); have := tree (h := h) (d := d)
  have := Nat.div_le_self h d; have := dvd (h := h) (d := d)
  exact ⟨Nat.pos_of_dvd_of_pos this (h_pos d), Nat.le_of_dvd (h_pos d) this, by omega, by omega⟩

/-- 4.2.2: the number of trees on a layer. -/
abbrev trees (h d layer : Nat) : Nat := 1 <<< ((d - 1 - layer) * (h / d))

/-- 4.2.2. `getXMSS_SK x y` is the reduced private key of tree `x` on layer `y`. -/
structure PrivateKeyMT (h d : Nat) where
  idx_MT : Nat
  getXMSS_SK : Nat → Nat → Fin (2 ^ (h / d)) → Chains
  SK_PRF : Str n
  root : Str n
  SEED : Str n

/-- Algorithm 15: `setXMSS_SK`. -/
def PrivateKeyMT.setXMSS_SK (SK_MT : PrivateKeyMT h d) (wots_sk : Vector Chains (2 ^ (h / d))) (tree layer : Nat) :
    PrivateKeyMT h d :=
  {SK_MT with getXMSS_SK := fun x y => if x = tree ∧ y = layer then (wots_sk[·]) else SK_MT.getXMSS_SK x y}

theorem trees_le (layer : Nat) : trees h d layer ≤ 2 ^ 64 := by
  have := Layers.bounds h d; have := Layers.tree (h := h) (d := d)
  have := Nat.mul_div_cancel' (Layers.dvd (h := h) (d := d))
  have := Nat.mul_le_mul_right (h / d) (show d - 1 - layer + 1 ≤ d by omega)
  rw [trees, Nat.one_shiftLeft]; exact Nat.pow_le_pow_right (by omega) (by rw [Nat.succ_mul] at this; omega)

/-- Algorithm 15. `random layer tree i` gives the draws for `wots_sk[i]` of that tree. -/
def XMSSMT_keyGen (h d : Nat) [Layers h d] (OID : Str 4) (SK_PRF SEED : RBG n)
    (random : Nat → Nat → Nat → Nat → RBG n) : Option (PrivateKeyMT h d × PublicKey) := do
  have := Layers.bounds h d
  let zero := toByte 0 n (Nat.two_pow_pos _)
  let idx_MT := 0
  let SK_PRF ← SK_PRF
  let SEED ← SEED
  let mut SK_MT : PrivateKeyMT h d := ⟨idx_MT, fun _ _ _ => .replicate len zero, SK_PRF, zero, SEED⟩
  let mut ADRS : Address := toByte 0 32
  for layer in List.finRange d do
    ADRS := ADRS.setLayerAddress layer
    for tree in List.finRange (trees h d layer) do
      ADRS := ADRS.setTreeAddress tree (Nat.lt_of_lt_of_le tree.isLt (trees_le _))
      let wots_sk ← Vector.ofFnM fun i => WOTS_genSK (random layer tree i.val)
      SK_MT := SK_MT.setXMSS_SK wots_sk tree layer
  let SK : PrivateKey (h / d) := ⟨0, SK_MT.getXMSS_SK 0 (d - 1), SK_PRF, zero, SEED⟩
  let root := (treeHash SK 0 (h / d) ADRS).get (treeHash_isSome (by simp))
  return ({SK_MT with root}, OID ++ root ++ SEED)

/-- 4.2.3. -/
abbrev SignatureMT (h d : Nat) := Str (ceilDiv h 8 + n + d * ((len + h / d) * n))

/-- 2.7, 4.2.3, 4.2.5. -/
def SignatureMT.getIdx (Sig_MT : SignatureMT h d) : Fin (2 ^ (8 * ceilDiv h 8)) :=
  natOfBytesBE (part Sig_MT 0 (ceilDiv h 8)) mod (2 ^ (8 * ceilDiv h 8))
def SignatureMT.getR (Sig_MT : SignatureMT h d) : Str n := part Sig_MT (ceilDiv h 8) n
def SignatureMT.getXMSSSignature (Sig_MT : SignatureMT h d) (i : Nat) (hi : i < d := by bound) : Reduced (h / d) :=
  (strings (part Sig_MT (ceilDiv h 8 + n) (d * ((len + h / d) * n))))[i]

/-- Algorithm 16, and Algorithm 17: the `h / d` least significant bits of an index, and the bits above them. -/
def leafBits (h d : Nat) (idx : Nat) : Fin (2 ^ (h / d)) := idx mod (2 ^ (h / d))
def treeBits (h d : Nat) (idx : Nat) (hi : idx < 2 ^ (64 + h / d) := by bound) : Fin (2 ^ 64) :=
  ⟨idx >>> (h / d), by rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact hi⟩

/-- Algorithm 16. A WOTS+ key is left on the bottom layer. The reduced signatures are collected in `Sigs`. -/
def XMSSMT_sign (M : Bytes) (SK_MT : PrivateKeyMT h d) (hM : Fits M ∧ SK_MT.idx_MT < 2 ^ h) :
    PrivateKeyMT h d × SignatureMT h d := Id.run do
  have := Layers.bounds h d; have := Layers.tree (h := h) (d := d); have := Layers.idx (h := h) (d := d)
  let zero := toByte 0 n (Nat.two_pow_pos _)
  let mut ADRS : Address := toByte 0 32
  let SEED := SK_MT.SEED
  let SK_PRF := SK_MT.SK_PRF
  let idx_sig : Fin (2 ^ h) := ⟨SK_MT.idx_MT, hM.2⟩
  let SK_MT := {SK_MT with idx_MT := idx_sig + 1}
  let r := PRF SK_PRF (toByte idx_sig 32 (lt_pow idx_sig.isLt (by omega)))
  let M' := H_msg ((r ++ SK_MT.root ++ toByte idx_sig n (lt_pow idx_sig.isLt (by omega))).cast (by omega)) M hM.1
  let mut idx_tree := treeBits h d idx_sig (lt_pow idx_sig.isLt (by omega))
  let mut idx_leaf := leafBits h d idx_sig
  let mut SK : PrivateKey (h / d) := ⟨idx_leaf, SK_MT.getXMSS_SK idx_tree 0, SK_PRF, zero, SEED⟩
  ADRS := ADRS.setLayerAddress 0
  ADRS := ADRS.setTreeAddress idx_tree
  let mut Sigs := Vector.replicate d (treeSig M' SK idx_leaf ADRS)
  for j in between 1 (d - 1) do
    let root := (treeHash SK 0 (h / d) ADRS).get (treeHash_isSome (by simp))
    idx_leaf := leafBits h d idx_tree
    idx_tree := treeBits h d idx_tree (lt_pow idx_tree.isLt (Nat.le_add_right ..))
    SK := ⟨idx_leaf, SK_MT.getXMSS_SK idx_tree j, SK_PRF, zero, SEED⟩
    ADRS := ADRS.setLayerAddress j
    ADRS := ADRS.setTreeAddress idx_tree
    Sigs := Sigs.set j (treeSig root SK idx_leaf ADRS)
  return (SK_MT, toByte idx_sig (ceilDiv h 8) (lt_pow idx_sig.isLt (by omega)) ++ r ++ Sigs.flatten)

/-- Algorithm 17. -/
def XMSSMT_verify (Sig_MT : SignatureMT h d) (M : Bytes) (PK_MT : PublicKey) (hM : Fits M) : Bool := Id.run do
  have := Layers.bounds h d; have := Layers.tree (h := h) (d := d); have := Layers.idx (h := h) (d := d)
  have := Height.pow_le (h / d)
  let idx_sig := Sig_MT.getIdx
  let SEED := PK_MT.getSEED
  let mut ADRS : Address := toByte 0 32
  let M' := H_msg
    ((Sig_MT.getR ++ PK_MT.getRoot ++ toByte idx_sig n (lt_pow idx_sig.isLt (by omega))).cast (by omega)) M hM
  let mut idx_leaf := leafBits h d idx_sig
  let mut idx_tree := treeBits h d idx_sig (lt_pow idx_sig.isLt (by omega))
  let Sig' := Sig_MT.getXMSSSignature 0
  ADRS := ADRS.setLayerAddress 0
  ADRS := ADRS.setTreeAddress idx_tree
  let mut node := XMSS_rootFromSig idx_leaf Sig'.getSig_ots Sig'.getAuth M' SEED ADRS
  for j in between 1 (d - 1) do
    idx_leaf := leafBits h d idx_tree
    idx_tree := treeBits h d idx_tree (lt_pow idx_tree.isLt (Nat.le_add_right ..))
    let Sig' := Sig_MT.getXMSSSignature j
    ADRS := ADRS.setLayerAddress j
    ADRS := ADRS.setTreeAddress idx_tree
    node := XMSS_rootFromSig idx_leaf Sig'.getSig_ots Sig'.getAuth node SEED ADRS
  return node = PK_MT.getRoot

/-- 4.2.6: `S[x][y]`, and the reduced private key that it gives. -/
def S_XMSS (S_MT : Str n) (x y : Nat) (h : x < 2 ^ 256 ∧ y < 2 ^ 256 := by bound) : Str n :=
  PRF (PRF S_MT (toByte y 32)) (toByte x 32)
def XMSSMT_expandSK (S_MT : Str n) (x y : Nat) (hxy : x < 2 ^ 256 ∧ y < 2 ^ 256 := by bound) :
    Fin (2 ^ (h / d)) → Chains :=
  XMSS_expandSK (S_XMSS S_MT x y)

end

/-! ## 5 Parameter sets -/

/-- 5.1: the hash functions, each with the limit on its input. -/
inductive Family | SHA2_256 | SHA2_512 | SHAKE128 | SHAKE256

namespace Family

/-- Table 1, Table 2, Table 4: `n` follows from the function, and `w` is 16. -/
abbrev winternitz : Family → Winternitz
  | SHA2_256 | SHAKE128 => ⟨32, 16, by decide, by decide⟩
  | SHA2_512 | SHAKE256 => ⟨64, 16, by decide, by decide⟩

/-- 5.1. -/
def Within : Family → Nat → Prop
  | SHA2_256, l => l < 2 ^ 61
  | SHA2_512, l => l < 2 ^ 125
  | SHAKE128, _ | SHAKE256, _ => True

def hash : (f : Family) → (X : Bytes) → f.Within X.length → Str f.winternitz.n
  | SHA2_256, X, h => Fips180.SHA256.bytes X h
  | SHA2_512, X, h => Fips180.SHA512.bytes X h
  | SHAKE128, X, _ => bytesOfBitsLsb (n := 32) (Fips202.SHAKE128 (bitsOfBytesLsb X) 256)
  | SHAKE256, X, _ => bytesOfBitsLsb (n := 64) (Fips202.SHAKE256 (bitsOfBytesLsb X) 512)

theorem within (f : Family) {l : Nat} (h : l ≤ 4 * f.winternitz.n) : f.Within l := by
  cases f <;> first | trivial | exact Nat.lt_of_le_of_lt h (by decide)

/-- 5.1: the hash of `toByte(i, n) || KEY || M`. -/
def keyed (f : Family) (i : Fin 4) (KEY M : Bytes) (h : f.Within (f.winternitz.n + KEY.length + M.length)) :
    Str f.winternitz.n :=
  f.hash (toByte i f.winternitz.n (lt_pow (a := 2) i.isLt (by cases f <;> decide)) ++ KEY ++ M) (by simpa [Nat.add_assoc] using h)

/-- 5.1. -/
abbrev functions (f : Family) : Functions where
  toWinternitz := f.winternitz
  F KEY M := f.keyed 0 KEY M (f.within (by simp; omega))
  H KEY M := f.keyed 1 KEY M (f.within (by simp; omega))
  Fits M := f.Within (4 * f.winternitz.n + M.length)
  H_msg KEY M h := f.keyed 2 KEY M (by simpa [show ∀ n, n + 3 * n = 4 * n by omega] using h)
  PRF KEY M := f.keyed 3 KEY M (f.within (by cases f <;> simp <;> decide))
  len_le := by cases f <;> decide
  len_2_bits := by cases f <;> decide
  four_le := by cases f <;> decide

end Family
open Family

/-- Table 6, and Table 1. -/
def WOTSP.registry : List (Nat × Family) := [
  (0x00000001, SHA2_256), (0x00000002, SHA2_512), (0x00000003, SHAKE128), (0x00000004, SHAKE256)]

/-- Table 7, and Table 2: the identifier, the function and `h`. -/
def XMSS.registry : List (Nat × Family × Nat) := [
  (0x00000001, SHA2_256, 10), (0x00000002, SHA2_256, 16), (0x00000003, SHA2_256, 20),
  (0x00000004, SHA2_512, 10), (0x00000005, SHA2_512, 16), (0x00000006, SHA2_512, 20),
  (0x00000007, SHAKE128, 10), (0x00000008, SHAKE128, 16), (0x00000009, SHAKE128, 20),
  (0x0000000A, SHAKE256, 10), (0x0000000B, SHAKE256, 16), (0x0000000C, SHAKE256, 20)]

/-- Table 8, and Table 4: the identifier, the function, `h` and `d`. -/
def XMSSMT.registry : List (Nat × Family × Nat × Nat) := [
  (0x00000001, SHA2_256, 20, 2), (0x00000002, SHA2_256, 20, 4), (0x00000003, SHA2_256, 40, 2),
  (0x00000004, SHA2_256, 40, 4), (0x00000005, SHA2_256, 40, 8), (0x00000006, SHA2_256, 60, 3),
  (0x00000007, SHA2_256, 60, 6), (0x00000008, SHA2_256, 60, 12),
  (0x00000009, SHA2_512, 20, 2), (0x0000000A, SHA2_512, 20, 4), (0x0000000B, SHA2_512, 40, 2),
  (0x0000000C, SHA2_512, 40, 4), (0x0000000D, SHA2_512, 40, 8), (0x0000000E, SHA2_512, 60, 3),
  (0x0000000F, SHA2_512, 60, 6), (0x00000010, SHA2_512, 60, 12),
  (0x00000011, SHAKE128, 20, 2), (0x00000012, SHAKE128, 20, 4), (0x00000013, SHAKE128, 40, 2),
  (0x00000014, SHAKE128, 40, 4), (0x00000015, SHAKE128, 40, 8), (0x00000016, SHAKE128, 60, 3),
  (0x00000017, SHAKE128, 60, 6), (0x00000018, SHAKE128, 60, 12),
  (0x00000019, SHAKE256, 20, 2), (0x0000001A, SHAKE256, 20, 4), (0x0000001B, SHAKE256, 40, 2),
  (0x0000001C, SHAKE256, 40, 4), (0x0000001D, SHAKE256, 40, 8), (0x0000001E, SHAKE256, 60, 3),
  (0x0000001F, SHAKE256, 60, 6), (0x00000020, SHAKE256, 60, 12)]

end Standards.Rfc8391Second
