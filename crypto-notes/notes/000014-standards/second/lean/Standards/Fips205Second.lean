import Standards.Fips180.Fast
import Standards.Fips198
import Standards.Fips202.Fast
import Standards.Pseudocode
import Standards.Rfc8017

/-!
# FIPS 205, Stateless Hash-Based Digital Signature Standard (August 2024), second text

In the notation of 2.3, `X ∥ Y` is `X ++ Y`, `|X|` is `X.length`, `≫`, `≪` and `⊕` are `>>>`, `<<<` and `^^^`,
`⌊x / y⌋` is `x / y` on natural numbers, and `⊥` is `none`. Addresses are passed by value. An array that the text
fills without an initial value starts as zeros, and a string that grows by parts of one length is the array of
its parts.
-/
namespace Standards.Fips205Second

/-! ## 2 Symbols -/

/-- 4.1: `𝔹^ℓ`. -/
abbrev 𝔹 (ℓ : Nat) := Vector Byte ℓ

/-- 2.3: `X[i : j]`, of length `s = j - i`. -/
abbrev slice {α : Type} {ℓ : Nat} (X : Vector α ℓ) (i j : Nat) (s : Nat := j - i)
    (pre : i + s = j ∧ j ≤ ℓ := by bound) : Vector α s :=
  Standards.slice X i j pre

/-- 2.3: `Trunc_ℓ(X)`. -/
abbrev Trunc (ℓ : Nat) (X : Bytes) (pre : ℓ ≤ X.length := by bound) : 𝔹 ℓ := first ℓ X pre

/-! ## 3 Overview -/

/-- Algorithm 1, the loop. It ends because `capacity` grows. -/
def gen_len₂.while (w max_checksum len₂ capacity : Nat) (pre : 2 ≤ w ∧ 0 < capacity) : Nat :=
  -- 6., 9.
  if capacity ≤ max_checksum then
    -- 7., 8.
    gen_len₂.while w max_checksum (len₂ + 1) (capacity * w) ⟨pre.1, Nat.mul_pos pre.2 (by omega)⟩
  -- 10.
  else len₂
termination_by max_checksum + 1 - capacity
decreasing_by have := Nat.mul_le_mul_left capacity pre.1; omega

/-- Algorithm 1. -/
def gen_len₂ (n lgw : Nat) (pre : 0 < lgw := by bound) : Nat :=
  -- 1.
  let w := 2 ^ lgw
  -- 2.
  let len₁ := (8 * n + lgw - 1) / lgw
  -- 3.
  let max_checksum := len₁ * (w - 1)
  -- 4.
  let len₂ := 1
  -- 5.
  let capacity := w
  gen_len₂.while w max_checksum len₂ capacity ⟨Nat.one_lt_two_pow (by omega), Nat.two_pow_pos lgw⟩

/-! ## 4.4 Arrays, byte strings and integers -/

/-- 4.4: a string of `m · n` bytes as an array of `m` strings. The other direction is `Vector.flatten`. -/
def strings {m n : Nat} (X : 𝔹 (m * n)) : Vector (𝔹 n) m :=
  .ofFn fun i => slice X (i * n) ((i + 1) * n) n ⟨by grind, Nat.mul_le_mul_right n i.isLt⟩

/-- Algorithm 2. -/
def toInt {n : Nat} (X : 𝔹 n) : Nat := Id.run do
  -- 1.
  let mut total := 0
  -- 2., 4.
  for i in List.finRange n do
    -- 3.
    total := 256 * total + X[i].toNat
  -- 5.
  return total

/-- Algorithm 3. -/
def toByte (x n : Nat) : 𝔹 n := Id.run do
  let mut S : 𝔹 n := 0
  -- 1.
  let mut total := x
  -- 2., 5.
  for i in List.finRange n do
    -- 3.
    S := S.set (n - 1 - i) (.ofFin (total mod 256))
    -- 4.
    total := total >>> 8
  -- 6.
  return S

/-- Algorithm 4: the three variables, when `used` bits have been given out. -/
structure base_2b.State (used : Nat) where
  («in» bits total : Nat)
  count : 8 * «in» = used + bits

/-- Algorithm 4, the inner loop. It ends because `bits` grows. -/
def base_2b.while (X : Bytes) (b : Nat) {used : Nat} (s : State used) (pre : used + b ≤ 8 * X.length) :
    {s : State used // b ≤ s.bits} :=
  have := s.count
  -- 5., 9.
  if _ : s.bits < b then
    base_2b.while X b
      -- 6.
      { total := (s.total <<< 8) + X[s.in].toNat
        -- 7.
        «in» := s.in + 1
        -- 8.
        bits := s.bits + 8
        count := by omega } pre
  else ⟨s, by omega⟩
termination_by b - s.bits

/-- Algorithm 4, the variables and `baseb` after `out` passes of the outer loop. -/
def base_2b.for (X : Bytes) (b : Nat) :
    (out : Nat) → (pre : out * b ≤ 8 * X.length) → State (out * b) × Vector (Fin (2 ^ b)) out
  -- 1., 2., 3.
  | 0, _ => ({«in» := 0, bits := 0, total := 0, count := by omega}, #v[])
  -- 4., 12.
  | out + 1, pre =>
    have := Nat.succ_mul out b
    let (s, baseb) := base_2b.for X b out (by bound)
    let ⟨s, _⟩ := base_2b.while X b s (by bound)
    -- 10.
    let bits := s.bits - b
    -- 11.
    ({s with bits, count := by have := s.count; bound}, baseb.push ((s.total >>> bits : Nat) mod 2 ^ b))

/-- Algorithm 4. -/
def base_2b (X : Bytes) (b out_len : Nat) (pre : ceilDiv (out_len * b) 8 ≤ X.length := by bound) :
    Vector (Fin (2 ^ b)) out_len :=
  -- 13.
  (base_2b.for X b out_len (by have := le_ceilDiv_mul (out_len * b) 8; omega)).2

/-! ## 4.2, 4.3 Addresses -/

/-- 4.2. -/
abbrev Address := 𝔹 32

/-- 4.2: the values of the type word. -/
def WOTS_HASH : Nat := 0
def WOTS_PK : Nat := 1
def TREE : Nat := 2
def FORS_TREE : Nat := 3
def FORS_ROOTS : Nat := 4
def WOTS_PRF : Nat := 5
def FORS_PRF : Nat := 6

namespace Address
variable (ADRS : Address)

/-- Table 1. -/
def setLayerAddress (l : Nat) : Address := toByte l 4 ++ slice ADRS 4 32
def setTreeAddress (t : Nat) : Address := slice ADRS 0 4 ++ toByte t 12 ++ slice ADRS 16 32
def setTypeAndClear (Y : Nat) : Address := slice ADRS 0 16 ++ toByte Y 4 ++ toByte 0 12
def setKeyPairAddress (i : Nat) : Address := slice ADRS 0 20 ++ toByte i 4 ++ slice ADRS 24 32
def setChainAddress (i : Nat) : Address := slice ADRS 0 24 ++ toByte i 4 ++ slice ADRS 28 32
def setTreeHeight (i : Nat) : Address := slice ADRS 0 24 ++ toByte i 4 ++ slice ADRS 28 32
def setHashAddress (i : Nat) : Address := slice ADRS 0 28 ++ toByte i 4
def setTreeIndex (i : Nat) : Address := slice ADRS 0 28 ++ toByte i 4
def getKeyPairAddress : Nat := toInt (slice ADRS 20 24)
def getTreeIndex : Nat := toInt (slice ADRS 28 32)

end Address

/-! ## Parameters and functions -/

/-- 11: the six parameters, with what the algorithms need of them. A message of `n` bytes is a whole number of
digits, the layers have one height, and the indices fit in the fields of an address. -/
class Parameters where
  (n h d a k lgw : Nat)
  shape : n ∈ [16, 24, 32] ∧ lgw ∣ 8 * n ∧ 0 < d ∧ d ∣ h := by decide
  fit : d ≤ 2 ^ 32 ∧ h - h / d ≤ 96 ∧ h / d ≤ 32 ∧ lgw ≤ 32 ∧ k * 2 ^ a ≤ 2 ^ 32 := by decide

export Parameters (n h d a k lgw)

section
variable [Parameters]

theorem lgw_range : 0 < lgw ∧ lgw ≤ 32 :=
  have ⟨_, hw, _⟩ := Parameters.shape
  ⟨Nat.pos_of_dvd_of_pos hw (by grind), Parameters.fit.2.2.2.1⟩

instance : NeZero lgw := ⟨by have := lgw_range; omega⟩
instance : NeZero (8 * d) := ⟨by have := Parameters.shape; omega⟩

/-- Equation 5.1. -/
abbrev w : Nat := 2 ^ lgw
/-- Equation 5.2. -/
def len₁ : Nat := ceilDiv (8 * n) lgw
/-- Equation 5.3. -/
def len₂ : Nat := (len₁ * (w - 1)).log2 / lgw + 1
/-- Equation 5.4. -/
abbrev len : Nat := len₁ + len₂

/-- 7: `h = d · h′`. -/
abbrev h' : Nat := h / d

/-- 9. -/
def m : Nat := ceilDiv (h - h') 8 + ceilDiv (k * a) 8 + ceilDiv h' 8

theorem h_eq : h = d * h' := (Nat.mul_div_cancel' Parameters.shape.2.2.2).symm

theorem len₁_mul : len₁ * lgw = 8 * n := by
  obtain ⟨c, e⟩ := Parameters.shape.2.1
  have := lgw_range
  rw [len₁, ceilDiv, e, Nat.mul_add_div this.1, Nat.div_eq_of_lt (by omega), Nat.add_zero, Nat.mul_comm]

theorem len_le : len ≤ 2 ^ 32 := by
  have ⟨hn, _⟩ := Parameters.shape; have hw := lgw_range
  have : len₁ ≤ 256 := by have := Nat.mul_le_mul_left len₁ hw.1; have := len₁_mul; grind
  have : len₁ * (w - 1) < 2 ^ (9 + lgw) :=
    Nat.pow_add .. ▸ Nat.mul_lt_mul'' (by omega) (Nat.sub_one_lt (Nat.ne_of_gt (Nat.two_pow_pos lgw)))
  have : (len₁ * (w - 1)).log2 < 9 + lgw := by
    by_cases z : len₁ * (w - 1) = 0
    · simp [z]; omega
    · exact (Nat.log2_lt z).2 this
  have := Nat.div_le_self (len₁ * (w - 1)).log2 lgw
  simp only [len, len₂]; omega

theorem k_le : k ≤ 2 ^ 32 ∧ k * a ≤ 2 ^ 32 := by
  have := Parameters.fit
  have := Nat.mul_le_mul_left k (Nat.two_pow_pos a)
  have := Nat.mul_le_mul_left k (Nat.le_of_lt (Nat.lt_two_pow_self (n := a)))
  omega

theorem ceilDiv_h : ceilDiv h (8 * d) = ceilDiv h' 8 := by
  have := Parameters.shape
  refine Nat.le_antisymm (ceilDiv_le ?_) (ceilDiv_le (Nat.le_of_mul_le_mul_left ?_ this.2.2.1))
  · have := Nat.mul_le_mul_left d (le_ceilDiv_mul h' 8); have := h_eq; grind
  · have := le_ceilDiv_mul h (8 * d); have := h_eq; grind

end

/-- A level further down has twice as many nodes. -/
theorem two_pow_level {t z : Nat} (c : Nat) (pre : z ≠ 0 ∧ z ≤ t) : c * 2 ^ (t - (z - 1)) = 2 * (c * 2 ^ (t - z)) := by
  rw [show t - (z - 1) = t - z + 1 by omega, Nat.pow_succ', Nat.mul_left_comm]

/-- The sibling of the node above leaf `i` at height `j` is a node of that level. -/
theorem sibling_lt {i t j : Nat} (hi : i < 2 ^ t) (hj : j < t) : i / 2 ^ j ^^^ 1 < 2 ^ (t - j) :=
  Nat.xor_lt_two_pow (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hj)]))
    (Nat.one_lt_two_pow (by omega))

/-- 4.1: the six functions. `Takes` holds of the lengths of messages that the hash functions under `PRF_msg` and
`H_msg` accept, and `ℓ` is a number of chains or trees. -/
class Functions [Parameters] where
  Takes : Nat → Prop
  PRF_msg (SK_prf opt_rand : 𝔹 n) (M : Bytes) (pre : Takes M.length := by bound) : 𝔹 n
  H_msg (R PK_seed PK_root : 𝔹 n) (M : Bytes) (pre : Takes M.length := by bound) : 𝔹 m
  PRF (PK_seed SK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n
  T (ℓ : Nat) (PK_seed : 𝔹 n) (ADRS : Address) (M : 𝔹 (ℓ * n)) (pre : ℓ ≤ 2 ^ 32) : 𝔹 n
  H (PK_seed : 𝔹 n) (ADRS : Address) (M₂ : 𝔹 (n + n)) : 𝔹 n
  F (PK_seed : 𝔹 n) (ADRS : Address) (M₁ : 𝔹 n) : 𝔹 n

export Functions (Takes PRF_msg H_msg PRF T H F)

section
variable [Parameters] [Functions]

/-! ## 5 WOTS⁺ -/

/-- Algorithm 5. -/
def chain (X : 𝔹 n) (i s : Nat) (PK_seed : 𝔹 n) (ADRS : Address) (_ : i + s < w := by bound) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1.
  let mut tmp := X
  -- 2., 5.
  for j in fromTo i (i + s - 1) do
    -- 3.
    ADRS := ADRS.setHashAddress j.toNat
    -- 4.
    tmp := F PK_seed ADRS tmp
  -- 6.
  return tmp

/-- Algorithm 6. -/
def wots_pkGen (SK_seed PK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n := Id.run do
  have : 0 < w := Nat.two_pow_pos lgw
  let mut ADRS := ADRS
  let mut tmp : Vector (𝔹 n) len := 0
  -- 1.
  let mut skADRS := ADRS
  -- 2.
  skADRS := skADRS.setTypeAndClear WOTS_PRF
  -- 3.
  skADRS := skADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 4., 9.
  for i in List.finRange len do
    -- 5.
    skADRS := skADRS.setChainAddress i
    -- 6.
    let sk := PRF PK_seed SK_seed skADRS
    -- 7.
    ADRS := ADRS.setChainAddress i
    -- 8.
    tmp := tmp.set i (chain sk 0 (w - 1) PK_seed ADRS)
  -- 10.
  let mut wotspkADRS := ADRS
  -- 11.
  wotspkADRS := wotspkADRS.setTypeAndClear WOTS_PK
  -- 12.
  wotspkADRS := wotspkADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 13.
  let pk := T len PK_seed wotspkADRS tmp.flatten len_le
  -- 14.
  return pk

/-- Algorithm 7. -/
def wots_sign (M SK_seed PK_seed : 𝔹 n) (ADRS : Address) : Vector (𝔹 n) len := Id.run do
  let mut ADRS := ADRS
  let mut sig : Vector (𝔹 n) len := 0
  -- 1.
  let mut csum := 0
  -- 2.
  let msg := base_2b M lgw len₁ (ceilDiv_le (by simp [len₁_mul, Nat.mul_comm]))
  -- 3., 5.
  for i in List.finRange len₁ do
    -- 4.
    csum := csum + w - 1 - msg[i].val
  -- 6.
  csum := csum <<< ((8 - (len₂ * lgw) mod 8) mod 8).val
  -- 7.
  let msg := msg ++ base_2b (toByte csum (ceilDiv (len₂ * lgw) 8)) lgw len₂
  -- 8.
  let mut skADRS := ADRS
  -- 9.
  skADRS := skADRS.setTypeAndClear WOTS_PRF
  -- 10.
  skADRS := skADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 11., 16.
  for i in List.finRange len do
    -- 12.
    skADRS := skADRS.setChainAddress i
    -- 13.
    let sk := PRF PK_seed SK_seed skADRS
    -- 14.
    ADRS := ADRS.setChainAddress i
    -- 15.
    sig := sig.set i (chain sk 0 msg[i] PK_seed ADRS)
  -- 17.
  return sig

/-- Algorithm 8. -/
def wots_pkFromSig (sig : Vector (𝔹 n) len) (M PK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  let mut tmp : Vector (𝔹 n) len := 0
  -- 1.
  let mut csum := 0
  -- 2.
  let msg := base_2b M lgw len₁ (ceilDiv_le (by simp [len₁_mul, Nat.mul_comm]))
  -- 3., 5.
  for i in List.finRange len₁ do
    -- 4.
    csum := csum + w - 1 - msg[i].val
  -- 6.
  csum := csum <<< ((8 - (len₂ * lgw) mod 8) mod 8).val
  -- 7.
  let msg := msg ++ base_2b (toByte csum (ceilDiv (len₂ * lgw) 8)) lgw len₂
  -- 8., 11.
  for i in List.finRange len do
    -- 9.
    ADRS := ADRS.setChainAddress i
    -- 10.
    tmp := tmp.set i (chain sig[i] msg[i] (w - 1 - msg[i]) PK_seed ADRS (by have := msg[i].isLt; bound))
  -- 12.
  let mut wotspkADRS := ADRS
  -- 13.
  wotspkADRS := wotspkADRS.setTypeAndClear WOTS_PK
  -- 14.
  wotspkADRS := wotspkADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 15.
  let pk_sig := T len PK_seed wotspkADRS tmp.flatten len_le
  -- 16.
  return pk_sig

/-! ## 6 XMSS -/

/-- Figure 11, and the parts that steps 3 and 4 of Algorithm 11 take. -/
abbrev XMSSSignature := 𝔹 ((h' + len) * n)

def XMSSSignature.getWOTSSig (SIG : XMSSSignature) : Vector (𝔹 n) len :=
  strings (slice SIG 0 (len * n) _ (by grind))
def XMSSSignature.getXMSSAUTH (SIG : XMSSSignature) : Vector (𝔹 n) h' :=
  strings (slice SIG (len * n) ((len + h') * n) _ (by grind))

/-- Algorithm 9. -/
def xmss_node (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (ADRS : Address)
    (pre : z ≤ h' ∧ i < 2 ^ (h' - z)) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1.
  if hz : z = 0 then
    -- 2.
    ADRS := ADRS.setTypeAndClear WOTS_HASH
    -- 3.
    ADRS := ADRS.setKeyPairAddress i
    -- 4., 13.
    return wots_pkGen SK_seed PK_seed ADRS
  -- 5., 12.
  else
    have := two_pow_level 1 ⟨hz, pre.1⟩
    -- 6.
    let lnode := xmss_node SK_seed (2 * i) (z - 1) PK_seed ADRS (by omega)
    -- 7.
    let rnode := xmss_node SK_seed (2 * i + 1) (z - 1) PK_seed ADRS (by omega)
    -- 8.
    ADRS := ADRS.setTypeAndClear TREE
    -- 9.
    ADRS := ADRS.setTreeHeight z
    -- 10.
    ADRS := ADRS.setTreeIndex i
    -- 11., 13.
    return H PK_seed ADRS (lnode ++ rnode)
termination_by z

/-- Algorithm 10. -/
def xmss_sign (M SK_seed : 𝔹 n) (idx : Fin (2 ^ h')) (PK_seed : 𝔹 n) (ADRS : Address) : XMSSSignature :=
  Id.run do
  let mut ADRS := ADRS
  let mut AUTH : Vector (𝔹 n) h' := 0
  -- 1., 4.
  for j in List.finRange h' do
    -- 2.
    let k := idx.val / 2 ^ j.val ^^^ 1
    -- 3.
    AUTH := AUTH.set j (xmss_node SK_seed k j PK_seed ADRS ⟨by omega, sibling_lt idx.isLt j.isLt⟩)
  -- 5.
  ADRS := ADRS.setTypeAndClear WOTS_HASH
  -- 6.
  ADRS := ADRS.setKeyPairAddress idx
  -- 7.
  let sig := wots_sign M SK_seed PK_seed ADRS
  -- 8.
  let SIG_XMSS := sig.flatten ++ AUTH.flatten
  -- 9.
  return SIG_XMSS.cast (by grind)

/-- Algorithm 11. -/
def xmss_pkFromSig (idx : Fin (2 ^ h')) (SIG_XMSS : XMSSSignature) (M PK_seed : 𝔹 n) (ADRS : Address) : 𝔹 n :=
  Id.run do
  let mut ADRS := ADRS
  -- 1.
  ADRS := ADRS.setTypeAndClear WOTS_HASH
  -- 2.
  ADRS := ADRS.setKeyPairAddress idx
  -- 3.
  let sig := SIG_XMSS.getWOTSSig
  -- 4.
  let AUTH := SIG_XMSS.getXMSSAUTH
  -- 5.
  let mut node₀ := wots_pkFromSig sig M PK_seed ADRS
  -- 6.
  ADRS := ADRS.setTypeAndClear TREE
  -- 7.
  ADRS := ADRS.setTreeIndex idx
  -- 8., 18.
  for k in List.finRange h' do
    let mut node₁ := node₀
    -- 9.
    ADRS := ADRS.setTreeHeight (k.val + 1)
    -- 10.
    if idx.val / 2 ^ k.val % 2 = 0 then
      -- 11.
      ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
      -- 12.
      node₁ := H PK_seed ADRS (node₀ ++ AUTH[k])
    -- 13., 16.
    else
      -- 14.
      ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
      -- 15.
      node₁ := H PK_seed ADRS (AUTH[k] ++ node₀)
    -- 17.
    node₀ := node₁
  -- 19.
  return node₀

/-! ## 7 The hypertree -/

/-- Figure 13, and the parts that steps 3 and 10 of Algorithm 13 take. -/
abbrev HTSignature := 𝔹 ((h + d * len) * n)

omit [Functions] in
theorem HTSignature.length : d * ((h' + len) * n) = (h + d * len) * n := by have := h_eq; grind

def HTSignature.getXMSSSignature (SIG : HTSignature) (j : Nat) (pre : j < d := by bound) : XMSSSignature :=
  slice SIG (j * (h' + len) * n) ((j + 1) * (h' + len) * n) _
    ⟨by grind, by rw [← length, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ pre⟩

/-- Algorithm 12. -/
def ht_sign (M SK_seed PK_seed : 𝔹 n) (idx_tree : Fin (2 ^ (h - h'))) (idx_leaf : Fin (2 ^ h')) : HTSignature :=
  Id.run do
  have := Parameters.shape
  let mut (idx_tree, idx_leaf) := (idx_tree.val, idx_leaf)
  let mut SIG_HT : Vector XMSSSignature d := 0
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 3.
  let mut SIG_tmp := xmss_sign M SK_seed idx_leaf PK_seed ADRS
  -- 4.
  SIG_HT := SIG_HT.set 0 SIG_tmp
  -- 5.
  let mut root := xmss_pkFromSig idx_leaf SIG_tmp M PK_seed ADRS
  -- 6., 16.
  for ⟨j, _⟩ in between 1 (d - 1) do
    -- 7.
    idx_leaf := idx_tree mod 2 ^ h'
    -- 8.
    idx_tree := idx_tree >>> h'
    -- 9.
    ADRS := ADRS.setLayerAddress j
    -- 10.
    ADRS := ADRS.setTreeAddress idx_tree
    -- 11.
    SIG_tmp := xmss_sign root SK_seed idx_leaf PK_seed ADRS
    -- 12.
    SIG_HT := SIG_HT.set j SIG_tmp
    -- 13., 15.
    if j < d - 1 then
      -- 14.
      root := xmss_pkFromSig idx_leaf SIG_tmp root PK_seed ADRS
  -- 17.
  return SIG_HT.flatten.cast HTSignature.length

/-- Algorithm 13. -/
def ht_verify (M : 𝔹 n) (SIG_HT : HTSignature) (PK_seed : 𝔹 n) (idx_tree : Fin (2 ^ (h - h')))
    (idx_leaf : Fin (2 ^ h')) (PK_root : 𝔹 n) : Bool := Id.run do
  have := Parameters.shape
  let mut (idx_tree, idx_leaf) := (idx_tree.val, idx_leaf)
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 3.
  let mut SIG_tmp := SIG_HT.getXMSSSignature 0
  -- 4.
  let mut node := xmss_pkFromSig idx_leaf SIG_tmp M PK_seed ADRS
  -- 5., 12.
  for ⟨j, _⟩ in between 1 (d - 1) do
    -- 6.
    idx_leaf := idx_tree mod 2 ^ h'
    -- 7.
    idx_tree := idx_tree >>> h'
    -- 8.
    ADRS := ADRS.setLayerAddress j
    -- 9.
    ADRS := ADRS.setTreeAddress idx_tree
    -- 10.
    SIG_tmp := SIG_HT.getXMSSSignature j
    -- 11.
    node := xmss_pkFromSig idx_leaf SIG_tmp node PK_seed ADRS
  -- 13., 14.
  if node = PK_root then return true
  -- 15., 16., 17.
  else return false

/-! ## 8 FORS -/

/-- 8. -/
abbrev t : Nat := 2 ^ a

/-- Figure 14, and the parts that steps 3 and 7 of Algorithm 17 take. -/
abbrev FORSSignature := 𝔹 (k * (1 + a) * n)

omit [Functions] in
theorem FORSSignature.bound (i : Fin k) : (i + 1) * (a + 1) * n ≤ k * (1 + a) * n :=
  Nat.mul_le_mul_right n (Nat.mul_le_mul i.isLt (by omega))

def FORSSignature.getSK (SIG : FORSSignature) (i : Fin k) : 𝔹 n :=
  slice SIG (i * (a + 1) * n) ((i * (a + 1) + 1) * n) _ (by have := bound i; grind)
def FORSSignature.getAUTH (SIG : FORSSignature) (i : Fin k) : Vector (𝔹 n) a :=
  strings (slice SIG ((i * (a + 1) + 1) * n) ((i + 1) * (a + 1) * n) _ ⟨by grind, bound i⟩)

/-- Algorithm 14. -/
def fors_skGen (SK_seed PK_seed : 𝔹 n) (ADRS : Address) (idx : Nat) : 𝔹 n := Id.run do
  -- 1.
  let mut skADRS := ADRS
  -- 2.
  skADRS := skADRS.setTypeAndClear FORS_PRF
  -- 3.
  skADRS := skADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 4.
  skADRS := skADRS.setTreeIndex idx
  -- 5.
  return PRF PK_seed SK_seed skADRS

/-- Algorithm 15. -/
def fors_node (SK_seed : 𝔹 n) (i z : Nat) (PK_seed : 𝔹 n) (ADRS : Address)
    (pre : z ≤ a ∧ i < k * 2 ^ (a - z)) : 𝔹 n := Id.run do
  let mut ADRS := ADRS
  -- 1.
  if hz : z = 0 then
    -- 2.
    let sk := fors_skGen SK_seed PK_seed ADRS i
    -- 3.
    ADRS := ADRS.setTreeHeight 0
    -- 4.
    ADRS := ADRS.setTreeIndex i
    -- 5., 13.
    return F PK_seed ADRS sk
  -- 6., 12.
  else
    have := two_pow_level k ⟨hz, pre.1⟩
    -- 7.
    let lnode := fors_node SK_seed (2 * i) (z - 1) PK_seed ADRS (by omega)
    -- 8.
    let rnode := fors_node SK_seed (2 * i + 1) (z - 1) PK_seed ADRS (by omega)
    -- 9.
    ADRS := ADRS.setTreeHeight z
    -- 10.
    ADRS := ADRS.setTreeIndex i
    -- 11., 13.
    return H PK_seed ADRS (lnode ++ rnode)
termination_by z

/-- Algorithm 16. -/
def fors_sign (md : 𝔹 (ceilDiv (k * a) 8)) (SK_seed PK_seed : 𝔹 n) (ADRS : Address) : FORSSignature := Id.run do
  -- 1.
  let mut SIG_FORS : Vector (𝔹 (n + a * n)) k := 0
  -- 2.
  let indices := base_2b md a k
  -- 3., 10.
  for i in List.finRange k do
    let mut AUTH : Vector (𝔹 n) a := 0
    -- 4.
    let sk := fors_skGen SK_seed PK_seed ADRS (i * 2 ^ a + indices[i].val)
    -- 5., 8.
    for j in List.finRange a do
      -- 6.
      let s := indices[i].val / 2 ^ j.val ^^^ 1
      -- 7.
      AUTH := AUTH.set j (fors_node SK_seed (i * 2 ^ (a - j) + s) j PK_seed ADRS (by
        have := sibling_lt indices[i].isLt j.isLt; have := Nat.mul_le_mul_right (2 ^ (a - j)) i.isLt; grind))
    -- 4., 9.
    SIG_FORS := SIG_FORS.set i (sk ++ AUTH.flatten)
  -- 11.
  return SIG_FORS.flatten.cast (by grind)

/-- Algorithm 17. -/
def fors_pkFromSig (SIG_FORS : FORSSignature) (md : 𝔹 (ceilDiv (k * a) 8)) (PK_seed : 𝔹 n) (ADRS : Address) :
    𝔹 n := Id.run do
  let mut ADRS := ADRS
  let mut root : Vector (𝔹 n) k := 0
  -- 1.
  let indices := base_2b md a k
  -- 2., 20.
  for i in List.finRange k do
    -- 3.
    let sk := SIG_FORS.getSK i
    -- 4.
    ADRS := ADRS.setTreeHeight 0
    -- 5.
    ADRS := ADRS.setTreeIndex (i * 2 ^ a + indices[i].val)
    -- 6.
    let mut node₀ := F PK_seed ADRS sk
    -- 7.
    let auth := SIG_FORS.getAUTH i
    -- 8., 18.
    for j in List.finRange a do
      let mut node₁ := node₀
      -- 9.
      ADRS := ADRS.setTreeHeight (j.val + 1)
      -- 10.
      if indices[i].val / 2 ^ j.val % 2 = 0 then
        -- 11.
        ADRS := ADRS.setTreeIndex (ADRS.getTreeIndex / 2)
        -- 12.
        node₁ := H PK_seed ADRS (node₀ ++ auth[j])
      -- 13., 16.
      else
        -- 14.
        ADRS := ADRS.setTreeIndex ((ADRS.getTreeIndex - 1) / 2)
        -- 15.
        node₁ := H PK_seed ADRS (auth[j] ++ node₀)
      -- 17.
      node₀ := node₁
    -- 19.
    root := root.set i node₀
  -- 21.
  let mut forspkADRS := ADRS
  -- 22.
  forspkADRS := forspkADRS.setTypeAndClear FORS_ROOTS
  -- 23.
  forspkADRS := forspkADRS.setKeyPairAddress ADRS.getKeyPairAddress
  -- 24.
  let pk := T k PK_seed forspkADRS root.flatten k_le.1
  -- 25.
  return pk

/-! ## 9 Internal functions -/

/-- Figure 16. -/
structure PublicKey where
  (seed root : 𝔹 n)

def PublicKey.bytes (PK : PublicKey) : 𝔹 (2 * n) := (PK.seed ++ PK.root).cast (by omega)

/-- Figure 15. -/
structure PrivateKey where
  (seed prf : 𝔹 n)
  PK : PublicKey

def PrivateKey.bytes (SK : PrivateKey) : 𝔹 (4 * n) :=
  (SK.seed ++ SK.prf ++ SK.PK.seed ++ SK.PK.root).cast (by omega)

/-- Figure 17, and the parts that steps 5 to 7 of Algorithm 20 take. -/
abbrev Signature := 𝔹 ((1 + k * (1 + a) + h + d * len) * n)

def Signature.getR (SIG : Signature) : 𝔹 n := slice SIG 0 n _ (by grind)
def Signature.getSIG_FORS (SIG : Signature) : FORSSignature := slice SIG n ((1 + k * (1 + a)) * n) _ (by grind)
def Signature.getSIG_HT (SIG : Signature) : HTSignature :=
  slice SIG ((1 + k * (1 + a)) * n) ((1 + k * (1 + a) + h + d * len) * n) _ (by grind)

/-- Algorithm 18. -/
def slh_keygen_internal (SK_seed SK_prf PK_seed : 𝔹 n) : PrivateKey × PublicKey := Id.run do
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  ADRS := ADRS.setLayerAddress (d - 1)
  -- 3.
  let PK_root := xmss_node SK_seed 0 h' PK_seed ADRS (by simp)
  -- 4.
  return (⟨SK_seed, SK_prf, PK_seed, PK_root⟩, ⟨PK_seed, PK_root⟩)

/-- Algorithm 19. `addrnd` is `none` in the deterministic variant. -/
def slh_sign_internal (M : Bytes) (SK : PrivateKey) (addrnd : Option (𝔹 n)) (pre : Takes M.length := by bound) :
    Signature := Id.run do
  have := ceilDiv_h
  let PK := SK.PK
  -- 1.
  let mut ADRS : Address := toByte 0 32
  -- 2.
  let opt_rand := match addrnd with
    | some addrnd => addrnd
    | none => PK.seed
  -- 3., 4.
  let R := PRF_msg SK.prf opt_rand M
  -- 5.
  let digest := H_msg R PK.seed PK.root M
  -- 6.
  let md := slice digest 0 (ceilDiv (k * a) 8) _ (by grind [m])
  -- 7.
  let tmp_idx_tree := slice digest (ceilDiv (k * a) 8) (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8)
    (ceilDiv (h - h / d) 8) (by grind [m])
  -- 8.
  let tmp_idx_leaf := slice digest (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8)
    (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8 + ceilDiv h (8 * d)) (ceilDiv h (8 * d)) (by grind [m])
  -- 9.
  let idx_tree := toInt tmp_idx_tree mod 2 ^ (h - h / d)
  -- 10.
  let idx_leaf := toInt tmp_idx_leaf mod 2 ^ (h / d)
  -- 11.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 12.
  ADRS := ADRS.setTypeAndClear FORS_TREE
  -- 13.
  ADRS := ADRS.setKeyPairAddress idx_leaf
  -- 14.
  let SIG_FORS := fors_sign md SK.seed PK.seed ADRS
  -- 15.
  let SIG := R ++ SIG_FORS
  -- 16.
  let PK_FORS := fors_pkFromSig SIG_FORS md PK.seed ADRS
  -- 17.
  let SIG_HT := ht_sign PK_FORS SK.seed PK.seed idx_tree idx_leaf
  -- 18.
  let SIG := SIG ++ SIG_HT
  -- 19.
  return SIG.cast (by grind)

/-- Algorithm 20. -/
def slh_verify_internal (M SIG : Bytes) (PK : PublicKey) (pre : Takes M.length := by bound) : Bool :=
  -- 1., 2., 3.
  if _ : SIG.length ≠ (1 + k * (1 + a) + h + d * len) * n then false else Id.run do
  have := ceilDiv_h
  let SIG : Signature := first _ SIG
  -- 4.
  let mut ADRS : Address := toByte 0 32
  -- 5.
  let R := SIG.getR
  -- 6.
  let SIG_FORS := SIG.getSIG_FORS
  -- 7.
  let SIG_HT := SIG.getSIG_HT
  -- 8.
  let digest := H_msg R PK.seed PK.root M
  -- 9.
  let md := slice digest 0 (ceilDiv (k * a) 8) _ (by grind [m])
  -- 10.
  let tmp_idx_tree := slice digest (ceilDiv (k * a) 8) (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8)
    (ceilDiv (h - h / d) 8) (by grind [m])
  -- 11.
  let tmp_idx_leaf := slice digest (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8)
    (ceilDiv (k * a) 8 + ceilDiv (h - h / d) 8 + ceilDiv h (8 * d)) (ceilDiv h (8 * d)) (by grind [m])
  -- 12.
  let idx_tree := toInt tmp_idx_tree mod 2 ^ (h - h / d)
  -- 13.
  let idx_leaf := toInt tmp_idx_leaf mod 2 ^ (h / d)
  -- 14.
  ADRS := ADRS.setTreeAddress idx_tree
  -- 15.
  ADRS := ADRS.setTypeAndClear FORS_TREE
  -- 16.
  ADRS := ADRS.setKeyPairAddress idx_leaf
  -- 17.
  let PK_FORS := fors_pkFromSig SIG_FORS md PK.seed ADRS
  -- 18.
  return ht_verify PK_FORS SIG_HT PK.seed idx_tree idx_leaf PK.root

/-- 3.1: public-key validation. -/
def checkPublicKey (pk : Bytes) : Option PublicKey :=
  if _ : pk.length ≠ 2 * n then none else
  let pk := first (2 * n) pk
  some ⟨slice pk 0 n n, slice pk n (2 * n) n⟩

/-- 3.1: assurance of private-key possession by regeneration. -/
def checkPrivateKey (sk : Bytes) : Option PrivateKey :=
  if _ : sk.length ≠ 4 * n then none else
  let sk := first (4 * n) sk
  let (SK, PK) := slh_keygen_internal (slice sk 0 n n) (slice sk n (2 * n) n) (slice sk (2 * n) (3 * n) n)
  if PK.root ≠ slice sk (3 * n) (4 * n) n then none else some SK

end

/-! ## 10 External functions -/

/-- 10.2.2, 11.1: the functions of FIPS 202 on byte strings. The length `d` of the output is given in bits. -/
def SHAKE128 (M : Bytes) (d : Nat) {ℓ : Nat} (pre : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((Fips202.SHAKE128 (bitsOfBytesLsb M) d).cast pre)
def SHAKE256 (M : Bytes) (d : Nat) {ℓ : Nat} (pre : d = 8 * ℓ := by bound) : 𝔹 ℓ :=
  bytesOfBitsLsb ((Fips202.SHAKE256 (bitsOfBytesLsb M) d).cast pre)

/-- 10.2.2, 11.2: the functions of FIPS 180-4 on byte strings. -/
def SHA256 (M : Bytes) (pre : M.length < 2 ^ 61 := by bound) : 𝔹 32 := Fips180.SHA256.bytes M pre
def SHA512 (M : Bytes) (pre : M.length < 2 ^ 125 := by bound) : 𝔹 64 := Fips180.SHA512.bytes M pre

/-- 10.2.2: a pre-hash function, as what its case of the switch assigns to `OID` and `PH_M`. -/
structure PreHash where
  OID : Bytes
  L : Nat
  Takes : Nat → Prop
  hash (M : Bytes) (pre : Takes M.length := by bound) : 𝔹 L

/-- Algorithm 23, the cases of the switch. -/
-- 9., 10., 11.
def PreHash.SHA256 : PreHash := ⟨toByte 0x0609608648016503040201 11, 32, (· < 2 ^ 61), @Fips205Second.SHA256⟩
-- 12., 13., 14.
def PreHash.SHA512 : PreHash := ⟨toByte 0x0609608648016503040203 11, 64, (· < 2 ^ 125), @Fips205Second.SHA512⟩
-- 15., 16., 17.
def PreHash.SHAKE128 : PreHash :=
  ⟨toByte 0x060960864801650304020B 11, 32, fun _ => True, fun M _ => Fips205Second.SHAKE128 M 256⟩
-- 18., 19., 20.
def PreHash.SHAKE256 : PreHash :=
  ⟨toByte 0x060960864801650304020C 11, 64, fun _ => True, fun M _ => Fips205Second.SHAKE256 M 512⟩

section
variable [Parameters] [Functions]

/-- Algorithm 21. -/
def slh_keygen
    -- 1., 2., 3.
    (SK_seed SK_prf PK_seed : RBG n) : Option (PrivateKey × PublicKey) := Id.run do
  -- 4., 5., 6.
  let (some SK_seed, some SK_prf, some PK_seed) := (SK_seed, SK_prf, PK_seed) | return none
  -- 7.
  return some (slh_keygen_internal SK_seed SK_prf PK_seed)

/-- 10.2: the variants of signing. The hedged one draws `addrnd`. -/
inductive Variant
  | hedged (addrnd : RBG n)
  | deterministic

/-- Algorithm 22. -/
def slh_sign (M ctx : Bytes) (SK : PrivateKey) (variant : Variant)
    (pre : Takes (1 + 1 + ctx.length + M.length) := by bound) : Option Signature := Id.run do
  -- 1., 2., 3.
  if ctx.length > 255 then return none
  let mut addrnd := none
  -- 4.
  if let .hedged drawn := variant then
    addrnd := drawn
    -- 5., 6., 7.
    if addrnd = none then return none
  -- 8.
  let M' := (toByte 0 1).toList ++ toByte ctx.length 1 ++ ctx ++ M
  -- 9.
  let SIG := slh_sign_internal M' SK addrnd (by simpa +zetaDelta [← Nat.add_assoc] using pre)
  -- 10.
  return some SIG

/-- Algorithm 23. -/
def hash_slh_sign (M ctx : Bytes) (PH : PreHash) (SK : PrivateKey) (variant : Variant)
    (pre : PH.Takes M.length ∧ Takes (1 + 1 + ctx.length + PH.OID.length + PH.L) := by bound) :
    Option Signature := Id.run do
  -- 1., 2., 3.
  if ctx.length > 255 then return none
  let mut addrnd := none
  -- 4.
  if let .hedged drawn := variant then
    addrnd := drawn
    -- 5., 6., 7.
    if addrnd = none then return none
  -- 8., 21., 22., 23.
  let OID := PH.OID
  let PH_M := PH.hash M pre.1
  -- 24.
  let M' := (toByte 1 1).toList ++ toByte ctx.length 1 ++ ctx ++ OID ++ PH_M
  -- 25.
  let SIG := slh_sign_internal M' SK addrnd (by simpa +zetaDelta [← Nat.add_assoc] using pre.2)
  -- 26.
  return some SIG

/-- Algorithm 24. -/
def slh_verify (M SIG ctx : Bytes) (PK : PublicKey)
    (pre : Takes (1 + 1 + ctx.length + M.length) := by bound) : Bool :=
  -- 1., 2., 3.
  if ctx.length > 255 then false else
  -- 4.
  let M' := (toByte 0 1).toList ++ toByte ctx.length 1 ++ ctx ++ M
  -- 5.
  slh_verify_internal M' SIG PK (by simpa +zetaDelta [← Nat.add_assoc] using pre)

/-- Algorithm 25. The cases of the switch are those of Algorithm 23. -/
def hash_slh_verify (M SIG ctx : Bytes) (PH : PreHash) (PK : PublicKey)
    (pre : PH.Takes M.length ∧ Takes (1 + 1 + ctx.length + PH.OID.length + PH.L) := by bound) : Bool :=
  -- 1., 2., 3.
  if ctx.length > 255 then false else
  -- 4., 5., 6., 7., 8., 9., 10., 11., 12., 13., 14., 15., 16., 17., 18., 19.
  let OID := PH.OID
  let PH_M := PH.hash M pre.1
  -- 20.
  let M' := (toByte 1 1).toList ++ toByte ctx.length 1 ++ ctx ++ OID ++ PH_M
  -- 21.
  slh_verify_internal M' SIG PK (by simpa +zetaDelta [← Nat.add_assoc] using pre.2)

end

/-! ## 11 Parameter sets -/

/-- 11.1. -/
@[reducible] def SHAKE [Parameters] : Functions where
  Takes _ := True
  H_msg R PK_seed PK_root M _ := SHAKE256 ((R ++ PK_seed ++ PK_root).toList ++ M) (8 * m)
  PRF PK_seed SK_seed ADRS := SHAKE256 (PK_seed ++ ADRS ++ SK_seed) (8 * n)
  PRF_msg SK_prf opt_rand M _ := SHAKE256 ((SK_prf ++ opt_rand).toList ++ M) (8 * n)
  F PK_seed ADRS M₁ := SHAKE256 (PK_seed ++ ADRS ++ M₁) (8 * n)
  H PK_seed ADRS M₂ := SHAKE256 (PK_seed ++ ADRS ++ M₂) (8 * n)
  T _ PK_seed ADRS M _ := SHAKE256 (PK_seed ++ ADRS ++ M) (8 * n)

/-- MGF1 refuses only a mask or a seed that is too long. -/
theorem MGF1_isSome {Hash : Hash} {mgfSeed : Bytes} {maskLen : Nat}
    (pre : maskLen ≤ 2 ^ 32 * Hash.L ∧ mgfSeed.length + 4 < Hash.max) : (Rfc8017.MGF1 Hash mgfSeed maskLen).isSome := by
  have T (c : Nat) (hc : c ≤ 2 ^ 32) : (Rfc8017.MGF1.T Hash mgfSeed pre.2 c).isSome := by
    induction c with
    | zero => rfl
    | succ c ih =>
      obtain ⟨T, e⟩ := Option.isSome_iff_exists.1 (ih (by omega))
      simp [Rfc8017.MGF1.T, e, Rfc8017.I2OSP, show ¬256 ^ 4 ≤ c by omega]
  have : NeZero Hash.L := ⟨by have := Hash.sizes; omega⟩
  obtain ⟨T, e⟩ := Option.isSome_iff_exists.1 (T _ (ceilDiv_le pre.1))
  simp [Rfc8017.MGF1, Nat.not_lt.2 pre.1, pre.2, e]

/-- 11.2: MGF1 from RFC 8017. -/
def MGF1_SHA256 (mgfSeed : Bytes) (maskLen : Nat)
    (pre : maskLen ≤ 2 ^ 32 * 32 ∧ mgfSeed.length + 4 < 2 ^ 61 := by bound) : 𝔹 maskLen :=
  (Rfc8017.MGF1 Fips180.SHA256.bytes mgfSeed maskLen).get (MGF1_isSome pre)
def MGF1_SHA512 (mgfSeed : Bytes) (maskLen : Nat)
    (pre : maskLen ≤ 2 ^ 32 * 64 ∧ mgfSeed.length + 4 < 2 ^ 125 := by bound) : 𝔹 maskLen :=
  (Rfc8017.MGF1 Fips180.SHA512.bytes mgfSeed maskLen).get (MGF1_isSome pre)

/-- 11.2: HMAC from FIPS 198-1, on byte strings. -/
def HMAC_SHA256 (K text : Bytes) (pre : K.length < 2 ^ 61 ∧ 64 + text.length < 2 ^ 61 := by bound) : 𝔹 32 :=
  bytesOfBitsMsb (Fips198.HMAC bitsMsb (B := 64) @Fips180.SHA256 (bitsOfBytesMsb K) (bitsOfBytesMsb text))
def HMAC_SHA512 (K text : Bytes) (pre : K.length < 2 ^ 125 ∧ 128 + text.length < 2 ^ 125 := by bound) : 𝔹 64 :=
  bytesOfBitsMsb (Fips198.HMAC bitsMsb (B := 128) @Fips180.SHA512 (bitsOfBytesMsb K) (bitsOfBytesMsb text))

/-- Figure 18. -/
abbrev Compressed := 𝔹 22

/-- 11.2: `ADRS^c`. -/
def Address.c (ADRS : Address) : Compressed :=
  #v[ADRS[3]] ++ slice ADRS 8 16 ++ #v[ADRS[19]] ++ slice ADRS 20 32

namespace Compressed
variable (ADRS : Compressed)

/-- Table 3. -/
def setLayerAddress (l : Nat) : Compressed := toByte l 1 ++ slice ADRS 1 22
def setTreeAddress (t : Nat) : Compressed := slice ADRS 0 1 ++ toByte t 8 ++ slice ADRS 9 22
def setTypeAndClear (Y : Nat) : Compressed := slice ADRS 0 9 ++ toByte Y 1 ++ toByte 0 12
def setKeyPairAddress (i : Nat) : Compressed := slice ADRS 0 10 ++ toByte i 4 ++ slice ADRS 14 22
def setChainAddress (i : Nat) : Compressed := slice ADRS 0 14 ++ toByte i 4 ++ slice ADRS 18 22
def setTreeHeight (i : Nat) : Compressed := slice ADRS 0 14 ++ toByte i 4 ++ slice ADRS 18 22
def setHashAddress (i : Nat) : Compressed := slice ADRS 0 18 ++ toByte i 4
def setTreeIndex (i : Nat) : Compressed := slice ADRS 0 18 ++ toByte i 4
def getKeyPairAddress : Nat := toInt (slice ADRS 10 14)
def getTreeIndex : Nat := toInt (slice ADRS 18 22)

end Compressed

/-- The sizes that the calls of SHA-2 and MGF1 below need. -/
theorem sizes [Parameters] : n ≤ 32 ∧ m ≤ 2 ^ 32 ∧ ∀ ℓ ≤ 2 ^ 32, ℓ * n ≤ 2 ^ 37 := by
  have := Parameters.shape; have := Parameters.fit; have := k_le
  have hn : n ≤ 32 := by grind
  exact ⟨hn, by simp only [m, ceilDiv, h']; omega, fun ℓ hℓ => by have := Nat.mul_le_mul hℓ hn; omega⟩

/-- 11.2.1. -/
@[reducible] def SHA2_category1 [Parameters] (_ : n = 16 := by decide) : Functions :=
  have := sizes
  { Takes ℓ := 64 + n + ℓ < 2 ^ 61
    H_msg R PK_seed PK_root M _ :=
      MGF1_SHA256 (R ++ PK_seed ++ SHA256 ((R ++ PK_seed ++ PK_root).toList ++ M)) m
    PRF PK_seed SK_seed ADRS := Trunc n (SHA256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ SK_seed))
    PRF_msg SK_prf opt_rand M _ := Trunc n (HMAC_SHA256 SK_prf (opt_rand.toList ++ M))
    F PK_seed ADRS M₁ := Trunc n (SHA256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M₁))
    H PK_seed ADRS M₂ := Trunc n (SHA256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M₂))
    T ℓ PK_seed ADRS M pre :=
      have := sizes.2.2 ℓ pre
      Trunc n (SHA256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M)) }

/-- 11.2.2. -/
@[reducible] def SHA2_categories3and5 [Parameters] (_ : n = 24 ∨ n = 32 := by decide) : Functions :=
  have := sizes
  { Takes ℓ := 128 + n + ℓ < 2 ^ 125
    H_msg R PK_seed PK_root M _ :=
      MGF1_SHA512 (R ++ PK_seed ++ SHA512 ((R ++ PK_seed ++ PK_root).toList ++ M)) m
    PRF PK_seed SK_seed ADRS := Trunc n (SHA256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ SK_seed))
    PRF_msg SK_prf opt_rand M _ := Trunc n (HMAC_SHA512 SK_prf (opt_rand.toList ++ M))
    F PK_seed ADRS M₁ := Trunc n (SHA256 (PK_seed ++ toByte 0 (64 - n) ++ ADRS.c ++ M₁))
    H PK_seed ADRS M₂ := Trunc n (SHA512 (PK_seed ++ toByte 0 (128 - n) ++ ADRS.c ++ M₂))
    T ℓ PK_seed ADRS M pre :=
      have := sizes.2.2 ℓ pre
      Trunc n (SHA512 (PK_seed ++ toByte 0 (128 - n) ++ ADRS.c ++ M)) }

/-- Table 2: the six sets of values. -/
@[reducible] def values128s : Parameters := {n := 16, h := 63, d := 7, a := 12, k := 14, lgw := 4}
@[reducible] def values128f : Parameters := {n := 16, h := 66, d := 22, a := 6, k := 33, lgw := 4}
@[reducible] def values192s : Parameters := {n := 24, h := 63, d := 7, a := 14, k := 17, lgw := 4}
@[reducible] def values192f : Parameters := {n := 24, h := 66, d := 22, a := 8, k := 33, lgw := 4}
@[reducible] def values256s : Parameters := {n := 32, h := 64, d := 8, a := 14, k := 22, lgw := 4}
@[reducible] def values256f : Parameters := {n := 32, h := 68, d := 17, a := 9, k := 35, lgw := 4}

/-- 11: a parameter set. -/
structure ParameterSet where
  values : Parameters
  functions : @Functions values
  category : Nat

/-- Table 2. -/
def SLH_DSA_SHA2_128s : ParameterSet := ⟨values128s, @SHA2_category1 values128s rfl, 1⟩
def SLH_DSA_SHAKE_128s : ParameterSet := ⟨values128s, @SHAKE values128s, 1⟩
def SLH_DSA_SHA2_128f : ParameterSet := ⟨values128f, @SHA2_category1 values128f rfl, 1⟩
def SLH_DSA_SHAKE_128f : ParameterSet := ⟨values128f, @SHAKE values128f, 1⟩
def SLH_DSA_SHA2_192s : ParameterSet := ⟨values192s, @SHA2_categories3and5 values192s (.inl rfl), 3⟩
def SLH_DSA_SHAKE_192s : ParameterSet := ⟨values192s, @SHAKE values192s, 3⟩
def SLH_DSA_SHA2_192f : ParameterSet := ⟨values192f, @SHA2_categories3and5 values192f (.inl rfl), 3⟩
def SLH_DSA_SHAKE_192f : ParameterSet := ⟨values192f, @SHAKE values192f, 3⟩
def SLH_DSA_SHA2_256s : ParameterSet := ⟨values256s, @SHA2_categories3and5 values256s (.inr rfl), 5⟩
def SLH_DSA_SHAKE_256s : ParameterSet := ⟨values256s, @SHAKE values256s, 5⟩
def SLH_DSA_SHA2_256f : ParameterSet := ⟨values256f, @SHA2_categories3and5 values256f (.inr rfl), 5⟩
def SLH_DSA_SHAKE_256f : ParameterSet := ⟨values256f, @SHAKE values256f, 5⟩

end Standards.Fips205Second
