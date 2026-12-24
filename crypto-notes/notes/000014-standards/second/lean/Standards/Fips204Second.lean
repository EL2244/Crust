import Standards.Fips180.Fast
import Standards.Fips203.Fast

/-!
# FIPS 204, Module-Lattice-Based Digital Signature Standard (August 2024), second text

In the notation of 2.3, `a || b` is `a ++ b`, `⌊a / b⌋` is `a / b`, `mod±` is `modPM`, `⊥` is `none` and `λ` is `lam`.
The letters b, t, v and M with a hat are written `bh`, `th`, `vh` and `Mh`, and c with a tilde is `ct`. Polynomials
and vectors are added, subtracted and negated with Lean's `+` and `-` on vectors, entry by entry. An array that
the text fills without an initial value starts as zeros. The ranges that the text gives for coefficients are
in the types, so the bounds `a` and `b` of a packing algorithm are its first arguments.
-/
namespace Standards.Fips204Second
open Fips203 (𝔹 Z Absorbing Squeezing)

/-! ## 2 Notation -/

/-- 2.3. -/
abbrev q : Nat := 8380417

/-- 2.3: `[-a, b]`. -/
abbrev Range (a b : Nat) := {x : Int // -a ≤ x ∧ x ≤ b}

instance {a b : Nat} : Zero (Range a b) := ⟨0, by omega⟩

/-- 2.3: the arrays of coefficients or entries that represent elements of `R`, `R_q`, `R_2` and `T_q`. -/
abbrev R := Vector Int 256
abbrev Rq := Vector (Z q) 256
abbrev R₂ := Vector Bool 256
abbrev Tq := Vector (Z q) 256

/-- 2.3: the elements of `R` with coefficients in `[-a, b]`. -/
abbrev RIn (a b : Nat) := Vector (Range a b) 256

/-- 2.3. -/
def bitlen (a : Nat) : Nat := a.log2 + 1

/-- 2.3: `m mod± α`. -/
def modPM (m : Int) (α : Nat) [NeZero α] : Int :=
  let m' : Int := (m mod α).val
  if m' ≤ (α / 2 : Nat) then m' else m' - α

/-- 2.3: the infinity norm. -/
class Norm (α : Type) where
  norm : α → Nat

scoped notation "‖" w "‖∞" => Norm.norm w

instance : Norm Int := ⟨Int.natAbs⟩
instance : Norm (Z q) := ⟨fun w => (modPM w.val q).natAbs⟩
instance {α : Type} {m : Nat} [Norm α] : Norm (Vector α m) := ⟨fun w => w.toList.foldr (fun wᵢ => max ‖wᵢ‖∞) 0⟩

theorem le_norm {α : Type} {m : Nat} [Norm α] {w : Vector α m} {x : α} (h : x ∈ w) : ‖x‖∞ ≤ ‖w‖∞ := by
  rw [← Vector.mem_toList_iff] at h
  show _ ≤ List.foldr _ _ _
  generalize w.toList = l at h
  induction h <;> simp only [List.foldr_cons] <;> omega

/-- 2.4.1: the typecast from `R` to `R_q`. -/
def R.cast (w : R) : Rq := w.map (· mod q)
def RIn.cast {a b : Nat} (w : RIn a b) : Rq := w.map (·.val mod q)

/-! ## 4 Parameter sets -/

/-- Table 1: the parameters that all sets share. -/
abbrev ζ : Nat := 1753
abbrev d : Nat := 13

/-- Table 1: the other parameters, with the ranges that the algorithms need. -/
class ParameterSet where
  (τ lam γ₁ γ₂ k ℓ η ω : Nat)
  range : τ ≤ 64 ∧ γ₁ ∈ [2 ^ 17, 2 ^ 19] ∧ γ₂ ∈ [(q - 1) / 88, (q - 1) / 32] ∧ η ∈ [2, 4] ∧ 0 < ω ∧ ω < 256 := by
    decide

export ParameterSet (τ lam γ₁ γ₂ k ℓ η ω)

/-- Table 1. -/
def β [ParameterSet] : Nat := τ * η

@[reducible] def ML_DSA_44 : ParameterSet :=
  {τ := 39, lam := 128, γ₁ := 2 ^ 17, γ₂ := (q - 1) / 88, k := 4, ℓ := 4, η := 2, ω := 80}
@[reducible] def ML_DSA_65 : ParameterSet :=
  {τ := 49, lam := 192, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, k := 6, ℓ := 5, η := 4, ω := 55}
@[reducible] def ML_DSA_87 : ParameterSet :=
  {τ := 60, lam := 256, γ₁ := 2 ^ 19, γ₂ := (q - 1) / 32, k := 8, ℓ := 7, η := 2, ω := 75}

/-- 5.1: public keys, private keys and signatures. -/
abbrev PublicKey [ParameterSet] := 𝔹 (32 + 32 * k * (bitlen (q - 1) - d))
abbrev PrivateKey [ParameterSet] := 𝔹 (32 + 32 + 64 + 32 * ((ℓ + k) * bitlen (2 * η) + d * k))
abbrev Signature [ParameterSet] := 𝔹 (lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k)

/-- Table 2. -/
theorem sizes : (@PrivateKey ML_DSA_44, @PublicKey ML_DSA_44, @Signature ML_DSA_44) = (𝔹 2560, 𝔹 1312, 𝔹 2420) ∧
    (@PrivateKey ML_DSA_65, @PublicKey ML_DSA_65, @Signature ML_DSA_65) = (𝔹 4032, 𝔹 1952, 𝔹 3309) ∧
    (@PrivateKey ML_DSA_87, @PublicKey ML_DSA_87, @Signature ML_DSA_87) = (𝔹 4896, 𝔹 2592, 𝔹 4627) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 7.1 Conversion between data types -/

/-- Algorithm 9. -/
def IntegerToBits (x α : Nat) : Vector Bool α := Id.run do
  let mut y := zeros α
  -- 1.
  let mut x' := x
  -- 2., 5.
  for i in List.finRange α do
    -- 3.
    y := y.set i (x' % 2 = 1)
    -- 4.
    x' := x' / 2
  -- 6.
  return y

/-- Algorithm 10. -/
def BitsToInteger {α : Nat} (y : Vector Bool α) : Nat := Id.run do
  -- 1.
  let mut x := 0
  -- 2., 4.
  for i in between 1 α do
    -- 3.
    x := 2 * x + y[α - i.val].toNat
  -- 5.
  return x

/-- Algorithm 11. -/
def IntegerToBytes (x α : Nat) : 𝔹 α := Id.run do
  let mut y : 𝔹 α := 0
  -- 1.
  let mut x' := x
  -- 2., 5.
  for i in List.finRange α do
    -- 3.
    y := y.set i (.ofFin (x' mod 256))
    -- 4.
    x' := x' / 256
  -- 6.
  return y

/-- Algorithm 12. -/
def BitsToBytes {α : Nat} (y : Vector Bool α) : 𝔹 (ceilDiv α 8) := Id.run do
  -- 1.
  let mut z : 𝔹 (ceilDiv α 8) := 0
  -- 2., 4.
  for i in List.finRange α do
    have : i / 8 < ceilDiv α 8 := by unfold ceilDiv; omega
    -- 3.
    z := z.set (i / 8) (z[i.val / 8] + (y[i].toNat * 2 ^ (i.val % 8) : Nat))
  -- 5.
  return z

/-- Algorithm 13. -/
def BytesToBits {α : Nat} (z : 𝔹 α) : Vector Bool (8 * α) := Id.run do
  let mut y := zeros (8 * α)
  -- 1.
  let mut z' := z
  -- 2., 7.
  for i in List.finRange α do
    -- 3., 6.
    for j in List.finRange 8 do
      -- 4.
      y := y.set (8 * i + j) (z'[i] % 2 = 1)
      -- 5.
      z' := z'.set i (z'[i] / 2)
  -- 8.
  return y

/-- 7.1: Algorithm 13 on a string whose length the text does not fix. -/
def BytesToBits.list (z : Bytes) : Bits := BytesToBits (first z.length z)

/-- Algorithm 14. -/
def CoeffFromThreeBytes (b₀ b₁ b₂ : Byte) : Option (Z q) := Id.run do
  -- 1.
  let mut b₂' := b₂.toNat
  -- 2., 4.
  if b₂' > 127 then
    -- 3.
    b₂' := b₂' - 128
  -- 5.
  let z := 2 ^ 16 * b₂' + 2 ^ 8 * b₁.toNat + b₀.toNat
  -- 6.
  if h : z < q then return some ⟨z, h⟩
  -- 7., 8.
  else return none

/-- Algorithm 15. -/
def CoeffFromHalfByte [ParameterSet] (b : Fin 16) : Option (Range η η) :=
  -- 1.
  if h : η = 2 ∧ b < 15 then some ⟨2 - (b mod 5).val, by omega⟩
  -- 2., 6.
  else
    -- 3.
    if h : η = 4 ∧ b < 9 then some ⟨4 - b, by omega⟩
    -- 4., 5.
    else none

theorem ceilDiv_256 (c : Nat) : ceilDiv (256 * c) 8 = 32 * c := by unfold ceilDiv; omega

/-- Algorithm 16. -/
def SimpleBitPack (b : Nat) (w : RIn 0 b) : 𝔹 (32 * bitlen b) :=
  -- 1., 2., 3., 4.
  let z := w.flatMap fun wᵢ => IntegerToBits wᵢ.val.toNat (bitlen b)
  -- 5.
  (BitsToBytes z).cast (ceilDiv_256 _)

/-- Algorithm 17. -/
def BitPack (a b : Nat) (w : RIn a b) : 𝔹 (32 * bitlen (a + b)) :=
  -- 1., 2., 3., 4.
  let z := w.flatMap fun wᵢ => IntegerToBits (b - wᵢ.val).toNat (bitlen (a + b))
  -- 5.
  (BitsToBytes z).cast (ceilDiv_256 _)

theorem piece_le {i n : Nat} (c : Nat) (h : i < n) : i * c + c ≤ n * c :=
  Nat.succ_mul i c ▸ Nat.mul_le_mul_right c h

/-- Algorithm 18. -/
def SimpleBitUnpack (b : Nat) (v : 𝔹 (32 * bitlen b)) : R :=
  -- 1.
  let c := bitlen b
  -- 2.
  let z := BytesToBits v
  -- 3., 5., 6.
  .ofFn fun i =>
    have := piece_le c i.isLt
    -- 4.
    BitsToInteger (slice z (i * c) (i * c + c) (s := c))

/-- Algorithm 19. -/
def BitUnpack (a b : Nat) (v : 𝔹 (32 * bitlen (a + b))) : R :=
  -- 1.
  let c := bitlen (a + b)
  -- 2.
  let z := BytesToBits v
  -- 3., 5., 6.
  .ofFn fun i =>
    have := piece_le c i.isLt
    -- 4.
    b - BitsToInteger (slice z (i * c) (i * c + c) (s := c))

variable [P : ParameterSet]

/-- 7.1: the number of 1's in `h`. -/
def ones {k : Nat} (h : Vector R₂ k) : Nat := (h.toList.map (·.count 1)).sum

/-- 7.1: a hint has at most `ω` of them. -/
abbrev Hint := {h : Vector R₂ k // ones h ≤ ω}

/-- Algorithm 20. -/
def HintBitPack (h : Hint) : 𝔹 (ω + k) := Id.run do
  -- 1.
  let mut y : 𝔹 (ω + k) := 0
  -- 2.
  let mut Index := 0
  -- 3., 11.
  for i in List.finRange k do
    -- 4., 9.
    for j in List.finRange 256 do
      -- 5., 8.
      if h.val[i][j] ≠ 0 then
        -- 6.
        y := y.setIfInBounds Index (.ofFin j)
        -- 7.
        Index := Index + 1
    -- 10.
    y := y.set (ω + i) (.ofNat 8 Index)
  -- 12.
  return y

/-- Algorithm 21, the loop at step 7, which gives `h[i]` and `Index`. -/
def HintBitUnpack.while (y : 𝔹 (ω + k)) (i : Fin k) (hy : y[ω + i.val].toNat ≤ ω) (First Index : Nat) (hᵢ : R₂) :
    Option (R₂ × Nat) :=
  -- 7., 14.
  if h : Index < y[ω + i.val].toNat then
    -- 8., 9., 10., 11.
    if Index > First ∧ y[Index - 1] ≥ y[Index] then none else
    -- 12.
    let hᵢ := hᵢ.set y[Index].toNat 1 y[Index].isLt
    -- 13.
    HintBitUnpack.while y i hy First (Index + 1) hᵢ
  else some (hᵢ, Index)
termination_by y[ω + i.val].toNat - Index

/-- Algorithm 21. -/
def HintBitUnpack (y : 𝔹 (ω + k)) : Option (Vector R₂ k) := do
  have := P.range
  -- 1.
  let mut h : Vector R₂ k := .replicate k (zeros 256)
  -- 2.
  let mut Index := 0
  -- 3., 15.
  for i in List.finRange k do
    -- 4., 5.
    if hy : y[ω + i.val].toNat < Index ∨ y[ω + i.val].toNat > ω then none else
    -- 6.
    let First := Index
    let (hᵢ, Index') ← HintBitUnpack.while y i (by omega) First Index h[i]
    (h, Index) := (h.set i hᵢ, Index')
  -- 16., 19.
  for i in between Index (ω - 1) do
    -- 17., 18.
    if y[i.val] ≠ 0 then none
  -- 20.
  return h

/-! ## 7.2 Encodings of ML-DSA keys and signatures -/

omit P in
theorem bitlen_t : bitlen (q - 1) - d = 10 ∧ bitlen (2 ^ (bitlen (q - 1) - d) - 1) = 10 ∧
    bitlen (2 ^ (d - 1) - 1 + 2 ^ (d - 1)) = d := by decide +kernel

theorem bitlen_z : bitlen (γ₁ - 1 + γ₁) = 1 + bitlen (γ₁ - 1) := by
  obtain ⟨-, h, -⟩ := P.range
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> rw [h] <;> decide +kernel

/-- 7.2: `n` strings of length `c`, the first of which begins at `start`. -/
def pieces {m : Nat} (B : 𝔹 m) (start n c : Nat) (h : start + n * c ≤ m) : Vector (𝔹 c) n :=
  .ofFn fun i => have := piece_le c i.isLt; slice B (start + i * c) (start + i * c + c)

/-- Algorithm 22. -/
def pkEncode (ρ : 𝔹 32) (t₁ : Vector (RIn 0 (2 ^ (bitlen (q - 1) - d) - 1)) k) : PublicKey :=
  -- 1.
  let pk := ρ
  -- 2., 3., 4.
  let pk := pk ++ t₁.flatMap (SimpleBitPack (2 ^ (bitlen (q - 1) - d) - 1))
  -- 5.
  pk.cast (by have := bitlen_t; grind)

/-- Algorithm 23. -/
def pkDecode (pk : PublicKey) : 𝔹 32 × Vector R k :=
  -- 1.
  let ρ := slice pk 0 32
  let z := pieces pk 32 k (32 * (bitlen (q - 1) - d)) (by grind)
  -- 2., 3., 4.
  let t₁ := z.map fun zᵢ => SimpleBitUnpack (2 ^ (bitlen (q - 1) - d) - 1) (zᵢ.cast (by have := bitlen_t; grind))
  -- 5.
  (ρ, t₁)

/-- Algorithm 24. -/
def skEncode (ρ K : 𝔹 32) (tr : 𝔹 64) (s₁ : Vector (RIn η η) ℓ) (s₂ : Vector (RIn η η) k)
    (t₀ : Vector (RIn (2 ^ (d - 1) - 1) (2 ^ (d - 1))) k) : PrivateKey :=
  -- 1.
  let sk := ρ ++ K ++ tr
  -- 2., 3., 4.
  let sk := sk ++ s₁.flatMap (BitPack η η)
  -- 5., 6., 7.
  let sk := sk ++ s₂.flatMap (BitPack η η)
  -- 8., 9., 10.
  let sk := sk ++ t₀.flatMap (BitPack (2 ^ (d - 1) - 1) (2 ^ (d - 1)))
  -- 11.
  sk.cast (by rw [bitlen_t.2.2, Nat.two_mul η]; grind)

/-- Algorithm 25. -/
def skDecode (sk : PrivateKey) : 𝔹 32 × 𝔹 32 × 𝔹 64 × Vector R ℓ × Vector R k × Vector R k :=
  -- 1.
  let (ρ, K, tr) := (slice sk 0 32, slice sk 32 64, slice sk 64 128)
  let c := 32 * bitlen (2 * η)
  let y := pieces sk 128 ℓ c (by grind)
  let z := pieces sk (128 + ℓ * c) k c (by grind)
  let w := pieces sk (128 + ℓ * c + k * c) k (32 * d) (by grind)
  -- 2., 3., 4.
  let s₁ := y.map fun yᵢ => BitUnpack η η (yᵢ.cast (by rw [← Nat.two_mul]))
  -- 5., 6., 7.
  let s₂ := z.map fun zᵢ => BitUnpack η η (zᵢ.cast (by rw [← Nat.two_mul]))
  -- 8., 9., 10.
  let t₀ := w.map fun wᵢ => BitUnpack (2 ^ (d - 1) - 1) (2 ^ (d - 1)) (wᵢ.cast (by rw [bitlen_t.2.2]))
  -- 11.
  (ρ, K, tr, s₁, s₂, t₀)

/-- Algorithm 26. -/
def sigEncode (ct : 𝔹 (lam / 4)) (z : Vector (RIn (γ₁ - 1) γ₁) ℓ) (h : Hint) : Signature :=
  -- 1.
  let σ := ct
  -- 2., 3., 4.
  let σ := σ ++ z.flatMap (BitPack (γ₁ - 1) γ₁)
  -- 5.
  let σ := σ ++ HintBitPack h
  -- 6.
  σ.cast (by rw [bitlen_z]; grind)

/-- Algorithm 27. -/
def sigDecode (σ : Signature) : 𝔹 (lam / 4) × Vector R ℓ × Option (Vector R₂ k) :=
  -- 1.
  let c := 32 * (1 + bitlen (γ₁ - 1))
  let ct := slice σ 0 (lam / 4)
  let x := pieces σ (lam / 4) ℓ c (by grind)
  let y := slice σ (lam / 4 + ℓ * c) (lam / 4 + ℓ * c + (ω + k)) (by grind)
  -- 2., 3., 4.
  let z := x.map fun xᵢ => BitUnpack (γ₁ - 1) γ₁ (xᵢ.cast (by rw [bitlen_z]))
  -- 5.
  let h := HintBitUnpack y
  -- 6.
  (ct, z, h)

/-- Algorithm 28. -/
def w1Encode (w₁ : Vector (RIn 0 ((q - 1) / (2 * γ₂) - 1)) k) : 𝔹 (32 * k * bitlen ((q - 1) / (2 * γ₂) - 1)) :=
  -- 1., 2., 3., 4., 5.
  (w₁.flatMap (SimpleBitPack ((q - 1) / (2 * γ₂) - 1))).cast (by grind)

/-! ## 3.7 Use of symmetric cryptography -/

section
variable (XOF : Bits → (n : Nat) → Vector Bool n)

/-- 3.7: the wrappers around an XOF, on a bit string and on a byte string. The length `ℓ` is given in bytes. -/
def wrapBits (str : Bits) (ℓ : Nat) : 𝔹 ℓ := (BitsToBytes (XOF str (8 * ℓ))).cast (by unfold ceilDiv; omega)
def wrap (str : Bytes) (ℓ : Nat) : 𝔹 ℓ := wrapBits XOF (BytesToBits.list str) ℓ

/-- 3.7: the incremental interface, defined by the output that is asked of it. -/
def Init : Absorbing := ⟨[]⟩
def Absorb (ctx : Absorbing) (str : Bytes) : Absorbing := ⟨ctx.str ++ str⟩
def Squeeze (ctx : Squeezing) (ℓ : Nat) : Squeezing × 𝔹 ℓ :=
  let n := ctx.extracted
  ({ctx with extracted := n + ℓ}, slice (wrap XOF ctx.str (n + ℓ)) n (n + ℓ))
end

/-- 3.7: `H` and `G`. -/
def H := wrap Fips202.SHAKE256
def H.bits := wrapBits Fips202.SHAKE256
def G := wrap Fips202.SHAKE128
def H.Init := Fips204Second.Init
def G.Init := Fips204Second.Init
def H.Absorb := Fips204Second.Absorb
def G.Absorb := Fips204Second.Absorb
def H.Squeeze := Fips204Second.Squeeze Fips202.SHAKE256
def G.Squeeze := Fips204Second.Squeeze Fips202.SHAKE128

/-! ## 7.3 Pseudorandom sampling -/

/-- Algorithm 29, the loop at step 8. -/
def SampleInBall.while (i : Nat) (ctx : Squeezing) (j : Byte) : IfEnds (Squeezing × Byte) :=
  -- 8., 10.
  if j.toNat > i then
    -- 9.
    let (ctx, j) := H.Squeeze ctx 1
    SampleInBall.while i ctx j[0]
  else some (ctx, j)
partial_fixpoint

/-- Algorithm 29. -/
def SampleInBall (ρ : 𝔹 (lam / 4)) : IfEnds R := do
  have := P.range
  -- 1.
  let mut c : R := 0
  -- 2.
  let ctx₀ := H.Init
  -- 3.
  let ctx₀ := H.Absorb ctx₀ ρ
  -- 4.
  let mut (ctx, s) := H.Squeeze ctx₀ 8
  -- 5.
  let h := BytesToBits s
  -- 6., 13.
  for i in between (256 - τ) 255 do
    -- 7.
    let (ctx', j) := H.Squeeze ctx 1
    let (ctx', j) ← SampleInBall.while i ctx' j[0]
    ctx := ctx'
    -- 11.
    c := c.set i (c[j.toNat]'j.isLt)
    -- 12.
    c := c.set j.toNat ((-1) ^ h[i.val + τ - 256].toNat) j.isLt
  -- 14.
  return c

/-- Algorithm 30, entered at step 4. -/
def RejNTTPoly.while (ctx : Squeezing) (â : Tq) (j : Nat) : IfEnds Tq :=
  -- 4., 10.
  if hj : j < 256 then
    -- 5.
    let (ctx, s) := G.Squeeze ctx 3
    -- 6., 7., 8., 9.
    let (â, j) := if let some x := CoeffFromThreeBytes s[0] s[1] s[2] then (â.set j x, j + 1) else (â, j)
    RejNTTPoly.while ctx â j
  -- 11.
  else some â
partial_fixpoint

/-- Algorithm 30. -/
def RejNTTPoly (ρ : 𝔹 34) : IfEnds Tq :=
  -- 1.
  let j := 0
  -- 2.
  let ctx := G.Init
  -- 3.
  let ctx := G.Absorb ctx ρ
  RejNTTPoly.while ctx 0 j

/-- Algorithm 31, entered at step 4. -/
def RejBoundedPoly.while (ctx : Squeezing) (a : RIn η η) (j : Nat) : IfEnds (RIn η η) :=
  -- 4., 16.
  if hj : j < 256 then
    -- 5.
    let (ctx, z) := H.Squeeze ctx 1
    -- 6.
    let z₀ := CoeffFromHalfByte (z[0].toNat mod 16)
    -- 7.
    let z₁ := CoeffFromHalfByte ⟨z[0].toNat / 16, by omega⟩
    -- 8., 9., 10., 11.
    let (a, j) := if let some z₀ := z₀ then (a.set j z₀, j + 1) else (a, j)
    -- 12., 13., 14., 15.
    let (a, j) := if h : z₁.isSome ∧ j < 256 then (a.set j (z₁.get h.1) h.2, j + 1) else (a, j)
    RejBoundedPoly.while ctx a j
  -- 17.
  else some a
partial_fixpoint

/-- Algorithm 31. -/
def RejBoundedPoly (ρ : 𝔹 66) : IfEnds (RIn η η) :=
  -- 1.
  let j := 0
  -- 2.
  let ctx := H.Init
  -- 3.
  let ctx := H.Absorb ctx ρ
  RejBoundedPoly.while ctx 0 j

/-- Algorithm 32. -/
def ExpandA (ρ : 𝔹 32) : IfEnds (Vector (Vector Tq ℓ) k) := do
  let mut Â : Vector (Vector Tq ℓ) k := 0
  -- 1., 6.
  for r in List.finRange k do
    -- 2., 5.
    for s in List.finRange ℓ do
      -- 3.
      let ρ' := ρ ++ IntegerToBytes s 1 ++ IntegerToBytes r 1
      -- 4.
      Â := Â.set r (Â[r].set s (← RejNTTPoly ρ'))
  -- 7.
  return Â

/-- Algorithm 33. -/
def ExpandS (ρ : 𝔹 64) : IfEnds (Vector (RIn η η) ℓ × Vector (RIn η η) k) := do
  let mut s₁ : Vector (RIn η η) ℓ := 0
  let mut s₂ : Vector (RIn η η) k := 0
  -- 1., 3.
  for r in List.finRange ℓ do
    -- 2.
    s₁ := s₁.set r (← RejBoundedPoly (ρ ++ IntegerToBytes r 2))
  -- 4., 6.
  for r in List.finRange k do
    -- 5.
    s₂ := s₂.set r (← RejBoundedPoly (ρ ++ IntegerToBytes (r + ℓ) 2))
  -- 7.
  return (s₁, s₂)

/-- Algorithm 34. -/
def ExpandMask (ρ : 𝔹 64) (μ : Nat) : Vector R ℓ :=
  -- 1.
  let c := 1 + bitlen (γ₁ - 1)
  -- 2., 6., 7.
  .ofFn fun r =>
    -- 3.
    let ρ' := ρ ++ IntegerToBytes (μ + r) 2
    -- 4.
    let v := H ρ' (32 * c)
    -- 5.
    BitUnpack (γ₁ - 1) γ₁ (v.cast (by rw [bitlen_z]))

/-! ## 7.4 High-order and low-order bits and hints -/

/-- 7.4: a function applied to each coefficient of a vector of polynomials, or of two. -/
def coefficientwise {α γ : Type} {k : Nat} (f : α → γ) (r : Vector (Vector α 256) k) : Vector (Vector γ 256) k :=
  .ofFn fun i => .ofFn fun j => f r[i][j]
def coefficientwise₂ {α β γ : Type} {k : Nat} (f : α → β → γ) (z : Vector (Vector α 256) k)
    (r : Vector (Vector β 256) k) : Vector (Vector γ 256) k :=
  .ofFn fun i => .ofFn fun j => f z[i][j] r[i][j]

omit P in
theorem modPM_eq (m : Int) (α : Nat) [NeZero α] :
    modPM m α = if m % α ≤ (α / 2 : Nat) then m % α else m % α - α := by
  have := Int.emod_nonneg m (b := α) (by have := NeZero.ne α; omega)
  simp only [modPM, Standards.mod, Int.toNat_of_nonneg this]

omit P in
theorem rp_lt (r : Z q) : 0 ≤ ((r mod q).val : Int) ∧ ((r mod q).val : Int) < 8380417 := by
  have : (r mod q).val < 8380417 := Fin.isLt _
  omega

/-- Algorithm 35. -/
def Power2Round (r : Z q) : Range 0 (2 ^ (bitlen (q - 1) - d) - 1) × Range (2 ^ (d - 1) - 1) (2 ^ (d - 1)) :=
  -- 1.
  let rp : Int := (r mod q).val
  -- 2.
  let r₀ := modPM rp (2 ^ d)
  -- 3.
  (⟨(rp - r₀) / 2 ^ d, by have := rp_lt r; rw [bitlen_t.1]; simp [r₀, rp, modPM_eq, d] at *; omega⟩,
    ⟨r₀, by simp [r₀, modPM_eq, d]; omega⟩)

theorem γ₂_eq : γ₂ = 95232 ∨ γ₂ = 261888 := by simpa using P.range.2.2.1

instance : NeZero (2 * γ₂) := ⟨by have := γ₂_eq; omega⟩
instance : NeZero ((q - 1) / (2 * γ₂)) := ⟨by rcases γ₂_eq with h | h <;> simp [h]⟩

/-- Algorithm 36. -/
def Decompose (r : Z q) : Range 0 ((q - 1) / (2 * γ₂) - 1) × Int :=
  -- 1.
  let rp : Int := (r mod q).val
  -- 2.
  let r₀ := modPM rp (2 * γ₂)
  -- 3., 7.
  if h : rp - r₀ = q - 1 then
    -- 4.
    let r₁ := 0
    -- 5.
    let r₀ := r₀ - 1
    -- 8.
    (r₁, r₀)
  else
    -- 6.
    let r₁ := ⟨(rp - r₀) / (2 * γ₂), by
      have : 0 ≤ rp ∧ rp < 8380417 := rp_lt r
      rcases γ₂_eq with e | e <;> simp [r₀, modPM_eq, e, q] at h ⊢ <;> omega⟩
    (r₁, r₀)

/-- Algorithm 37. -/
def HighBits (r : Z q) : Range 0 ((q - 1) / (2 * γ₂) - 1) :=
  -- 1.
  let (r₁, _) := Decompose r
  -- 2.
  r₁

/-- Algorithm 38. -/
def LowBits (r : Z q) : Int :=
  -- 1.
  let (_, r₀) := Decompose r
  -- 2.
  r₀

/-- Algorithm 39. -/
def MakeHint (z r : Z q) : Bool :=
  -- 1.
  let r₁ := HighBits r
  -- 2.
  let v₁ := HighBits (r + z)
  -- 3.
  r₁ ≠ v₁

/-- Algorithm 40. -/
def UseHint (h : Bool) (r : Z q) : Range 0 ((q - 1) / (2 * γ₂) - 1) :=
  -- 1.
  let m := (q - 1) / (2 * γ₂)
  -- 2.
  let (r₁, r₀) := Decompose r
  -- 3.
  if h = 1 ∧ r₀ > 0 then ⟨((r₁ + 1) mod m).val, by omega⟩ else
  -- 4.
  if h = 1 ∧ r₀ ≤ 0 then ⟨((r₁ - 1) mod m).val, by omega⟩ else
  -- 5.
  r₁

/-! ## 7.5 NTT and its inverse -/

set_option maxRecDepth 2000 in
/-- Appendix B. -/
def zetas : Vector (Z q) 256 := #v[
  0, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987,
  7778734, 3542485, 2682288, 2129892, 3764867, 7375178, 557458, 7159240,
  5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
  5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733,
  3602218, 3182878, 2740543, 4793971, 5269599, 2101410, 3704823, 1159875,
  394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
  3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364,
  5483103, 3192354, 556856, 3870317, 2917338, 1853806, 3345963, 1858416,
  3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
  2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088,
  1528066, 482649, 1148858, 5418153, 7814814, 169688, 2462444, 5046034,
  4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
  5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354,
  7062739, 2461387, 3035980, 621164, 3901472, 7153756, 2925816, 3374250,
  1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
  348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507,
  1753, 6444997, 5720892, 6924527, 2660408, 6600190, 8321269, 2772600,
  1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
  8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952,
  6695264, 4969849, 2678278, 4611469, 4829411, 635956, 8129971, 5925040,
  4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
  3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000,
  2998219, 141835, 8291116, 2513018, 7025525, 613238, 7070156, 6161950,
  7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
  6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006,
  6903432, 1994046, 2491325, 6987258, 507927, 7192532, 7655613, 6545891,
  5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
  3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144,
  3994671, 8368538, 7009900, 3020393, 3363542, 214880, 545376, 7609976,
  3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
  6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710,
  8077412, 3531229, 4405932, 4606686, 1900052, 7598542, 1054478, 7648983]

omit P in
/-- The loop at step 8 of Algorithms 41 and 42 ends. -/
theorem starts_end {len : Nat} (h : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) : 2 * len ∣ 0 ∧
    ∀ i, 2 * len ∣ i → i < 256 → 2 * len ∣ i + 2 * len ∧ 256 - (i + 2 * len) < 256 - i :=
  ⟨Nat.dvd_zero _, fun _ h _ => ⟨Nat.dvd_add h (Nat.dvd_refl _), by simp at *; omega⟩⟩

omit P in
/-- The entries `j` and `j + len` in Algorithms 41 and 42 are within the array. -/
theorem butterfly_lt {len start j : Nat} (h : len ∈ [1, 2, 4, 8, 16, 32, 64, 128])
    (hs : 2 * len ∣ start ∧ start < 256) (hj : j ≤ start + len - 1) : j + len < 256 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Algorithm 41. -/
def NTT (w : Rq) : Tq := Id.run do
  -- 1., 2., 3.
  let mut ŵ := w
  -- 4.
  let mut m : Fin 256 := 0
  -- 5., 6., 18., 19.
  for hl : len in loop 128 (· ≥ 1) (· / 2) (·) (· ∈ [0, 1, 2, 4, 8, 16, 32, 64, 128]) (by decide) do
    have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; grind
    -- 7., 8., 16., 17.
    for hs : start in loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl) do
      -- 9.
      m := m + 1
      -- 10.
      let z := zetas[m]
      -- 11., 15.
      for j in between start (start + len - 1) do
        have : j + len < 256 := butterfly_lt hl (loop_cond hs :) j.2.2
        -- 12.
        let t := z * ŵ[j.val + len]
        -- 13.
        ŵ := ŵ.set (j + len) (ŵ[j.val] - t)
        -- 14.
        ŵ := ŵ.set j (ŵ[j.val] + t)
  -- 20.
  return ŵ

/-- Algorithm 42. -/
def NTTinv (ŵ : Tq) : Rq := Id.run do
  -- 1., 2., 3.
  let mut w := ŵ
  -- 4.
  let mut m : Fin 256 := 256
  -- 5., 6., 19., 20.
  for hl : len in loop 1 (· < 256) (2 * ·) (256 - ·) (· ∈ [1, 2, 4, 8, 16, 32, 64, 128, 256]) (by decide) do
    have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at *; omega
    -- 7., 8., 17., 18.
    for hs : start in loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl) do
      -- 9.
      m := m - 1
      -- 10.
      let z := -zetas[m]
      -- 11., 16.
      for j in between start (start + len - 1) do
        have : j + len < 256 := butterfly_lt hl (loop_cond hs :) j.2.2
        -- 12.
        let t := w[j.val]
        -- 13.
        w := w.set j (t + w[j.val + len])
        -- 14.
        w := w.set (j + len) (t - w[j.val + len])
        -- 15.
        w := w.set (j + len) (z * w[j.val + len])
  -- 21.
  let f : Z q := 8347681
  -- 22., 24.
  for j in List.finRange 256 do
    -- 23.
    w := w.set j (f * w[j])
  -- 25.
  return w

/-- Algorithm 43. -/
def BitRev8 (m : Fin 256) : Nat := Id.run do
  -- 1.
  let b := IntegerToBits m 8
  -- 2.
  let mut brev := zeros 8
  -- 3., 5.
  for i in List.finRange 8 do
    -- 4.
    brev := brev.set i b[7 - i.val]
  -- 6.
  let r := BitsToInteger brev
  -- 7.
  return r

/-! ## 7.6 Arithmetic under NTT -/

/-- Algorithm 44. -/
def AddNTT (â bh : Tq) : Tq :=
  -- 1., 2., 3., 4.
  .ofFn fun i => â[i] + bh[i]

/-- Algorithm 45. -/
def MultiplyNTT (â bh : Tq) : Tq :=
  -- 1., 2., 3., 4.
  .ofFn fun i => â[i] * bh[i]

/-- Algorithm 46. -/
def AddVectorNTT {ℓ : Nat} (vh ŵ : Vector Tq ℓ) : Vector Tq ℓ :=
  -- 1., 2., 3., 4.
  .ofFn fun i => AddNTT vh[i] ŵ[i]

/-- Algorithm 47. -/
def ScalarVectorNTT {ℓ : Nat} (ĉ : Tq) (vh : Vector Tq ℓ) : Vector Tq ℓ :=
  -- 1., 2., 3., 4.
  .ofFn fun i => MultiplyNTT ĉ vh[i]

/-- Algorithm 48. -/
def MatrixVectorNTT {k ℓ : Nat} (Mh : Vector (Vector Tq ℓ) k) (vh : Vector Tq ℓ) : Vector Tq k := Id.run do
  -- 1.
  let mut ŵ : Vector Tq k := 0
  -- 2., 6.
  for i in List.finRange k do
    -- 3., 5.
    for j in List.finRange ℓ do
      -- 4.
      ŵ := ŵ.set i (AddNTT ŵ[i] (MultiplyNTT Mh[i][j] vh[j]))
  -- 7.
  return ŵ

/-! ## 6 Internal functions -/

/-- Algorithm 6. -/
def ML_DSA.KeyGen_internal (ξ : 𝔹 32) : IfEnds (PublicKey × PrivateKey) := do
  -- 1., 2.
  let seeds := H (ξ ++ IntegerToBytes k 1 ++ IntegerToBytes ℓ 1) 128
  let (ρ, ρ', K) := (slice seeds 0 32, slice seeds 32 96, slice seeds 96 128)
  -- 3.
  let Â ← ExpandA ρ
  -- 4.
  let (s₁, s₂) ← ExpandS ρ'
  -- 5.
  let t := (MatrixVectorNTT Â (s₁.map fun s => NTT s.cast)).map NTTinv + s₂.map RIn.cast
  -- 6., 7.
  let (t₁, t₀) := (coefficientwise (Power2Round · |>.1) t, coefficientwise (Power2Round · |>.2) t)
  -- 8.
  let pk := pkEncode ρ t₁
  -- 9.
  let tr := H pk 64
  -- 10.
  let sk := skEncode ρ K tr s₁ s₂ t₀
  -- 11.
  return (pk, sk)

/-- 6.2: a response that has passed the check at step 23 of Algorithm 7. -/
abbrev Response := {z : Vector Rq ℓ // (‖z‖∞ : Int) < γ₁ - β}

/-- 6.2: `z mod± q`. -/
def Response.modPM (z : Response) : Vector (RIn (γ₁ - 1) γ₁) ℓ :=
  .ofFn fun i => .ofFn fun j => ⟨Fips204Second.modPM z.val[i][j].val q, by
    have : ‖z.val[i][j]‖∞ ≤ ‖z.val‖∞ :=
      Nat.le_trans (le_norm (Vector.getElem_mem j.isLt)) (le_norm (Vector.getElem_mem i.isLt))
    have := z.2; simp only [Norm.norm] at *; omega⟩

/-- Algorithm 7, the loop at step 10. -/
def ML_DSA.Sign_internal.while (ŝ₁ : Vector Tq ℓ) (ŝ₂ th₀ : Vector Tq k) (Â : Vector (Vector Tq ℓ) k) (μ ρ'' : 𝔹 64)
    (κ : Nat) : IfEnds (𝔹 (lam / 4) × Response × Hint) := do
  -- 11.
  let y := (ExpandMask ρ'' κ).map R.cast
  -- 12.
  let w := (MatrixVectorNTT Â (y.map NTT)).map NTTinv
  -- 13., 14.
  let w₁ := coefficientwise HighBits w
  -- 15.
  let ct := H (μ ++ w1Encode w₁) (lam / 4)
  -- 16.
  let c := (← SampleInBall ct).cast
  -- 17.
  let ĉ := NTT c
  -- 18.
  let cs₁ := (ScalarVectorNTT ĉ ŝ₁).map NTTinv
  -- 19.
  let cs₂ := (ScalarVectorNTT ĉ ŝ₂).map NTTinv
  -- 20.
  let z := y + cs₁
  -- 21., 22.
  let r₀ := coefficientwise LowBits (w - cs₂)
  let zh : Option (Response × Hint) :=
    -- 23.
    if hz : (‖z‖∞ : Int) ≥ γ₁ - β ∨ (‖r₀‖∞ : Int) ≥ γ₂ - β then none
    -- 24., 30.
    else
      -- 25.
      let ct₀ := (ScalarVectorNTT ĉ th₀).map NTTinv
      -- 26., 27.
      let h := coefficientwise₂ MakeHint (-ct₀) (w - cs₂ + ct₀)
      -- 28., 29.
      if hh : ‖ct₀‖∞ ≥ γ₂ ∨ ones h > ω then none else some (⟨z, by omega⟩, ⟨h, by omega⟩)
  -- 31.
  let κ := κ + ℓ
  -- 10., 32.
  if h : zh = none then Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ
  else return (ct, zh.get (Option.isSome_iff_ne_none.2 h))
partial_fixpoint

/-- Algorithm 7. The last argument is `μ`, if a different module has computed it. -/
def ML_DSA.Sign_internal (sk : PrivateKey) (M' : Bits) (rnd : 𝔹 32) (given : Option (𝔹 64) := none) :
    IfEnds Signature := do
  -- 1.
  let (ρ, K, tr, s₁, s₂, t₀) := skDecode sk
  -- 2.
  let ŝ₁ := s₁.map fun s => NTT s.cast
  -- 3.
  let ŝ₂ := s₂.map fun s => NTT s.cast
  -- 4.
  let th₀ := t₀.map fun t => NTT t.cast
  -- 5.
  let Â ← ExpandA ρ
  -- 6.
  let μ : 𝔹 64 := if let some μ := given then μ else H.bits (BytesToBits tr ++ M') 64
  -- 7.
  let ρ'' := H (K ++ rnd ++ μ) 64
  -- 8.
  let κ := 0
  -- 9.
  let (ct, z, h) ← Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ
  -- 33.
  let σ := sigEncode ct z.modPM h
  -- 34.
  return σ

/-- Algorithm 8. The last argument is `μ`, if a different module has computed it. -/
def ML_DSA.Verify_internal (pk : PublicKey) (M' : Bits) (σ : Signature) (given : Option (𝔹 64) := none) :
    IfEnds Bool := do
  -- 1.
  let (ρ, t₁) := pkDecode pk
  -- 2.
  let (ct, z, h) := sigDecode σ
  -- 3., 4.
  let some h := h | return false
  -- 5.
  let Â ← ExpandA ρ
  -- 6.
  let tr := H pk 64
  -- 7.
  let μ : 𝔹 64 := if let some μ := given then μ else H.bits (BytesToBits tr ++ M') 64
  -- 8.
  let c := (← SampleInBall ct).cast
  -- 9.
  let wApprox := (MatrixVectorNTT Â (z.map fun z => NTT z.cast) -
    ScalarVectorNTT (NTT c) (t₁.map fun t => NTT (R.cast (t.map (· * 2 ^ d))))).map NTTinv
  -- 10., 11.
  let w₁' := coefficientwise₂ UseHint h wApprox
  -- 12.
  let ct' := H (μ ++ w1Encode w₁') (lam / 4)
  -- 13.
  return (‖z‖∞ : Int) < γ₁ - β ∧ ct = ct'

/-! ## 5 External functions -/

/-- Algorithm 1. -/
def ML_DSA.KeyGen
    -- 1.
    (ξ : RBG 32) : IfEnds (Option (PublicKey × PrivateKey)) := do
  -- 2., 3., 4.
  let some ξ := ξ | return none
  -- 5.
  return some (← KeyGen_internal ξ)

/-- 3.4: what the deterministic variants of Algorithms 2 and 4 take for `rnd`. -/
def deterministic : RBG 32 := some 0

/-- Algorithm 2. -/
def ML_DSA.Sign (sk : PrivateKey) (M : Bits) (ctx : Bytes)
    -- 4., 5.
    (rnd : RBG 32) : IfEnds (Option Signature) := do
  -- 1., 2., 3.
  if ctx.length > 255 then return none
  -- 6., 7., 8.
  let some rnd := rnd | return none
  -- 9., 10.
  let M' := BytesToBits.list (IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx) ++ M
  -- 11.
  let σ ← Sign_internal sk M' rnd
  -- 12.
  return some σ

/-- Algorithm 3. -/
def ML_DSA.Verify (pk : PublicKey) (M : Bits) (σ : Signature) (ctx : Bytes) : IfEnds Bool := do
  -- 1., 2., 3.
  if ctx.length > 255 then return false
  -- 4., 5.
  let M' := BytesToBits.list (IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx) ++ M
  -- 6.
  Verify_internal pk M' σ

/-- 5.4.1: the pre-hash functions. Any other is given by its OID and its values on the messages that it takes. -/
inductive PreHash
  | SHA_256 | SHA_512 | SHAKE128
  | other (OID : Bytes) (Takes : Bits → Prop) (PH : (M : Bits) → Takes M → Bytes)

/-- 5.4.1: the messages that a pre-hash function takes. -/
def PreHash.Takes : PreHash → Bits → Prop
  | SHA_256, M => M.length < 2 ^ 64
  | SHA_512, M => M.length < 2 ^ 128
  | SHAKE128, _ => True
  | other _ Takes _, M => Takes M

/-- 3.7: the pre-hash functions on bit strings, with byte strings as outputs. -/
def SHA256 (M : Bits) (h : M.length < 2 ^ 64) : 𝔹 32 := bytesOfBitsMsb (Fips180.SHA256 M)
def SHA512 (M : Bits) (h : M.length < 2 ^ 128) : 𝔹 64 := bytesOfBitsMsb (Fips180.SHA512 M)
def SHAKE128 (M : Bits) (d : Nat) : 𝔹 (ceilDiv d 8) := BitsToBytes (Fips202.SHAKE128 M d)

/-- Algorithm 4. -/
def HashML_DSA.Sign (sk : PrivateKey) (M : Bits) (ctx : Bytes) (PH : PreHash)
    -- 4., 5.
    (rnd : RBG 32) (hM : PH.Takes M) : IfEnds (Option Signature) := do
  -- 1., 2., 3.
  if ctx.length > 255 then return none
  -- 6., 7., 8.
  let some rnd := rnd | return none
  -- 9., 10., 22.
  let (OID, PH_M) : Bytes × Bytes := match PH, hM with
    -- 11., 12., 13.
    | .SHA_256, hM => ([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01], SHA256 M hM)
    -- 14., 15., 16.
    | .SHA_512, hM => ([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03], SHA512 M hM)
    -- 17., 18., 19.
    | .SHAKE128, _ => ([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0B], SHAKE128 M 256)
    -- 20., 21.
    | .other OID _ PH, hM => (OID, PH M hM)
  -- 23.
  let M' := BytesToBits.list (IntegerToBytes 1 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ OID ++ PH_M)
  -- 24.
  let σ ← ML_DSA.Sign_internal sk M' rnd
  -- 25.
  return some σ

/-- Algorithm 5. -/
def HashML_DSA.Verify (pk : PublicKey) (M : Bits) (σ : Signature) (ctx : Bytes) (PH : PreHash) (hM : PH.Takes M) :
    IfEnds Bool := do
  -- 1., 2., 3.
  if ctx.length > 255 then return false
  -- 4., 5., 17.
  let (OID, PH_M) : Bytes × Bytes := match PH, hM with
    -- 6., 7., 8.
    | .SHA_256, hM => ([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01], SHA256 M hM)
    -- 9., 10., 11.
    | .SHA_512, hM => ([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03], SHA512 M hM)
    -- 12., 13., 14.
    | .SHAKE128, _ => ([0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x0B], SHAKE128 M 256)
    -- 15., 16.
    | .other OID _ PH, hM => (OID, PH M hM)
  -- 18.
  let M' := BytesToBits.list (IntegerToBytes 1 1 ++ IntegerToBytes ctx.length 1 ++ ctx ++ OID ++ PH_M)
  -- 19.
  ML_DSA.Verify_internal pk M' σ

/-- 3.6.2: verification on strings of any length. -/
def lengthChecked (verify : PublicKey → Signature → IfEnds Bool) (pk σ : Bytes) : IfEnds Bool :=
  if h : pk.length = 32 + 32 * k * (bitlen (q - 1) - d) ∧
      σ.length = lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k then
    verify (first _ pk) (first _ σ)
  else some false

/-! ## Appendix A -/

/-- Algorithm 49. -/
def MontgomeryReduce (a : Range (2 ^ 31 * q) (2 ^ 31 * q)) : Int :=
  -- 1.
  let QINV := 58728449
  -- 2.
  let t : Int := (((a mod 2 ^ 32).val * QINV) mod 2 ^ 32).val
  -- 3.
  let r := (a - t * q) / 2 ^ 32
  -- 4.
  r

end Standards.Fips204Second
