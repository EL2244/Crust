import Mathlib
/-! The concrete fields: the byte field B, the S-box sb and the bit map io, and the gate, K, L, the embedding, w. -/
open Finset Polynomial
namespace AesBytes
def xt (a : ℕ) : ℕ := (2 * a) ^^^ (if 128 ≤ a then 0x11b else 0)
def mulN : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ mulN n (xt a) (b / 2)
lemma xt_lt : ∀ a < 256, xt a < 256 := by decide +kernel
lemma mulN_lt (n a b) (h : a < 256) : mulN n a b < 256 := by
  induction n generalizing a b with
  | zero => simp [mulN]
  | succ n ih => exact Nat.xor_lt_two_pow (n := 8) (by split_ifs <;> omega) (ih _ _ (xt_lt a h))

section iota
variable {K : Type} [Field K] [CharP K 2] (θ : K)
def io : ℕ → ℕ → K
  | 0, _ => 0
  | k + 1, n => (if n % 2 = 1 then 1 else 0) + θ * io k (n / 2)
lemma io_zero (k) : io θ k 0 = 0 := by induction k <;> simp [io, *]
lemma io_xor (k a b) : io θ k (a ^^^ b) = io θ k a + io θ k b := by
  induction k generalizing a b with
  | zero => simp [io]
  | succ k ih =>
    simp only [io, Nat.xor_div_two, ih, Nat.xor_mod_two_eq_one]
    by_cases h : a % 2 = 1 <;> by_cases h' : b % 2 = 1 <;> simp only [h, h'] <;> simp <;>
      first | ring1 | linear_combination -CharTwo.add_self_eq_zero (1 : K)
lemma io_succ (k a) (h : a < 2 ^ k) : io θ (k + 1) a = io θ k a := by
  induction k generalizing a with
  | zero => obtain rfl : a = 0 := by omega
            simp [io]
  | succ k ih => rw [io, ih _ (by omega)]; rfl
variable (hθ : θ ^ 8 + θ ^ 4 + θ ^ 3 + θ + 1 = 0)
include hθ
lemma io_xt (a) (h : a < 256) : io θ 8 (xt a) = θ * io θ 8 a := by
  rw [← io_succ θ 8 _ (xt_lt a h), xt, io_xor]
  have : io θ (8 + 1) (if 128 ≤ a then 0x11b else 0) = 0 := by
    split_ifs
    · simp [io]; linear_combination hθ
    · exact io_zero _ _
  rw [this, io]; simp
lemma io_mul (n a b) (h : a < 256) : io θ 8 (mulN n a b) = io θ 8 a * io θ n b := by
  induction n generalizing a b with
  | zero => rw [mulN, io_zero, io, mul_zero]
  | succ n ih =>
    rw [mulN, io_xor, ih _ _ (xt_lt a h), io_xt θ hθ a h, io.eq_2 θ _ n]
    split_ifs <;> (try simp only [io_zero]) <;> ring
end iota

/-- AES bytes -/
def B := Fin 256
instance : DecidableEq B := inferInstanceAs (DecidableEq (Fin 256))
instance : Fintype B := inferInstanceAs (Fintype (Fin 256))
instance (p : B → Prop) [h : DecidablePred p] : Decidable (∀ a, p a) := @Nat.decidableForallFin 256 p h
def β (n : ℕ) : B := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
instance : Add B := ⟨fun a b => ⟨a.1 ^^^ b.1, Nat.xor_lt_two_pow (n := 8) a.2 b.2⟩⟩
instance : Mul B := ⟨fun a b => ⟨mulN 8 a.1 b.1, mulN_lt _ _ _ a.2⟩⟩
instance : Neg B := ⟨id⟩
instance : Zero B := ⟨β 0⟩
instance : One B := ⟨β 1⟩
def p7 : ℕ → B → B
  | 0, _ => 1
  | n + 1, a => (a * a) * p7 n (a * a)
instance : Inv B := ⟨p7 7⟩
lemma inv_ok : ∀ a : B, a ≠ 0 → a * a⁻¹ = 1 := by decide +kernel

lemma model : ∃ (K : Type) (_ : Field K) (f : B → K), Function.Injective f ∧
    (∀ a b, f (a + b) = f a + f b) ∧ ∀ a b, f (a * b) = f a * f b := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_root (k := AlgebraicClosure (ZMod 2))
    (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1) (by
      have : (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 :
        Polynomial (AlgebraicClosure (ZMod 2))).degree = 8 := by compute_degree!
      rw [this]; decide)
  have hθ : θ ^ 8 + θ ^ 4 + θ ^ 3 + θ + 1 = 0 := by simpa using h
  have m : ∀ a b : B, io θ 8 (a * b).1 = io θ 8 a.1 * io θ 8 b.1 := fun a b => io_mul θ hθ 8 _ _ a.2
  have ad : ∀ a b : B, io θ 8 (a + b).1 = io θ 8 a.1 + io θ 8 b.1 := fun a b => io_xor θ 8 _ _
  refine ⟨_, inferInstance, fun a => io θ 8 a.1, fun a b e => ?_, ad, m⟩
  by_contra c
  have := m (a + b) (a + b)⁻¹
  rw [inv_ok _ fun q => c (Fin.ext (Nat.xor_eq_zero_iff.1 (congrArg Fin.val q))), ad,
    show io θ 8 a.1 = io θ 8 b.1 from e, CharTwo.add_self_eq_zero, zero_mul] at this
  simp [show (1 : B).1 = 1 from rfl, io] at this

instance : CommRing B := CommRing.ofMinimalAxioms
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ _ => i (by simp only [a]; ring))
  (by decide +kernel) (by decide +kernel)
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ _ => i (by simp only [m]; ring))
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ => i (by simp only [m]; ring))
  (by decide +kernel)
  (by obtain ⟨K, _, f, i, a, m⟩ := model; exact fun _ _ _ => i (by simp only [a, m]; ring))
instance : Field B where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := inv_ok
  inv_zero := by decide +kernel
  nnqsmul := _
  qsmul := _
instance : CharP B 2 := CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) (by
  rw [← one_add_one_eq_two]; decide +kernel)

def rotl (a : B) (i : ℕ) : B := β ((a.1 <<< i) ||| (a.1 >>> (8 - i)))
/-- linear part of the S-box, FIPS 197 bit form -/
def Lb (a : B) : B := a + rotl a 1 + rotl a 2 + rotl a 3 + rotl a 4
def sb (a : B) : B := Lb a⁻¹ + β 0x63
end AesBytes

namespace AesProofSig
open AesBytes

lemma card_B : Fintype.card B = 256 := Fintype.card_fin 256
lemma pow256 (x : B) : x ^ 256 = x := by rw [← card_B]; exact FiniteField.pow_card x
theorem inv_254 : ∀ x : B, x⁻¹ = x ^ 254 := fun x => by
  by_cases h : x = 0
  · simp [h]
  · have := FiniteField.pow_card_sub_one_eq_one x h
    rw [card_B] at this
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact this)
lemma sq128 (x : B) : (x ^ 128) ^ 2 = x := by rw [← pow_mul]; exact pow256 x

/-- The gate: for bytes x, y, any field embedding e and any w off its image,
x (sqrt y + w y^2) = sqrt x + w y iff y = x^254. Square roots are 128th powers. -/
theorem gate {L : Type*} [Field L] (e : B →+* L) (w : L) (hw : ∀ b, e b ≠ w) (x y : B) :
    e x * (e (y ^ 128) + w * e (y ^ 2)) = e (x ^ 128) + w * e y ↔ y = x ^ 254 := by
  rw [← inv_254]
  constructor
  · intro h
    have h0 : e (x * y ^ 128 - x ^ 128) = w * e (y - x * y ^ 2) := by
      simp only [map_sub, map_mul]; linear_combination h
    have h2 : y - x * y ^ 2 = 0 := by
      by_contra z
      refine hw ((x * y ^ 128 - x ^ 128) / (y - x * y ^ 2)) ?_
      rw [map_div₀, h0, mul_div_cancel_right₀ _ ((map_ne_zero e).2 z)]
    rw [h2, map_zero, mul_zero, map_eq_zero, sub_eq_zero] at h0
    have h1 : x ^ 2 * y = x := by rw [← sq128 y, ← mul_pow, h0, sq128]
    by_cases hx : x = 0
    · subst hx; simpa using h2
    · exact eq_inv_of_mul_eq_one_right (mul_left_cancel₀ hx (by linear_combination h1))
  · rintro rfl
    have h1 : x * x⁻¹ ^ 128 = x ^ 128 := by
      by_cases hx : x = 0
      · simp [hx]
      · conv_lhs => rw [inv_pow]; congr; rw [← sq128 x]
        field_simp
    have h2 : x * x⁻¹ ^ 2 = x⁻¹ := by
      by_cases hx : x = 0
      · simp [hx]
      · field_simp
    rw [mul_add, ← map_mul, h1, mul_left_comm, ← map_mul, h2]

/-- The inverse of the S-box's linear layer as the twisted form of the byte format. -/
def la : Fin 8 → B := ![β 0x05, β 0xfe, β 0x7f, β 0x5a, β 0x78, β 0x59, β 0xdb, β 0x6e]
def sqn : ℕ → B → B
  | 0, v => v
  | n + 1, v => sqn n (v * v)
lemma sqn_eq (n v) : sqn n v = v ^ 2 ^ n := by
  induction n generalizing v with
  | zero => simp [sqn]
  | succ n ih => rw [sqn, ih, ← pow_two, ← pow_mul, pow_succ']
def linInv (v : B) : B := ∑ j : Fin 8, la j * v ^ 2 ^ j.1
theorem linInv_ok : (∀ v, Lb (linInv v) = v) ∧ ∀ v, linInv (Lb v) = v := by
  simp only [linInv, ← sqn_eq]; decide +kernel
/-- The gate on a wire v says that v + 63 is the AES S-box of x. -/
theorem gate_sbox {L : Type*} [Field L] (e : B →+* L) (w : L) (hw : ∀ b, e b ≠ w) (x v : B) :
    e x * (e (linInv v ^ 128) + w * e (linInv v ^ 2)) = e (x ^ 128) + w * e (linInv v) ↔ v + β 0x63 = sb x := by
  rw [gate e w hw, ← inv_254, sb, add_left_inj]
  exact ⟨fun h => by rw [← h, linInv_ok.1], fun h => by rw [h, linInv_ok.2]⟩
/-- FIPS 197 table entries. -/
example : sb (β 0) = β 0x63 ∧ sb (β 0x53) = β 0xed ∧ sb (β 0xff) = β 0x16 := by decide +kernel

/-! 64-bit words -/
def xw (a : ℕ) : ℕ := (2 * (a % 2 ^ 63)) ^^^ (if a / 2 ^ 63 % 2 = 1 then 0x1b else 0)
def mw : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ mw n (xw a) (b / 2)
def sw : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => sw n (mw 64 a a)
def trw : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, a => a ^^^ trw n (mw 64 a a)

section root
variable {K : Type} [Field K] [CharP K 2] (θ : K)
lemma io_top (k a) : io θ (k + 1) a = io θ k (a % 2 ^ k) + if a / 2 ^ k % 2 = 1 then θ ^ k else 0 := by
  induction k generalizing a with
  | zero => simp [io]
  | succ k ih =>
    have e1 : a % 2 ^ (k + 1) / 2 = a / 2 % 2 ^ k := by rw [pow_succ', Nat.mod_mul_right_div_self]
    have e2 : a % 2 ^ (k + 1) % 2 = a % 2 := Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
    have e3 : a / 2 / 2 ^ k = a / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [io.eq_2 θ _ (k + 1), ih, io.eq_2 θ _ k, e1, e2, e3]
    split_ifs <;> ring
lemma io_two (k a) : io θ (k + 1) (2 * a) = θ * io θ k a := by rw [io]; simp
lemma io_one (k) : io θ (k + 1) 1 = 1 := by rw [io]; simp [io_zero]
lemma io_odd (k a) : io θ (k + 1) (2 * a + 1) = 1 + θ * io θ k a := by
  rw [io, if_pos (by omega), show (2 * a + 1) / 2 = a by omega]
lemma io_pow (j k) : io θ (k + 1 + j) (2 ^ j) = θ ^ j := by
  induction j with
  | zero => simp [io_one]
  | succ j ih => rw [pow_succ', ← add_assoc, io_two, ih, pow_succ']
variable (hθ : θ ^ 64 + θ ^ 4 + θ ^ 3 + θ + 1 = 0)
include hθ
lemma io_xw (a) : io θ 64 (xw a) = θ * io θ 64 a := by
  rw [xw, io_xor, io_two θ 63, io_top θ 63 a]
  split_ifs
  · rw [show 0x1b = 2 * (2 * (2 * (2 * 1 + 1)) + 1) + 1 from rfl, io_odd θ 63, io_odd θ 62, io_two θ 61,
      io_odd θ 60, io_one θ 59]
    linear_combination hθ - CharTwo.add_self_eq_zero (θ ^ 64)
  · rw [io_zero]; ring
lemma io_mw (n a b) : io θ 64 (mw n a b) = io θ 64 a * io θ n b := by
  induction n generalizing a b with
  | zero => rw [mw, io_zero, io, mul_zero]
  | succ n ih =>
    rw [mw, io_xor, ih, io_xw θ hθ a, io.eq_2 θ _ n]
    split_ifs <;> (try simp only [io_zero]) <;> ring
lemma io_sw (n a) : io θ 64 (sw n a) = io θ 64 a ^ 2 ^ n := by
  induction n generalizing a with
  | zero => simp [sw]
  | succ n ih => rw [sw, ih, io_mw θ hθ, ← pow_two, ← pow_mul, pow_succ']
lemma io_trw (n a) (r : K) (h : r ^ 2 + r = io θ 64 a) : io θ 64 (trw n a) = r ^ 2 ^ n + r := by
  induction n generalizing a r with
  | zero => simp [trw, io_zero, CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [trw, io_xor, ih _ (r ^ 2) (by rw [io_mw θ hθ, ← h, ← pow_two, CharTwo.add_sq]), ← h, ← pow_mul, ← pow_succ']
    linear_combination CharTwo.add_self_eq_zero (r ^ 2)
lemma io_unit (a u) (h : mw 64 a u = 1) : io θ 64 a ≠ 0 := fun z => by
  have := io_mw θ hθ 64 a u
  rw [h, z, io_one θ 63] at this; simp at this
lemma root64 : θ ^ 2 ^ 64 = θ ∧ θ ^ 2 ^ 32 ≠ θ := by
  have t : io θ 64 2 = θ := by simpa using io_pow θ 1 62
  refine ⟨?_, fun z => io_unit θ hθ (sw 32 2 ^^^ 2) 0x53cad161bf5a89c7 (by decide +kernel) ?_⟩
  · have := io_sw θ hθ 64 2
    rwa [show sw 64 2 = 2 by decide +kernel, t, eq_comm] at this
  · rw [io_xor, io_sw θ hθ, t, z, CharTwo.add_self_eq_zero]
end root

noncomputable def fK : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1
lemma fK_deg : fK.natDegree = 64 := by unfold fK; compute_degree!
/-- X^64 + X^4 + X^3 + X + 1 is irreducible over F_2. -/
theorem fK_irr : Irreducible fK := by
  have h0 : fK ≠ 0 := fun z => by have := fK_deg; rw [z] at this; simp at this
  obtain ⟨g, hg, hd⟩ := exists_irreducible_of_natDegree_pos (f := fK) (by rw [fK_deg]; norm_num)
  have : Fact (Irreducible g) := ⟨hg⟩
  have : CharP (AdjoinRoot g) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
  have hθ : aeval (AdjoinRoot.root g) fK = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hd
  have r := root64 (AdjoinRoot.root g) (by simpa [fK] using hθ)
  have key : ∀ n, g.natDegree ∣ n ↔ (AdjoinRoot.root g) ^ 2 ^ n = AdjoinRoot.root g := fun n => by
    rw [hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, ← AdjoinRoot.mk_eq_zero, Nat.card_zmod, map_sub, map_pow,
      AdjoinRoot.mk_X, sub_eq_zero]
  have d1 := (key 64).2 r.1
  have d2 := fun z => r.2 ((key 32).1 z)
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 6)).1 d1
  have : i = 6 := by
    by_contra z; exact d2 (e ▸ (pow_dvd_pow 2 (show i ≤ 5 by omega)))
  exact (associated_of_dvd_of_natDegree_le hd h0 (by rw [fK_deg, e, this]; norm_num)).irreducible hg
instance : Fact (Irreducible fK) := ⟨fK_irr⟩
/-- Words. -/
abbrev K := AdjoinRoot fK
noncomputable abbrev θ : K := AdjoinRoot.root fK
instance : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) _).injective 2
lemma hθ : θ ^ 64 + θ ^ 4 + θ ^ 3 + θ + 1 = 0 := by
  have : aeval θ fK = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have e : ∀ t : K, aeval t fK = t ^ 64 + t ^ 4 + t ^ 3 + t + 1 := fun t => by
    rw [show (aeval t : (ZMod 2)[X] → K) fK = aeval t (X ^ 64 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) from rfl]; simp
  rwa [e] at this
instance : Module.Finite (ZMod 2) K := (AdjoinRoot.powerBasis fK_irr.ne_zero).finite
instance : Finite K := Module.finite_of_finite (ZMod 2)
noncomputable instance : Fintype K := Fintype.ofFinite K
theorem card_K : Fintype.card K = 2 ^ 64 := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, (AdjoinRoot.powerBasis fK_irr.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, fK_deg]
/-- The element of K with the given bits in the polynomial basis. -/
noncomputable def wd (a : ℕ) : K := io θ 64 a

noncomputable def fL : K[X] := X ^ 2 + X + C (θ ^ 61)
lemma fL_deg : fL.natDegree = 2 := by unfold fL; compute_degree!
/-- Z^2 + Z + X^61 is irreducible over K. -/
theorem fL_irr : Irreducible fL := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [fL_deg]; decide) fun r hr => ?_
  have h1 : r ^ 2 + r = io θ 64 (2 ^ 61) := by
    rw [io_pow θ 61 2]
    have : r ^ 2 + r + θ ^ 61 = 0 := by simpa [fL] using hr
    exact CharTwo.add_eq_zero.1 this
  have := io_trw θ hθ 64 _ r h1
  rw [show trw 64 (2 ^ 61) = 1 by decide +kernel, io_one θ 63, ← card_K, FiniteField.pow_card,
    CharTwo.add_self_eq_zero] at this
  exact one_ne_zero this
instance : Fact (Irreducible fL) := ⟨fL_irr⟩
abbrev LL := AdjoinRoot fL
instance : CharP LL 2 := charP_of_injective_algebraMap (algebraMap K _).injective 2
instance : Module.Finite K LL := (AdjoinRoot.powerBasis fL_irr.ne_zero).finite
instance : Finite LL := Module.finite_of_finite K
noncomputable instance : Fintype LL := Fintype.ofFinite LL
theorem card_L : Fintype.card LL = 2 ^ 128 := by
  rw [Module.card_eq_pow_finrank (K := K), card_K, (AdjoinRoot.powerBasis fL_irr.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim, fL_deg, ← pow_mul]

lemma emb_root : wd 0x033ce8beddc8a656 ^ 8 + wd 0x033ce8beddc8a656 ^ 4 + wd 0x033ce8beddc8a656 ^ 3 +
    wd 0x033ce8beddc8a656 + 1 = 0 := by
  have h : (sw 3 0x033ce8beddc8a656 ^^^ sw 2 0x033ce8beddc8a656 ^^^
    mw 64 (sw 1 0x033ce8beddc8a656) 0x033ce8beddc8a656 ^^^ 0x033ce8beddc8a656 ^^^ 1) = 0 := by decide +kernel
  have := congrArg (io θ 64) h
  rw [io_xor, io_xor, io_xor, io_xor, io_mw θ hθ, io_sw θ hθ, io_sw θ hθ, io_sw θ hθ, io_zero, io_one θ 63] at this
  unfold wd; linear_combination this
/-- The embedding of bytes in K: x goes to 0x033ce8beddc8a656. -/
noncomputable def emb : B →+* K where
  toFun a := io (wd 0x033ce8beddc8a656) 8 a.1
  map_one' := io_one _ 7
  map_mul' a b := io_mul _ emb_root 8 _ _ a.2
  map_zero' := io_zero _ _
  map_add' a b := io_xor _ 8 _ _
theorem emb_x : emb (β 2) = wd 0x033ce8beddc8a656 := by
  show io _ 8 2 = _
  simpa using io_pow (wd 0x033ce8beddc8a656) 1 6
/-- w = 0x4087b8cbb37a32ec is not a byte (w^256 = w + 1). -/
theorem w_off : ∀ b, emb b ≠ wd 0x4087b8cbb37a32ec := fun b z => by
  have h1 : wd 0x4087b8cbb37a32ec ^ 2 ^ 8 = wd 0x4087b8cbb37a32ec := by
    rw [← z, ← map_pow]; exact congrArg emb (pow256 b)
  have := io_sw θ hθ 8 0x4087b8cbb37a32ec
  rw [show sw 8 0x4087b8cbb37a32ec = 0x4087b8cbb37a32ec ^^^ 1 by decide +kernel, io_xor, io_one θ 63] at this
  unfold wd at h1; rw [h1] at this; simp at this
/-- The gate in the concrete fields of the byte format, read in L. -/
theorem gate_L (x v : B) :
    let e := (algebraMap K LL).comp emb
    let w := algebraMap K LL (wd 0x4087b8cbb37a32ec)
    e x * (e (linInv v ^ 128) + w * e (linInv v ^ 2)) = e (x ^ 128) + w * e (linInv v) ↔ v + β 0x63 = sb x :=
  gate_sbox _ _ (fun b z => w_off b ((algebraMap K LL).injective z)) x v
end AesProofSig
#print axioms AesProofSig.gate
#print axioms AesProofSig.gate_L
#print axioms AesProofSig.fK_irr
#print axioms AesProofSig.fL_irr
#print axioms AesProofSig.card_L
#print axioms AesProofSig.emb_x
