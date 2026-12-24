import Theorems.Curve.Chord
import Theorems.Field
import Theorems.Rfc6979.Conversions

/-! RFC 6979, 2.1 to 2.4 and 3: the groups, and what the signatures satisfy. -/
namespace Standards.Rfc6979
variable {p q : ℕ} [NeZero p] [NeZero q] [GF.OddPrime q]

/-! ## The groups -/

omit [NeZero q] in
/-- The values `g^j` for `j < q` are distinct, if `g^q = 1` and `g ≠ 1`. -/
theorem DSA.size [GF.OddPrime p] (D : DSA p q) (h : D.g ^ q = 1) (h1 : D.g ≠ 1) : Set.InjOn (D.g ^ ·) (Set.Iio q) := by
  have := pow_injOn_Iio_orderOf (x := D.g)
  rwa [orderOf_eq_prime h h1] at this

/-- The points of the curve are those of a group `A`, in which `G` is `P`. -/
structure ECDSA.IsGroup {F A : Type} [AddCommGroup A] (E : ECDSA F q) (f : A → Option (F × F)) (P : A) : Prop where
  injective : f.Injective
  zero : f 0 = none
  add : ∀ a b, E.add (f a) (f b) = f (a + b)
  G : f P = some E.G

variable [GF.OddPrime p] {F A : Type} [AddCommGroup A] {E : ECDSA F q} {f : A → Option (F × F)} {P : A}

omit [NeZero q] [GF.OddPrime q] in
/-- A curve over a prime field gives Mathlib's group of points. -/
theorem ECDSA.isGroup_prime {W : Weierstrass (GF p)} {G} {P : W.toAffine.Point} (hP : coords 1 P = some G) :
    (prime W q G).IsGroup (coords 1) P := ⟨coords_injective one_ne_zero, rfl, W.add_coords, hP⟩

omit [NeZero q] [GF.OddPrime q] in
private theorem iterate_eq (h : E.IsGroup f P) (a : A) (j : ℕ) : iterate E.add none (f a) j = f (j • a) :=
  iterate_nsmul (fun x a => x = f a) h.zero.symm rfl (by rintro _ _ a b rfl rfl; exact h.add a b) j

omit [NeZero q] [GF.OddPrime q] in
theorem ECDSA.mul_eq (h : E.IsGroup f P) (j : ℕ) : E.mul j = f (j • P) := by rw [mul, ← h.G, iterate_eq h]

omit [NeZero q] [GF.OddPrime q] in
private theorem order (h : E.IsGroup f P) (hG : E.mul q = none) : q • P = 0 :=
  h.injective (by rw [← ECDSA.mul_eq h, hG, h.zero])

omit [NeZero q] in
/-- The points `jG` for `j < q` are distinct, if `qG = 0`. -/
theorem ECDSA.size (h : E.IsGroup f P) (hG : E.mul q = none) : Set.InjOn E.mul (Set.Iio q) := by
  have h0 : P ≠ 0 := by rintro rfl; cases h.zero.symm.trans h.G
  have : addOrderOf P = q := addOrderOf_eq_prime (order h hG) h0
  intro i hi j hj e
  rw [mul_eq h, mul_eq h] at e
  exact nsmul_injOn_Iio_addOrderOf (this ▸ hi) (this ▸ hj) (h.injective e)

omit [NeZero q] in
/-- `kG` has an X coordinate. -/
theorem ECDSA.mul_ne_none (h : E.IsGroup f P) (hG : E.mul q = none) (k : Range q) : E.mul k ≠ none := fun e => by
  have := size h hG (show k.val < q by omega) (show 0 < q by omega) (by rw [e, mul_eq h, zero_nsmul, h.zero])
  omega

/-! ## Signatures -/

omit [GF.OddPrime q] in
theorem divisor_ne_zero (k : Range q) : GF.ofNat q k ≠ 0 := fun e => by
  have := congrArg GF.val e
  rw [GF.val_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  change _ = 0 % q at this
  rw [Nat.zero_mod] at this; omega

variable {R : Range q → GF q} {x k' : Range q} {h1 : Bits} {r s : GF q}

/-- With `u₁ = h / s` and `u₂ = r / s`, which a verifier computes, `u₁ + u₂ x = k`. -/
theorem pair_verifies (e : pair R x h1 k' = (r, s)) (hs : suitable R x h1 k') :
    r ≠ 0 ∧ s ≠ 0 ∧ r = R k' ∧ .ofNat q (bits2int q h1) / s + r / s * .ofNat q x = .ofNat q k' := by
  simp only [suitable, e, decide_eq_true_eq] at hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have := divisor_ne_zero k'
  have : GF.ofNat q (bits2int q h1) + .ofNat q x * R k' ≠ 0 := fun z => hs.2 (by rw [z, zero_div])
  refine ⟨hs.1, hs.2, rfl, ?_⟩
  field_simp

omit [GF.OddPrime q] in
private theorem exponent {u v : GF q} (e : u + v * .ofNat q x = .ofNat q k') : (u.val + x * v.val) % q = k' % q := by
  simpa [GF.val_add, GF.val_mul, GF.val_ofNat, mul_comm] using congrArg GF.val e

/-- The equation by which DSA verifies. -/
theorem DSA.verifies (D : DSA p q) (hg : D.g ^ q = 1) (e : pair D.r x h1 k' = (r, s)) (hs : suitable D.r x h1 k') :
    .ofNat q (D.g ^ (.ofNat q (bits2int q h1) / s).val * D.publicKey x ^ (r / s).val).val = r := by
  obtain ⟨-, -, hr, h⟩ := pair_verifies e hs
  rw [publicKey, ← pow_mul, ← pow_add, pow_eq_pow_mod _ hg, exponent h, ← pow_eq_pow_mod _ hg, hr, DSA.r]

/-- The equation by which ECDSA verifies. -/
theorem ECDSA.verifies (h : E.IsGroup f P) (hG : E.mul q = none) (e : pair E.r x h1 k' = (r, s))
    (hs : suitable E.r x h1 k') : ∃ X Y, E.add (E.mul (.ofNat q (bits2int q h1) / s).val)
      (iterate E.add none (E.publicKey x) (r / s).val) = some (X, Y) ∧ .ofNat q (E.toNat X) = r := by
  obtain ⟨-, -, hr, hk⟩ := pair_verifies e hs
  have hq := order h hG
  rw [publicKey, mul_eq h, mul_eq h, iterate_eq h, h.add, ← mul_nsmul, ← add_nsmul,
    nsmul_eq_mod_nsmul _ hq, exponent hk, ← nsmul_eq_mod_nsmul _ hq, ← mul_eq h, hr, ECDSA.r]
  cases e : E.mul k' with
  | none => exact absurd e (mul_ne_none h hG k')
  | some U => exact ⟨U.1, U.2, rfl, rfl⟩

variable {H : Hash} {m : Bytes} {σ : GF q × GF q}

omit [GF.OddPrime q] in
/-- Plain signing gives the pair for the first suitable random value. -/
theorem sign_eq_some {ks : ℕ → Range q} {h} : sign H R x m ks h = some σ ↔
    let h1 := bitsOfBytesMsb (H m h)
    ∃ n, pair R x h1 (ks n) = σ ∧ suitable R x h1 (ks n) ∧ ∀ j < n, ¬suitable R x h1 (ks j) := by
  simp only [sign, Option.map_eq_some_iff, select_eq_some, zero_add]
  exact ⟨fun ⟨_, ⟨n, rfl, h⟩, e⟩ => ⟨n, e, h⟩, fun ⟨n, e, h⟩ => ⟨_, ⟨n, rfl, h⟩, e⟩⟩

omit [GF.OddPrime q] in
/-- A deterministic signature is the plain signature for the generated `k`. -/
theorem signDeterministic_eq_some {h} : signDeterministic H R x m h = some σ ↔
    ∃ k', k H R x m h = some k' ∧ sign H R x m (fun _ => k') h.1 = some σ := by
  simp only [signDeterministic, Option.map_eq_some_iff, sign_eq_some]
  refine exists_congr fun k' => and_congr_right fun e => ⟨fun e' => ⟨0, e', ?_, by simp⟩, fun ⟨_, e', _⟩ => e'⟩
  obtain ⟨_, -, hs, -⟩ := (search_eq_some ..).1 e
  exact hs

omit [GF.OddPrime q] in
/-- 3.5: `k` and the pair depend on the hash value only through `h`. -/
theorem congr_hash {h1' : Bits} (e : bits2int q h1 % q = bits2int q h1' % q) (h) :
    kOfHash H (suitable R x h1) x h1 h = kOfHash H (suitable R x h1') x h1' h ∧ pair R x h1 = pair R x h1' := by
  have p : pair R x h1 = pair R x h1' := by
    funext k; simp only [pair, show GF.ofNat q (bits2int q h1) = .ofNat q (bits2int q h1') from GF.ext e]
  have s : suitable R x h1 = suitable R x h1' := by funext k; simp only [suitable, p]
  simp only [kOfHash, bits2octets_eq, e, s, p, and_self]

omit [GF.OddPrime q] in
/-- 3.6: each variant contains the process of 3.2. -/
theorem variants (S : Range q → Bool) (h) :
    kWholeHash H S x (bits2octets q h1) = kOfHash H S x h1 h ∧ kAdditional H S x h1 [] = kOfHash H S x h1 h ∧
      kSecret H S (int2octets q x) h1 = kOfHash H S x h1 h := by
  simp [kWholeHash, kAdditional, kSecret, kOfHash]

/-- The premises above can be met, and both reasons to refuse a value occur. -/
theorem witness_DSA : let D : DSA 67 11 := ⟨9⟩
    D.g ^ 11 = 1 ∧ D.g ≠ 1 ∧ (between 1 10).map (pair D.r ⟨3, by decide⟩ [1, 0, 1]) =
      [(9, 10), (3, 7), (4, 2), (7, 1), (0, 1), (9, 9), (7, 10), (3, 10), (2, 0), (4, 5)] := by decide +kernel

theorem witness_ECDSA : let W : Weierstrass (GF 11) := ⟨1, 6⟩
    W.OnCurve (some (2, 7)) ∧ (ECDSA.prime W 13 (2, 7)).mul 13 = none ∧
      (between 1 12).map (suitable (ECDSA.prime W 13 (2, 7)).r ⟨3, by decide⟩ [1, 1, 1]) =
        [0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] :=
  ⟨show _ = _ by decide +kernel, by decide +kernel⟩

end Standards.Rfc6979
