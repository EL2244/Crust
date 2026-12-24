import Theorems.Rfc8017
import VerifiedGarbage.Spec.Rsa

/-! RFC 8017, sections 3 to 5. The outside functions take keys as octet strings, with two primes. -/
namespace Agree.Rfc8017
open Standards Standards.Rfc8017 VG.Spec

/-! ## Integers -/

/-- Every octet string. -/
theorem os2ip (X : Bytes) : Rsa.os2ip X = OS2IP X := by
  simp [Rsa.os2ip, OS2IP, natOfBytesBE, natOfBytesLE, Nat.add_comm]

theorem length_i2osp (x n : ℕ) : (Rsa.i2osp x n).length = n := by simp [Rsa.i2osp]

/-- Every integer that fits. -/
theorem i2osp {x n : ℕ} {X} (h : I2OSP x n = some X) : Rsa.i2osp x n = X.toList := by
  refine List.ext_getElem (by simp [length_i2osp]) fun i hi _ => BitVec.eq_of_toNat_eq ?_
  rw [length_i2osp] at hi
  simpa [Rsa.i2osp, Nat.sub_sub, Nat.add_comm] using (getElem_I2OSP h (i + 1) (by omega)).symm

/-- The outside function reduces the integers that the text refuses. -/
theorem i2osp_mod (x n : ℕ) : Rsa.i2osp x n = Rsa.i2osp (x % 256 ^ n) n := by
  refine List.map_congr_left fun i hi => BitVec.eq_of_toNat_eq ?_
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + i := ⟨n - 1 - i, by simp at hi; omega⟩
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show j + 1 + i - 1 - i = j by omega, Nat.add_assoc, pow_add,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (by rw [pow_add]; exact Dvd.intro _ rfl)]

/-- Every base, exponent and modulus. -/
theorem powMod (a e m : ℕ) : Rsa.powMod a e m = a ^ e % m := by
  fun_induction Rsa.powMod a e m with
  | case1 => simp
  | case2 e _ t u h ih => rw [← Nat.div_add_mod' e 2, h, Nat.add_zero, pow_mul, sq, Nat.mul_mod, ← ih]
  | case3 e _ t u h ih =>
    rw [← Nat.div_add_mod' e 2, show e % 2 = 1 by omega, pow_succ, pow_mul, sq, Nat.mul_mod (_ * _),
      Nat.mul_mod (a ^ _), ← ih, Nat.mul_mod_mod]

/-- Every public key and representative. -/
theorem encrypt (P : PublicKey) (x : ℕ) : Rsa.encrypt P.n P.e x = RSAEP P x ∧ Rsa.encrypt P.n P.e x = RSAVP1 P x := by
  simp [Rsa.encrypt, RSAVP1_eq, RSAEP_eq, powMod]

/-- Every key of two factors in the second form, valid or not, and every representative. The outside function also
takes the modulus, and refuses a coefficient that is not reduced. -/
theorem decryptCrt (n : ℕ) (p q dP dQ qInv : Positive) (c : ℕ) : Rsa.decryptCrt n p q dP dQ qInv c =
    if p * q = n ∧ qInv.val < p then RSADP (.second ⟨p, q, dP, dQ, qInv, []⟩) c else none := by
  have hn : (PrivateKey.second ⟨p, q, dP, dQ, qInv, []⟩).n = p * q := by simp [PrivateKey.n]
  split_ifs with h
  · obtain ⟨rfl, h⟩ := h
    by_cases c < p * q <;> simp [Rsa.decryptCrt, RSADP, *, powMod, powMod_eq]
    rfl
  · exact if_no (fun h' => h h'.2) ..

theorem xgcd (a m r r' : ℕ) (s s' : ℤ) (h : r ≡ a * s [ZMOD m]) (h' : r' ≡ a * s' [ZMOD m]) :
    r.gcd r' ≡ a * (Rsa.xgcd r s r' s').2 [ZMOD m] := by
  fun_induction Rsa.xgcd r s r' s' with
  | case1 => simpa using h'
  | case2 r s r' s' _ ih =>
    rw [Nat.gcd_rec]
    refine ih ?_ h
    have := h'.sub (h.mul_left (r' / r : ℕ))
    rw [Int.natCast_mod, Int.emod_def]
    convert this using 1 <;> push_cast <;> ring

/-- Every number, and every modulus above 1. -/
theorem inverse {a m x : ℕ} (hm : 1 < m) : Rsa.inverse a m = some x ↔ x < m ∧ a * x ≡ 1 modulo m := by
  have lt (s : ℤ) : (s % m).toNat < m := by have := Int.emod_lt_of_pos s (b := m); omega
  simp only [Rsa.inverse, congruent_one, Option.ite_none_right_eq_some, Option.some.injEq, Nat.ModEq,
    Nat.mod_eq_of_lt hm]
  refine ⟨fun ⟨h, e⟩ => e ▸ ⟨lt _, h⟩, fun ⟨hx, h⟩ => ?_⟩
  have co : a.Coprime m := Nat.coprime_of_mul_modEq_one x (h.trans (Nat.mod_eq_of_lt hm).symm)
  have := xgcd a m (a % m) m 1 0 (by simp [Int.ModEq]) (by simp [Int.ModEq])
  generalize (Rsa.xgcd ..).2 = s at *
  have key : a * (s % m).toNat ≡ 1 [MOD m] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    rw [← Nat.gcd_rec, co.symm] at this
    exact ((Int.mod_modEq ..).mul_left _).trans this.symm
  refine ⟨Eq.trans key (Nat.mod_eq_of_lt hm), Nat.ModEq.eq_of_lt_of_lt ?_ (lt s) hx⟩
  exact Nat.ModEq.cancel_left_of_coprime co.symm (Eq.trans key ((Nat.mod_eq_of_lt hm).trans h.symm))

/-! ## Keys -/

/-- The limits of the outside functions on a modulus and its length, in the terms of the text. -/
theorem modulusValid {n l : ℕ} (h : n < 256 ^ l) :
    Rsa.modulusValid n l ↔ n % 2 = 1 ∧ 512 ≤ modBits n ∧ modBits n ≤ 8192 ∧ l = k n := by
  simp only [Rsa.modulusValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun odd => ?_
  have hn : n ≠ 0 := by omega
  rw [show 256 = 2 ^ 8 from rfl, ← pow_mul] at *
  rw [← Nat.log2_lt hn] at h
  rw [← Nat.le_log2 (k := 511) hn, ← Nat.le_log2 hn, ← Nat.log2_lt (k := 8192) hn, k, ceilDiv, modBits]
  omega

/-- `nB` and `eB` are the octets of `P`, and the outside functions take them. -/
structure Public (nB eB : Bytes) (P : PublicKey) : Prop where
  n : OS2IP nB = P.n
  e : OS2IP eB = P.e
  length : nB.length = k P.n
  modulus : P.n.val % 2 = 1 ∧ 512 ≤ modBits P.n ∧ modBits P.n ≤ 8192
  exponent : P.e.val % 2 = 1 ∧ 3 ≤ P.e.val ∧ P.e.val < 2 ^ 33

theorem public_iff {nB eB : Bytes} : (∃ P, Public nB eB P) ↔
    Rsa.modulusValid (Rsa.os2ip nB) nB.length ∧ Rsa.exponentValid (Rsa.os2ip eB) := by
  simp only [os2ip, modulusValid (OS2IP_lt nB), Rsa.exponentValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun ⟨_, n, e, _, _, _⟩ => by rw [n, e]; omega,
    fun _ => ⟨⟨⟨OS2IP nB, by omega⟩, ⟨OS2IP eB, by omega⟩⟩, rfl, rfl, by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩⟩

/-- The octet strings give `P` and a private key `K` of two factors, and the outside functions take them. The key need
not be valid. -/
structure Private (nB eB pB qB dPB dQB qInvB : Bytes) (P : PublicKey) (K : SecondForm) : Prop
    extends Public nB eB P where
  p : OS2IP pB = K.p
  q : OS2IP qB = K.q
  dP : OS2IP dPB = K.dP
  dQ : OS2IP dQB = K.dQ
  qInv : OS2IP qInvB = K.qInv
  two : K.triplets = []
  product : K.p.val * K.q = P.n
  reduced : K.qInv.val < K.p

theorem private_iff {nB eB pB qB dPB dQB qInvB : Bytes} : (∃ P K, Private nB eB pB qB dPB dQB qInvB P K) ↔
    (∃ P, Public nB eB P) ∧ OS2IP pB * OS2IP qB = OS2IP nB ∧ OS2IP qInvB < OS2IP pB ∧
      0 < OS2IP dPB ∧ 0 < OS2IP dQB ∧ 0 < OS2IP qInvB := by
  refine ⟨fun ⟨P, K, h⟩ => ⟨⟨P, h.toPublic⟩, ?_⟩, fun ⟨⟨P, h⟩, e, lt, hP, hQ, hI⟩ => ?_⟩
  · rw [h.n, h.p, h.q, h.dP, h.dQ, h.qInv]; exact ⟨h.product, h.reduced, K.dP.2, K.dQ.2, K.qInv.2⟩
  · have hq : 0 < OS2IP qB := Nat.pos_of_mul_pos_left (e ▸ h.n ▸ P.n.2)
    exact ⟨P, ⟨⟨OS2IP pB, by omega⟩, ⟨_, hq⟩, ⟨_, hP⟩, ⟨_, hQ⟩, ⟨_, hI⟩, []⟩, h, rfl, rfl, rfl, rfl, rfl, rfl,
      e.trans h.n, lt⟩

variable {nB eB dB pB qB dPB dQB qInvB : Bytes} {P : PublicKey} {K : SecondForm}

theorem Private.n_eq (h : Private nB eB pB qB dPB dQB qInvB P K) : (PrivateKey.second K).n = P.n := by
  simp [PrivateKey.n, h.two, h.product]

/-- Every key pair of two primes within the limits has such octet strings. -/
theorem exists_private (pair : KeyPair P (.second K)) (two : K.triplets = [])
    (hn : 512 ≤ modBits P.n ∧ modBits P.n ≤ 8192) (he : P.e.val < 2 ^ 33) :
    ∃ nB eB pB qB dPB dQB qInvB, Private nB eB pB qB dPB dQB qInvB P K := by
  have octets (x : Positive) : ∃ X : Vector Byte (k x), OS2IP X.toList = x :=
    (Option.ne_none_iff_exists'.1 (mt I2OSP_eq_none.1 (k_spec x.2).2.2.not_ge)).imp fun _ => I2OSP_eq_some.1
  choose o ho using octets
  have product : K.p.val * K.q = P.n := by simpa [PrivateKey.n, two] using pair.n_eq
  obtain ⟨_, ⟨hr, h3, -, co⟩, rfl, -, -, -, -, lt, -⟩ := pair
  have ⟨hp, hq⟩ : K.p.val % 2 = 1 ∧ K.q.val % 2 = 1 := ⟨(hr.2.2.1 _ (by simp)).2, (hr.2.2.1 _ (by simp)).2⟩
  have : 2 ∣ lambda (K.factors.map (·.val)) := .trans (by omega) (lambda_dvd_iff.1 dvd_rfl K.p (by simp))
  refine ⟨_, _, _, _, _, _, _, ⟨ho _, ho _, by simp, ⟨by rw [← product, Nat.mul_mod, hp, hq], hn⟩, ?_, h3, he⟩,
    ho _, ho _, ho _, ho _, ho _, two, product, lt⟩
  exact Nat.odd_iff.1 (Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right this co))

theorem exponent_iff {e d p : ℕ} (hp : 3 ≤ p) :
    d < p - 1 ∧ e * d % (p - 1) = 1 ↔ d < p ∧ e * d ≡ 1 modulo p - 1 := by
  rw [congruent_one, Nat.ModEq, Nat.mod_eq_of_lt (a := 1) (by omega)]
  refine and_congr_left fun h => ⟨by omega, fun _ => Nat.lt_of_le_of_ne (by omega) ?_⟩
  rintro rfl; simp at h

/-- Every key of two primes in the second form. The outside check does not test primality. -/
theorem crtKeyValid (two : K.triplets = []) (hp : IsPrime K.p) (hq : IsPrime K.q) (l) :
    Rsa.crtKeyValid l P.n P.e K.p K.q K.dP K.dQ K.qInv ↔
      Rsa.modulusValid P.n l ∧ Rsa.exponentValid P.e ∧ KeyPair P (.second K) := by
  obtain ⟨p, q, dP, dQ, qInv, _⟩ := K
  obtain rfl := two
  have one : (q * qInv : ℤ) ≡ 1 modulo p ↔ q.val * qInv % p = 1 := by
    rw [congruent_one, Nat.ModEq, Nat.mod_eq_of_lt hp.1]
  simp only [Rsa.crtKeyValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc, KeyPair, PrivateKey.Valid,
    one]
  refine and_congr_right fun hn => and_congr_right fun he => ⟨fun ⟨e, h1, h2, h3, h4, h5, h6⟩ => ?_, ?_⟩
  · simp only [Rsa.modulusValid, Rsa.exponentValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn he
    have ⟨op, oq⟩ := Nat.odd_mul.1 (Nat.odd_iff.2 (e ▸ hn.1.1.1))
    rw [Nat.odd_iff] at op oq
    have ⟨h1, h2⟩ := (exponent_iff (by have := hp.1; omega)).1 ⟨h1, h2⟩
    have ⟨h3, h4⟩ := (exponent_iff (by have := hq.1; omega)).1 ⟨h3, h4⟩
    refine ⟨_, ⟨⟨by simp, ?_, by simp [*], by simp [e]⟩, he.1.2, ?_, ?_⟩, rfl, h1, h3, h2, h4, h5, h6,
      by simp [between]⟩
    · simp; intro e; simp [e] at h6
    · have : 2 ^ 33 ≤ 2 ^ 511 := by decide +kernel
      omega
    · simpa [lambda] using Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul ..)
        ((Nat.coprime_of_mul_modEq_one _ (congruent_one.1 h2)).mul_right
          (Nat.coprime_of_mul_modEq_one _ (congruent_one.1 h4)))
  · rintro ⟨_, ⟨hr, -⟩, rfl, h1, h3, h2, h4, h5, h6, -⟩
    have ⟨h1, h2⟩ := (exponent_iff (hr.three_le (by simp))).2 ⟨h1, h2⟩
    have ⟨h3, h4⟩ := (exponent_iff (hr.three_le (by simp))).2 ⟨h3, h4⟩
    exact ⟨by simpa using hr.2.2.2.symm, h1, h2, h3, h4, h5, h6⟩

/-- The same with the private exponent. -/
theorem keyValid {K : RSAPrivateKey} (two : K.otherPrimeInfos = []) (hp : IsPrime K.prime1)
    (hq : IsPrime K.prime2) (l) :
    Rsa.keyValid l K.modulus K.publicExponent K.privateExponent K.prime1 K.prime2
      K.exponent1 K.exponent2 K.coefficient ↔
      Rsa.modulusValid K.modulus l ∧ Rsa.exponentValid K.publicExponent ∧ K.Valid := by
  have crt := crtKeyValid (P := K.publicKey) (K := K.secondForm) two hp hq l
  obtain ⟨n, e, d, p, q, dP, dQ, qInv, _⟩ := K
  obtain rfl := two
  dsimp only [RSAPrivateKey.publicKey, RSAPrivateKey.secondForm] at crt
  simp only [Rsa.keyValid, Rsa.crtKeyValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at crt ⊢
  have lam {r} (hr : Factors n r) (e' : r = [p.val, q.val]) :
      (e * d : ℤ) ≡ 1 modulo lambda r ↔ d.val * e % (p - 1) = 1 ∧ d.val * e % (q - 1) = 1 := by
    have := hr.three_le (p := p) (by simp [e']); have := hr.three_le (p := q) (by simp [e'])
    have pos : 1 ≤ e.val * d := Nat.mul_pos e.2 d.2
    rw [congruent_one, Nat.ModEq.comm, Nat.modEq_iff_dvd' pos, lambda_dvd_iff, Nat.mul_comm d]
    simp only [e', List.forall_mem_cons, ← Nat.modEq_iff_dvd' pos, Nat.ModEq]
    rw [Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (a := 1) (by omega)]
    simp [eq_comm]
  refine ⟨fun ⟨hn, he, hd, _, _, h0, h1, h2, h⟩ => ⟨hn, he, ?_⟩, fun ⟨hn, he, h⟩ => ?_⟩
  · obtain ⟨_, hP, rfl, hK⟩ := (crt.1 ⟨hn, he, h0, h⟩).2.2
    have hl := (lam hP.1 rfl).2 ⟨h1, h2⟩
    have key {x dx : ℕ} (hx) := (exponent_eq (dP := dx) (hP.1.three_le hx)
      ((congruent_one.1 hl).of_dvd (lambda_dvd_iff.1 dvd_rfl x hx))).1
    exact ⟨hP, ⟨rfl, hd, hl⟩, key (x := p) (by simp) ⟨hK.1, congruent_one.1 hK.2.2.1⟩,
      key (x := q) (by simp) ⟨hK.2.1, congruent_one.1 hK.2.2.2.1⟩, hK.2.2.2.2.1, hK.2.2.2.2.2.1, nofun⟩
  · obtain ⟨-, -, h0, h'⟩ := crt.2 ⟨hn, he, h.keyPair.2⟩
    have := hp.1; have := hq.1
    have ⟨h1, h2⟩ := (lam h.1.1 rfl).1 h.2.1.2.2
    exact ⟨hn, he, h.2.1.2.1, by dsimp only at *; nlinarith, by dsimp only at *; nlinarith, h0, h1, h2, h'⟩

/-- Every valid key. -/
theorem crtValues {K : RSAPrivateKey} (h : K.Valid) :
    Rsa.crtValues K.prime1 K.prime2 K.privateExponent = some (K.exponent1.val, K.exponent2.val, K.coefficient.val) := by
  obtain ⟨hP, -, hp, hq, h1, h2, -⟩ := h
  have := hP.1.three_le (p := K.prime1) (by simp [RSAPrivateKey.secondForm])
  rw [Rsa.crtValues, (inverse (a := K.prime2) (m := K.prime1) (by omega)).2 ⟨h1, h2⟩]
  exact congrArg some (Prod.ext hp.symm (Prod.ext hq.symm rfl))

/-! ## The functions on octet strings -/

/-- Every key of two primes that the outside functions take. -/
theorem checkCrtKey (h : Private nB eB pB qB dPB dQB qInvB P K) (hp : IsPrime K.p) (hq : IsPrime K.q) :
    Rsa.checkCrtKey nB eB pB qB dPB dQB qInvB ↔ KeyPair P (.second K) := by
  have ⟨h1, h2⟩ := public_iff.1 ⟨_, h.toPublic⟩
  simp only [os2ip, h.n, h.e] at h1 h2
  simp only [Rsa.checkCrtKey, os2ip, h.n, h.e, h.p, h.q, h.dP, h.dQ, h.qInv, crtKeyValid h.two hp hq, h1, h2, true_and]

theorem checkKey {K : RSAPrivateKey} (h : Private nB eB pB qB dPB dQB qInvB K.publicKey K.secondForm)
    (hd : OS2IP dB = K.privateExponent) (hp : IsPrime K.prime1) (hq : IsPrime K.prime2) :
    Rsa.checkKey nB eB dB pB qB dPB dQB qInvB ↔ K.Valid := by
  have ⟨h1, h2⟩ := public_iff.1 ⟨_, h.toPublic⟩
  simp only [os2ip, h.n, h.e] at h1 h2
  simp only [Rsa.checkKey, os2ip, h.n, h.e, h.p, h.q, h.dP, h.dQ, h.qInv, hd]
  exact (keyValid h.two hp hq _).trans ⟨fun h => h.2.2, fun h => ⟨h1, h2, h⟩⟩

/-- Every valid key of two primes that the outside functions take. -/
theorem crtKey {K : RSAPrivateKey} (h : Private nB eB pB qB dPB dQB qInvB K.publicKey K.secondForm)
    (hd : OS2IP dB = K.privateExponent) (valid : K.Valid) : Rsa.crtKey nB pB qB dB =
      some (Rsa.i2osp K.exponent1 pB.length, Rsa.i2osp K.exponent2 qB.length, Rsa.i2osp K.coefficient pB.length) := by
  have ⟨h1, _⟩ := public_iff.1 ⟨_, h.toPublic⟩
  simp only [Rsa.crtKey, h1, true_and]
  simp only [os2ip, h.n, h.p, h.q, hd, h.product, ite_true]
  exact congrArg (Option.map _) (crtValues valid)

theorem map_i2osp {n : ℕ} {x : Option ℕ} (h : ∀ y, x = some y → y < n) :
    x.map (Rsa.i2osp · (k n)) = (x.bind (I2OSP · (k n))).map (·.toList) := by
  cases x
  · rfl
  · obtain ⟨Y, e⟩ := I2OSP_k (h _ rfl)
    simp [e, i2osp e]

/-- Every modulus that the outside function takes, every exponent and every input. -/
theorem publicOp (hn : OS2IP nB = P.n) (he : OS2IP eB = P.e) (h : Rsa.modulusValid P.n nB.length) (X : Bytes) :
    Rsa.publicOp nB eB X = ((RSAEP P (OS2IP X)).bind (I2OSP · (k P.n))).map (·.toList) := by
  simp only [Rsa.publicOp, os2ip, hn, he, h, ite_true, (encrypt P _).1]
  rw [((modulusValid (hn ▸ OS2IP_lt nB)).1 h).2.2.2, map_i2osp fun _ e => (RSAEP_lt e).2]

/-- Every key that the outside function takes, and every input. -/
theorem publicOpChecked (h : Public nB eB P) (X : Bytes) :
    Rsa.publicOpChecked nB eB X = ((RSAEP P (OS2IP X)).bind (I2OSP · (k P.n))).map (·.toList) := by
  have ⟨h1, h2⟩ := public_iff.1 ⟨_, h⟩
  rw [os2ip, h.n] at h1
  rw [Rsa.publicOpChecked, if_yes h2, publicOp h.n h.e h1]

/-- Every key that the outside functions take, and every input. -/
theorem privateCrt (h : Private nB eB pB qB dPB dQB qInvB P K) (X : Bytes) :
    Rsa.privateCrt nB X pB qB dPB dQB qInvB =
      ((RSADP (.second K) (OS2IP X)).bind (I2OSP · (k P.n))).map (·.toList) := by
  have ⟨h1, _⟩ := public_iff.1 ⟨_, h.toPublic⟩
  obtain ⟨p, q, dP, dQ, qInv, _⟩ := K
  obtain rfl := h.two
  simp only [Rsa.privateCrt, h1, ite_true]
  simp only [os2ip, h.n, h.p, h.q, h.dP, h.dQ, h.qInv, h.length, decryptCrt, if_yes (And.intro h.product h.reduced)]
  exact map_i2osp fun _ e => h.n_eq ▸ (RSADP_lt e).2

/-- Every key that the outside function takes, and every input: it gives the result of 5.1.2 if 5.1.1 undoes it. -/
theorem privateChecked (h : Private nB eB pB qB dPB dQB qInvB P K) (X : Bytes) :
    Rsa.privateChecked nB eB X pB qB dPB dQB qInvB = match RSADP (.second K) (OS2IP X) with
      | none => .invalid
      | some m => if RSAEP P m = some (OS2IP X) then .ok (Rsa.i2osp m (k P.n)) else .fault := by
  have ⟨h1, h2⟩ := public_iff.1 ⟨_, h.toPublic⟩
  obtain ⟨p, q, dP, dQ, qInv, _⟩ := K
  obtain rfl := h.two
  simp only [Rsa.privateChecked, Rsa.decryptChecked, h1, h2, and_self, ite_true]
  simp only [os2ip, h.n, h.e, h.p, h.q, h.dP, h.dQ, h.qInv, h.length, decryptCrt,
    if_yes (And.intro h.product h.reduced)]
  cases e : RSADP _ (OS2IP X)
  · rfl
  · have := h.n_eq ▸ (RSADP_lt e).2
    simp only [Option.map_some, RSAEP_eq, powMod, this, ite_true, Option.some.injEq]
    split_ifs <;> rfl

/-- The outside outcome is our result, unless it is the failure of the check against `P`, which no key pair causes. -/
def Matches (P : PublicKey) (K : SecondForm) (theirs : Rsa.Outcome) (ours : Option Bytes) : Prop :=
  theirs = ours.elim .invalid .ok ∨ theirs = .fault ∧ ¬KeyPair P (.second K)

theorem privateChecked_matches (h : Private nB eB pB qB dPB dQB qInvB P K) (X : Bytes) :
    Matches P K (Rsa.privateChecked nB eB X pB qB dPB dQB qInvB)
      (((RSADP (.second K) (OS2IP X)).bind (I2OSP · (k (PrivateKey.second K).n))).map (·.toList)) := by
  rw [privateChecked h]
  cases e : RSADP _ (OS2IP X)
  · exact .inl rfl
  · obtain ⟨Y, e'⟩ := I2OSP_k (RSADP_lt e).2
    dsimp only; split
    · exact .inl (by simp [e', ← h.n_eq, i2osp e'])
    · exact .inr ⟨rfl, fun pair => ‹¬_› ((RSADP_eq_some pair).1 e)⟩

theorem Matches.eq {theirs ours} (h : Matches P K theirs ours) (pair : KeyPair P (.second K)) :
    theirs = ours.elim .invalid .ok := h.resolve_right fun h => h.2 pair

/-- The outside operation refuses all other public keys. -/
theorem publicOpChecked_none (h : ¬∃ P, Public nB eB P) (X : Bytes) : Rsa.publicOpChecked nB eB X = none := by
  rw [public_iff] at h
  simp only [Rsa.publicOpChecked, Rsa.publicOp]; split_ifs <;> simp_all

/-- The same for private keys, apart from those with a component 0, which are no keys in the text. -/
theorem privateChecked_invalid (h : ¬∃ P K, Private nB eB pB qB dPB dQB qInvB P K)
    (pos : 0 < OS2IP dPB ∧ 0 < OS2IP dQB ∧ 0 < OS2IP qInvB) (X : Bytes) :
    Rsa.privateChecked nB eB X pB qB dPB dQB qInvB = .invalid := by
  rw [private_iff, public_iff] at h
  simp only [Rsa.privateChecked, Rsa.decryptChecked, Rsa.decryptCrt]
  split
  · rw [if_no fun ⟨_, e, lt⟩ => h ⟨‹_›, by simpa [os2ip, pos] using And.intro e lt⟩]; rfl
  · rfl

/-- A key pair within the limits, and a key that fails the check. -/
theorem witness : (∃ nB eB pB qB dPB dQB qInvB P K, Private nB eB pB qB dPB dQB qInvB P K ∧ KeyPair P (.second K)) ∧
    ∃ nB eB pB qB dPB dQB qInvB P K X, Private nB eB pB qB dPB dQB qInvB P K ∧
      Rsa.privateChecked nB eB X pB qB dPB dQB qInvB = .fault := by
  constructor
  · let r := [Rfc7748.p25519, Rfc7748.p448]
    have : PublicKey.Valid ⟨⟨r.prod, by decide +kernel⟩, ⟨65537, by omega⟩⟩ r := by
      refine ⟨⟨by simp [r], by decide +kernel, ?_, by dsimp only⟩, by decide +kernel⟩
      simp only [r, List.forall_mem_cons, isPrime_iff, Rfc7748.primes25519, Rfc7748.primes448, true_and]
      decide +kernel
    obtain ⟨K, e, h, hr⟩ := this.exists_key
    have two : K.secondForm.triplets = [] := by simpa [r] using congrArg List.length hr
    obtain ⟨_, _, _, _, _, _, _, h'⟩ := exists_private h.keyPair.2 two (by rw [e]; decide +kernel)
      (by rw [e]; decide +kernel)
    exact ⟨_, _, _, _, _, _, _, _, _, h', h.keyPair.2⟩
  · obtain ⟨P, K, h⟩ := (private_iff (nB := .replicate 64 0xff) (eB := [3]) (pB := .replicate 64 0xff) (qB := [1])
      (dPB := [1]) (dQB := [1]) (qInvB := [1])).2 ⟨public_iff.2 (by decide +kernel), by decide +kernel⟩
    exact ⟨_, _, _, _, _, _, _, P, K, [2], h, by decide +kernel⟩

end Agree.Rfc8017
