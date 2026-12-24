import Theorems.Rfc8017.Primitives
import Theorems.Rfc7748.Primes
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-! Section 3 and A.1.2: what validity implies, and that valid keys exist. -/
namespace Standards.Rfc8017
variable {n : ℕ} {r : List ℕ} {P : PublicKey}

/-- The modulus determines its factors up to their order. -/
theorem Factors.perm (h : Factors n r) : r.Perm n.primeFactorsList :=
  Nat.primeFactorsList_unique h.2.2.2.symm fun _ => h.prime

/-- `\lambda(n)` is Carmichael's function. -/
theorem Factors.lambda_eq (h : Factors n r) : lambda r = ArithmeticFunction.carmichael n := by
  have hp : ∀ p ∈ r, p.Prime := fun _ => h.prime
  have hc := h.coprime
  rw [h.2.2.2]; clear h
  induction r with
  | nil => simp [lambda]
  | cons p r ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons, ArithmeticFunction.carmichael_mul (Nat.coprime_list_prod_right_iff.2 hc.1),
      ArithmeticFunction.carmichael_of_prime (hp p (by simp)), ← ih (fun q hq => hp q (by simp [hq])) hc.2]; rfl

theorem Factors.three_le (h : Factors n r) {p} (hp : p ∈ r) : 3 ≤ p := by
  have := (h.prime hp).two_le; have := (h.2.2.1 p hp).2; omega

/-- The modulus and the exponent of a valid key are odd. -/
theorem PublicKey.Valid.odd (h : P.Valid r) : Odd P.n.val ∧ Odd P.e.val := by
  obtain ⟨hr, -, -, he⟩ := h
  obtain ⟨p, hp⟩ := List.exists_mem_of_length_pos (l := r) (by have := hr.1; omega)
  have : 2 ∣ lambda r := .trans (by have := (hr.2.2.1 p hp).2; omega) (lambda_dvd_iff.1 dvd_rfl p hp)
  refine ⟨Nat.coprime_two_right.1 (hr.2.2.2 ▸ Nat.coprime_list_prod_left_iff.2 fun q hq => ?_),
    Nat.coprime_two_right.1 (Nat.Coprime.coprime_dvd_right this he)⟩
  exact Nat.coprime_two_right.2 (Nat.odd_iff.2 (hr.2.2.1 q hq).2)

/-- A CRT exponent below its prime is the private exponent, reduced. -/
theorem exponent_eq {e d dP p : ℕ} (hp : 3 ≤ p) (h : e * d ≡ 1 [MOD p - 1]) :
    dP < p ∧ e * dP ≡ 1 [MOD p - 1] ↔ dP = d % (p - 1) := by
  have := Nat.mod_lt d (show 0 < p - 1 by omega)
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun e => e ▸ ⟨by omega, ((Nat.mod_modEq ..).mul_left _).trans h⟩⟩
  have : dP ≡ d [MOD p - 1] := (h2.trans h.symm).cancel_left_of_coprime (Nat.coprime_of_mul_modEq_one d h).symm
  rw [← this, Nat.mod_eq_of_lt]
  by_contra
  obtain rfl : dP = p - 1 := by omega
  have := Nat.le_of_dvd one_pos ((h2.dvd_iff dvd_rfl).1 (dvd_mul_left ..)); omega

/-- The fields of a valid `RSAPrivateKey` give a key pair in either form. -/
theorem RSAPrivateKey.Valid.keyPair {K : RSAPrivateKey} (h : K.Valid) :
    KeyPair K.publicKey K.firstForm ∧ KeyPair K.publicKey (.second K.secondForm) := by
  obtain ⟨hP, hd, hp, hq, h1, h2, hi⟩ := h
  have key {p d : ℕ} (hp : p ∈ K.secondForm.factors.map (·.val)) (e : d = K.privateExponent % (p - 1)) :=
    (exponent_eq (hP.1.three_le hp) ((congruent_one.1 hd.2.2).of_dvd (lambda_dvd_iff.1 dvd_rfl p hp))).2 e
  have kp := key (by simp) hp
  have kq := key (by simp) hq
  exact ⟨⟨_, hP, hd⟩, _, hP, rfl, kp.1, kq.1, congruent_one.2 kp.2, congruent_one.2 kq.2, h1, h2, fun i h =>
    ⟨congruent_one.2 (key (List.mem_map_of_mem (List.getElem_mem _)) (hi i h).1).2, (hi i h).2⟩⟩

theorem exists_inverse {a m : ℕ} (h : a.Coprime m) (hm : 1 < m) : ∃ b : Positive, b.val < m ∧ a * b ≡ 1 modulo m := by
  obtain ⟨b, hb, e⟩ := Nat.exists_mul_mod_eq_one_of_coprime h hm
  exact ⟨⟨b, Nat.pos_of_ne_zero (by rintro rfl; simp at e)⟩, hb, congruent_one.2 (e.trans (Nat.mod_eq_of_lt hm).symm)⟩

/-- Every valid public key has a valid private key. -/
theorem PublicKey.Valid.exists_key (h : P.Valid r) : ∃ K : RSAPrivateKey, K.publicKey = P ∧ K.Valid ∧
    K.secondForm.factors.map (·.val) = r := by
  have ⟨hr, _, _, he⟩ := h
  obtain ⟨p, q, rest, rfl⟩ : ∃ p q rest, r = p :: q :: rest := match r, hr.1 with | p :: q :: rest, _ => ⟨_, _, _, rfl⟩
  have hl (x) (hx) := lambda_dvd_iff.1 (dvd_refl (lambda (p :: q :: rest))) x hx
  have lt : lambda (p :: q :: rest) < P.n := by
    rw [hr.lambda_eq]
    have := hr.three_le (p := p) (by simp)
    have := Nat.le_of_dvd P.n.2 (hr.2.2.2 ▸ List.dvd_prod (show p ∈ _ by simp))
    exact (Nat.le_of_dvd (Nat.totient_pos.2 P.n.2) (ArithmeticFunction.carmichael_dvd_totient _)).trans_lt
      (Nat.totient_lt _ (by omega))
  have pos : 0 < lambda (p :: q :: rest) := by
    rw [hr.lambda_eq]
    exact Nat.pos_of_dvd_of_pos (ArithmeticFunction.carmichael_dvd_totient _) (Nat.totient_pos.2 P.n.2)
  obtain ⟨d, hd, ed⟩ := exists_inverse he (by
    have := hr.three_le (p := p) (by simp); have := Nat.le_of_dvd pos (hl p (by simp)); omega)
  have reduced {x} (hx : x ∈ p :: q :: rest) : 0 < d % (x - 1) := Nat.pos_of_ne_zero fun e => by
    have h0 := (exponent_eq (hr.three_le hx) ((congruent_one.1 ed).of_dvd (hl x hx))).2 e.symm
    have := hr.three_le hx
    have := Nat.le_of_dvd one_pos ((h0.2.dvd_iff dvd_rfl).1 (by simp)); omega
  have coprime (j) (hj : j < (p :: q :: rest).length) : ((p :: q :: rest).take j).prod.Coprime (p :: q :: rest)[j] :=
    Nat.coprime_list_prod_left_iff.2 fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hx
      exact List.pairwise_iff_getElem.1 hr.coprime _ _ _ _ (by omega)
  have three (j : Fin rest.length) := hr.three_le (p := rest[j]) (by simp)
  choose t ht using fun j : Fin rest.length => exists_inverse (coprime (j + 2) (by simp)) (show 1 < rest[j] by
    have := three j; omega)
  obtain ⟨qInv, hqInv⟩ := exists_inverse (a := q) (m := p) (Nat.Coprime.symm (mul_one p ▸ coprime 1 (by simp)))
    (hr.prime (by simp)).one_lt
  let K : RSAPrivateKey := ⟨P.n, P.e, d, ⟨p, (hr.prime (by simp)).pos⟩, ⟨q, (hr.prime (by simp)).pos⟩,
    ⟨_, reduced (x := p) (by simp)⟩, ⟨_, reduced (x := q) (by simp)⟩, qInv,
    .ofFn fun j => ⟨⟨rest[j], by have := three j; omega⟩, ⟨_, reduced (x := rest[j]) (by simp)⟩, t j⟩⟩
  have hK : K.secondForm.factors.map (·.val) = p :: q :: rest := by
    simp [K, RSAPrivateKey.secondForm, List.map_ofFn, Function.comp_def]
  refine ⟨K, rfl, ⟨hK ▸ h, ⟨rfl, hd.trans lt, hK ▸ ed⟩, rfl, rfl, hqInv.1, hqInv.2, ?_⟩, hK⟩
  rintro ⟨i, h3, hu⟩ -
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
  have hj : j < rest.length := by simp [K, RSAPrivateKey.secondForm, SecondForm.u] at hu; omega
  have := ht ⟨j, hj⟩
  simp only [SecondForm.R, toList_first, List.map_take, hK]
  simpa [K, RSAPrivateKey.secondForm, SecondForm.r, SecondForm.d, SecondForm.t] using this

/-- A valid key of 956 bits with three primes, those of RFC 7748. The theorems on key pairs apply to it. -/
theorem witness : ∃ P K K', KeyPair P (.first P.n K) ∧ KeyPair P (.second K') ∧ K'.u = 3 ∧ modBits P.n = 956 := by
  let r := [Rfc7748.p25519, Rfc7748.p448, Rfc7748.curve25519.order]
  have : PublicKey.Valid ⟨⟨r.prod, by decide +kernel⟩, ⟨65537, by omega⟩⟩ r := by
    refine ⟨⟨by simp [r], by decide +kernel, ?_, by dsimp only⟩, by decide +kernel⟩
    simp only [r, List.forall_mem_cons, isPrime_iff, Rfc7748.primes25519, Rfc7748.primes448, true_and]
    decide +kernel
  obtain ⟨K, hP, hK, hr⟩ := this.exists_key
  refine ⟨K.publicKey, _, _, hK.keyPair.1, hK.keyPair.2, by simpa [r, SecondForm.u] using congrArg List.length hr, ?_⟩
  rw [hP]; decide +kernel

end Standards.Rfc8017
