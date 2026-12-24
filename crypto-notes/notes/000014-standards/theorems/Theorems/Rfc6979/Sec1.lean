import Standards.Sec1
import Theorems.Domain
import Theorems.Rfc6979.Signature

/-! RFC 6979 and SEC 1 describe the same conversions and the same ECDSA. -/
namespace Standards.Rfc6979
variable {K : Fq} (T : Domain K)

theorem int2octets_eq_Sec1 {q x : ℕ} (h : x < q) (h') : int2octets q x = Sec1.integerToOctets x (rolen q) h' := rfl

private theorem value_octets {n : ℕ} (B : Vector Bool n) :
    Sec1.octetsToInteger (Sec1.bitsToOctets B) = natOfBitsMsb B := by
  have m : n ≤ 8 * ceilDiv n 8 ∧ 8 * ceilDiv n 8 < n + 8 := by simp only [ceilDiv]; omega
  have : bitsOfBytesMsb (Sec1.bitsToOctets B) = .replicate (8 * ceilDiv n 8 - n) false ++ B.toList := by
    refine List.ext_getElem (by simp; omega) fun k h _ => ?_
    have octet (f : Fin 8 → Bool) (j : Fin 8) : (Sec1.octet f)[7 - j.val] = f j := by
      simpa [Sec1.octet] using congrArg (·[j.val]) (bitsMsb_ofNat_natOfBitsMsb (Vector.ofFn f))
    simp only [length_bitsOfBytesMsb, Vector.length_toList] at h
    rw [getElem_bitsOfBytesMsb, Vector.getElem_toList, List.getElem_append]
    simp only [Sec1.bitsToOctets, Vector.getElem_ofFn]
    rw [octet _ ⟨k % 8, by omega⟩]
    simp only [List.length_replicate, List.getElem_replicate, Vector.getElem_toList]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  rw [Sec1.octetsToInteger, ← natOfBitsMsb_bitsOfBytesMsb, this, natOfBitsMsb, List.reverse_append, natOfBitsLsb_append,
    List.reverse_replicate]
  have (j : ℕ) : natOfBitsLsb (.replicate j false) = 0 := by induction j <;> simp_all [natOfBitsLsb, List.replicate_succ]
  rw [this]; rfl

variable [prime : GF.OddPrime T.n]

theorem bits2int_eq_Sec1 {n : ℕ} (h : Vector Byte n) : bits2int T.n (bitsOfBytesMsb h) = Sec1.deriveInteger T h := by
  have two := prime.two_lt
  have len : Sec1.clog2 T.n = qlen T.n := by
    have := qlen_odd (prime.prime.odd_of_ne_two two.ne') (by omega)
    have a := (qlen_least (T.n - 1)).2 (show T.n - 1 < 2 ^ qlen T.n by omega)
    have b : qlen T.n - 1 < qlen (T.n - 1) := lt_of_not_ge fun c => by
      have := (lt_two_pow_qlen (T.n - 1)).trans_le (Nat.pow_le_pow_right two_pos c); omega
    have : qlen (T.n - 1) = Sec1.clog2 T.n := by simp [qlen, Sec1.clog2, Nat.sub_eq_zero_iff_le]
    omega
  have bits : (Sec1.octetsToBits h).toList = bitsOfBytesMsb h := by
    refine List.ext_getElem (by simp) fun k _ _ => ?_
    simp [Sec1.octetsToBits, getElem_bitsOfBytesMsb]
  rw [bits2int_eq_take, Sec1.deriveInteger, value_octets, toList_first, List.take_length, ← len, ← bits]
  split
  · rw [List.take_of_length_le (by simpa)]
  · rfl

variable {H : Hash} {x : Range T.n} {m : Bytes}

/-- One pass of the loop of SEC 1. -/
private theorem pass (h : m.length < H.max) (k : Range T.n) (again : IfEnds (Option (ℕ × ℕ))) :
    (match T.mul k T.G with
      | none => again
      | some (xR, _) =>
        if Sec1.elementToInteger xR % T.n = 0 ∨ ¬true then again else
        match Sec1.hash H m with
        | none => some none
        | some h1 =>
          let s := (GF.ofNat T.n k)⁻¹ * .ofNat T.n (Sec1.deriveInteger T h1 + Sec1.elementToInteger xR % T.n * x)
          if s = 0 then again else some (some (Sec1.elementToInteger xR % T.n, s.val))) =
      let σ := pair (ECDSA.ofDomain T).r x (bitsOfBytesMsb (H m h)) k
      if suitable (ECDSA.ofDomain T).r x (bitsOfBytesMsb (H m h)) k then some (some (σ.1.val, σ.2.val)) else again := by
  simp only [suitable, pair, ECDSA.r, show (ECDSA.ofDomain T).mul k = T.mul k T.G from rfl, Sec1.hash, h, ↓reduceDIte,
    bits2int_eq_Sec1]
  rcases T.mul k T.G with _ | ⟨xR, _⟩
  · simp
  · have r : Sec1.elementToInteger xR % T.n = 0 ↔ GF.ofNat T.n ((ECDSA.ofDomain T).toNat xR) = 0 :=
      ⟨fun e => GF.ext (e.trans (Nat.zero_mod _).symm), fun e => (congrArg GF.val e).trans (Nat.zero_mod _)⟩
    have s (e : ℕ) : (GF.ofNat T.n k)⁻¹ * .ofNat T.n (e + Sec1.elementToInteger xR % T.n * x) =
        (.ofNat T.n e + .ofNat T.n x * .ofNat T.n ((ECDSA.ofDomain T).toNat xR)) / .ofNat T.n k := by
      rw [div_eq_inv_mul]; congr 1
      apply GF.toZMod_injective
      simp [GF.toZMod_add, GF.toZMod_mul, mul_comm]; exact .inl rfl
    simp only [r, s]
    split_ifs <;> simp_all; rfl

/-- Plain ECDSA is the signing operation of SEC 1, 4.1.3. -/
theorem sign_eq_Sec1 (h : m.length < H.max) (ks : ℕ → Range T.n) : Sec1.sign T H x m ks (fun _ => true) =
    (sign H (ECDSA.ofDomain T).r x m ks).map fun σ => some (σ.1.val, σ.2.val) := by
  rw [sign, Option.map_map]
  generalize 0 = i
  refine Option.ext fun a => ⟨?_, ?_⟩
  · refine Sec1.sign.partial_correctness T H x m ks _ (fun i a => (select _ ks i).map _ = some a) ?_ i a
    intro next ih i a e
    rw [select]
    have e := (pass T h (ks i) (next (i + 1))).symm.trans e
    split <;> simp_all
  · rw [Option.map_eq_some_iff]
    rintro ⟨k, e, rfl⟩
    refine select.partial_correctness _ ks (fun i k => Sec1.sign T H x m ks (fun _ => true) i =
      some (some ((pair _ x _ k).1.val, (pair _ x _ k).2.val))) ?_ i k e
    intro next ih i k e
    rw [Sec1.sign]
    refine (pass T h (ks i) _).trans ?_
    split at e
    · cases e; exact if_yes ‹_› ..
    · exact (if_no ‹_› ..).trans (ih _ _ e)

omit prime
variable [K.Valid] [T.Valid]

/-- Domain parameters over either kind of field give a group, in which `qG = 0`. -/
theorem ECDSA.isGroup_ofDomain : (ofDomain T).IsGroup Subtype.val T.base ∧ (ofDomain T).mul T.n = none :=
  ⟨⟨Subtype.val_injective, Curve.Point.val_zero, fun _ _ => (Curve.Point.val_add ..).symm, rfl⟩,
    (Curve.Point.val_nsmul _ T.base).symm.trans (Curve.Point.val_eq_none.2 ((T.nsmul_base_eq_zero_iff _).2 dvd_rfl))⟩

/-- The verifying operation of SEC 1, 4.1.4, accepts a deterministic signature. -/
theorem verify_Sec1 {h r s} (e : signDeterministic H (ECDSA.ofDomain T).r x m h = some (r, s)) :
    Sec1.verify T H ((ECDSA.ofDomain T).publicKey x) m r.val s.val := by
  obtain ⟨k, -, e⟩ := signDeterministic_eq_some.1 e
  obtain ⟨_, e, hs, -⟩ := sign_eq_some.1 e
  obtain ⟨r0, s0, -⟩ := pair_verifies e hs
  obtain ⟨X, Y, sum, hr⟩ := ECDSA.verifies (ECDSA.isGroup_ofDomain T).1 (ECDSA.isGroup_ofDomain T).2 e hs
  have range {a : GF T.n} (h : a ≠ 0) : 1 ≤ (a.val : ℤ) ∧ (a.val : ℤ) ≤ T.n - 1 := by
    have := a.val_lt
    have : a.val ≠ 0 := fun z => h (GF.ext (z.trans (Nat.zero_mod _).symm))
    omega
  have sum' : T.add (T.mul ((GF.ofNat T.n (Sec1.deriveInteger T (H m h.1))) * (GF.ofNat T.n s.val)⁻¹).val T.G)
      (T.mul ((GF.ofNat T.n r.val) * (GF.ofNat T.n s.val)⁻¹).val ((ECDSA.ofDomain T).publicKey x)) = some (X, Y) := by
    rw [GF.ofNat_val, GF.ofNat_val, ← bits2int_eq_Sec1]; exact sum
  simp only [Sec1.verify, Sec1.verifyWith, Sec1.hash, h.1, range r0, range s0, ↓reduceDIte, and_self, not_true,
    ↓reduceIte]
  erw [sum']
  exact decide_eq_true (congrArg Nat.cast (congrArg GF.val hr))

end Standards.Rfc6979
