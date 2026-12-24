import Theorems.Curve.BinaryTrace
import Theorems.Sp800186.BinaryCurves
import Theorems.Sp800186.Generation

/-! C.1, C.2.4, C.3.3 and C.3.4 for the curves over binary fields. -/
namespace Standards.Sp800186

private theorem meets {m r odd} [Fact (Irreducible (modulus r))] (D : Domain (.binary m r odd)) [h : D.Valid]
    (hm : m.Prime) (c : criteria (fun _ => true) (2 ^ m) (D.h * D.n) D.h D.n) :
    criteria isPrime (2 ^ m) (Nat.card D.Point) D.h D.n := by
  have := h.prime; have := h.card
  simp_all [criteria]

theorem criteria_binary :
    criteria isPrime (2 ^ 163) (Nat.card K163.Point) K163.h K163.n ∧
    criteria isPrime (2 ^ 233) (Nat.card K233.Point) K233.h K233.n ∧
    criteria isPrime (2 ^ 283) (Nat.card K283.Point) K283.h K283.n ∧
    criteria isPrime (2 ^ 409) (Nat.card K409.Point) K409.h K409.n ∧
    criteria isPrime (2 ^ 571) (Nat.card K571.Point) K571.h K571.n ∧
    criteria isPrime (2 ^ 163) (Nat.card B163.Point) B163.h B163.n ∧
    criteria isPrime (2 ^ 233) (Nat.card B233.Point) B233.h B233.n ∧
    criteria isPrime (2 ^ 283) (Nat.card B283.Point) B283.h B283.n ∧
    criteria isPrime (2 ^ 409) (Nat.card B409.Point) B409.h B409.n ∧
    criteria isPrime (2 ^ 571) (Nat.card B571.Point) B571.h B571.n := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact meets _ (by norm_num) (by decide +kernel)

/-- C.2.4.1: the order of a Koblitz curve modulo 4. -/
theorem card_koblitz_mod_four {m} {r : BitVec m} [Fact (Irreducible (modulus r))] (odd : m % 2 = 1) (a : Fin 2) :
    Nat.card (Koblitz.curve (r := r) a).Point % 4 = if a = 0 then 0 else 2 := by
  have : (Koblitz.curve (r := r) a).Smooth := ⟨one_ne_zero⟩
  rw [BinaryWeierstrass.card_mod_four odd]
  fin_cases a <;> simp [Koblitz.curve, GF2.trace_one odd]
  simp [GF2.trace]

/-- C.3.3 gives the first seed whose curve is suitable, and ends if there is one. The result passes C.3.4. -/
theorem generateBinary_eq_some_iff {l m : ℕ} [NeZero l] (HASH : HASH l) (seeds choose suitable) {i s} {a b : Vector Bool m} :
    generateBinary HASH seeds choose suitable i = some (s, a, b) ↔
      ∃ j ≥ i, s = seeds j ∧ a = choose j ∧ verifyBinary HASH b s ∧ suitable a b ∧
        ∀ k, i ≤ k → k < j → ¬suitable (choose k) (binaryH m HASH (seeds k)) := by
  simp only [verifyBinary, decide_eq_true_eq]
  constructor
  · refine generateBinary.partial_correctness HASH seeds choose suitable
      (fun i r => ∃ j ≥ i, r.1 = seeds j ∧ r.2.1 = choose j ∧ binaryH m HASH r.1 = r.2.2 ∧ suitable r.2.1 r.2.2 ∧
        ∀ k, i ≤ k → k < j → ¬suitable (choose k) (binaryH m HASH (seeds k))) ?_ i (s, a, b)
    intro f ih i r e
    simp only at e
    split at e
    · cases e; exact ⟨i, le_rfl, rfl, rfl, rfl, ‹_›, by omega⟩
    · obtain ⟨j, hj, h₁, h₂, h₃, h₄, h₅⟩ := ih _ _ e
      exact ⟨j, by omega, h₁, h₂, h₃, h₄, fun k h h' => h.eq_or_lt.elim (· ▸ ‹_›) (h₅ k · h')⟩
  · rintro ⟨j, hj, rfl, rfl, rfl, h, hk⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d generalizing i with
    | zero => rw [generateBinary]; exact if_yes h ..
    | succ d ih =>
      rw [generateBinary, show i + (d + 1) = i + 1 + d by omega] at *
      exact (if_no (hk i le_rfl (by omega)) ..).trans (ih (by omega) h fun k a b => hk k (by omega) b)

/-- SHA-1 on numbers, in the form that the kernel evaluates fastest. -/
private def sha1 (x : BitVec 160) : ℕ :=
  natOfBytesBE (Fips180.Fast.SHA1.bytes (bytesBE (n := 20) x) (by simp [Fips180.Fast.SHA1.bytes]))

private theorem sha1_eq (x : BitVec 160) : bitStringToInteger (SHA1 (bitsMsb x)) = sha1 x := by
  have (H H' : Hash) (e : H = H') (M h h') : natOfBytesBE (H M h) = natOfBytesBE (H' M h') := by subst e; rfl
  refine .trans ?_ (this _ _ Fips180.Fast.SHA1.bytes_eq _ (by simp) _)
  rw [← natOfBitsMsb_bitsOfBytesMsb]
  simp only [bitsOfBytesMsb_bytesOfBitsMsb, bitsOfBytesMsb_bytesBE (n := 20), bitStringToInteger, SHA1]

private theorem verify {m : ℕ} {s : BitVec 160} {b : BitVec m}
    (e : (List.range ((m - 1) / 160)).foldl (fun c i => c * 2 ^ 160 + sha1 (.ofNat 160 (s.toNat + (i + 1))))
      (sha1 s % 2 ^ (m - 160 * ((m - 1) / 160))) = b.toNat) : verifyBinary SHA1 (bitsMsb b) (bitsMsb s) := by
  have red (x) : BitVec.ofNat 160 (x % 2 ^ 160) = .ofNat 160 x := BitVec.eq_of_toNat_eq (Nat.mod_mod ..)
  have := bitStringToInteger_expandSeed SHA1 (bitsMsb s) ((m - 1) / 160) _ (sub_mul_div_le m 160)
  simp only [integerToBitString, sha1_eq, BitVec.ofNatLT_eq_ofNat, red] at this
  simp only [bitStringToInteger, natOfBitsMsb_bitsMsb, e] at this
  refine decide_eq_true ((bitsMsb_natOfBitsMsb _).symm.trans ?_)
  simp [binaryH, Vector.toList_cast, this]

theorem verifyBinary_seed : verifyBinary SHA1 B163.normalb B163.Seed ∧ verifyBinary SHA1 B233.normalb B233.Seed ∧
    verifyBinary SHA1 B283.normalb B283.Seed ∧ verifyBinary SHA1 B409.normalb B409.Seed ∧
    verifyBinary SHA1 B571.normalb B571.Seed :=
  ⟨verify (by decide +kernel), verify (by decide +kernel), verify (by decide +kernel), verify (by decide +kernel),
    verify (by decide +kernel)⟩

end Standards.Sp800186
