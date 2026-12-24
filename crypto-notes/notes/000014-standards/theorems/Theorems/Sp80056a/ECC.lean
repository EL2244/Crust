import Theorems.Sec1.Schemes
import Theorems.Sp800186.BinaryCurves
import Theorems.Sp800186.Curves
import Theorems.Sp80056a.Conversions

/-! Keys and primitives on elliptic curves. They are those of SEC 1 and SP 800-186. -/
namespace Standards.Sp80056a
open Sec1 Curve.Point
variable {K : Fq}

/-! ## Approved curves -/

/-- The domain parameters are valid, and `n` does not divide the cofactor. -/
def Sound (A : Σ K, Domain K) : Prop := ∃ _ : A.1.Valid, A.2.Valid ∧ ¬A.2.n ∣ A.2.h

theorem table24_sound : ∀ r ∈ table24, Sound r.1 := by
  simp only [table24, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨inferInstance, inferInstance, by decide +kernel⟩

/-- The order `n` has at least `2 s` bits, but for K-233 and B-233. -/
theorem table24_lengths :
    ((table24.filter fun r => len r.1.2.n < 2 * r.2).map fun r => (len r.1.2.n, r.2)) = [(232, 128), (233, 128)] := by
  decide +kernel

namespace ECC
variable (D : Domain K)

/-- 5.5.1.2: the numbers determine the domain parameters. -/
theorem parameters_injective {A B : Σ K, Domain K} (e : parameters A.2 = parameters B.2) : A = B := by
  obtain ⟨K, ⟨a, b⟩, ⟨x, y⟩, n, h⟩ := A
  obtain ⟨K', ⟨a', b'⟩, ⟨x', y'⟩, n', h'⟩ := B
  simp only [parameters, Prod.mk.injEq] at e
  obtain rfl : K = K' := by
    obtain ⟨e₁, e₂, -⟩ := e
    cases K <;> cases K' <;> simp only [Fq.q, FR, reduceCtorEq, Option.some.injEq] at e₁ e₂
    · subst e₁; rfl
    · obtain rfl := Nat.pow_right_injective le_rfl e₁
      obtain rfl := BitVec.eq_of_toNat_eq (Nat.add_left_cancel e₂)
      rfl
  simp_all [Fq.val_injective.eq_iff]

theorem strength_eq_some {s} (h : strength D = some s) : (⟨K, D⟩, s) ∈ table24 := by
  obtain ⟨⟨A, _⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : A = ⟨K, D⟩ := parameters_injective (by simpa using List.find?_some e)
  exact List.mem_of_find?_eq_some e

theorem sound_of_approved (h : (strength D).isSome) : Sound ⟨K, D⟩ :=
  have ⟨_, e⟩ := Option.isSome_iff_exists.1 h
  table24_sound _ (strength_eq_some D e)

theorem selectable_iff (s) : selectable D s ↔ ∃ m, strength D = some m ∧ 112 ≤ s ∧ s ≤ m := by
  simp [selectable, supports, Option.any_eq_true]

/-! ## Key-pair generation -/

/-- The public key belongs to the private key. -/
def KeyPair.Matches {D : Domain K} (k : KeyPair D) : Prop := some k.Q = D.mul k.d D.G

theorem consistent_iff (k : KeyPair D) : consistent D k.d (Point.val (some k.Q)) ↔ k.Matches := by
  simp [consistent, KeyPair.Matches, Point.val_injective.eq_iff, eq_comm]

/-- On an approved curve every private key has a key pair, so that `dG = Ø` does not occur. -/
theorem exists_matches (h : (strength D).isSome) (d : Interval D.n) : ∃ Q, KeyPair.Matches ⟨d, Q⟩ :=
  have ⟨_, _, _⟩ := sound_of_approved D h
  (Option.ne_none_iff_exists.1 (generateKeyPair_ne_none D d))

theorem extraRandomBits_eq_some_iff {s bits} {k : KeyPair D} : extraRandomBits D s bits = some k ↔
    strength D = some s ∧ k.Matches ∧ ∃ b, bits = some b ∧ k.d = natOfBitsMsb b % (D.n - 1) + 1 := by
  obtain ⟨⟨d, hd⟩, Q⟩ := k
  unfold extraRandomBits
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · rcases bits with _ | b
    · simp
    simp only [KeyPair.Matches, bitStringToInteger_eq, val_mod, ← Int.natCast_mod, Int.toNat_natCast]
    simp [Option.bind_eq_some_iff]; grind

private theorem loop_iff {h bits} (i : ℕ) (r : Option (KeyPair D)) : testingCandidates.loop D h bits i = some r ↔
    ∃ j ≥ i, (∀ l, i ≤ l → l < j → ∃ b, bits l = some b ∧ D.n - 2 < natOfBitsMsb b) ∧
      (bits j = none ∧ r = none ∨ ∃ b : Vector Bool _, ∃ le : natOfBitsMsb b ≤ D.n - 2, bits j = some b ∧
        r = (D.mul (natOfBitsMsb b + 1) D.G).map fun Q => ⟨⟨natOfBitsMsb b + 1, by omega⟩, Q⟩) := by
  constructor
  · revert i r
    refine testingCandidates.loop.partial_correctness D h bits _ ?_
    intro f ih i r e
    split at e
    · exact ⟨i, le_rfl, by omega, .inl ⟨‹_›, by simpa using e.symm⟩⟩
    simp only [bitStringToInteger_eq] at e
    split at e
    · obtain ⟨j, le, h₁, h₂⟩ := ih _ _ e
      exact ⟨j, by omega, fun l a b => if c : l = i then c ▸ ⟨_, ‹_›, ‹_›⟩ else h₁ l (by omega) b, h₂⟩
    · exact ⟨i, le_rfl, by omega, .inr ⟨_, Nat.le_of_not_lt ‹_›, ‹_›, (Option.some.inj e).symm⟩⟩
  · rintro ⟨j, le, h₁, h₂⟩
    induction le using Nat.decreasingInduction with
    | self =>
      rw [testingCandidates.loop]
      obtain ⟨e, rfl⟩ | ⟨b, le, e, rfl⟩ := h₂
      · simp [e]
      · simp [e, bitStringToInteger_eq, le.not_gt]
    | of_succ l lt ih =>
      obtain ⟨b, e, h⟩ := h₁ l le_rfl lt
      rw [testingCandidates.loop]
      simp [e, bitStringToInteger_eq, h, ih fun m a => h₁ m (by omega)]

/-- 5.6.1.2.2: the private key comes from the first string that step 6 accepts. -/
theorem testingCandidates_eq_some_iff {s bits} {k : KeyPair D} : testingCandidates D s bits = some (some k) ↔
    strength D = some s ∧ k.Matches ∧ ∃ j b, (∀ l < j, ∃ b, bits l = some b ∧ D.n - 2 < natOfBitsMsb b) ∧
      bits j = some b ∧ natOfBitsMsb b ≤ D.n - 2 ∧ k.d = natOfBitsMsb b + 1 := by
  obtain ⟨⟨d, hd⟩, Q⟩ := k
  unfold testingCandidates
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · simp [loop_iff, KeyPair.Matches, eq_comm (a := some _), Option.map_eq_some_iff]; grind

/-- 5.6.1.2.2: the errors are those of steps 1, 2 and 4. -/
theorem testingCandidates_eq_error_iff {s bits} : testingCandidates D s bits = some none ↔
    strength D ≠ some s ∨ ∃ j, (∀ l < j, ∃ b, bits l = some b ∧ D.n - 2 < natOfBitsMsb b) ∧ bits j = none := by
  unfold testingCandidates
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · have (d : Interval D.n) : D.mul d D.G ≠ none := fun e => by
      obtain ⟨Q, m⟩ := exists_matches D (Option.isSome_iff_ne_none.2 h₁) d
      cases Eq.trans m e
    have two := two_le_n h₁
    simp only [loop_iff, h₂, false_or, Nat.zero_le, true_and, ge_iff_le, and_true, forall_const, eq_comm (a := none),
      Option.map_eq_none_iff]
    refine exists_congr fun j => and_congr_right fun _ => or_iff_left ?_
    rintro ⟨b, le, -, e⟩
    exact this ⟨_, by omega⟩ e

/-! ## Validation and primitives -/

/-- 5.6.2.3.4. -/
theorem partialValidation_eq_some_iff {Q P} :
    partialValidation D Q = some P ↔ Q = Point.val (some P) ∧ D.OnCurve (some P) := by
  obtain ⟨x, y⟩ := P
  simp [partialValidation, Option.bind_eq_some_iff, Fq.ofNat?_eq_some, Point.val, guard]

/-- 5.6.2.3.3. -/
theorem fullValidation_eq_some_iff {Q P} :
    fullValidation D Q = some P ↔ partialValidation D Q = some P ∧ D.mul D.n P = none := by
  obtain ⟨x, y⟩ := P
  simp [fullValidation, partialValidation_eq_some_iff, Option.bind_eq_some_iff, Fq.ofNat?_eq_some, Point.val, guard]; grind

theorem partialValidation_isSome (Q) : (partialValidation D Q).isSome = Sp800186.partialValidation D.toCurve Q := by
  rw [Bool.eq_iff_iff, Sp800186.partialValidation_iff]
  simp [Option.isSome_iff_exists, partialValidation_eq_some_iff, and_comm]

theorem avf_eq (Q) : avf D Q = bar D Q := by simp [avf, bar, fieldElementToInteger_eq]

/-- 5.7.1.2. -/
theorem CDH_eq (d Q) : CDH D d Q = (cofactorDH D d Q).map elementToOctets := by
  simp only [CDH, cofactorDH, fieldElementToByteString_eq]; cases D.mul (D.h * d) Q <;> rfl

/-- 5.7.2.3. -/
theorem MQV_eq (ds Qs de Qe Qe' Q) :
    MQV D ds Qs de Qe Qe' = (Sec1.MQV D ⟨ds, Q⟩ ⟨de, Qe⟩ Qs Qe').map elementToOctets := by
  simp only [MQV, Sec1.MQV, fieldElementToByteString_eq, avf_eq, Option.bind_eq_bind, Option.bind_some]
  cases D.mul .. <;> rfl

variable {D} [K.Valid] [v : D.Valid]

theorem fullValidation_isSome (Q) : (fullValidation D Q).isSome = Sp800186.fullValidation D Q := by
  have := Fact.mk v.prime
  rw [Bool.eq_iff_iff, Sp800186.fullValidation_iff]
  simp only [Option.isSome_iff_exists, fullValidation_eq_some_iff, partialValidation_eq_some_iff]
  constructor
  · rintro ⟨P, ⟨rfl, h⟩, e⟩
    exact ⟨⟨_, h⟩, addOrderOf_eq_prime (val_eq_none.1 ((val_nsmul ..).trans e)) (mt val_eq_none.2 nofun), rfl⟩
  · rintro ⟨⟨_ | P, h⟩, o, rfl⟩
    · rw [val_eq_none.1 (rfl : (⟨none, h⟩ : D.Point).1 = none), addOrderOf_zero] at o; have := v.two_lt; omega
    · exact ⟨P, ⟨rfl, h⟩, (val_nsmul _ (⟨_, h⟩ : D.Point)).symm.trans (val_eq_none.2 (o ▸ addOrderOf_nsmul_eq_zero _))⟩

theorem Method.validate_matches (m : Method D) {k : KeyPair D} (h : k.Matches) :
    m.validate (Point.val (some k.Q)) = some k.Q := by
  have e : some k.Q = (k.d.val • D.base).1 := h.trans (generateKeyPair_Q D k.d)
  have p := (partialValidation_eq_some_iff D).2 ⟨rfl, e ▸ (k.d.val • D.base).2⟩
  cases m
  exacts [p, (fullValidation_eq_some_iff D).2 ⟨p, by rw [e, ← val_nsmul, smul_comm, nsmul_base, smul_zero, val_zero]⟩]

/-- Both parties compute the same value. -/
theorem CDH_comm {A B : KeyPair D} (hA : A.Matches) (hB : B.Matches) : CDH D A.d B.Q = CDH D B.d A.Q := by
  rw [CDH_eq, CDH_eq, hA, hB]; exact congrArg _ (cofactorDH_comm ..)

/-- 5.6.2.3.4: the primitive refuses exactly the points of the curve that the cofactor kills. -/
theorem CDH_eq_none_iff (d) {Q} (h : D.OnCurve (some Q)) : CDH D d Q = none ↔ D.mul D.h Q = none := by
  rw [CDH_eq]
  exact Option.map_eq_none_iff.trans (by rw [cofactorDH_eq_none_iff D d ⟨_, h⟩, ← val_eq_none, val_nsmul])

/-- No error occurs on a valid key. -/
theorem CDH_ne_none (hn : ¬D.n ∣ D.h) (d) {B : KeyPair D} (hB : B.Matches) : CDH D d B.Q ≠ none := by
  rw [CDH_eq]
  refine mt Option.map_eq_none_iff.1 ?_
  rw [hB, show D.mul B.d D.G = _ from generateKeyPair_Q D B.d, cofactorDH_eq_none_iff, smul_smul,
    D.nsmul_base_eq_zero_iff, v.prime.dvd_mul]
  have := B.d.2
  exact not_or.2 ⟨hn, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩

theorem MQV_comm {A B A' B' : KeyPair D} (hA : A.Matches) (hB : B.Matches) (hA' : A'.Matches) (hB' : B'.Matches) :
    MQV D A.d B.Q A'.d A'.Q B'.Q = MQV D B.d A.Q B'.d B'.Q A'.Q := by
  rw [MQV_eq (Q := A.Q), MQV_eq (Q := B.Q), hA, hB, hA', hB']; exact congrArg _ (Sec1.MQV_comm ..)

/-- 5.7.2.3: on valid keys the error occurs exactly if the implicit signature of one of the parties is 0. -/
theorem MQV_eq_none_iff (hn : ¬D.n ∣ D.h) (ds de Qe) {B B' : KeyPair D} (hB : B.Matches) (hB' : B'.Matches) :
    MQV D ds B.Q de Qe B'.Q = none ↔ D.n ∣ de.val + avf D Qe * ds.val ∨ D.n ∣ B'.d.val + avf D B'.Q * B.d.val := by
  have e {B : KeyPair D} (h : B.Matches) : some B.Q = (B.d.val • D.base).1 := h.trans (generateKeyPair_Q D B.d)
  have (P : Point K) : (P.bind fun x => some (fieldElementToByteString x.1)) = none ↔ P = none := by cases P <;> simp
  simp only [MQV, Option.bind_eq_bind, Option.pure_def, this]
  rw [e hB, e hB', ← val_nsmul, ← val_add, ← val_nsmul, val_eq_none, smul_smul, ← add_nsmul, smul_smul,
    D.nsmul_base_eq_zero_iff, v.prime.dvd_mul, v.prime.dvd_mul, or_iff_right hn, val_mod, ← Nat.cast_mul, ← Nat.cast_add,
    ← Int.natCast_mod, Int.toNat_natCast, Nat.dvd_mod_iff dvd_rfl]

end ECC
end Standards.Sp80056a
