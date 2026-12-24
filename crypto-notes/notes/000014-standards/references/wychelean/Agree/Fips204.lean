import Agree.Fips204.Arithmetic
import Agree.Fips204.Sampling
import Wychelean.Signatures.MLDSA.Scheme

/-! FIPS 204, 5 and 6, on messages that are any bit strings and on all inputs on which the loops of ours end. -/
namespace Agree.Fips204
open Standards Standards.Fips204 Wychelean.Signatures

variable (p : MLDSA.ParameterSet) {n c : Nat}

theorem append {m} (v : Vector UInt8 n) (w : Vector UInt8 m) :
    (bytes (v.append w)).toList = (bytes v).toList ++ (bytes w).toList :=
  (congrArg _ (bytes_append v w)).trans Vector.toList_append

theorem message {m} (x : Vector UInt8 m) (M : Vector Bool n) :
    ((Wychelean.bytesToBits x).append M).toList = bitsOfBytesLsb (bytes x) ++ M.toList :=
  Vector.toList_append.trans (congrArg (· ++ _) (Agree.bytesToBits x))

/-! ## Algorithms 6 to 8 -/

/-- Algorithm 6, for every seed on which the loops end, a condition of all that follows. -/
theorem keyGenInternal {ξ r} (h : ML_DSA.KeyGen_internal (P := params p) (bytes ξ) = some r) :
    (MLDSA.Internal.KeyGen p ξ).map bytes bytes = r := by
  have e (x : Vector UInt8 128) : (split 32 96 (bytes x)).1 = bytes (Wychelean.slice x 0 32) ∧
      (split 64 32 (split 32 96 (bytes x)).2).1 = bytes (Wychelean.slice x 32 64) ∧
      (split 64 32 (split 32 96 (bytes x)).2).2 = bytes (Wychelean.slice x 96 32) := by
    and_intros <;> ext1 <;> simp [Wychelean.slice, ← Nat.add_assoc]
  simp only [ML_DSA.KeyGen_internal, ← integerToBytes, ← append, ← H_eq, e, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨_, hA, s, hs, h⟩ := h
  obtain rfl := expandA p hA
  obtain ⟨e₁, e₂⟩ : polys _ = _ ∧ polys _ = _ := Prod.ext_iff.1 (expandS p hs)
  dsimp only [Prod.map] at e₁ e₂
  simp only [← e₁, ← e₂, ← cast_vec, ← ntt_vec, ← matrixVectorNTT, ← nttInv_vec, ← add_vec, ← power2Round_vec,
    Prod.map_fst, Prod.map_snd, ← pkEncode_eq] at h
  erw [← H_eq, ← skEncode_eq] at h
  exact Option.some.inj h

/-- Their response, hint and commitment hash stand for `x`. -/
def Stands (x : Option (Accepted (P := params p)))
    (s : Option (Vector MLDSA.Rq (MLDSA.ℓ p) × Vector MLDSA.R₂ (MLDSA.k p)) × Vector UInt8 (MLDSA.«λ» p / 4)) :=
  let _ := params p
  s.1.map (fun y => (bytes s.2, y.1.map rq, polys y.2)) = x.map fun a => (a.ctilde, a.z, a.h)

/-- Algorithm 7, steps 10 to 32, for a body `F` that makes the passes of ours. -/
theorem signLoop {ŝ₁ ŝ₂ th₀ Â μ ρ'' κ x a}
    (h : ML_DSA.Sign_internal.while (P := params p) ŝ₁ ŝ₂ th₀ Â μ ρ'' κ x = some a)
    (F : Unit → _ → Id (ForInStep _)) (stop : ∀ κ y c, F () (κ, some y, c) = pure (.done (κ, some y, c)))
    (pass : ∀ κ c x, ML_DSA.Sign_internal.attempt (P := params p) ŝ₁ ŝ₂ th₀ Â μ ρ'' κ = some x →
      ∃ s, F () (κ, none, c) = pure (.yield (κ + MLDSA.ℓ p, s)) ∧ Stands p x s) (s) (hs : Stands p x s) :
    Stands p (some a) (forIn Lean.Loop.mk (κ, s) F).run.2 := by
  refine ML_DSA.Sign_internal.while.partial_correctness (P := params p) ŝ₁ ŝ₂ th₀ Â μ ρ''
    (fun κ x a => ∀ s, Stands p x s → Stands p (some a) (forIn Lean.Loop.mk (κ, s) F).run.2) ?_ _ _ _ h s hs
  rintro next ih κ (_ | x) a h ⟨_ | y, c⟩ hs
  any_goals cases hs
  · obtain ⟨x, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, e, hs⟩ := pass κ c x e
    rw [while_yield e]; exact ih _ _ _ h s hs
  · rw [while_done (stop ..)]; exact Option.some.inj h ▸ hs

/-- Algorithm 7, for every string of the length of a private key and every message. -/
theorem signInternal {sk rnd σ} {M' : Vector Bool n}
    (h : ML_DSA.Sign_internal (P := params p) (bytes sk) M' (bytes rnd) = some σ) :
    bytes (MLDSA.Internal.Sign p sk M' rnd) = σ := by
  simp only [ML_DSA.Sign_internal, ML_DSA.Sign_μ, BytesToBits_eq, skDecode_eq, ← message, ← H_bits, ← append, ← H_eq,
    ← cast_vec, ← ntt_vec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, hA, a, ha, h⟩ := h
  obtain rfl := expandA p hA
  simp only [MLDSA.Internal.Sign]
  generalize e : forIn (m := Id) Lean.Loop.mk _ _ = r
  suffices Stands p (some a) r.run.2 by
    obtain ⟨_, _ | y, c⟩ := r
    · cases this
    · have : (bytes c, y.1.map rq, polys y.2) = _ := Option.some.inj this
      simp only [Prod.mk.injEq] at this
      simp only [← this, ← modPM_vec, ← sigEncode_eq] at h
      exact Option.some.inj h
  subst e
  refine signLoop p ha _ (fun _ _ _ => rfl) (fun κ c x h => ?_) _ rfl
  simp only [ML_DSA.Sign_internal.attempt, ← expandMask, ← cast_vec, ← ntt_vec, ← matrixVectorNTT, ← nttInv_vec,
    ← highBits_vec, ← w1Encode_eq] at h
  erw [← append, ← H_eq] at h
  obtain ⟨_, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := sampleInBall p hc
  simp only [← cast_eq, ← ntt, ← scalarVectorNTT, ← nttInv_vec, ← add_vec, ← sub_vec, ← neg_vec, ← lowBits_vec,
    ← makeHint_vec, ← normR, ← normRq, ← numberOfOnes] at h
  split at h
  next c₁ => exact ⟨_, (if_yes rfl ..).trans (if_yes c₁ ..), Option.some.inj h ▸ rfl⟩
  next c₁ =>
    split at h
    next c₂ => exact ⟨_, (if_yes rfl ..).trans ((if_no c₁ ..).trans (if_yes c₂ ..)), Option.some.inj h ▸ rfl⟩
    next c₂ => exact ⟨_, (if_yes rfl ..).trans ((if_no c₁ ..).trans (if_no c₂ ..)), Option.some.inj h ▸ rfl⟩

/-- Algorithm 8, for all strings of the right lengths and every message. -/
theorem verifyInternal {pk σ b} {M' : Vector Bool n}
    (h : ML_DSA.Verify_internal (P := params p) (bytes pk) M' (bytes σ) = some b) :
    MLDSA.Internal.Verify p pk M' σ = b := by
  simp only [ML_DSA.Verify_internal, ML_DSA.Verify_μ, pkDecode_eq, sigDecode_eq, BytesToBits_eq, ← H_eq, ← message,
    ← H_bits] at h
  simp only [MLDSA.Internal.Verify]
  rcases e : (MLDSA.sigDecode p σ).2.2 with _ | x <;> simp only [e] at h
  · exact Option.some.inj h
  · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, hA, _, hc, h⟩ := h
    obtain rfl := expandA p hA
    obtain rfl := sampleInBall p hc
    simp only [← mul_vec, ← cast_vec, ← cast_eq, ← ntt, ← ntt_vec, ← matrixVectorNTT, ← scalarVectorNTT, ← sub_ntt,
      ← nttInv_vec, ← useHint_vec, ← w1Encode_eq, ← normR] at h
    erw [← append, ← H_eq] at h
    simp only [bytes_inj] at h
    exact Option.some.inj h

/-! ## Algorithms 1 to 3 -/

/-- Algorithm 1, for every seed that the generator gives. -/
theorem keyGen {ξ r} (h : ML_DSA.KeyGen (P := params p) (some (bytes ξ)) = some r) :
    some ((MLDSA.KeyGen p ξ).map bytes bytes) = r := by
  obtain ⟨_, e, h⟩ := Option.bind_eq_some_iff.1 h
  exact keyGenInternal p e ▸ Option.some.inj h

theorem formatted_eq (M : Vector Bool n) (ctx : Vector UInt8 c) : formatted 0 (bytes ctx) M = ((Wychelean.bytesToBits
    (((MLDSA.IntegerToBytes 0 1).append (MLDSA.IntegerToBytes c 1)).append ctx)).append M).toList := by
  simp only [formatted, message, append, integerToBytes, BytesToBits_eq, Vector.length_toList]

/-- Algorithm 2, for every message, context string and output of the generator. -/
theorem sign {sk rnd r} {M : Vector Bool n} {ctx : Vector UInt8 c}
    (h : ML_DSA.Sign (P := params p) (bytes sk) M (bytes ctx) (some (bytes rnd)) = some r) :
    (MLDSA.Sign p sk M ctx rnd).map bytes = r := by
  rw [Sign_eq (P := params p), formatted_eq, Vector.length_toList] at h
  unfold MLDSA.Sign
  split <;> simp only [*, ↓reduceIte] at h
  · exact Option.some.inj h
  · obtain ⟨_, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact congrArg some (signInternal p e)

/-- Algorithm 3, for every message and context string. For a long context string theirs gives `⊥`, as printed, and
ours false, as in NIST's potential update. -/
theorem verify {pk σ b} {M : Vector Bool n} {ctx : Vector UInt8 c}
    (h : ML_DSA.Verify (P := params p) (bytes pk) M (bytes σ) (bytes ctx) = some b) :
    if c > 255 then MLDSA.Verify p pk M σ ctx = none ∧ b = false else MLDSA.Verify p pk M σ ctx = some b := by
  rw [Verify_eq (P := params p), formatted_eq, Vector.length_toList] at h
  unfold MLDSA.Verify
  split <;> simp only [*, ↓reduceIte] at h
  · exact ⟨rfl, (Option.some.inj h).symm⟩
  · exact congrArg some (verifyInternal p h)

end Agree.Fips204
