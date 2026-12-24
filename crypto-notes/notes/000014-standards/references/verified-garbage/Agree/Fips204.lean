import Agree.Fips204.Sampling
import Standards.Basic.Lsb
import Theorems.Fips204.Numbers

/-! FIPS 204, 5 and 6, and `Spec/MlDsa.lean`. Their messages are whole bytes. Their algorithms take the bounds of
Appendix C as an argument, and `Limit` says how they meet ours. -/
namespace Agree.Fips204
open Standards Standards.Fips204 VG.Spec

/-- Their least bounds are those of Table 3 as printed. NIST's potential update has 821 for signing. -/
theorem minBounds : let b := MlDsa.minBounds
    Fips204.Limit (((5.1 - 1) / 5.1) ^ ·) b.sign ∧ Fips204.Limit (fun n => fewer (9 / 16) (2 * n)) b.rejBounded ∧
      Fips204.Limit (fewer (q / 2 ^ 23)) (b.rejNTT / 3) ∧ 3 ∣ b.rejNTT ∧ Fips204.Limit (more · 60) b.ball :=
  ⟨table3_sign.1, table3_reject.1, table3_reject.2.2, by decide, table3_bytes.1⟩

theorem messageRep (tr : 𝔹 64) (M' : Bytes) :
    MlDsa.messageRep tr.toList M' = (H.bits (BytesToBits tr ++ bitsOfBytesLsb M') 64).toList := by
  rw [MlDsa.messageRep, H_eq, H, bitsOfBytesLsb_append, ← BytesToBits_eq]; rfl

/-- The formatted message of Algorithms 2 and 3, for every context string and message of whole bytes. -/
theorem formatMessage (ctx M : Bytes) : (MlDsa.formatMessage ctx M).map bitsOfBytesLsb = if ctx.length > 255 then none
    else some (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes ctx.length 1 ++ ctx) ++ bitsOfBytesLsb M) := by
  rw [MlDsa.formatMessage]
  split
  · rfl
  · simp only [Option.map_some, bitsOfBytesLsb_append _ M, BytesToBits_eq, integerToBytes]

/-! ## Functions applied to each entry of a vector -/

section
variable {m : Nat}

theorem map_toRq (s : Vector R m) : s.toList.map MlDsa.toRq = (Fips204.cast s).toList := by
  rw [funext toRq, Fips204.cast, Vector.toList_map]

theorem map_ntt (s : Vector R m) :
    (s.toList.map fun s => MlDsa.ntt (MlDsa.toRq s)) = ((Fips204.cast s).map NTT).toList := by
  rw [Vector.toList_map, ← map_toRq, List.map_map, ← funext ntt]; rfl

theorem map_nttInv (v : Vector Tq m) : v.toList.map MlDsa.nttInv = (v.map NTTinv).toList := by
  rw [funext nttInv, Vector.toList_map]

theorem map_multiplyNTT (c : Tq) (v : Vector Tq m) : (v.toList.map fun s => MlDsa.nttInv (MlDsa.multiplyNTT c s)) =
    ((ScalarVectorNTT c v).map NTTinv).toList := by
  rw [← map_nttInv, ← scalarVectorNTT, MlDsa.scalarVectorNTT, List.map_map]; rfl

theorem map_neg (v : Vector Rq m) : v.toList.map MlDsa.neg = (-v).toList :=
  List.ext_getElem (by simp) (by simp [neg])

theorem ones_eq (h : Vector R₂ m) : (h.toList.map fun f => (f.toList.filter id).length).sum = ones h := by
  have (f : R₂) : (f.toList.filter id).length = f.count 1 := by
    rw [← List.countP_eq_length_filter, ← Vector.count_toList, List.count]; simp; rfl
  rw [ones, funext this, ← Vector.toList_map, Vector.sum_toList]
end

variable [P : ParameterSet]

section
variable (z r : Vector Rq k) (h : Vector R₂ k)

theorem power2Round_vec : (r.toList.map fun w => w.map fun c => (MlDsa.power2Round c).1.toNat) =
    nats (Power2Round.vec r).1 ∧ (r.toList.map fun w => w.map fun c => (MlDsa.power2Round c).2) =
    (Power2Round.vec r).2.toList := by
  constructor <;> exact List.ext_getElem (by simp [nats]) fun _ _ _ => by ext; simp [nats, Power2Round.vec, power2Round]

theorem highBits_vec : (r.toList.map fun w => w.map fun c => (MlDsa.highBits γ₂ c).toNat) = nats (HighBits.vec r) :=
  List.ext_getElem (by simp [nats]) fun _ _ _ => by ext; simp [nats, HighBits.vec, highBits]

theorem lowBits_vec : (r.toList.map fun w => w.map (MlDsa.lowBits γ₂)) = (LowBits.vec r).toList :=
  List.ext_getElem (by simp) fun _ _ _ => by ext; simp [LowBits.vec, lowBits]

theorem makeHint_vec : List.zipWith (fun u v => Vector.zipWith (MlDsa.makeHint γ₂) u v) z.toList r.toList =
    (MakeHint.vec z r).toList :=
  List.ext_getElem (by simp) fun _ _ _ => by ext; simp [MakeHint.vec, makeHint]

theorem useHint_vec : List.zipWith (fun f w => Vector.zipWith (fun b c => (MlDsa.useHint γ₂ b c).toNat) f w)
    h.toList r.toList = nats (UseHint.vec h r) :=
  List.ext_getElem (by simp [nats]) fun _ _ _ => by ext; simp [nats, UseHint.vec, useHint]
end

/-! ## Algorithms 6 to 8 -/

/-- Algorithm 6, for every seed. -/
theorem keyGenInternal (ξ : 𝔹 32) : Limit (MlDsa.keyGenInternal params · ξ.toList)
    ((ML_DSA.KeyGen_internal ξ).map fun r => (r.1.toList, r.2.toList)) := by
  simp only [MlDsa.keyGenInternal, ML_DSA.KeyGen_internal, show params.k = k from rfl, show params.ℓ = ℓ from rfl,
    integerToBytes, ← Vector.toList_append, H_eq]
  generalize H _ 128 = x
  have e : x.toList.take 32 = (split 32 96 x).1.toList ∧
      (x.toList.drop 32).take 64 = (split 64 32 (split 32 96 x).2).1.toList ∧
      (x.toList.drop 96).take 32 = (split 64 32 (split 32 96 x).2).2.toList := by
    simp [split_fst, split_snd, List.take_take, List.drop_take]
  simp only [e, Option.bind_eq_bind, Option.map_bind, Function.comp_def]
  refine (expandA _).bind_map fun Â => (expandS _).bind_map fun s => .of_eq fun _ => ?_
  simp only [map_ntt, matrixVectorNTT, map_nttInv, map_toRq, addVec, AddVectorNTT_eq, power2Round_vec,
    Option.pure_def, Option.map_some, ← pkEncode_eq, ← skEncode_eq]

section
variable (ŝ₁ : Vector Tq ℓ) (ŝ₂ th₀ : Vector Tq k) (Â : Vector (Vector Tq ℓ) k) (μ ρ'' : 𝔹 64)
open ML_DSA.Sign_internal

/-- A commitment hash, response and hint, as theirs. -/
def lists (a : Accepted) : Bytes × List Rq × List R₂ := (a.ctilde.toList, a.z.toList, a.h.toList)

/-- Algorithm 7, steps 11 to 30, on all inputs of ours. Theirs also gives the commitment hash of a rejected pass. -/
theorem signIteration (κ : Nat) : Limit (fun b => (MlDsa.signIteration params b (rows Â) ŝ₁.toList ŝ₂.toList th₀.toList
    μ.toList ρ''.toList κ).map fun r => r.2.map (r.1, ·)) ((attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' κ).map (·.map lists)) := by
  simp only [MlDsa.signIteration, MlDsa.signCommit, attempt, expandMask, map_ntt, matrixVectorNTT, map_nttInv,
    show params.γ₂ = γ₂ from rfl, highBits_vec, Option.bind_eq_bind, Option.map_bind, Function.comp_def, H_eq,
    ← w1Encode_eq]
  refine ((sampleInBall _).part MlDsa.Bounds.ball).bind fun c _ => .of_eq fun _ => ?_
  simp only [map_multiplyNTT, map_toRq, addVec, AddVectorNTT_eq, subVec, lowBits_vec, normRq, normR, map_neg,
    makeHint_vec, ones_eq, ntt, toRq, show params.γ₁ = γ₁ from rfl, show params.β = β from rfl,
    show params.ω = ω from rfl]
  split
  · rfl
  · split <;> rfl

omit P in
theorem signLoop_eq_some (p b Â ŝ₁ ŝ₂ th₀ μ ρ'') (n κ : Nat) (r) :
    let f (κ) := (MlDsa.signIteration p b Â ŝ₁ ŝ₂ th₀ μ ρ'' κ).map fun r => r.2.map (r.1, ·)
    MlDsa.signLoop p b Â ŝ₁ ŝ₂ th₀ μ ρ'' n κ = some r ↔
      ∃ i < n, f (κ + i * p.ℓ) = some (some r) ∧ ∀ j < i, f (κ + j * p.ℓ) = some none := by
  induction n generalizing κ with
  | zero => simp [MlDsa.signLoop]
  | succ n ih =>
    simp only [MlDsa.signLoop, Nat.exists_lt_succ_left, Nat.forall_lt_succ_left, Nat.zero_mul, Nat.add_zero,
      Nat.succ_mul, ← Nat.add_assoc, Nat.add_right_comm κ _ p.ℓ]
    rcases MlDsa.signIteration p b Â ŝ₁ ŝ₂ th₀ μ ρ'' κ with _ | ⟨c, _ | ⟨z, h⟩⟩ <;> simp [ih]

/-- Algorithm 7, steps 10 to 32, with the limit of Appendix C, for every limit on the number of passes. Theirs does
not tell an exceeded limit from a loop that does not end. -/
theorem signLoop_bounded (n κ : Nat) : Limit (fun b => MlDsa.signLoop params b (rows Â) ŝ₁.toList ŝ₂.toList th₀.toList
    μ.toList ρ''.toList n κ) ((bounded ŝ₁ ŝ₂ th₀ Â μ ρ'' n κ).join.map lists) := by
  induction n generalizing κ with
  | zero => exact .const none
  | succ n ih =>
    have := (signIteration ŝ₁ ŝ₂ th₀ Â μ ρ'' κ).bind_map (g := fun b r => r.elim (MlDsa.signLoop params b (rows Â)
      ŝ₁.toList ŝ₂.toList th₀.toList μ.toList ρ''.toList n (κ + ℓ)) some) (z := fun a => a.elim
      ((bounded ŝ₁ ŝ₂ th₀ Â μ ρ'' n (κ + ℓ)).join.map lists) (some <| lists ·)) fun | none => ih _ | some _ => .const _
    refine _root_.cast (congr (congrArg _ (funext fun b => ?_)) ?_) this
    · rw [MlDsa.signLoop]
      rcases MlDsa.signIteration params b _ _ _ _ _ _ κ with _ | ⟨_, _ | _⟩ <;> rfl
    · rw [bounded]
      rcases attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' κ with _ | _ | _ <;> rfl

/-- Algorithm 7, steps 10 to 32, on all inputs of ours. -/
theorem signLoop (κ : Nat) : Limit (fun b => MlDsa.signLoop params b (rows Â) ŝ₁.toList ŝ₂.toList th₀.toList
    μ.toList ρ''.toList b.sign κ) ((ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ none).map lists) := by
  have pass := signIteration ŝ₁ ŝ₂ th₀ Â μ ρ''
  simp only [Limit, signLoop_eq_some, Option.map_eq_some_iff (f := lists), Sign_while_eq_some]
  refine ⟨fun b y ⟨i, _, e, r⟩ => ?_, fun y ⟨a, ⟨i, e, r⟩, ha⟩ => ?_⟩
  · obtain ⟨_, e, ha⟩ := Option.map_eq_some_iff.1 ((pass _).1 b _ e)
    obtain ⟨a, rfl, hy⟩ := Option.map_eq_some_iff.1 ha
    refine ⟨a, ⟨i, e, fun j hj => ?_⟩, hy⟩
    obtain ⟨_, e, h⟩ := Option.map_eq_some_iff.1 ((pass _).1 b _ (r j hj))
    exact Option.map_eq_none_iff.1 h ▸ e
  · obtain ⟨t, ht⟩ := (pass _).2 (some y) (by rw [e, ← ha]; rfl)
    obtain ⟨u, hu⟩ := Bound.forall_lt i fun j hj => (pass _).2 none (by rw [r j hj]; rfl)
    exact ⟨t + u + i + 1, fun b h => ⟨i, by simp only [Bound.least] at h; omega, ht b (by omega), hu b (by omega)⟩⟩
end

/-- Algorithm 7 on `μ`, for every string of the length of a private key. -/
theorem signMu (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) :
    Limit (MlDsa.signMu params · sk.toList μ.toList rnd.toList) ((ML_DSA.Sign_μ sk μ rnd).map Vector.toList) := by
  simp only [MlDsa.signMu, ML_DSA.Sign_μ, skDecode_eq, map_ntt, ← Vector.toList_append, H_eq, Option.bind_eq_bind,
    Option.map_bind, Function.comp_def]
  refine (expandA _).bind_map fun Â => (signLoop ..).bind_map fun a => .of_eq fun _ => ?_
  simp only [lists, modPm, Option.pure_def, Option.map_some, ← sigEncode_eq, Vector.toList_map]

theorem skTr (sk : PrivateKey) : MlDsa.skTr sk.toList = (skDecode sk).2.2.1.toList := by
  have := congrArg (·.2.2.1) (skDecode_eq sk)
  simpa only [MlDsa.skDecode, MlDsa.skTr] using this

/-- Algorithm 7, for every string of the length of a private key and every message of whole bytes. -/
theorem signInternal (sk : PrivateKey) (M' : Bytes) (rnd : 𝔹 32) :
    Limit (MlDsa.signInternal params · sk.toList M' rnd.toList)
      ((ML_DSA.Sign_internal sk (bitsOfBytesLsb M') rnd).map Vector.toList) := by
  simp only [MlDsa.signInternal, skTr, messageRep]; exact signMu ..

/-- Algorithm 8 on `μ`, for all strings of the lengths of a public key and a signature. -/
theorem verifyMu (pk : PublicKey) (μ : 𝔹 64) (σ : Signature) :
    Limit (MlDsa.verifyMu params · pk.toList μ.toList σ.toList) (ML_DSA.Verify_μ pk μ σ) := by
  have scaled : ((nats (pkDecode pk).2).map fun t => MlDsa.ntt (t.map fun c => MlDsa.ofInt (c * 2 ^ MlDsa.d : Nat))) =
      ((Fips204.cast ((pkDecode pk).2.map (·.map (· * 2 ^ d)))).map NTT).toList := by
    refine List.ext_getElem (by simp [nats]) fun i _ hi => ?_
    simp only [nats, Fips204.cast, R.cast, List.getElem_map, Vector.getElem_toList, Vector.getElem_map, ntt, ofInt]
    congr 1; ext1 j hj
    have := (pkDecode_range pk ⟨i, by simpa using hi⟩ ⟨j, hj⟩).1
    simp at this; simp [Int.toNat_of_nonneg this]
  simp only [MlDsa.verifyMu, ML_DSA.Verify_μ, pkDecode_eq, sigDecode_eq, scaled]
  cases (sigDecode σ).2.2 with
  | none => exact .const _
  | some h =>
    simp only [Option.map_some, Option.bind_eq_bind]
    refine (expandA _).bind_map fun Â => ((sampleInBall _).part MlDsa.Bounds.ball).bind fun c _ => .of_eq fun _ => ?_
    simp only [map_ntt, matrixVectorNTT, scalarVectorNTT, subVec, map_nttInv, show params.γ₂ = γ₂ from rfl,
      useHint_vec, normR, H_eq, ← w1Encode_eq]
    rw [ntt, toRq, Bool.decide_and]
    congr 2; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact Vector.toList_inj

/-- Algorithm 8, for all strings of the right lengths and every message of whole bytes. -/
theorem verifyInternal (pk : PublicKey) (M' : Bytes) (σ : Signature) :
    Limit (MlDsa.verifyInternal params · pk.toList M' σ.toList) (ML_DSA.Verify_internal pk (bitsOfBytesLsb M') σ) := by
  simp only [MlDsa.verifyInternal, MlDsa.pkTr, H_eq, messageRep]; exact verifyMu ..

/-- 3.6.2. Theirs leaves the check of lengths to its caller, and passes over bytes after a key or a signature. -/
theorem verifyMu_append (pk : PublicKey) (μ : 𝔹 64) (σ : Signature) (x y : Bytes) (h : x ≠ [] ∨ y ≠ []) :
    Limit (MlDsa.verifyMu params · (pk.toList ++ x) μ.toList (σ.toList ++ y)) (ML_DSA.Verify_μ pk μ σ) ∧
      LengthChecked (ML_DSA.Verify_μ · μ ·) (pk.toList ++ x) (σ.toList ++ y) = some false := by
  have cut {n} (v : 𝔹 n) (x : Bytes) (a b) (h : a + b ≤ n) :
      ((v.toList ++ x).drop a).take b = (v.toList.drop a).take b := by
    rw [List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
  have piece {m} (r i) (h : i ∈ List.range m) : r * i + r ≤ r * m := Nat.mul_le_mul_left r (List.mem_range.1 h)
  have key : MlDsa.pkDecode params (pk.toList ++ x) = MlDsa.pkDecode params pk.toList :=
    Prod.ext (cut pk x 0 32 (by omega)) (List.map_congr_left fun i hi => congrArg (MlDsa.simpleBitUnpack · _)
      (cut pk x _ _ (by have := piece 320 i hi; show 32 + 320 * i + 320 ≤ 32 + 32 * params.k * 10; omega)))
  have sig : MlDsa.sigDecode params (σ.toList ++ y) = MlDsa.sigDecode params σ.toList := by
    simp only [MlDsa.sigDecode, MlDsa.pieces, params, MlDsa.Params.ctildeLen, bitlen_eq]
    rw [cut σ y _ _ (by grind), List.take_append_of_le_length (by simp; omega), List.map_congr_left fun i hi =>
      cut σ y _ _ (by have := piece (32 * (1 + bitlen (γ₁ - 1))) i hi; grind)]
  refine ⟨by simpa only [MlDsa.verifyMu, key, sig] using verifyMu pk μ σ, dif_no ?_ ..⟩
  simpa [← List.length_pos_iff, or_iff_not_imp_left] using h

/-! ## Algorithms 1 to 3

They define the formatting of the message, and leave its composition with the internal functions to the caller. -/

/-- Algorithm 1, for every seed that the generator gives. -/
theorem keyGen (ξ : 𝔹 32) : Limit (fun b => (MlDsa.keyGenInternal params b ξ.toList).map some)
    ((ML_DSA.KeyGen (some ξ)).map (·.map fun r => (r.1.toList, r.2.toList))) := by
  simp only [ML_DSA.KeyGen, bind_pure_comp, Option.map_eq_map, Option.map_map]
  exact (keyGenInternal ξ).map fun _ => rfl

/-- Algorithm 2, for every context string, message of whole bytes and output of the generator. -/
theorem sign (sk : PrivateKey) (M ctx : Bytes) (rnd : 𝔹 32) :
    Limit (fun b => (MlDsa.formatMessage ctx M).mapM (MlDsa.signInternal params b sk.toList · rnd.toList))
      ((ML_DSA.Sign sk (bitsOfBytesLsb M) ctx (some rnd)).map (·.map Vector.toList)) := by
  have := formatMessage ctx M
  unfold ML_DSA.Sign
  generalize MlDsa.formatMessage ctx M = x at this
  split at this <;> cases x
  next h => rw [if_yes h]; exact .const _
  any_goals contradiction
  next h _ =>
    simp only [if_no h, ← Option.some.inj this, Option.mapM_some, bind_pure_comp, Option.map_eq_map, Option.map_map]
    exact (signInternal ..).map fun _ => rfl

/-- Algorithm 3, for every context string and message of whole bytes. Their `⊥` for a long context string stands for
false, as in NIST's potential update. -/
theorem verify (pk : PublicKey) (M : Bytes) (σ : Signature) (ctx : Bytes) :
    Limit (fun b => (MlDsa.formatMessage ctx M).elim (some false) (MlDsa.verifyInternal params b pk.toList · σ.toList))
      (ML_DSA.Verify pk (bitsOfBytesLsb M) σ ctx) := by
  have := formatMessage ctx M
  unfold ML_DSA.Verify
  generalize MlDsa.formatMessage ctx M = x at this
  split at this <;> cases x
  next h => rw [if_yes h]; exact .const _
  any_goals contradiction
  next h _ => rw [if_no h, ← Option.some.inj this]; exact verifyInternal ..

end Agree.Fips204
