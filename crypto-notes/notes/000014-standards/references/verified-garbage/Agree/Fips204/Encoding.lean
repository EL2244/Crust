import Standards.Fips204.Lemmas
import VerifiedGarbage.Spec.MlDsa
import Agree.Fips202
import Agree.Loops

/-! FIPS 204, 2.3, 3.7, 7.1 and 7.2, and `Spec/MlDsa.lean`. Their byte strings and vectors of polynomials are lists,
so ours are compared through `toList`. Their encodings have no preconditions, and the theorems carry ours. -/
namespace Agree.Fips204
open Standards Standards.Fips204 VG.Spec

/-! ## Notation, and the hash functions on byte strings -/

theorem ofInt (x : Int) : MlDsa.ofInt x = x mod q := by
  ext; simp only [MlDsa.ofInt, Fin.val_ofNat, val_mod, MlDsa.q, q]; omega

theorem toRq (w : R) : MlDsa.toRq w = w.cast := congrArg (w.map ·) (funext ofInt)

theorem bitlen_eq : MlDsa.bitlen = bitlen := rfl

/-- For every positive modulus. -/
theorem modPm (m : Int) (α : Nat) [NeZero α] : MlDsa.modPm m α = m mod± α := by
  have := Int.emod_nonneg m (b := α) (by simpa using NeZero.ne α)
  simp only [MlDsa.modPm, modPM, val_mod]; grind

theorem normZq (w : Z q) : MlDsa.normZq w = ‖w‖∞ := congrArg Int.natAbs (modPm ..)

theorem norm_flatMap {S : Type} [InfinityNorm S] {m} (v : Vector (Vector S 256) m) :
    (v.toList.flatMap fun w => w.toList.map (‖·‖∞)).foldl max 0 = ‖v‖∞ := by
  have (l : List Nat) (a b : Nat) : l.foldl max a ≤ b ↔ a ≤ b ∧ ∀ x ∈ l, x ≤ b := by
    induction l generalizing a <;> simp_all [Nat.max_le, and_assoc]
  have (b : Nat) : (v.toList.flatMap fun w => w.toList.map (‖·‖∞)).foldl max 0 ≤ b ↔ ‖v‖∞ ≤ b := by
    simp only [this, norm_le_iff, List.mem_flatMap, List.mem_map, Vector.mem_toList_iff, Vector.mem_iff_getElem]
    exact ⟨fun h i j => h.2 _ ⟨_, ⟨i, i.isLt, rfl⟩, _, ⟨j, j.isLt, rfl⟩, rfl⟩,
      fun h => ⟨Nat.zero_le _, by rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩; exact h ⟨i, hi⟩ ⟨j, hj⟩⟩⟩
  exact Nat.le_antisymm ((this _).2 (Nat.le_refl _)) ((this _).1 (Nat.le_refl _))

theorem normRq {m} (v : Vector Rq m) : MlDsa.normRq v.toList = ‖v‖∞ := by
  rw [MlDsa.normRq, funext normZq]; exact norm_flatMap v

theorem normR {m} (v : Vector R m) : MlDsa.normR v.toList = ‖v‖∞ := norm_flatMap v

theorem H_eq (s : Bytes) (ℓ : Nat) : MlDsa.H s ℓ = (H s ℓ).toList := Fips202.shake256 s ℓ
theorem G_eq (s : Bytes) (ℓ : Nat) : MlDsa.G s ℓ = (G s ℓ).toList := Fips202.shake128 s ℓ

/-! ## Algorithms 9 to 14 and 16 to 19, on all inputs of ours -/

theorem integerToBits (x α : Nat) : MlDsa.integerToBits x α = (IntegerToBits x α).toList :=
  List.ext_getElem (by simp [MlDsa.integerToBits]) (by simp [MlDsa.integerToBits, Nat.testBit_eq_decide_div_mod_eq])

theorem bitsToInteger {α} (y : Vector Bool α) : MlDsa.bitsToInteger y.toList = BitsToInteger y := by
  simp only [BitsToInteger_eq, MlDsa.bitsToInteger, natOfBitsLsb, Nat.add_comm]

theorem integerToBytes (x α : Nat) : MlDsa.integerToBytes x α = (IntegerToBytes x α).toList :=
  List.ext_getElem (by simp [MlDsa.integerToBytes]) fun i _ h => BitVec.eq_of_toNat_eq (by
    simp [MlDsa.integerToBytes, toNat_IntegerToBytes])

theorem bitsToBytes {α} (y : Vector Bool α) : MlDsa.bitsToBytes y.toArray = (BitsToBytes y).toList := by
  have (f : Nat → Bool) : ((List.range 8).map fun j => (f j).toNat * 2 ^ j).sum =
      natOfBitsLsb ((List.range 8).map f) := by
    simp [List.range_succ, natOfBitsLsb]; omega
  refine List.ext_getElem (by rw [Vector.length_toList]; simp [MlDsa.bitsToBytes, ceilDiv]) fun i _ hi => ?_
  simp only [MlDsa.bitsToBytes, List.getElem_map, List.getElem_range, Vector.getElem_toList]
  rw [this fun j => y.toArray.getD (8 * i + j) false]
  ext j hj
  rw [getElem_BitsToBytes _ _ _ _ hj, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb,
    List.getElem?_map, List.getElem?_range hj]
  by_cases h : 8 * i + j < α <;> simp [h, hj]

theorem bytesToBits (z : Bytes) : MlDsa.bytesToBits z = (BytesToBits z).toArray := by
  have : ∀ c : Byte, ((List.range 8).map fun j => decide (c.toNat / 2 ^ j % 2 = 1)) = (bitsLsb c).toList := by
    decide +kernel
  simp only [MlDsa.bytesToBits, this]
  exact congrArg List.toArray (BytesToBits_eq z).symm

theorem coeffFromThreeBytes : MlDsa.coeffFromThreeBytes = CoeffFromThreeBytes := by
  funext b₀ b₁ b₂
  simp only [MlDsa.coeffFromThreeBytes, CoeffFromThreeBytes]
  split <;> rfl

theorem toList_flatMap {α β m r} (v : Vector α m) (f : α → Vector β r) :
    (v.flatMap f).toList = v.toList.flatMap fun a => (f a).toList := by
  rcases v with ⟨⟨v⟩, rfl⟩; simp [Vector.flatMap, Vector.toList]

theorem pack_eq (c : Nat) (w : Vector Nat 256) :
    MlDsa.bitsToBytes (w.toList.flatMap (MlDsa.integerToBits · c)).toArray = (pack c w).toList := by
  simp only [integerToBits, ← toList_flatMap]; exact bitsToBytes _

theorem unpack_eq (c : Nat) (v : 𝔹 (32 * c)) : (Vector.ofFn fun i : Fin 256 => MlDsa.bitsToInteger
    ((List.range c).map fun j => (MlDsa.bytesToBits v.toList).getD (i.val * c + j) false)) = unpack c v := by
  ext i hi
  simp only [unpack, Vector.getElem_ofFn, ← bitsToInteger, bytesToBits]
  refine congrArg _ (List.ext_getElem (by simp) fun j _ hj => ?_)
  have := bit_lt v ⟨i, hi⟩ ⟨j, by simpa using hj⟩
  simp at this; simp [this]

theorem simpleBitPack (w : R) (b h) : MlDsa.simpleBitPack (w.map Int.toNat) b = (SimpleBitPack w b h).toList := by
  rw [SimpleBitPack_eq]; exact pack_eq ..

theorem bitPack (w : R) (a b h) : MlDsa.bitPack w a b = (BitPack w a b h).toList := by
  rw [BitPack_eq, ← pack_eq, Vector.toList_map, List.flatMap_map]; rfl

theorem simpleBitUnpack (b v) : (MlDsa.simpleBitUnpack v.toList b).map (↑·) = SimpleBitUnpack b v := by
  rw [SimpleBitUnpack_eq, ← unpack_eq]; rfl

theorem bitUnpack (a b v) : MlDsa.bitUnpack v.toList a b = BitUnpack a b v := by
  rw [BitUnpack_eq, ← unpack_eq, Vector.map_ofFn]; rfl

/-- The property that they state of Algorithms 17 and 19. -/
theorem bitPackRoundTrip : MlDsa.BitPackRoundTrip := fun w a b h => by
  rw [bitPack w a b fun i => h _ (by simp), bitUnpack, BitUnpack_BitPack]

/-! ## Algorithms 15, 20 and 21 -/

variable [P : ParameterSet]

/-- For every half byte. -/
theorem coeffFromHalfByte (b : Fin 16) : MlDsa.coeffFromHalfByte η b = (CoeffFromHalfByte b).map (·.val) := by
  simp only [MlDsa.coeffFromHalfByte, CoeffFromHalfByte, Fin.lt_def, apply_dite (Option.map _)]; rfl

omit P in
theorem set!_eq {α n} (v : Vector α n) (i a) (h : i < n) : v.set! i a = v.set i a := by
  ext1; simp [Vector.getElem_set, Vector.set!, Array.getElem_setIfInBounds, *]

/-- For every hint with at most `ω` ones. -/
theorem hintBitPack (h : Vector R₂ k) (hh) : MlDsa.hintBitPack ω k h.toList = (HintBitPack h hh).toList := by
  simp only [MlDsa.hintBitPack, HintBitPack, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    Id.run_pure, range_eq, List.foldl_map]
  let φ (s : 𝔹 (ω + k) × Nat) := (s.1.toArray, s.2)
  refine congrArg (·.1.toList) (List.foldl_hom φ (init := (0, 0)) fun s i => ?_)
  rw [List.foldl_hom φ (init := s) (g₁ := fun s j => if h[i][j] ≠ 0 then (s.1.setIfInBounds s.2 (.ofFin j), s.2 + 1)
    else (s.1, s.2)) fun s j => ?_]
  · simp [φ, Array.set!, Array.setIfInBounds]
  · simp [φ]; split <;> simp_all

section
omit P
variable {σ τ β : Type} (φ : σ → τ)

/-- A loop that returns `⊥` early, whose state is `r`, mirrors one in `Option`, whose result is `x`. -/
inductive Mirrors : (r : Option (Option β) × τ) → (x : Option σ) → Prop
  | refused t : Mirrors (some none, t) none
  | passed s : Mirrors (none, φ s) (some s)

theorem Mirrors.forIn {ι κ} (e : ι → κ) (l : List ι) {f : κ → _ → Id (ForInStep (Option (Option β) × τ))}
    {g : ι → σ → Option (ForInStep σ)} (s : σ) (h : ∀ i s, match g i s with
      | none => ∃ t, f (e i) (none, φ s) = .done (some none, t)
      | some r => ∃ s', r = .yield s' ∧ f (e i) (none, φ s) = .yield (none, φ s')) :
    Mirrors φ (forIn (m := Id) (l.map e) (none, φ s) f) (forIn l s g) := by
  induction l generalizing s with
  | nil => exact .passed s
  | cons i l ih =>
    have := h i s
    rw [List.map_cons, List.forIn_cons, List.forIn_cons]
    cases e : g i s <;> simp only [e] at this
    · obtain ⟨t, this⟩ := this; rw [this]; exact .refused t
    · obtain ⟨t, rfl, this⟩ := this; rw [this]; exact ih _

theorem Mirrors.bind {γ} {r : Id _} {x} (h : Mirrors (β := β) φ r x) {K : _ → Id (Option β)} {L : σ → Option γ}
    {ψ : γ → β} (refused : ∀ t, K (some none, t) = none) (passed : ∀ s, K (none, φ s) = (L s).map ψ) :
    (r >>= K).run = (x >>= L).map ψ := by
  cases h
  · exact refused _
  · exact passed _
end

theorem hintWhile (y : 𝔹 (ω + k)) (i : Fin k) (hy First) (l : List Nat) (h Index)
    (hl : l.length = y[ω + i.val].toNat - Index) (f : Nat → _ → Id (ForInStep (Option (Option (List R₂)) × _)))
    (hf : ∀ x (h : Vector R₂ k) Index (_ : Index < y[ω + i.val].toNat), f x (none, h.toArray, Index) =
      if Index > First ∧ y[Index - 1].toNat ≥ y[Index].toNat then .done (some none, h.toArray, Index)
      else .yield (none, (h.set i (h[i].set y[Index].toNat 1)).toArray, Index + 1)) :
    Mirrors (fun s => (s.1.toArray, s.2)) (forIn (m := Id) l (none, h.toArray, Index) f)
      (HintBitUnpack.while y i hy First h Index) := by
  induction l generalizing h Index with
  | nil => rw [HintBitUnpack.while, dif_no (by simp at hl; omega)]; exact .passed (h, Index)
  | cons x l ih =>
    have lt : Index < y[ω + i.val].toNat := by simp at hl; omega
    rw [HintBitUnpack.while, dif_yes lt, List.forIn_cons, hf _ _ _ lt]
    split
    · exact .refused _
    · exact ih _ (Index + 1) (by simp at hl; omega) hf

/-- For every string of `ω + k` bytes, refusals included. -/
theorem hintBitUnpack (y : 𝔹 (ω + k)) : MlDsa.hintBitUnpack ω k y.toList = (HintBitUnpack y).map Vector.toList := by
  have := P.range
  have get (t : Nat) (h : t < ω + k) : y.toList.toArray.getD t 0 = y[t] := by simp [h]
  simp only [MlDsa.hintBitUnpack, HintBitUnpack, range_eq k]
  let φ (s : Vector R₂ k × Nat) := (s.1.toArray, s.2)
  refine (Mirrors.forIn φ _ _ (0, 0) fun i s => ?_).bind φ (fun _ => rfl) fun s => ?_
  · simp only [get _ (show ω + i < ω + k by omega), φ]
    by_cases c : y[ω + i.val].toNat < s.2 ∨ y[ω + i.val].toNat > ω
    · simp only [dif_yes c, if_yes c]; exact ⟨_, rfl⟩
    · simp only [dif_no c, if_no c]
      have := fun f => hintWhile y i (by omega) s.2 (List.range (y[ω + i.val].toNat - s.2)) s.1 s.2 (by simp) f
      generalize e : forIn (m := Id) (List.range _) _ _ = r
      replace this : Mirrors φ r _ := e ▸ this _ fun _ h t _ => by
        simp only [get (t - 1) (by omega), get t (by omega)]
        by_cases t > s.2 <;> simp [*, set!_eq _ _ _ y[t].isLt, Array.setIfInBounds, pure]
      generalize HintBitUnpack.while .. = x at this
      cases this
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl, rfl⟩
  · have : List.range' s.2 (ω - s.2) = (between s.2 (ω - 1)).map (·.val) :=
      List.ext_getElem (by simp [between]; omega) (by simp [between])
    simp only [φ, this]
    refine (Mirrors.forIn id _ _ () fun i _ => ?_).bind id (fun _ => rfl) fun _ => rfl
    simp only [get i (by omega)]
    by_cases c : y[i.val] ≠ 0
    · simp only [if_yes c]; exact ⟨_, rfl⟩
    · simp only [if_no c]; exact ⟨_, rfl, rfl⟩

/-! ## Algorithms 22 to 28 -/

/-- Our parameter set as theirs. -/
def params : MlDsa.Params := ⟨k, ℓ, η, τ, lam, γ₁, γ₂, ω⟩

omit P in
/-- Table 1. The theorems hold for all values in the ranges of `ParameterSet`. -/
theorem params_eq : params (P := ML_DSA_44) = MlDsa.mlDsa44 ∧ params (P := ML_DSA_65) = MlDsa.mlDsa65 ∧
    params (P := ML_DSA_87) = MlDsa.mlDsa87 := ⟨rfl, rfl, rfl⟩

/-- `β` and the lengths of keys and signatures. -/
theorem lengths : params.β = β ∧ PublicKey = 𝔹 params.pkLen ∧ PrivateKey = 𝔹 params.skLen ∧
    Signature = 𝔹 params.sigLen := ⟨rfl, rfl, rfl, rfl⟩

/-- Polynomials whose coefficients are not negative, as theirs. -/
def nats {m} (w : Vector R m) : List (Vector Nat 256) := w.toList.map (·.map Int.toNat)

section
omit P
variable {α β : Type} {m r n : Nat}

theorem flatMap_eq {s : Vector α m} {g : α → List β} {f : Fin m → Vector β r} (h : ∀ i, g s[i] = (f i).toList) :
    s.toList.flatMap g = (Vector.ofFn f).flatten.toList := by
  have : (Vector.ofFn f).flatten = (Vector.ofFn f).flatMap id := by simp
  rw [this, toList_flatMap, List.flatMap, List.flatMap]
  exact congrArg _ (List.ext_getElem (by simp) fun i _ hi => by simpa using h ⟨i, by simpa using hi⟩)

theorem split_fst (a b) (y : Vector α n) (h) : (split a b y h).1.toList = y.toList.take a := by
  simp [split, toList_slice]

theorem split_snd (a b) (y : Vector α n) (h) : (split a b y h).2.toList = (y.toList.drop a).take b := by
  simp [split, toList_slice, List.take_of_length_le, h]

theorem pieces_eq {B : Bytes} {o} {z : 𝔹 (m * r)} (h : z.toList = (B.drop o).take (m * r)) (g : Bytes → α) {f : 𝔹 r → α}
    (e : ∀ v, g v.toList = f v) :
    (MlDsa.pieces B o r m).map g = (Vector.ofFn fun i : Fin m => f (parts m r z)[i]).toList := by
  refine List.ext_getElem (by simp [MlDsa.pieces]) fun i _ hi => ?_
  have hi : i < m := by simpa using hi
  have := Nat.mul_le_mul_right r hi
  have l := congrArg List.length h
  simp only [MlDsa.pieces, List.getElem_map, List.getElem_range, Vector.getElem_toList, Vector.getElem_ofFn, ← e]
  refine congrArg _ (List.ext_getElem (by simp at l ⊢; grind) fun j _ hj => ?_)
  simp only [Vector.getElem_toList, Fin.getElem_fin, getElem_parts]
  rw [← Vector.getElem_toList (by simp at hj ⊢; grind)]
  simp [h, Nat.mul_comm, Nat.add_assoc]

theorem simpleBitPacks (w : Vector R m) (b) (h : ∀ i : Fin m, Within 0 (b : Nat) w[i]) : (nats w).flatMap
    (MlDsa.simpleBitPack · b) = (Vector.ofFn fun i => SimpleBitPack w[i] b (h i)).flatten.toList := by
  rw [nats, List.flatMap_map]; exact flatMap_eq fun i => simpleBitPack _ _ (h i)

theorem bitPacks (w : Vector R m) (a b : Nat) (h : ∀ i : Fin m, Within (-a) b w[i]) :
    w.toList.flatMap (MlDsa.bitPack · a b) = (Vector.ofFn fun i => BitPack w[i] a b (h i)).flatten.toList :=
  flatMap_eq fun i => bitPack _ _ _ (h i)
end

/-- Algorithms 22, 24, 26 and 28, on all inputs of ours. -/
theorem pkEncode_eq (ρ t₁ h) : MlDsa.pkEncode ρ.toList (nats t₁) = (pkEncode ρ t₁ h).toList :=
  (congrArg _ (simpleBitPacks _ _ h)).trans Vector.toList_append.symm

theorem skEncode_eq (ρ K tr s₁ s₂ t₀ h) :
    MlDsa.skEncode params ρ.toList K.toList tr.toList s₁.toList s₂.toList t₀.toList =
      (skEncode ρ K tr s₁ s₂ t₀ h).toList := by
  rw [MlDsa.skEncode, bitPacks _ params.η params.η h.1, bitPacks _ params.η params.η h.2.1,
    bitPacks _ (2 ^ (d - 1) - 1) (2 ^ (d - 1)) h.2.2]
  simp only [← Vector.toList_append]; rfl

theorem sigEncode_eq (ctilde z h hz) :
    MlDsa.sigEncode params ctilde.toList z.toList h.toList = (sigEncode ctilde z h hz).toList := by
  rw [sigEncode, Vector.toList_cast]
  simp only [Vector.toList_append, ← bitPacks, ← hintBitPack]; rfl

theorem w1Encode_eq (w₁ h) : MlDsa.w1Encode params (nats w₁) = (w1Encode w₁ h).toList :=
  simpleBitPacks _ _ h

/-- Algorithms 23, 25 and 27, on all strings of the right lengths. -/
theorem pkDecode_eq (pk : PublicKey) :
    MlDsa.pkDecode params pk.toList = ((pkDecode pk).1.toList, nats (pkDecode pk).2) := by
  have (v : 𝔹 320) : MlDsa.simpleBitUnpack v.toList 1023 = (SimpleBitUnpack 1023 v).map Int.toNat := by
    rw [← simpleBitUnpack 1023 v]; ext; simp; rfl
  have := pieces_eq (split_snd 32 (k * 320) pk (by show 32 + 32 * k * 10 = _; omega))
    (MlDsa.simpleBitUnpack · 1023) (f := fun v => (SimpleBitUnpack 1023 v).map Int.toNat) this
  rw [MlDsa.pieces, List.map_map] at this
  simp only [MlDsa.pkDecode, nats, pkDecode, ← Vector.toList_map, Vector.map_ofFn, split_fst]
  exact congrArg _ this

theorem skDecode_eq (sk : PrivateKey) : MlDsa.skDecode params sk.toList =
    let (ρ, K, tr, s₁, s₂, t₀) := skDecode sk
    (ρ.toList, K.toList, tr.toList, s₁.toList, s₂.toList, t₀.toList) := by
  simp only [MlDsa.skDecode, skDecode, params, Nat.two_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, pieces_eq ?_ _ (bitUnpack _ _), pieces_eq ?_ _ (bitUnpack _ _),
    pieces_eq ?_ _ (bitUnpack (2 ^ (d - 1) - 1) (2 ^ (d - 1)))⟩
  all_goals
    simp only [split_fst, split_snd, List.take_take, List.drop_take, bitlen_eq, Nat.mul_comm _ ℓ, Nat.mul_comm _ k]
  any_goals congr 1 <;> omega

theorem sigDecode_eq (σ : Signature) : MlDsa.sigDecode params σ.toList =
    let (ctilde, z, h) := sigDecode σ
    (ctilde.toList, z.toList, h.map Vector.toList) := by
  simp only [MlDsa.sigDecode, sigDecode, ← hintBitUnpack, params, MlDsa.Params.ctildeLen, bitlen_eq, ← bitlen_γ₁,
    Prod.mk.injEq]
  refine ⟨?_, pieces_eq ?_ _ (bitUnpack _ _), congrArg _ ?_⟩
  all_goals simp only [split_fst, split_snd, List.take_take, List.drop_take, Nat.mul_comm _ ℓ]
  all_goals congr 1 <;> omega

end Agree.Fips204
