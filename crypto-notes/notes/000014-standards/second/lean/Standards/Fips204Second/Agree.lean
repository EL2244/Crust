import Standards.Fips204
import Standards.Fips204Second.Lemmas

/-! The two texts of FIPS 204 define the same functions. Each theorem has the name of the definitions that it
equates, with the first text on the left. -/
namespace Standards.Fips204Second.Agree
open Fips203 (𝔹 Z)
set_option maxRecDepth 2000

/-! ## Notation -/

theorem constants : (Fips204.q, Fips204.ζ, Fips204.d) = (q, ζ, d) := rfl
theorem types : (Fips204.R, Fips204.Rq, Fips204.R₂, Fips204.Tq) = (R, Rq, R₂, Tq) := rfl
theorem Range (a b : Nat) : Fips204.Range (-a) b = Fips204Second.Range a b := rfl
theorem bitlen : Fips204.bitlen = Fips204Second.bitlen := rfl

theorem modPM : @Fips204.modPM = @Fips204Second.modPM := by
  funext m α _; simp only [Fips204.modPM, Fips204Second.modPM, Int.ofNat_le]

theorem norm_Int (w : Int) : Fips204.InfinityNorm.norm w = ‖w‖∞ := rfl
theorem norm_Z (w : Z q) : Fips204.InfinityNorm.norm w = ‖w‖∞ := congrArg Int.natAbs (by rw [modPM])

theorem norm_Vector {α m} [Fips204.InfinityNorm α] [Norm α] (h : ∀ w : α, Fips204.InfinityNorm.norm w = ‖w‖∞)
    (w : Vector α m) : Fips204.InfinityNorm.norm w = ‖w‖∞ := by
  have (l : List α) (a : Nat) : (l.map (‖·‖∞)).foldl max a = max a (l.foldr (fun wᵢ => max ‖wᵢ‖∞) 0) := by
    induction l generalizing a <;> grind
  show (w.map _).foldl max 0 = w.toList.foldr _ 0
  rw [← Vector.foldl_toList, Vector.toList_map, funext h, this, Nat.zero_max]

theorem norm_R {m} (w : Vector R m) : Fips204.InfinityNorm.norm w = ‖w‖∞ := norm_Vector (norm_Vector norm_Int) w
theorem norm_Rq {m} (w : Vector Rq m) : Fips204.InfinityNorm.norm w = ‖w‖∞ := norm_Vector (norm_Vector norm_Z) w

/-- The second text has ranges in the types, and the first as preconditions. -/
def val {a b : Nat} (w : RIn a b) : R := w.map (·.val)
def vals {a b m : Nat} (w : Vector (RIn a b) m) : Vector R m := w.map val

theorem within_iff {a b : Nat} (w : R) : Fips204.Within (-a) b w ↔ ∃ v : RIn a b, val v = w :=
  ⟨fun h => ⟨.ofFn fun i => ⟨w[i], h i⟩, by ext; simp [val]⟩, fun ⟨v, h⟩ i => by simpa [← h, val] using v[i].2⟩

theorem R.cast : Fips204.R.cast = Fips204Second.R.cast := rfl
theorem RIn.cast {a b} (w : RIn a b) : Fips204.R.cast (val w) = w.cast := by
  simp [Fips204.R.cast, Fips204Second.RIn.cast, val]

theorem split {S n} (a b) (y : Vector S n) (h h₁ h₂) :
    Fips204.split a b y h = (slice y 0 a h₁, slice y a (a + b) h₂) := by simp [Fips204.split, slice]

/-! ## Conversions and XOFs -/

theorem IntegerToBits : Fips204.IntegerToBits = Fips204Second.IntegerToBits := rfl
theorem BitsToInteger : @Fips204.BitsToInteger = @Fips204Second.BitsToInteger := rfl
theorem IntegerToBytes : Fips204.IntegerToBytes = Fips204Second.IntegerToBytes := rfl
theorem BitsToBytes : @Fips204.BitsToBytes = @Fips204Second.BitsToBytes := rfl
theorem BytesToBits.list (z) : (Fips204.BytesToBits z).toList = Fips204Second.BytesToBits.list z := rfl
theorem BytesToBits {α} (z : 𝔹 α) : (Fips204.BytesToBits z).toList = (Fips204Second.BytesToBits z).toList := by
  rw [BytesToBits.list, BytesToBits.list_eq, toList_BytesToBits]
theorem CoeffFromThreeBytes : Fips204.CoeffFromThreeBytes = Fips204Second.CoeffFromThreeBytes := rfl

theorem H.bits : Fips204.H.bits = Fips204Second.H.bits := by
  funext s ℓ; rw [Fips204Second.H.bits, wrapBits_eq]; rfl
theorem H : Fips204.H = Fips204Second.H := by
  funext s ℓ; rw [Fips204Second.H, wrap, wrapBits_eq, BytesToBits.list_eq]; rfl
theorem G : Fips204.G = Fips204Second.G := by
  funext s ℓ; rw [Fips204Second.G, wrap, wrapBits_eq, BytesToBits.list_eq]; rfl

/-- A context of the first text as one of the second. -/
def ctx {X} (c : Fips204.Squeezing X) : Fips203.Squeezing := ⟨⟨c.str⟩, c.extracted⟩

theorem Init (X) : (Fips204.Init X).str = Fips204Second.Init.str := rfl
theorem Absorb (X c s) : (Fips204.Absorb X c s).str = (Fips204Second.Absorb ⟨c.str⟩ s).str := rfl
theorem H.Squeeze (c ℓ) :
    (ctx (Fips204.H.Squeeze c ℓ).1, (Fips204.H.Squeeze c ℓ).2) = Fips204Second.H.Squeeze (ctx c) ℓ := by
  refine Prod.ext rfl ?_
  show (Fips204.split _ _ (Fips204.H ..) rfl).2 = _
  rw [congrFun H]; rfl
theorem G.Squeeze (c ℓ) :
    (ctx (Fips204.G.Squeeze c ℓ).1, (Fips204.G.Squeeze c ℓ).2) = Fips204Second.G.Squeeze (ctx c) ℓ := by
  refine Prod.ext rfl ?_
  show (Fips204.split _ _ (Fips204.G ..) rfl).2 = _
  rw [congrFun G]; rfl

theorem SimpleBitPack (b w h) : Fips204.SimpleBitPack (val w) b h = Fips204Second.SimpleBitPack b w := by
  simp only [Fips204.SimpleBitPack, val, Vector.flatMap_map]; rfl

theorem BitPack (a b w h) : Fips204.BitPack (val w) a b h = Fips204Second.BitPack a b w := by
  simp only [Fips204.BitPack, val, Vector.flatMap_map]; rfl

theorem getElem_BytesToBits {α} (z : 𝔹 α) (i : Nat) (h h') :
    (Fips204.BytesToBits z)[i]'h = (Fips204Second.BytesToBits z)[i]'h' := by
  exact (Vector.getElem_toList (by simpa using h)).symm.trans
    ((List.getElem_of_eq (BytesToBits z) _).trans (Vector.getElem_toList _))

theorem SimpleBitUnpack : Fips204.SimpleBitUnpack = Fips204Second.SimpleBitUnpack := by
  funext b v
  simp only [Fips204.SimpleBitUnpack, Fips204Second.SimpleBitUnpack, slice, BitsToInteger]
  congr; funext i; congr; funext j; exact getElem_BytesToBits ..

theorem BitUnpack : Fips204.BitUnpack = Fips204Second.BitUnpack := by
  funext a b v
  simp only [Fips204.BitUnpack, Fips204Second.BitUnpack, slice, BitsToInteger]
  congr; funext i; congr; funext j; exact getElem_BytesToBits ..

theorem ones : @Fips204.ones = @Fips204Second.ones := by
  funext k h; rw [Fips204.ones, Fips204Second.ones, ← Vector.sum_toList, Vector.toList_map]

/-! ## Parameter sets -/

/-- The second text does not ask that 4 divides `λ`. -/
@[reducible] def ParameterSet [P : Fips204.ParameterSet] : Fips204Second.ParameterSet :=
  {τ := P.τ, lam := P.lam, γ₁ := P.γ₁, γ₂ := P.γ₂, k := P.k, ℓ := P.ℓ, η := P.η, ω := P.ω,
    range := by simpa only [List.mem_cons, List.not_mem_nil, or_false] using ⟨P.range.1, P.range.2.2⟩}

theorem ML_DSA_44 : @ParameterSet Fips204.ML_DSA_44 = Fips204Second.ML_DSA_44 := rfl
theorem ML_DSA_65 : @ParameterSet Fips204.ML_DSA_65 = Fips204Second.ML_DSA_65 := rfl
theorem ML_DSA_87 : @ParameterSet Fips204.ML_DSA_87 = Fips204Second.ML_DSA_87 := rfl

attribute [local instance] ParameterSet
variable [P : Fips204.ParameterSet]

theorem parameters : (τ, lam, γ₁, γ₂, k, ℓ, η, ω) = (P.τ, P.lam, P.γ₁, P.γ₂, P.k, P.ℓ, P.η, P.ω) := rfl
private theorem ω_eq : ω = P.ω := rfl
private theorem k_eq : k = P.k := rfl
private theorem ℓ_eq : ℓ = P.ℓ := rfl
private theorem η_eq : η = P.η := rfl
private theorem τ_eq : τ = P.τ := rfl
private theorem lam_eq : lam = P.lam := rfl
private theorem γ₁_eq : γ₁ = P.γ₁ := rfl
private theorem γ₂_eq : γ₂ = P.γ₂ := rfl
theorem β : Fips204.β = Fips204Second.β := rfl
theorem keys : (Fips204.PublicKey, Fips204.PrivateKey, Fips204.Signature) = (PublicKey, PrivateKey, Signature) := rfl

theorem CoeffFromHalfByte : Fips204.CoeffFromHalfByte = Fips204Second.CoeffFromHalfByte := by
  funext b
  have : ((b.val : Int) mod 5).val = (b.val : Int) % 5 := by simp; omega
  simp only [Fips204.CoeffFromHalfByte, Fips204Second.CoeffFromHalfByte, this]; rfl

theorem HintBitPack (h : Hint) (hω) : Fips204.HintBitPack h.val hω = Fips204Second.HintBitPack h := rfl

theorem HintBitUnpack.while (y i hy First) (h : Vector R₂ P.k) (Index) :
    Fips204.HintBitUnpack.while y i hy First h Index =
      (Fips204Second.HintBitUnpack.while y i hy First Index h[i]).map fun s => (h.set i s.1, s.2) := by
  fun_induction Fips204.HintBitUnpack.while y i hy First h Index with
  | case1 h Index hI hc => rw [Fips204Second.HintBitUnpack.while]; simp [ω_eq, hI, hc.1, BitVec.le_def, hc.2]
  | case2 h Index hI hc h' ih =>
    rw [ih, Fips204Second.HintBitUnpack.while.eq_1 y i hy First Index]
    simp only [ω_eq, hI, ↓reduceDIte, ge_iff_le, BitVec.le_def, hc, ↓reduceIte]
    simp [h']
  | case3 h Index hI => rw [Fips204Second.HintBitUnpack.while]; simp [ω_eq, hI]

theorem HintBitUnpack : Fips204.HintBitUnpack = Fips204Second.HintBitUnpack := by
  funext y
  simp only [Fips204.HintBitUnpack, Fips204Second.HintBitUnpack, HintBitUnpack.while, ω_eq]
  congr 2
  funext i s
  split
  · rfl
  · cases Fips204Second.HintBitUnpack.while .. <;> rfl

/-! ## Encodings -/

omit P in
theorem flatten {a b m c} (f : RIn a b → 𝔹 c) (v : Vector (RIn a b) m) :
    (Vector.ofFn fun i : Fin m => f v[i]).flatten = v.flatMap f := by
  rw [Vector.flatMap_def]; congr 1; ext1; simp

omit P in
theorem getElem_vals {a b m} (v : Vector (RIn a b) m) (i : Fin m) : (vals v)[i] = val v[i] := by simp [vals]

omit P in
theorem flatten_SimpleBitPack {b m} (v : Vector (RIn 0 b) m) (h : ∀ i : Fin m, Fips204.Within 0 b (vals v)[i]) :
    (Vector.ofFn fun i => Fips204.SimpleBitPack (vals v)[i] b (h i)).flatten = v.flatMap (Fips204Second.SimpleBitPack b) := by
  simp only [getElem_vals, SimpleBitPack]; exact flatten ..

omit P in
theorem flatten_BitPack {a b m} (v : Vector (RIn a b) m) (h : ∀ i : Fin m, Fips204.Within (-a) b (vals v)[i]) :
    (Vector.ofFn fun i => Fips204.BitPack (vals v)[i] a b (h i)).flatten = v.flatMap (Fips204Second.BitPack a b) := by
  simp only [getElem_vals, BitPack]; exact flatten ..

theorem pkEncode (ρ t₁ h) : Fips204.pkEncode ρ (vals t₁) h = Fips204Second.pkEncode ρ t₁ := by
  exact congrArg (fun x => Vector.cast _ (ρ ++ x)) (flatten_SimpleBitPack t₁ h)

theorem skEncode (ρ K tr s₁ s₂ t₀ h) :
    Fips204.skEncode ρ K tr (vals s₁) (vals s₂) (vals t₀) h = Fips204Second.skEncode ρ K tr s₁ s₂ t₀ := by
  exact congrArg (Vector.cast Fips204.sk_length.symm) (congr (congrArg _ (congr (congrArg _ (congrArg _
    (flatten_BitPack s₁ h.1))) (flatten_BitPack s₂ h.2.1))) (flatten_BitPack t₀ h.2.2))

theorem sigEncode (ct z) (h : Hint) (hz) : Fips204.sigEncode ct (vals z) h.val hz = Fips204Second.sigEncode ct z h := by
  simp only [Fips204.sigEncode]; erw [flatten_BitPack]; rfl

theorem w1Encode (w₁ h) : Fips204.w1Encode (vals w₁) h = Fips204Second.w1Encode w₁ := by
  simp only [Fips204.w1Encode]; erw [flatten_SimpleBitPack]; rfl

omit P in
theorem parts {α n m r c start} (f : 𝔹 r → α) (y : 𝔹 (m * r)) (B : 𝔹 n) (h) (e : c = r)
    (hy : ∀ t (ht : t < m * r), y[t] = B[start + t]'(by subst e; omega)) :
    (Vector.ofFn fun i : Fin m => f (Fips204.parts m r y)[i]) = (pieces B start m c h).map fun x => f (x.cast e) := by
  subst e
  ext1; simp only [Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_map, Fips204.parts, pieces, slice, hy,
    Vector.cast_rfl, Nat.add_assoc]

theorem pkDecode : Fips204.pkDecode = Fips204Second.pkDecode := by
  funext pk
  simp only [Fips204.pkDecode, Fips204Second.pkDecode, Fips204.split, slice, SimpleBitUnpack, Nat.zero_add]
  exact Prod.ext rfl (parts _ _ _ _ rfl (by simp; exact fun _ _ => rfl))

theorem skDecode : Fips204.skDecode = Fips204Second.skDecode := by
  funext sk
  simp only [Fips204.skDecode, Fips204Second.skDecode, Fips204.split, slice, BitUnpack, Nat.zero_add, Prod.mk.injEq,
    Vector.getElem_ofFn]
  exact ⟨rfl, rfl, rfl, parts _ _ _ _ _ (by simp; exact fun _ _ => rfl), parts _ _ _ _ _ (by simp [Nat.two_mul]; exact fun _ _ => rfl),
    parts _ _ _ _ _ (by simp [Nat.two_mul]; exact fun _ _ => rfl)⟩

theorem sigDecode : Fips204.sigDecode = Fips204Second.sigDecode := by
  funext σ
  simp only [Fips204.sigDecode, Fips204Second.sigDecode, Fips204.split, slice, BitUnpack, HintBitUnpack, Nat.zero_add,
    Prod.mk.injEq, Vector.getElem_ofFn]
  exact ⟨rfl, parts _ _ _ _ _ (by simp; exact fun _ _ => rfl), by simp only [Fips204.bitlen_γ₁]; rfl⟩

/-! ## Sampling -/

omit P in
theorem SampleInBall.while (i c j) : (Fips204.SampleInBall.while i c j).map (fun s => (ctx s.1, s.2[0])) =
    Fips204Second.SampleInBall.while i (ctx c) j[0] := by
  refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    refine Fips204.SampleInBall.while.partial_correctness i (fun c j r =>
      Fips204Second.SampleInBall.while i (ctx c) j[0] = some (ctx r.1, r.2[0])) ?_ c j r hr
    intro next ih c j r h
    rw [Fips204Second.SampleInBall.while, ← H.Squeeze]
    split at h
    · simp [*]
    · cases h; simp [*]
  · refine Fips204Second.SampleInBall.while.partial_correctness i (fun c' j' r => ∀ c (j : 𝔹 1), c' = ctx c → j' = j[0] →
      (Fips204.SampleInBall.while i c j).map (fun s => (ctx s.1, s.2[0])) = some r) ?_ _ _ r h c j rfl rfl
    rintro next ih _ _ r h c j rfl rfl
    rw [← H.Squeeze] at h
    rw [Fips204.SampleInBall.while]
    split at h
    · simpa [*] using ih _ _ _ h _ _ rfl rfl
    · cases h; simp [*]

omit P in
theorem RejNTTPoly.while (c â j) : Fips204.RejNTTPoly.while c â j = Fips204Second.RejNTTPoly.while (ctx c) â j := by
  refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
  · refine Fips204.RejNTTPoly.while.partial_correctness (fun c â j r =>
      Fips204Second.RejNTTPoly.while (ctx c) â j = some r) ?_ c â j r h
    intro next ih c â j r h
    rw [Fips204Second.RejNTTPoly.while, ← G.Squeeze]
    split at h
    · rw [dif_yes ‹_›]; exact ih _ _ _ _ h
    · rw [dif_no ‹_›]; exact h
  · refine Fips204Second.RejNTTPoly.while.partial_correctness (fun c' â j r => ∀ c, c' = ctx c →
      Fips204.RejNTTPoly.while c â j = some r) ?_ _ â j r h c rfl
    rintro next ih _ â j r h c rfl
    rw [← G.Squeeze] at h
    rw [Fips204.RejNTTPoly.while]
    split at h
    · rw [dif_yes ‹_›]; exact ih _ _ _ _ h _ rfl
    · rw [dif_no ‹_›]; exact h

omit P in
theorem RejNTTPoly : Fips204.RejNTTPoly = Fips204Second.RejNTTPoly := by funext ρ; exact RejNTTPoly.while ..

theorem RejBoundedPoly.while (c a j) :
    Fips204.RejBoundedPoly.while c a j = Fips204Second.RejBoundedPoly.while (ctx c) a j := by
  refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
  · refine Fips204.RejBoundedPoly.while.partial_correctness (fun c a j r =>
      Fips204Second.RejBoundedPoly.while (ctx c) a j = some r) ?_ c a j r h
    intro next ih c a j r h
    rw [Fips204Second.RejBoundedPoly.while, ← H.Squeeze]
    split at h
    · rw [dif_yes ‹_›]
      by_cases j + 1 < 256 <;> cases e₀ : Fips204.CoeffFromHalfByte ((Fips204.H.Squeeze c 1).2[0].toNat mod 16) <;>
        cases e₁ : Fips204.CoeffFromHalfByte ⟨(Fips204.H.Squeeze c 1).2[0].toNat / 16, by omega⟩ <;>
        simp [← CoeffFromHalfByte, *] at h ⊢ <;> exact ih _ _ _ _ h
    · rw [dif_no ‹_›]; exact h
  · refine Fips204Second.RejBoundedPoly.while.partial_correctness (fun c' a j r => ∀ c, c' = ctx c →
      Fips204.RejBoundedPoly.while c a j = some r) ?_ _ a j r h c rfl
    rintro next ih _ a j r h c rfl
    rw [← H.Squeeze] at h
    rw [Fips204.RejBoundedPoly.while]
    split at h
    · rw [dif_yes ‹_›]
      by_cases j + 1 < 256 <;> cases e₀ : Fips204.CoeffFromHalfByte ((Fips204.H.Squeeze c 1).2[0].toNat mod 16) <;>
        cases e₁ : Fips204.CoeffFromHalfByte ⟨(Fips204.H.Squeeze c 1).2[0].toNat / 16, by omega⟩ <;>
        simp [← CoeffFromHalfByte, *] at h ⊢ <;> exact ih _ _ _ _ h _ rfl
    · rw [dif_no ‹_›]; exact h

theorem RejBoundedPoly : Fips204.RejBoundedPoly = Fips204Second.RejBoundedPoly := by
  funext ρ; exact RejBoundedPoly.while ..

theorem ExpandA : Fips204.ExpandA = Fips204Second.ExpandA := by
  funext ρ; simp only [Fips204.ExpandA, RejNTTPoly]; rfl

theorem Bounded.val {m} (s : Vector (RIn η η) m) : Fips204.Bounded.val s = vals s := rfl

theorem ExpandS : Fips204.ExpandS = Fips204Second.ExpandS := by
  funext ρ; simp only [Fips204.ExpandS, RejBoundedPoly]; rfl

theorem ExpandMask : Fips204.ExpandMask = Fips204Second.ExpandMask := by
  funext ρ μ; simp only [Fips204.ExpandMask, BitUnpack, H]; rfl

/-! ## Rounding and hints -/

omit P in
theorem Power2Round (r) :
    Fips204.Power2Round r = ((Fips204Second.Power2Round r).1.val, (Fips204Second.Power2Round r).2.val) := by
  simp only [Fips204.Power2Round, modPM]; rfl

theorem Decompose (r) : Fips204.Decompose r = ((Fips204Second.Decompose r).1.val, (Fips204Second.Decompose r).2) := by
  simp only [Fips204.Decompose, Fips204Second.Decompose, modPM]
  split
  · rw [dif_yes ‹_›]; rfl
  · rw [dif_no ‹_›]; rfl

theorem HighBits (r) : Fips204.HighBits r = (Fips204Second.HighBits r).val := by
  simp only [Fips204.HighBits, Decompose]; rfl

theorem LowBits : Fips204.LowBits = Fips204Second.LowBits := by
  funext r; simp only [Fips204.LowBits, Decompose]; rfl

theorem MakeHint : Fips204.MakeHint = Fips204Second.MakeHint := by
  funext z r; simp only [Fips204.MakeHint, Fips204Second.MakeHint, HighBits, ne_eq, Subtype.ext_iff]

theorem UseHint (h r) : Fips204.UseHint h r = (Fips204Second.UseHint h r).val := by
  simp only [Fips204.UseHint, Fips204Second.UseHint, Decompose, apply_ite Subtype.val]; rfl

omit P in
theorem vals_ofFn {a b m} (f : Fin m → Fin 256 → Fips204Second.Range a b) :
    (Vector.ofFn fun i => Vector.ofFn fun j => (f i j).val) = vals (.ofFn fun i => .ofFn fun j => f i j) := by
  ext; simp [vals, val]

theorem Power2Round.vec (r) : Fips204.Power2Round.vec r = (vals (coefficientwise (Fips204Second.Power2Round · |>.1) r),
    vals (coefficientwise (Fips204Second.Power2Round · |>.2) r)) := by
  simp only [Fips204.Power2Round.vec, Power2Round, vals_ofFn]; rfl

theorem Decompose.vec (r) : Fips204.Decompose.vec r = (vals (coefficientwise (Fips204Second.Decompose · |>.1) r),
    coefficientwise (Fips204Second.Decompose · |>.2) r) := by
  simp only [Fips204.Decompose.vec, Decompose, vals_ofFn]; rfl

theorem HighBits.vec (r) : Fips204.HighBits.vec r = vals (coefficientwise Fips204Second.HighBits r) := by
  simp only [Fips204.HighBits.vec, HighBits, vals_ofFn]; rfl

theorem LowBits.vec (r) : Fips204.LowBits.vec r = coefficientwise Fips204Second.LowBits r := by
  simp only [Fips204.LowBits.vec, LowBits]; rfl

theorem MakeHint.vec (z r) : Fips204.MakeHint.vec z r = coefficientwise₂ Fips204Second.MakeHint z r := by
  simp only [Fips204.MakeHint.vec, MakeHint]; rfl

theorem UseHint.vec (h r) : Fips204.UseHint.vec h r = vals (coefficientwise₂ Fips204Second.UseHint h r) := by
  simp only [Fips204.UseHint.vec, UseHint, vals_ofFn]; rfl

/-! ## NTT -/

section
omit P

theorem BitRev8 : Fips204.BitRev8 = Fips204Second.BitRev8 := by funext m; revert m; decide +kernel

/-- The first text computes the entries, and the second has the table of Appendix B. They differ in entry 0. -/
theorem zetas : ∀ m : Fin 256, m ≠ 0 → Fips204.zetas[m] = Fips204Second.zetas[m] := by decide +kernel
theorem zetas_zero : (Fips204.zetas[0], Fips204Second.zetas[0]) = (1, 0) := by decide +kernel

/-- Two loops agree if their bodies do on the states that are reached. -/
private theorem foldl_loop_congr {σ : Type} {a c s μ I} [DecidablePred c] {h} (J : Nat → σ → Prop)
    {f g : σ → {i // i ∈ loop a c s μ I h} → σ} {x : σ} (h0 : J a x)
    (step : ∀ i x, J i.val x → J (s i.val) (f x i) ∧ f x i = g x i) :
    (loop a c s μ I h).attach.foldl f x = (loop a c s μ I h).attach.foldl g x ∧
      ∃ e, I e ∧ ¬ c e ∧ J e ((loop a c s μ I h).attach.foldl f x) := by
  refine ⟨?_, foldl_loop J h0 fun i x hx => (step i x hx).1⟩
  obtain ⟨e, -, -, -, h⟩ := foldl_loop (x := (x, x)) (f := fun (y : σ × σ) i => (f y.1 i, g y.2 i))
    (fun i y => J i y.1 ∧ y.1 = y.2) ⟨h0, rfl⟩ fun i y ⟨hy, e⟩ => ⟨(step i _ hy).1, e ▸ (step i _ hy).2⟩
  exact (List.foldl_hom Prod.fst (init := (x, x)) fun _ _ => rfl).trans
    (h.trans (List.foldl_hom Prod.snd (init := (x, x)) fun _ _ => rfl).symm)

theorem NTT : Fips204.NTT = Fips204Second.NTT := by
  funext w
  simp only [Fips204.NTT, Fips204Second.NTT, List.forIn'_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  refine congrArg _ (foldl_loop_congr (fun len s => 0 < len → s.2.val + 1 = 128 / len) (by simp) ?_).1
  rintro ⟨len, hl⟩ s hs
  have hl' : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at *; omega
  refine (foldl_loop_congr (fun start s => start ≤ 256 ∧ s.2.val + 1 = 128 / len + start / (2 * len))
    (by simp at hl' hs ⊢; omega) ?_).symm.imp_left ?_
  · rintro ⟨start, hs⟩ ⟨w, m⟩ hm
    have := butterfly_lt hl' (loop_cond hs :) (Nat.le_refl _)
    have : (m + 1).val = m.val + 1 ∧ start + 2 * len ≤ 256 ∧
        m.val + 2 = 128 / len + (start + 2 * len) / (2 * len) := by
      simp [Fin.val_add] at hl' hm ⊢; rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨by dsimp only; omega, by simp only [zetas (m + 1) (by intro e; simp [e] at this)]⟩
  · rintro ⟨e, he, he', h₁, h₂⟩
    simp at hl'; rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at * <;> omega

theorem NTTinv : Fips204.NTTinv = Fips204Second.NTTinv := by
  have scale (f : Z q) (w : Rq) : w.map (f * ·) = (List.finRange 256).foldl (fun w j => w.set j (f * w[j])) w := by
    ext1 j hj
    refine (foldl_finRange (fun t (v : Rq) => ∀ j (hj : j < 256), v[j] = if j < t then f * w[j] else w[j]) (by simp)
      (fun t v ih j hj => ?_) j hj |>.trans (by simp [hj])).symm
    rw [Vector.getElem_set]; grind
  funext w
  simp only [Fips204.NTTinv, Fips204Second.NTTinv, List.forIn'_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure, ← scale]
  refine congrArg (fun s : Rq × Fin 256 => s.1.map _)
    (foldl_loop_congr (fun len s => s.2.val = 256 / len % 256) (by simp) ?_).1
  rintro ⟨len, hl⟩ s hs
  have hl' : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at *; omega
  refine (foldl_loop_congr (fun start s => start ≤ 256 ∧ s.2.val = (256 / len - start / (2 * len)) % 256)
    (by simpa using hs) ?_).symm.imp_left ?_
  · rintro ⟨start, hs⟩ ⟨w, m⟩ hm
    have := butterfly_lt hl' (loop_cond hs :) (Nat.le_refl _)
    have : (m - 1).val ≠ 0 ∧ start + 2 * len ≤ 256 ∧
        (m - 1).val = (256 / len - (start + 2 * len) / (2 * len)) % 256 := by
      simp only [Fin.val_sub]; simp at hl' hm ⊢; rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact ⟨this.2, by simp only [zetas (m - 1) (by intro e; simp [e] at this)]⟩
  · rintro ⟨e, he, he', h₁, h₂⟩
    simp at hl'; rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at * <;> omega

theorem AddNTT : Fips204.AddNTT = Fips204Second.AddNTT := rfl
theorem MultiplyNTT : Fips204.MultiplyNTT = Fips204Second.MultiplyNTT := rfl
theorem AddVectorNTT : @Fips204.AddVectorNTT = @Fips204Second.AddVectorNTT := rfl
theorem ScalarVectorNTT : @Fips204.ScalarVectorNTT = @Fips204Second.ScalarVectorNTT := rfl
theorem MatrixVectorNTT : @Fips204.MatrixVectorNTT = @Fips204Second.MatrixVectorNTT := rfl

theorem MontgomeryReduce (a h) : Fips204.MontgomeryReduce a.val h = Fips204Second.MontgomeryReduce a := rfl

/-- The second text has no signed version. It gives the same value as Algorithm 49, or that value plus `q`. -/
theorem MontgomeryReduce.signed (a h) : Fips204.MontgomeryReduce.signed a.val h = Fips204Second.MontgomeryReduce a ∨
    Fips204.MontgomeryReduce.signed a.val h = Fips204Second.MontgomeryReduce a + q := by
  simp only [Fips204.MontgomeryReduce.signed, Fips204Second.MontgomeryReduce, BitVec.toInt, BitVec.toNat_ofFin, q, Fips204.q]
  split <;> omega
end

omit P in
private theorem forIn_map {ι σ σ' α : Type} (φ : σ → σ') {f : ι → σ → Option (ForInStep σ)} {g} {out : σ → α} {out'}
    (hout : ∀ s, out s = out' (φ s)) (h : ∀ i s, (f i s).map (fun | .yield s => .yield (φ s) | .done s => .done (φ s)) = g i (φ s))
    (l : List ι) (s) : out <$> forIn l s f = out' <$> forIn l (φ s) g := by
  induction l generalizing s with
  | nil => simp [hout]
  | cons i l ih =>
    simp only [List.forIn_cons, ← h]
    rcases f i s with _ | s | s
    · rfl
    · simp [hout]
    · exact ih s

theorem SampleInBall : Fips204.SampleInBall = Fips204Second.SampleInBall := by
  funext ρ
  have bits (s : 𝔹 8) (h) : (Fips204.BytesToBits s).cast h = Fips204Second.BytesToBits s := by
    ext i hi; exact getElem_BytesToBits s i (by simpa using hi) hi
  have start : Fips204Second.H.Squeeze ⟨Fips204Second.H.Absorb Fips204Second.H.Init ρ, 0⟩ 8 = _ :=
    (H.Squeeze ⟨Fips204.H.Absorb Fips204.H.Init ρ, 0⟩ 8).symm
  simp only [Fips204.SampleInBall, Fips204Second.SampleInBall, start, bits, bind_pure_comp]
  refine forIn_map (fun s : Fips204.R × Fips204.Squeezing Fips204.H => (s.1, ctx s.2)) (out := Prod.fst)
    (out' := Prod.fst) (fun _ => rfl) (fun i s => ?_) _ (0, _)
  simp only [← H.Squeeze, ← SampleInBall.while]
  cases Fips204.SampleInBall.while .. <;> rfl

/-! ## Internal functions -/

omit P in
theorem cast {m} (w : Vector R m) : (Fips204.cast w).map Fips204.NTT = w.map fun s => Fips204Second.NTT s.cast := by
  simp only [Fips204.cast, NTT, Vector.map_map]; rfl

omit P in
theorem cast_vals {a b m} (w : Vector (RIn a b) m) : Fips204.cast (vals w) = w.map Fips204Second.RIn.cast := by
  simp only [Fips204.cast, vals, Vector.map_map, Function.comp_def, RIn.cast]

theorem ML_DSA.KeyGen_internal : Fips204.ML_DSA.KeyGen_internal = Fips204Second.ML_DSA.KeyGen_internal := by
  funext ξ
  simp only [Fips204.ML_DSA.KeyGen_internal, Fips204Second.ML_DSA.KeyGen_internal, Fips204.split, slice, H, ExpandA,
    ExpandS, Power2Round.vec, NTT, NTTinv, MatrixVectorNTT, IntegerToBytes, Vector.getElem_ofFn, Nat.zero_add,
    ← Nat.add_assoc]
  refine bind_congr fun Â => bind_congr fun s => ?_
  have e : Fips204.cast (Fips204.Bounded.val s.1) = _ ∧ Fips204.cast (Fips204.Bounded.val s.2) = _ :=
    ⟨cast_vals s.1, cast_vals s.2⟩
  simp only [e, Vector.map_map]
  erw [pkEncode, skEncode]; rfl

theorem sub_β : ((P.γ₁ - Fips204.β : Nat) : Int) = γ₁ - Fips204Second.β ∧
    ((P.γ₂ - Fips204.β : Nat) : Int) = γ₂ - Fips204Second.β := by
  obtain ⟨h, -, h₁, h₂, h₃, -⟩ := P.range
  have : Fips204.β ≤ 64 * 4 := Nat.mul_le_mul h (by omega)
  simp only [← β, γ₁_eq, γ₂_eq, Fips204.q] at *; omega

/-- What the loop of Algorithm 7 gives in the first text, as in the second. -/
def accepted (a : Fips204.Accepted) : 𝔹 (lam / 4) × Response × Hint :=
  (a.ctilde, ⟨a.z, by have := a.valid.1; rw [norm_Rq] at this; rw [← sub_β.1]; exact Int.ofNat_lt.2 this⟩,
    ⟨a.h, ones ▸ a.valid.2⟩)

/-- One turn of the loop in the second text, for any continuation. -/
private theorem turn (ŝ₁ ŝ₂ th₀ Â μ ρ'' κ) (next : Nat → IfEnds (𝔹 (lam / 4) × Response × Hint)) : (do
    let y := (Fips204Second.ExpandMask ρ'' κ).map Fips204Second.R.cast
    let w := (Fips204Second.MatrixVectorNTT Â (y.map Fips204Second.NTT)).map Fips204Second.NTTinv
    let ct := Fips204Second.H (μ ++ Fips204Second.w1Encode (coefficientwise Fips204Second.HighBits w)) (lam / 4)
    let ĉ := Fips204Second.NTT (← Fips204Second.SampleInBall ct).cast
    let cs₂ := (Fips204Second.ScalarVectorNTT ĉ ŝ₂).map Fips204Second.NTTinv
    let z := y + (Fips204Second.ScalarVectorNTT ĉ ŝ₁).map Fips204Second.NTTinv
    let zh : Option (Response × Hint) :=
      if hz : (‖z‖∞ : Int) ≥ γ₁ - Fips204Second.β ∨
          (‖coefficientwise Fips204Second.LowBits (w - cs₂)‖∞ : Int) ≥ γ₂ - Fips204Second.β then none else
        let ct₀ := (Fips204Second.ScalarVectorNTT ĉ th₀).map Fips204Second.NTTinv
        let h := coefficientwise₂ Fips204Second.MakeHint (-ct₀) (w - cs₂ + ct₀)
        if hh : ‖ct₀‖∞ ≥ γ₂ ∨ Fips204Second.ones h > ω then none else some (⟨z, by omega⟩, ⟨h, by omega⟩)
    if h : zh = none then next (κ + ℓ) else return (ct, zh.get (Option.isSome_iff_ne_none.2 h))) =
    (Fips204.ML_DSA.Sign_internal.attempt ŝ₁ ŝ₂ th₀ Â μ ρ'' κ).bind fun zh =>
      zh.elim (next (κ + P.ℓ)) (some ∘ accepted) := by
  have le (a b : Nat) : (a : Int) ≥ b ↔ a ≥ b := Int.ofNat_le
  simp only [Fips204.ML_DSA.Sign_internal.attempt, HighBits.vec, LowBits.vec, MakeHint.vec, H, SampleInBall, NTT, NTTinv,
    MatrixVectorNTT, ScalarVectorNTT, ExpandMask, norm_R, norm_Rq, ones, Fips204.cast, R.cast, ← sub_β.1, ← sub_β.2, le,
    Option.bind_eq_bind, Option.bind_assoc]
  erw [w1Encode]
  refine Option.bind_congr fun c _ => ?_
  simp only [k_eq, ℓ_eq, ω_eq, γ₂_eq]
  split
  · rfl
  · split <;> rfl

theorem ML_DSA.Sign_internal.while (ŝ₁ ŝ₂ th₀ Â μ ρ'' κ) :
    (Fips204.ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ none).map accepted =
      Fips204Second.ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ := by
  refine Option.ext fun r => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    refine Fips204.ML_DSA.Sign_internal.while.partial_correctness ŝ₁ ŝ₂ th₀ Â μ ρ'' (fun κ zh r =>
      zh.elim (Fips204Second.ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ) (some ∘ accepted) = some (accepted r))
      ?_ κ none r hr
    intro next ih κ zh r h
    cases zh with
    | some a => cases h; rfl
    | none =>
      obtain ⟨zh, e, h⟩ := Option.bind_eq_some_iff.1 h
      rw [Option.elim_none, Fips204Second.ML_DSA.Sign_internal.while]
      exact (turn ..).trans (by rw [e]; exact ih _ _ _ h)
  · refine Fips204Second.ML_DSA.Sign_internal.while.partial_correctness ŝ₁ ŝ₂ th₀ Â μ ρ'' (fun κ r =>
      (Fips204.ML_DSA.Sign_internal.while ŝ₁ ŝ₂ th₀ Â μ ρ'' κ none).map accepted = some r) ?_ κ r h
    intro next ih κ r h
    obtain ⟨zh, e, h⟩ := Option.bind_eq_some_iff.1 ((turn ..).symm.trans h)
    rw [Fips204.ML_DSA.Sign_internal.while]
    simp only [e, Option.bind_eq_bind, Option.bind_some]
    cases zh with
    | some a => rw [Fips204.ML_DSA.Sign_internal.while]; exact h
    | none => exact ih _ _ h

theorem ML_DSA.Sign_μ (sk μ rnd M') :
    Fips204.ML_DSA.Sign_μ sk μ rnd = Fips204Second.ML_DSA.Sign_internal sk M' rnd (some μ) := by
  simp only [Fips204.ML_DSA.Sign_μ, Fips204Second.ML_DSA.Sign_internal, skDecode, cast, ExpandA, H,
    ← ML_DSA.Sign_internal.while, bind_pure_comp]
  refine bind_congr fun Â => ?_
  cases Fips204.ML_DSA.Sign_internal.while .. with
  | none => rfl
  | some a =>
    have : a.z.map (·.map fun x => Fips204Second.modPM x.val q) = vals (accepted a).2.1.modPM := by
      ext; simp [vals, val, Response.modPM, accepted]
    simp only [Option.map_eq_map, Option.map_some, modPM, this]
    exact congrArg some (sigEncode _ _ (accepted a).2.2 _)

theorem ML_DSA.Sign_internal (sk M' rnd) :
    Fips204.ML_DSA.Sign_internal sk M' rnd = Fips204Second.ML_DSA.Sign_internal sk M' rnd := by
  simp only [Fips204.ML_DSA.Sign_internal, ML_DSA.Sign_μ (M' := M'), skDecode, BytesToBits, H.bits]; rfl

theorem ML_DSA.Verify_μ (pk μ σ M') :
    Fips204.ML_DSA.Verify_μ pk μ σ = Fips204Second.ML_DSA.Verify_internal pk M' σ (some μ) := by
  simp only [Fips204.ML_DSA.Verify_μ, Fips204Second.ML_DSA.Verify_internal, pkDecode, sigDecode, cast, ExpandA, H,
    SampleInBall, UseHint.vec, norm_R, ← sub_β.1, Int.ofNat_lt, Vector.map_map]
  cases (Fips204Second.sigDecode σ).2.2
  · rfl
  · refine bind_congr (m := Option) fun Â => bind_congr (m := Option) fun c => ?_
    erw [w1Encode]; simp only [NTT, NTTinv]; rfl

theorem ML_DSA.Verify_internal (pk M' σ) :
    Fips204.ML_DSA.Verify_internal pk M' σ = Fips204Second.ML_DSA.Verify_internal pk M' σ := by
  simp only [Fips204.ML_DSA.Verify_internal, ML_DSA.Verify_μ (M' := M'), BytesToBits, H.bits, H]; rfl

/-! ## External functions -/

theorem ML_DSA.KeyGen : Fips204.ML_DSA.KeyGen = Fips204Second.ML_DSA.KeyGen := by
  funext ξ; simp only [Fips204.ML_DSA.KeyGen, ML_DSA.KeyGen_internal]; rfl

omit P in
theorem deterministic : Fips204.deterministic = Fips204Second.deterministic := rfl

theorem ML_DSA.Sign : Fips204.ML_DSA.Sign = Fips204Second.ML_DSA.Sign := by
  funext sk M ctx rnd; simp only [Fips204.ML_DSA.Sign, ML_DSA.Sign_internal]; rfl

theorem ML_DSA.Verify : Fips204.ML_DSA.Verify = Fips204Second.ML_DSA.Verify := by
  funext pk M σ ctx; simp only [Fips204.ML_DSA.Verify, ML_DSA.Verify_internal]; rfl

/-- A pre-hash function of the first text as one of the second, which leaves the order of bits to the caller. -/
def preHash : Fips204.PreHash → PreHash
  | .SHA_256 => .SHA_256
  | .SHA_512 => .SHA_512
  | .SHAKE128 => .SHAKE128
  | .other OID _ Accepts PH => .other OID Accepts PH

omit P in
theorem PreHash.Accepts (PH : Fips204.PreHash) (M) : PH.Accepts M ↔ (preHash PH).Takes M := by
  cases PH <;> rfl

omit P in
theorem SHAKE128 (M) : (Fips204.SHAKE128 M 256 (ℓ := 32)).toList = (Fips204Second.SHAKE128 M 256).toList :=
  (congrArg Vector.toList (wrapBits_eq Fips202.SHAKE128 M 32)).symm.trans (Vector.toList_cast _)

attribute [local irreducible] Fips180.SHA256 Fips180.SHA512 Fips204Second.SHAKE128 Fips204Second.BytesToBits.list
  Fips204Second.ML_DSA.Sign_internal Fips204Second.ML_DSA.Verify_internal

theorem HashML_DSA.Sign (sk M ctx PH rnd h h') :
    Fips204.HashML_DSA.Sign sk M ctx PH rnd h = Fips204Second.HashML_DSA.Sign sk M ctx (preHash PH) rnd h' := by
  cases PH <;> simp only [Fips204.HashML_DSA.Sign, Fips204.PreHash.switch, ML_DSA.Sign_internal, SHAKE128,
    BytesToBits.list] <;> rfl

theorem HashML_DSA.Verify (pk M σ ctx PH h h') :
    Fips204.HashML_DSA.Verify pk M σ ctx PH h = Fips204Second.HashML_DSA.Verify pk M σ ctx (preHash PH) h' := by
  cases PH <;> simp only [Fips204.HashML_DSA.Verify, Fips204.PreHash.switch, ML_DSA.Verify_internal, SHAKE128,
    BytesToBits.list] <;> rfl

theorem LengthChecked : Fips204.LengthChecked = lengthChecked := rfl

end Standards.Fips204Second.Agree
