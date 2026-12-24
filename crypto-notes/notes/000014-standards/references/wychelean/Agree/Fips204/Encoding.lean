import Standards.Fips204.Lemmas
import Wychelean.Signatures.MLDSA.Encode
import Agree.Bytes
import Agree.Loops

/-! FIPS 204, 2.3, 2.4, 4, 7.1 and 7.2. Their polynomials are structures around the vector of coefficients, and their
`ZMod q` is our `Z q`. Their encodings have no preconditions, and the theorems carry ours. -/
namespace Agree.Fips204
open Standards Standards.Fips204 Wychelean.Signatures

/-! ## Rings and notation -/

section
variable {α : Type} {m n : Nat}

/-- Their elements of `R_q` and `T_q`, vectors over `R` and `R₂`, and matrices over `T_q`, as ours. -/
def rq (w : MLDSA.Rq) : Rq := w.coeffs
def tq (w : MLDSA.Tq) : Tq := w.coeffs
def polys (v : Vector (MLDSA.Polynomial α) m) : Vector (Vector α 256) m := v.map (·.coeffs)
def rows (Â : Vector (Vector MLDSA.Tq n) m) : Vector (Vector Tq n) m := Â.map (·.map tq)

@[simp] theorem getElem_polys (v : Vector (MLDSA.Polynomial α) m) (i : Nat) (h : i < m) :
    (polys v)[i] = v[i].coeffs := by simp [polys]

/-- 2.3 and Table 1. -/
theorem constants : MLDSA.q = q ∧ MLDSA.ζ = ζ mod q ∧ MLDSA.d = d := ⟨rfl, rfl, rfl⟩

theorem bitlen_eq : MLDSA.bitlen = bitlen := rfl

/-- 2.3, for every integer and positive modulus. -/
theorem modPM_eq (x : Int) (a : Nat) [NeZero a] : MLDSA.ModPM.modPM x a = x mod± a := by
  have := Int.emod_nonneg x (b := a) (by simpa using NeZero.ne a)
  simp only [MLDSA.ModPM.modPM, modPM, val_mod]; grind

/-- 2.3, on vectors over `R_q`. -/
theorem modPM_vec (v : Vector MLDSA.Rq m) (a : Nat) [NeZero a] :
    polys (MLDSA.ModPM.modPM v a) = (v.map rq).map (·.map (·.val mod± a)) := by
  ext1; simp only [MLDSA.ModPM.modPM, getElem_polys, Vector.getElem_map, ← modPM_eq]; rfl

/-- 2.3, on vectors over `R` and `R_q`. -/
theorem normR (v : Vector MLDSA.R m) : MLDSA.InfNorm.norm v = ‖polys v‖∞ := by
  simp only [MLDSA.InfNorm.norm, InfinityNorm.norm, polys, Vector.foldl_map]
theorem normRq (v : Vector MLDSA.Rq m) : MLDSA.InfNorm.norm v = ‖v.map rq‖∞ := by
  simp only [MLDSA.InfNorm.norm, InfinityNorm.norm, rq, Vector.foldl_map, ← modPM_eq]; rfl

/-- 2.4.1, the type cast to `R_q`. -/
theorem cast_eq (w : MLDSA.R) : rq w = R.cast w.coeffs := Vector.map_congr_left fun x _ => Fin.ext (by
  have := ZMod.val_intCast (n := q) x; simp only [val_mod, ← this]; rfl)
theorem cast_vec (v : Vector MLDSA.R m) : (v : Vector MLDSA.Rq m).map rq = Fips204.cast (polys v) := by
  ext1; simp [Fips204.cast, ← cast_eq]

/-- 2.4, sums, differences, negatives and multiples of vectors. -/
theorem add_vec (v w : Vector MLDSA.Rq m) : (v + w).map rq = v.map rq + w.map rq := by ext1; simp; rfl
theorem sub_vec (v w : Vector MLDSA.Rq m) : (v - w).map rq = v.map rq - w.map rq := by ext1; simp; rfl
theorem neg_vec (v : Vector MLDSA.Rq m) : (-v).map rq = -v.map rq := by ext1; simp; rfl
theorem sub_ntt (v w : Vector MLDSA.Tq m) : (v - w).map tq = v.map tq - w.map tq := by ext1; simp; rfl
theorem mul_vec (v : Vector MLDSA.R m) (c : Int) : polys (v * c) = (polys v).map (·.map (· * c)) := by
  ext1; simp [HMul.hMul, MLDSA.Polynomial.map]
end

/-! ## Parameter sets -/

/-- Their parameter set as ours. -/
@[reducible] def params (p : MLDSA.ParameterSet) : ParameterSet where
  τ := MLDSA.τ p
  lam := MLDSA.«λ» p
  γ₁ := MLDSA.γ₁ p
  γ₂ := MLDSA.γ₂ p
  k := MLDSA.k p
  ℓ := MLDSA.ℓ p
  η := MLDSA.η p
  ω := MLDSA.ω p
  range := by cases p <;> decide

/-- Table 1. -/
theorem params_eq : params .ML_DSA_44 = ML_DSA_44 ∧ params .ML_DSA_65 = ML_DSA_65 ∧ params .ML_DSA_87 = ML_DSA_87 :=
  ⟨rfl, rfl, rfl⟩

variable (p : MLDSA.ParameterSet)

/-- `β` and the lengths of keys and signatures. -/
theorem lengths : MLDSA.β p = β (P := params p) ∧ 𝔹 (MLDSA.pkLen p) = PublicKey (P := params p) ∧
    𝔹 (MLDSA.skLen p) = PrivateKey (P := params p) ∧ 𝔹 (MLDSA.sigLen p) = Signature (P := params p) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## Algorithms 9 to 21 -/

/-- Algorithms 9 to 11, on all inputs. -/
theorem integerToBits (x α : Nat) : MLDSA.IntegerToBits x α = IntegerToBits x α := by
  have (x : Nat) : Bool.ofNat (x % 2) = decide (x % 2 = 1) := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
  simp only [MLDSA.IntegerToBits, IntegerToBits, forIn'_finRange, this]

theorem bitsToInteger {α} (y : Vector Bool α) : MLDSA.BitsToInteger y = BitsToInteger y := by
  simp only [MLDSA.BitsToInteger, BitsToInteger, forIn'_between α rfl]

theorem integerToBytes (x α : Nat) : bytes (MLDSA.IntegerToBytes x α) = IntegerToBytes x α := by
  simp only [MLDSA.IntegerToBytes, IntegerToBytes, forIn'_finRange, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, show (0 : 𝔹 α) = bytes (.replicate α 0) by ext1; simp [bytes]]
  refine (congrArg Prod.fst (List.foldl_hom (Prod.map bytes id) fun s i => ?_)).symm
  simp only [bytes, Prod.map, Vector.map_set, id]
  congr; ext; simp; omega

/-- Algorithm 12, for strings of whole bytes. -/
theorem bitsToBytes {n} (y : Vector Bool (8 * n)) :
    (bytes (Wychelean.bitsToBytes y)).toList = (BitsToBytes y).toList := by
  rw [Agree.bitsToBytes, BitsToBytes_eq, Vector.toList_cast]

/-- Algorithm 13, for all byte strings. -/
theorem bytesToBits {n} (z : Vector UInt8 n) : (Wychelean.bytesToBits z).toList = (BytesToBits (bytes z)).toList := by
  rw [Agree.bytesToBits, BytesToBits_eq]

/-- Algorithm 14, for all bytes. -/
theorem coeffFromThreeBytes (b₀ b₁ b₂ : UInt8) :
    MLDSA.CoeffFromThreeBytes b₀ b₁ b₂ = CoeffFromThreeBytes b₀.toBitVec b₁.toBitVec b₂.toBitVec := by
  have cast (x : Nat) (h : x < q) : (x : ZMod q) = (⟨x, h⟩ : Z q) := Fin.ext (ZMod.val_cast_of_lt h)
  simp only [MLDSA.CoeffFromThreeBytes, CoeffFromThreeBytes, ← cast]
  rfl

/-- Algorithm 15, for every half byte. -/
theorem coeffFromHalfByte (b : Fin 16) : MLDSA.CoeffFromHalfByte p b = CoeffFromHalfByte (P := params p) b := by
  simp only [MLDSA.CoeffFromHalfByte, CoeffFromHalfByte, Fin.lt_def]; rfl

theorem pack_eq {c} (w : MLDSA.R) (f : Int → Vector Bool c) (h h') : bytes (n := 32 * c) (Wychelean.bitsToBytes
    ((Vector.ofFn fun i : Fin 256 => f w[i]).flatten.cast h)) = (BitsToBytes (w.coeffs.flatMap f)).cast h' := by
  ext i hi j hj
  simp [Agree.bitsToBytes, getElem_bytesOfBitsLsb, getElem_BitsToBytes, show 8 * i + j < 256 * c by omega,
    Vector.getElem_flatMap]
  rfl

theorem unpack_eq {c} (v : Vector UInt8 (32 * c)) (h) (i : Fin 256) :
    ((Wychelean.bytesToBits v).cast h).unflatten[i.val] =
      .ofFn fun j : Fin c => (BytesToBits (bytes v))[i.val * c + j]'(bit_lt (bytes v) i j) := by
  ext1; simp [Vector.unflatten, Wychelean.bytesToBits, ← BitVec.getLsbD_eq_getElem]

/-- Algorithms 16 and 17, for coefficients in range. -/
theorem simpleBitPack (w : MLDSA.R) (b h) : bytes (MLDSA.SimpleBitPack w b) = SimpleBitPack w.coeffs b h := by
  simp only [MLDSA.SimpleBitPack, SimpleBitPack, integerToBits]
  exact pack_eq _ (fun x => IntegerToBits x.toNat _) ..

theorem bitPack (w : MLDSA.R) (a b h) : bytes (MLDSA.BitPack w a b) = BitPack w.coeffs a b h := by
  simp only [MLDSA.BitPack, BitPack, integerToBits]
  exact pack_eq _ (fun x => IntegerToBits (b - x).toNat _) ..

/-- Algorithms 18 and 19, for all strings of the right length. -/
theorem simpleBitUnpack {n} (v : Vector UInt8 n) (b h) :
    (MLDSA.SimpleBitUnpack v b h).coeffs = SimpleBitUnpack b ((bytes v).cast h) := by
  subst h; simp only [MLDSA.SimpleBitUnpack, bitsToInteger, Fin.getElem_fin, unpack_eq]; rfl

theorem bitUnpack {n} (v : Vector UInt8 n) (a b h) :
    (MLDSA.BitUnpack v a b h).coeffs = BitUnpack a b ((bytes v).cast h) := by
  subst h; simp only [MLDSA.BitUnpack, bitsToInteger, Fin.getElem_fin, unpack_eq]; rfl

/-- Algorithm 20, for every hint with at most `ω` ones. -/
theorem hintBitPack (h hh) : bytes (MLDSA.HintBitPack p h) = HintBitPack (P := params p) (polys h) hh := by
  simp only [MLDSA.HintBitPack, HintBitPack, forIn'_finRange, ite_pure_yield, List.forIn_pure_yield_eq_foldl,
    bind_pure_comp, map_pure, Id.run_pure]
  let φ (s : Vector UInt8 (MLDSA.ω p + MLDSA.k p) × Nat) := (bytes s.1, s.2)
  refine congrArg (·.1) ((List.foldl_hom φ fun s i => ?_).symm.trans (congrArg (List.foldl _ · _) ?_))
  · rw [List.foldl_hom φ (init := s) (g₁ := fun s (j : Fin 256) => if h[i.val][j.val] ≠ 0 then
      (s.1.setIfInBounds s.2 (.ofNat j), s.2 + 1) else (s.1, s.2)) fun s j => ?_]
    · simp only [φ, bytes, Vector.map_set]; rfl
    · simp only [apply_ite φ, Fin.getElem_fin, getElem_polys]
      exact ite_congr rfl (fun _ => by simp [φ, bytes]) fun _ => rfl
  · simp [φ, bytes]; rfl

/-- A loop that returns `⊥` early, whose state is `r`, mirrors one in `Option`, whose result is `x`. -/
inductive Mirrors {σ β : Type} : (r : Option (Option β) × σ) → (x : Option σ) → Prop
  | refused t : Mirrors (some none, t) none
  | passed s : Mirrors (none, s) (some s)

theorem Mirrors.forIn {σ β ι} (l : List ι) {f : ι → _ → Id (ForInStep (Option (Option β) × σ))}
    {g : ι → σ → Option (ForInStep σ)} (s : σ) (h : ∀ i s, match g i s with
      | none => ∃ t, f i (none, s) = .done (some none, t)
      | some r => ∃ s', r = .yield s' ∧ f i (none, s) = .yield (none, s')) :
    Mirrors (forIn (m := Id) l (none, s) f) (forIn l s g) := by
  induction l generalizing s with
  | nil => exact .passed s
  | cons i l ih =>
    have := h i s
    rw [List.forIn_cons, List.forIn_cons]
    cases e : g i s <;> simp only [e] at this
    · obtain ⟨t, this⟩ := this; rw [this]; exact .refused t
    · obtain ⟨t, rfl, this⟩ := this; rw [this]; exact ih _

theorem Mirrors.bind {σ β γ} {r : Id _} {x} (h : Mirrors (β := β) r x) {K : _ → Id (Option β)} {L : σ → Option γ}
    {ψ : β → γ} (refused : ∀ t, K (some none, t) = none) (passed : ∀ s, (K (none, s)).map ψ = L s) :
    (r >>= K).run.map ψ = x >>= L := by
  cases h
  · exact congrArg _ (refused _)
  · exact passed _

theorem hintWhile {β} [ParameterSet] (y : 𝔹 (ω + k)) (i : Fin k) (hy First h Index)
    (F : Unit → _ → Id (ForInStep (Option (Option β) × _)))
    (hF : ∀ h Index, F () (none, h, Index) = if _ : Index < y[ω + i.val].toNat then
      if Index > First ∧ y[Index - 1].toNat ≥ y[Index].toNat then pure (.done (some none, h, Index))
      else pure (.yield (none, h.set i (h[i].set y[Index].toNat 1), Index + 1)) else pure (.done (none, h, Index))) :
    Mirrors (forIn (m := Id) Lean.Loop.mk (none, h, Index) F) (HintBitUnpack.while y i hy First h Index) := by
  fun_induction HintBitUnpack.while y i hy First h Index with
  | case1 h _ lt c => rw [while_done ((hF ..).trans ((dif_yes lt ..).trans (if_yes c ..)))]; exact .refused _
  | case2 h _ lt c _ ih => rw [while_yield ((hF ..).trans ((dif_yes lt ..).trans (if_no c ..)))]; exact ih
  | case3 h _ lt => rw [while_done ((hF ..).trans (dif_no lt ..))]; exact .passed _

/-- Algorithm 21, for every string of `ω + k` bytes, refusals included. -/
theorem hintBitUnpack (y) : (MLDSA.HintBitUnpack p y).map polys = HintBitUnpack (P := params p) (bytes y) := by
  have := (params p).range
  simp only [MLDSA.HintBitUnpack, HintBitUnpack, forIn'_finRange, ω]
  refine (Mirrors.forIn _ (0, 0) fun i s => ?_).bind (fun _ => rfl) fun s => ?_
  · simp only [getElem_bytes, UInt8.toNat_toBitVec]
    by_cases c : y[MLDSA.ω p + i.val].toNat < s.2 ∨ y[MLDSA.ω p + i.val].toNat > MLDSA.ω p
    · simp only [dif_yes c]; exact ⟨_, rfl⟩
    · simp only [dif_no c]
      generalize e : forIn (m := Id) Lean.Loop.mk _ _ = r
      have : Mirrors r _ := e ▸ @hintWhile _ (params p) (bytes y) i (by simp [ω]; omega) s.2 s.1 s.2 _ fun h t => by
        simp only [getElem_bytes, UInt8.toNat_toBitVec]
        refine dite_congr rfl (fun _ => ?_) fun _ => rfl
        have (v : R₂) (b : UInt8) : v.setIfInBounds b.toNat true = v.set b.toNat true b.toNat_lt := by
          ext1; simp [Vector.getElem_set, Vector.getElem_setIfInBounds]
        by_cases t > s.2 <;> simp [*, Wychelean.Utils.Linear.Mat.set, UInt8.le_iff_toNat_le]
      generalize HintBitUnpack.while (P := params p) .. = x at this
      cases this
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl, rfl⟩
  · simp only [forIn'_between _ (Nat.sub_add_cancel (show 0 < MLDSA.ω p from this.2.2.2.2.2.1)).symm]
    refine (Mirrors.forIn _ () fun i _ => ?_).bind (fun _ => rfl) fun _ => congrArg some (by ext1; simp)
    simp only [getElem_bytes, ne_eq, ← UInt8.toBitVec_inj, show UInt8.toBitVec 0 = 0 from rfl]
    split_ifs
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl⟩

/-! ## Algorithms 22 to 28 -/

section
variable {m r : Nat} {v : Vector UInt8 m} {V : 𝔹 m}

theorem bytes_cast (e : bytes v = V) (h : m = r) : bytes (v.cast h) = V.cast h := by subst h; exact e

theorem append_eq {w : Vector UInt8 r} {W} (e : bytes v = V) (e' : bytes w = W) : bytes (v.append w) = V ++ W :=
  e ▸ e' ▸ bytes_append v w

theorem split_eq (e : bytes v = V) {a b} (h) :
    bytes (Wychelean.split v a b h).1 = (split a b V h).1 ∧ bytes (Wychelean.split v a b h).2 = (split a b V h).2 := by
  constructor <;> ext1 <;> simp [← e, Wychelean.split, Wychelean.slice]

theorem packs {Q : R → Prop} (f : (x : R) → Q x → 𝔹 r) {g} (e : ∀ (x : MLDSA.R) hx, bytes (g x) = f x.coeffs hx)
    {w : Vector MLDSA.R m} (h : ∀ i : Fin m, Q (polys w)[i]) :
    bytes (w.map g).flatten = (Vector.ofFn fun i => f (polys w)[i] (h i)).flatten :=
  Vector.map_flatten.trans (congrArg _ (Vector.ext fun i hi => by
    rw [Vector.getElem_ofFn]; simpa [bytes] using e w[i] (by simpa using h ⟨i, hi⟩)))

theorem unpacks {z : Vector UInt8 (m * r)} {Z} (e : bytes z = Z) {g : _ → MLDSA.R} {f : 𝔹 r → R}
    (h : ∀ v, (g v).coeffs = f (bytes v)) : polys (z.unflatten.map g) = .ofFn fun i => f (parts m r Z)[i] := by
  ext1; simp only [getElem_polys, Vector.getElem_map, h, Vector.getElem_ofFn, ← e]
  congr; ext1; simp [Vector.unflatten]
end

/-- Algorithms 22, 24, 26 and 28, for coefficients and hints in the ranges of the text. -/
theorem pkEncode_eq (ρ t₁ h) :
    bytes (MLDSA.pkEncode p ρ t₁) = pkEncode (P := params p) (bytes ρ) (polys t₁) h :=
  bytes_cast (append_eq rfl (packs (SimpleBitPack · _ ·) (simpleBitPack · _) h)) (MLDSA.Bounds.pkLayout p).symm

theorem skEncode_eq (ρ K tr s₁ s₂ t₀ h) : bytes (MLDSA.skEncode p ρ K tr s₁ s₂ t₀) =
    skEncode (P := params p) (bytes ρ) (bytes K) (bytes tr) (polys s₁) (polys s₂) (polys t₀) h :=
  bytes_cast (append_eq (append_eq (append_eq (append_eq (append_eq rfl rfl) rfl)
    (packs (BitPack · _ _ ·) (bitPack · _ _) h.1)) (packs (BitPack · _ _ ·) (bitPack · _ _) h.2.1))
    (packs (BitPack · (2 ^ (d - 1) - 1) (2 ^ (d - 1)) ·) (bitPack · _ _) h.2.2)) (MLDSA.Bounds.skLayout p).symm

theorem sigEncode_eq (c z h hz) :
    bytes (MLDSA.sigEncode p c z h) = sigEncode (P := params p) (bytes c) (polys z) (polys h) hz :=
  bytes_cast (append_eq (append_eq rfl (packs (BitPack · _ _ ·) (bitPack · _ _) hz.1)) (hintBitPack _ _ hz.2))
    (MLDSA.Bounds.sigLayout p).symm

theorem w1Encode_eq (w₁ h) : bytes (MLDSA.w1Encode p w₁) = w1Encode (P := params p) (polys w₁) h :=
  bytes_cast (packs (SimpleBitPack · _ ·) (simpleBitPack · _) h) (by cases p <;> rfl)

/-- Algorithms 23, 25 and 27, on all strings of the right lengths. -/
theorem pkDecode_eq (pk) : pkDecode (P := params p) (bytes pk) =
    let (ρ, t₁) := MLDSA.pkDecode p pk
    (bytes ρ, polys t₁) :=
  have e := split_eq (bytes_cast (v := pk) rfl (MLDSA.Bounds.pkLayout p)) rfl
  (Prod.ext e.1 (unpacks e.2 fun _ => simpleBitUnpack ..)).symm

theorem skDecode_eq (sk) : skDecode (P := params p) (bytes sk) =
    let (ρ, K, tr, s₁, s₂, t₀) := MLDSA.skDecode p sk
    (bytes ρ, bytes K, bytes tr, polys s₁, polys s₂, polys t₀) :=
  have w := split_eq (bytes_cast (v := sk) rfl (MLDSA.Bounds.skLayout p)) rfl
  have z := split_eq w.1 rfl
  have y := split_eq z.1 rfl
  have tr := split_eq y.1 rfl
  have K := split_eq tr.1 rfl
  (Prod.ext K.1 (Prod.ext K.2 (Prod.ext tr.2 (Prod.ext (unpacks y.2 fun _ => bitUnpack ..)
    (Prod.ext (unpacks z.2 fun _ => bitUnpack ..) (unpacks w.2 fun _ => bitUnpack ..)))))).symm

theorem sigDecode_eq (σ) : sigDecode (P := params p) (bytes σ) =
    let (c, z, h) := MLDSA.sigDecode p σ
    (bytes c, polys z, h.map polys) :=
  have y := split_eq (bytes_cast (v := σ) rfl (MLDSA.Bounds.sigLayout p)) rfl
  have x := split_eq y.1 rfl
  (Prod.ext x.1 (Prod.ext (unpacks x.2 fun _ => bitUnpack ..)
    ((hintBitUnpack ..).trans (congrArg (HintBitUnpack (P := params p)) y.2)))).symm

end Agree.Fips204
