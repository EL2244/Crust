import Agree.Fips203.Sampling
import Wychelean.KEM.MLKEM.Scheme

/-! FIPS 203, sections 5 to 8, on all inputs on which Algorithm 7 ends. -/
namespace Agree.Fips203
open Standards Standards.Fips203 Wychelean.KEM Wychelean.Utils.Linear

/-- Their parameter set `p`, as ours. -/
@[reducible] def params (p : MLKEM.ParameterSet) : ParameterSet where
  k := MLKEM.k p
  η₁ := MLKEM.η₁ p
  η₂ := MLKEM.η₂
  du := MLKEM.dᵤ p
  dv := MLKEM.dᵥ p
  range := by cases p <;> decide

/-- Table 2. -/
theorem params_agree : params .ML_KEM_512 = ML_KEM_512 ∧ params .ML_KEM_768 = ML_KEM_768 ∧
    params .ML_KEM_1024 = ML_KEM_1024 := ⟨rfl, rfl, rfl⟩

/-! ## Vectors and matrices -/

section
variable {k : Nat}

theorem rq_add (f g) : rq (f + g) = rq f + rq g := rfl
theorem rq_sub (f g) : rq (f - g) = rq f - rq g := rfl
theorem map_rq_add (u v : Vector _ k) : (u + v).map rq = u.map rq + v.map rq := by ext1; simp [rq_add]
theorem map_tq_add (u v : Vector _ k) : (u + v).map tq = u.map tq + v.map tq := by ext1; simp; rfl

/-- Equations 2.12 to 2.14. -/
theorem dot_agrees (u v : Vector MLKEM.Tq k) : tq ⟪u, v⟫ = dot (u.map tq) (v.map tq) := by
  have (l : List MLKEM.Tq) (a) : tq (l.foldl (· + ·) a) = tq a + (l.map tq).sum := by
    induction l generalizing a with
    | nil => exact (Vector.add_zero Fin.add_zero _).symm
    | cons j l ih => exact (ih _).trans (Vector.add_assoc add_assoc ..)
  rw [innerProduct, ← Vector.foldl_toList, this]
  exact (Vector.zero_add zero_add _).trans
    (congrArg List.sum (List.ext_getElem (by simp) (by simp [MultiplyNTTs_agrees])))
theorem mulVec_agrees (A : Mat MLKEM.Tq k k) (u : Vector MLKEM.Tq k) :
    (A * u).map tq = mulVec (A.map (·.map tq)) (u.map tq) := by
  show (A.mulVec u).map tq = _
  ext1; simp [Mat.mulVec, dot_agrees, dot, mulVec]
theorem transposeMulVec_agrees (A : Mat MLKEM.Tq k k) (u : Vector MLKEM.Tq k) :
    (Aᵀ * u).map tq = transposeMulVec (A.map (·.map tq)) (u.map tq) := by
  rw [mulVec_agrees]; simp [Mat.transpose, mulVec, transposeMulVec]

/-- Algorithms 9 and 10 on vectors. -/
theorem map_NTT (u : Vector _ k) : (MLKEM.PolyVector.NTT u).map tq = (u.map rq).map NTT := by
  ext1; simp [MLKEM.PolyVector.NTT, NTT_agrees]
theorem map_NTTinv (u : Vector _ k) : (MLKEM.NTTVector.NTTInv u).map rq = (u.map tq).map NTTinv := by
  ext1; simp [MLKEM.NTTVector.NTTInv, NTTinv_agrees]

theorem foldl_matrix {α : Type} (g : Fin k → Fin k → α) (A : Mat α k k) :
    (List.finRange k).foldl (fun A (i : Fin k) => (List.finRange k).foldl (fun A (j : Fin k) =>
      Mat.set A i j (g i j)) A) A = .ofFn fun i => .ofFn (g i) := by
  ext i hi j hj
  simp only [Vector.getElem_ofFn]
  refine foldl_finRange (fun t (A : Mat α k k) => ∀ i j : Fin k, i < t → A[i][j] = g i j) (by simp)
    (fun t A ih i j _ => ?_) ⟨i, hi⟩ ⟨j, hj⟩ hi
  refine foldl_finRange (fun u (A : Mat α k k) => ∀ i j : Fin k, i < t ∨ i = t ∧ j < u → A[i][j] = g i j)
    (fun i j h => ih i j (by omega)) (fun u A ih i j h => ?_) i j (by omega)
  simp only [Mat.set, dif_yes t.isLt]
  grind

theorem foldl_noise (η σ) (v : Vector _ k) (N : Nat) : (List.finRange k).foldl
    (fun (s : Nat × Vector _ k) (i : Fin k) =>
      (s.1 + 1, s.2.set i (MLKEM.SamplePolyCBD (MLKEM.PRF η σ (.ofNat s.1))))) (N, v) =
      (N + k, .ofFn fun i => MLKEM.SamplePolyCBD (MLKEM.PRF η σ (.ofNat (N + i)))) := by
  have (g : Nat → MLKEM.Polynomial) := foldl_finRange (f := fun s (i : Fin k) => (s.1 + 1, s.2.set i (g s.1)))
    (fun t (s : Nat × Vector _ k) => s.1 = N + t ∧ ∀ i (h : i < k), i < t → s.2[i] = g (N + i)) (s := (N, v))
    (by simp) (by grind)
  obtain ⟨h₁, h₂⟩ := this fun N => MLKEM.SamplePolyCBD (MLKEM.PRF η σ (.ofNat N))
  exact Prod.ext h₁ (Vector.ext fun i hi => (h₂ i hi hi).trans (by rw [Vector.getElem_ofFn]))

theorem noise_agrees (η σ N) : rq (MLKEM.SamplePolyCBD (MLKEM.PRF η σ (.ofNat N))) = noise η (bytes σ) N := by
  rw [SamplePolyCBD_agrees, PRF_agrees]; rfl
end

/-! ## Encodings of polynomials and vectors, as K-PKE composes them -/

theorem bytes_flatten {α β k n} (u : Vector α k) (f : α → Vector UInt8 n) (c : α → β) (g : β → 𝔹 n)
    (e : ∀ x, bytes (f x) = g (c x)) {m} (h) :
    bytes ((u.map f).flatten.cast (m := m) h) = ((u.map c).flatMap g).cast h := by
  subst h
  simp only [bytes, Vector.cast_rfl, Vector.map_flatten, Vector.flatMap_def, Vector.map_map] at e ⊢
  exact congrArg (fun f => (u.map f).flatten) (funext e)

section
variable {d : Nat} [Modulus d (2 ^ d)] {k : MLKEM.K}

theorem encode (f h h') : bytes (MLKEM.ByteEncode d (MLKEM.Polynomial.Compress d f h).coeffs h') =
    ByteEncode d ((rq f).map (Compress d)) :=
  ByteEncode_agrees _ _ (fun _ => (congrArg ZMod.val (Vector.getElem_ofFn ..)).trans
    ((Compress_agrees _ h).trans (congrArg Fin.val (Vector.getElem_map ..).symm))) h'

theorem decode (B : Vector UInt8 (32 * d)) (h h') : rq (MLKEM.Polynomial.Decompress d ⟨MLKEM.ByteDecode B h⟩ h') =
    (ByteDecode d (bytes B)).map (Decompress d) :=
  Vector.ext fun i hi => (Vector.getElem_ofFn ..).trans
    ((Decompress_agrees _ _ (ByteDecode_agrees B h ⟨i, hi⟩) h').trans (Vector.getElem_map ..).symm)

theorem encode_vec (u h h') : bytes (MLKEM.PolyVector.ByteEncode (k := k) d (MLKEM.PolyVector.Compress d u h) h') =
    ByteEncode.vec d ((u.map rq).map (·.map (Compress d))) := by
  simp only [MLKEM.PolyVector.ByteEncode, MLKEM.PolyVector.Compress, Vector.map_map]
  exact bytes_flatten _ _ _ _ (fun f => encode f h h') _

theorem decode_vec (B : Vector UInt8 (32 * d * k)) (h h') : (MLKEM.PolyVector.Decompress d
    (MLKEM.PolyVector.ByteDecode d B h) h').map rq = (ByteDecode.vec d (bytes B)).map (·.map (Decompress d)) := by
  ext1 j hj
  simp only [MLKEM.PolyVector.Decompress, MLKEM.PolyVector.ByteDecode, ByteDecode.vec, Vector.getElem_map,
    Vector.getElem_ofFn, decode]
  rw [slice_agrees]

theorem encode12 (u) : bytes (MLKEM.ByteEncode₁₂ (k := k) u) = ByteEncode.vec 12 (u.map tq) :=
  bytes_flatten _ _ _ _ (fun _ => ByteEncode_agrees (m := q) _ _ (fun _ => rfl) _) _

theorem decode12 (B : Vector UInt8 (384 * k)) : (MLKEM.ByteDecode₁₂ B).map tq = ByteDecode.vec 12 (bytes B) := by
  have (B : Vector UInt8 (32 * 12)) (h) : tq ⟨MLKEM.ByteDecode B h⟩ = ByteDecode 12 (bytes B) :=
    Vector.ext fun i hi => Fin.ext (ByteDecode_agrees (m := q) B h ⟨i, hi⟩)
  ext1 j hj
  simp only [MLKEM.ByteDecode₁₂, ByteDecode.vec, Vector.getElem_map, Vector.getElem_ofFn, this]
  rw [slice_agrees]
end

variable (p : MLKEM.ParameterSet)

theorem expand_agrees {ρ : Vector UInt8 32} {Â} (h : expand (P := params p) (bytes ρ) = some Â) :
    Vector.map (Vector.map tq) (.ofFn fun i : Fin (MLKEM.k p) => .ofFn fun j : Fin (MLKEM.k p) =>
      MLKEM.SampleNTT (ρ.append #v[.ofNat j, .ofNat i])) = Â := by
  ext1 i hi; ext1 j hj
  simp only [Vector.getElem_map, Vector.getElem_ofFn]
  refine SampleNTT_agrees _ _ (.trans (congrArg _ ?_) ((expand_eq_some (P := params p) ..).1 h ⟨i, hi⟩ ⟨j, hj⟩))
  exact (bytes_append ..).trans (by simp [bytes]; rfl)

/-! ## K-PKE -/

attribute [local irreducible] NTT NTTinv MultiplyNTTs SamplePolyCBD ByteEncode ByteDecode SHA3_256 SHA3_512
  Standards.Fips203.SHAKE256

instance : Modulus (MLKEM.dᵤ p) (2 ^ MLKEM.dᵤ p) := ⟨by cases p <;> decide⟩
instance : Modulus (MLKEM.dᵥ p) (2 ^ MLKEM.dᵥ p) := ⟨by cases p <;> decide⟩

/-- Their ciphertexts and decapsulation keys, whose lengths are written as sums, as ours. -/
abbrev ct (c : Vector UInt8 (MLKEM.ctLen p)) : 𝔹 (32 * ((params p).du * (params p).k + (params p).dv)) :=
  (bytes c).cast (by cases p <;> rfl)
abbrev key (dk : Vector UInt8 (MLKEM.dkLen p)) : 𝔹 (768 * (params p).k + 96) := (bytes dk).cast (by cases p <;> rfl)

theorem fst_G {n} (s : Vector UInt8 n) : bytes (MLKEM.G s).1 = (G (bytes s)).1 := congrArg Prod.fst (G_agrees s)
theorem snd_G {n} (s : Vector UInt8 n) : bytes (MLKEM.G s).2 = (G (bytes s)).2 := congrArg Prod.snd (G_agrees s)

/-- Algorithm 13, for every seed on which Algorithm 7 ends. -/
theorem K_PKE.KeyGen_agrees (d x) (h : K_PKE.KeyGen (P := params p) (bytes d) = some x) :
    (MLKEM.K_PKE.KeyGen p d).map bytes bytes = x := by
  obtain ⟨Â, hA, rfl⟩ := Option.map_eq_some_iff.1 ((KeyGen_eq (P := params p) _).symm.trans h)
  have e : (bytes (d.append #v[.ofNat (MLKEM.k p)])).toList = (bytes d).toList ++ [.ofNat 8 (MLKEM.k p)] := by
    rw [toList_append]; simp [bytes]; rfl
  simp only [MLKEM.K_PKE.KeyGen, forIn'_finRange, forIn_finRange, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, Nat.cast, NatCast.natCast, foldl_matrix, foldl_noise, Nat.zero_add, Prod.map, append, encode12,
    map_tq_add, mulVec_agrees, map_NTT]
  rw [expand_agrees p (by rwa [fst_G, e])]
  simp only [Vector.map_ofFn, Function.comp_def, noise_agrees, fst_G, snd_G, e]
  rfl

/-- Algorithm 14, for every key, message and seed on which Algorithm 7 ends. -/
theorem K_PKE.Encrypt_agrees (ek m r c) (h : K_PKE.Encrypt (P := params p) (bytes ek) (bytes m) (bytes r) = some c) :
    ct p (MLKEM.K_PKE.Encrypt p ek m r) = c := by
  obtain ⟨Â, hA, rfl⟩ := Option.map_eq_some_iff.1 ((Encrypt_eq (P := params p) ..).symm.trans h)
  simp only [MLKEM.K_PKE.Encrypt, forIn'_finRange, forIn_finRange, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, Nat.cast, NatCast.natCast, foldl_matrix, foldl_noise, Nat.zero_add, ← Nat.two_mul, ct, append, encode,
    encode_vec, map_rq_add, rq_add, map_NTTinv, NTTinv_agrees, transposeMulVec_agrees, dot_agrees, map_NTT, decode,
    decode12]
  rw [expand_agrees p (by rwa [slice_agrees]), slice_agrees]
  simp only [Vector.map_ofFn, Function.comp_def, noise_agrees]
  rfl

/-- Algorithm 15, for every key and ciphertext. -/
theorem K_PKE.Decrypt_agrees (dk c) :
    bytes (MLKEM.K_PKE.Decrypt p dk c) = K_PKE.Decrypt (P := params p) (bytes dk) (ct p c) := by
  refine (encode _ _ (by decide)).trans ?_
  simp only [rq_sub, NTTinv_agrees, dot_agrees, map_NTT, decode, decode_vec, decode12]
  rw [slice_agrees _ _ _ _ _ ⟨rfl, by simp⟩, slice_agrees _ _ _ _ _ ⟨rfl, by simp⟩]
  rfl

/-! ## ML-KEM -/

/-- Steps 1 to 4 of Algorithm 18. -/
theorem unpack_agrees (dk : Vector UInt8 (MLKEM.dkLen p)) : let x : MLKEM.Dk p := Wychelean.unpack dk
    let k := (params p).k
    bytes x.pke = slice (key p dk) 0 (384 * k) ∧ bytes x.ek = slice (key p dk) (384 * k) (768 * k + 32) ∧
      bytes x.h = slice (key p dk) (768 * k + 32) (768 * k + 64) ∧
      bytes x.z = slice (key p dk) (768 * k + 64) (768 * k + 96) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext1 <;> simp [Wychelean.unpack, Wychelean.split, Wychelean.slice, slice] <;>
    congr 2 <;> cases p <;> rfl

/-- Algorithm 16, for all seeds on which Algorithm 7 ends. -/
theorem KeyGen_internal_agrees (d z x) (h : ML_KEM.KeyGen_internal (P := params p) (bytes d) (bytes z) = some x) :
    (MLKEM.Internal.KeyGen p d z).map bytes (key p) = x := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1
    (by simpa only [ML_KEM.KeyGen_internal, bind_pure_comp, Option.map_eq_map] using h)
  simp only [MLKEM.Internal.KeyGen, ← K_PKE.KeyGen_agrees p d y hy, Prod.map, key, Wychelean.pack, append, H_agrees]

/-- Algorithm 17, for every key and message on which Algorithm 7 ends. -/
theorem Encaps_internal_agrees (ek m x) (h : ML_KEM.Encaps_internal (P := params p) (bytes ek) (bytes m) = some x) :
    (MLKEM.Internal.Encaps p ek m).map bytes (ct p) = x := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1
    (by simpa only [ML_KEM.Encaps_internal, bind_pure_comp, Option.map_eq_map] using h)
  simp only [← H_agrees, ← toList_append, ← snd_G, ← fst_G] at hc ⊢
  exact congrArg (_, ·) (K_PKE.Encrypt_agrees p _ _ _ c hc)

/-- Algorithm 18, for every key and ciphertext on which Algorithm 7 ends. -/
theorem Decaps_internal_agrees (dk c K) (h : ML_KEM.Decaps_internal (P := params p) (key p dk) (ct p c) = some K) :
    bytes (MLKEM.Internal.Decaps p dk c) = K := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := unpack_agrees p dk
  simp only [ML_KEM.Decaps_internal, ← e₁, ← e₂, ← e₃, ← e₄, ← K_PKE.Decrypt_agrees, Vector.toList_cast,
    ← toList_append, ← G_agrees, ← J_agrees, Prod.map] at h
  obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain rfl := K_PKE.Encrypt_agrees p _ _ _ c' hc
  simp only [ct, ne_eq, Vector.cast_eq_cast, Vector.cast_rfl, bytes_inj, ← apply_ite] at h
  exact Option.some.inj h

/-- 7.2, for every string of the length of a key. -/
theorem EncapsulationKeyCheck_agrees (ek : Vector UInt8 (MLKEM.ekLen p)) :
    EncapsulationKeyCheck (P := params p) (bytes ek) =
      if MLKEM.Encaps.KeyCheck p ek then some (bytes ek) else none := by
  have e : first (384 * (params p).k + 32) (bytes ek).toList = bytes ek := by ext1; simp
  simp only [EncapsulationKeyCheck, MLKEM.Encaps.KeyCheck, e, decide_eq_true_eq, ← bytes_inj, encode12, decode12]
  rw [dif_no (by simp; rfl), ite_not, slice_agrees]

/-- 7.3, for every string of the length of a key. -/
theorem DecapsulationKeyCheck_agrees (dk : Vector UInt8 (MLKEM.dkLen p)) :
    DecapsulationKeyCheck (P := params p) (key p dk) =
      if MLKEM.Decaps.KeyCheck p dk then some (key p dk) else none := by
  have e : first _ (key p dk).toList = key p dk := by ext1; simp
  obtain ⟨-, e₂, e₃, -⟩ := unpack_agrees p dk
  simp only [DecapsulationKeyCheck, MLKEM.Decaps.KeyCheck, e, decide_eq_true_eq, ← bytes_inj, H_agrees, e₂, e₃]
  rw [dif_no (by simp), ite_not]

/-- Algorithm 19, where Algorithm 7 ends, as for Algorithms 20 and 21. Theirs takes random bytes that are not NULL. -/
theorem KeyGen_agrees (d z x) (h : ML_KEM.KeyGen (P := params p) (some (bytes d)) (some (bytes z)) = some (some x)) :
    (MLKEM.KeyGen p d z).map bytes (key p) = x := by
  obtain ⟨_, hx, ⟨⟩⟩ := Option.map_eq_some_iff.1
    (by simpa only [ML_KEM.KeyGen, bind_pure_comp, Option.map_eq_map] using h)
  exact KeyGen_internal_agrees p _ _ _ hx

/-- Algorithm 20. Theirs includes the check of 7.2. -/
theorem Encaps_agrees (ek m x checked)
    (h : ML_KEM.Encaps (P := params p) (bytes ek) (some (bytes m)) checked = some (some x)) :
    (MLKEM.Encaps p ek m).map (·.map bytes (ct p)) = some x := by
  obtain ⟨_, hx, ⟨⟩⟩ := Option.map_eq_some_iff.1
    (by simpa only [ML_KEM.Encaps, bind_pure_comp, Option.map_eq_map] using h)
  rw [EncapsulationKeyCheck_agrees, Option.ite_none_right_eq_some] at checked
  rw [MLKEM.Encaps, if_yes checked.1, Option.map_some, Encaps_internal_agrees p _ _ _ hx]
theorem Encaps_refuses (ek m) (h : EncapsulationKeyCheck (P := params p) (bytes ek).toList = none) :
    MLKEM.Encaps p ek m = none := by
  rw [EncapsulationKeyCheck_agrees] at h
  rw [MLKEM.Encaps]; split <;> simp_all

/-- Algorithm 21. Theirs includes the check of 7.3. -/
theorem Decaps_agrees (dk c K checked) (h : ML_KEM.Decaps (P := params p) (key p dk) (ct p c) checked = some K) :
    (MLKEM.Decaps p dk c).map bytes = some K := by
  rw [DecapsulationKeyCheck_agrees, Option.ite_none_right_eq_some] at checked
  rw [MLKEM.Decaps, if_yes checked.1, Option.map_some,
    Decaps_internal_agrees p dk c K (by simpa only [ML_KEM.Decaps, bind_pure] using h)]
theorem Decaps_refuses (dk c) (h : DecapsulationKeyCheck (P := params p) (key p dk).toList = none) :
    MLKEM.Decaps p dk c = none := by
  rw [DecapsulationKeyCheck_agrees] at h
  rw [MLKEM.Decaps]; split <;> simp_all

end Agree.Fips203
