import Agree.Fips203.Sampling

/-! FIPS 203: the definitions of the library agree with SymCrypt's on all inputs on which Algorithm 7 ends. -/
namespace Agree.Fips203
open Standards Standards.Fips203 Aeneas
open private foldl_counter from Standards.Fips203.Lemmas

/-- The outside parameter set `p` as one of the library. -/
@[reducible] def params (p : Spec.MLKEM.ParameterSet) : ParameterSet where
  k := Spec.MLKEM.k p
  η₁ := Spec.MLKEM.η₁ p
  η₂ := Spec.MLKEM.η₂
  du := Spec.MLKEM.dᵤ p
  dv := Spec.MLKEM.dᵥ p
  range := by cases p <;> decide

theorem params_agree : params .ML_KEM_512 = ML_KEM_512 ∧ params .ML_KEM_768 = ML_KEM_768 ∧
    params .ML_KEM_1024 = ML_KEM_1024 := ⟨rfl, rfl, rfl⟩

/-! ## Vectors and matrices -/

section
variable {k : Spec.MLKEM.K}

theorem foldl_add {n} (f : Fin n → Tq) : (List.finRange n).foldl (fun a j => a + f j) 0 = sum n f := by
  have (l : List (Fin n)) (a : Tq) : l.foldl (fun a j => a + f j) a = a + (l.map f).sum := by
    induction l generalizing a with
    | nil => exact (Vector.add_zero Fin.add_zero a).symm
    | cons j l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, Vector.add_assoc add_assoc]
  rw [this, Vector.zero_add zero_add, sum]

theorem dot_agrees : Spec.MLKEM.PolyVector.innerProductNTT (k := k) = dot := by
  funext (u : Vector Tq k) (v : Vector Tq k)
  simp only [Spec.MLKEM.PolyVector.innerProductNTT, forIn'_range, pure_bind, Id.run_pure, MultiplyNTTs_agrees]
  exact foldl_add _

theorem mul_eq (A : Spec.MLKEM.PolyMatrix q k) (u : Vector Tq k) :
    Spec.MLKEM.PolyMatrix.MulVectorNTT A u = .ofFn fun i => sum k fun j => A i j ×T u[j] := by
  simp only [Spec.MLKEM.PolyMatrix.MulVectorNTT, forIn'_range, bind_pure_comp, map_pure,
    MultiplyNTTs_agrees, Spec.MLKEM.PolyVector.set]
  have row (i : Fin k) (l : List (Fin k)) (w : Vector Tq k) : l.foldl (fun (w : Vector Tq k) j =>
      w.set i (w[i.val] + A i j ×T u[j.val])) w = w.set i (l.foldl (fun a j => a + A i j ×T u[j.val]) w[i.val]) := by
    induction l generalizing w <;> simp_all
  refine (congrArg (List.foldl · _ _) (funext₂ fun w i => row i _ w)).trans (Vector.ext fun i h => ?_)
  refine (foldl_finRange (s := (0 : Vector Tq k)) (f := fun (w : Vector Tq k) (i : Fin k) =>
      w.set i ((List.finRange k).foldl (fun a j => a + A i j ×T u[j.val]) w[i.val]))
    (fun t w => ∀ (i : Nat) (h : i < k), w[i] = if i < t then sum k fun j => A ⟨i, h⟩ j ×T u[j.val] else 0) (by simp)
    (fun t w ih i h => by
      rw [Vector.getElem_set]
      split
      next e => subst e; rw [ih, if_neg (by omega), foldl_add, if_pos (by omega)]
      next => rw [ih]; grind) i h).trans ((if_pos h).trans (by erw [Vector.getElem_ofFn]; rfl))

/-- A vector of rows as a matrix. -/
def matrix (Â : Vector (Vector Tq k) k) : Spec.MLKEM.PolyMatrix q k := fun i j => Â[i][j]

theorem mulVec_agrees (Â : Vector (Vector Tq k) k) (u : Spec.MLKEM.PolyVector q k) :
    matrix Â * u = mulVec Â u := mul_eq ..

theorem transposeMulVec_agrees (Â : Vector (Vector Tq k) k) (u : Spec.MLKEM.PolyVector q k) :
    HMul.hMul (α := Spec.MLKEM.PolyMatrix q k) (matrix Â).transpose u =
      transposeMulVec Â u := mul_eq ..

theorem add_agrees : HAdd.hAdd (α := Spec.MLKEM.PolyVector q k) (β := Spec.MLKEM.PolyVector q k) =
    fun u v : Vector Tq k => u + v :=
  funext₂ fun u v => Vector.ext fun i h => (Vector.getElem_ofFn h).trans (Vector.getElem_add (α := Tq) u v i h).symm

theorem matrix_eq (g : Nat → Nat → Spec.MLKEM.Polynomial) :
    (List.finRange k).foldl (fun A (i : Fin k) => (List.finRange k).foldl (fun A (j : Fin k) =>
      Spec.MLKEM.PolyMatrix.update A i j (g i j) i.isLt j.isLt) A) (Spec.MLKEM.PolyMatrix.zero q k) =
      Matrix.of fun (i j : Fin k) => g i j := by
  funext i j
  refine foldl_finRange (fun t (A : Spec.MLKEM.PolyMatrix q k) => ∀ i j : Fin k, i < t → A i j = g i j) (by simp)
    (fun t A ih i j hi => ?_) i j i.isLt
  refine foldl_finRange (fun u (A : Spec.MLKEM.PolyMatrix q k) => ∀ i j : Fin k, i < t ∨ i = t ∧ j < u → A i j = g i j)
    (fun i j h => ih i j (by omega)) (fun u A ih i j h => ?_) i j (by omega)
  simp only [Spec.MLKEM.PolyMatrix.update, Matrix.updateRow_apply]
  grind

variable {d m : Nat} [Modulus d m]

theorem ByteEncode_vec_agrees (F : Spec.MLKEM.PolyVector (Spec.MLKEM.m d) k) (F' : Vector (Vector (Z m) 256) k)
    (e : ∀ (j : Fin k) (i : Fin 256), F[j][i].val = F'[j][i].val) (h) :
    Spec.MLKEM.PolyVector.ByteEncode d F h = (ByteEncode.vec d F').cast (Nat.mul_comm ..) := by
  rw [Spec.MLKEM.PolyVector.ByteEncode, show F.map (Spec.MLKEM.ByteEncode d · h) = F'.map (ByteEncode d) by
    ext1 j hj; simpa using ByteEncode_agrees _ _ (e ⟨j, hj⟩) h, ← Vector.flatMap_def]
  rfl

theorem ByteDecode_vec_agrees (B : 𝔹 (32 * d * k)) (h) (j : Fin k) (i : Fin 256) :
    (Spec.MLKEM.PolyVector.ByteDecode d B h)[j][i].val = (ByteDecode.vec d (m := m) B)[j][i].val := by
  simp only [Spec.MLKEM.PolyVector.ByteDecode, ByteDecode.vec, Fin.getElem_fin, Vector.getElem_ofFn]
  exact ByteDecode_agrees _ h i
end

theorem foldl_noise {k : Spec.MLKEM.K} (η σ) (v : Spec.MLKEM.PolyVector q k) (N : Nat) : (List.finRange k).foldl
    (fun (s : BitVec 8 × Spec.MLKEM.PolyVector q k) (i : Fin k) =>
      (s.1 + 1, s.2.set i (Spec.MLKEM.SamplePolyCBD (Spec.MLKEM.PRF η σ s.1)) i.isLt))
      (.ofNat 8 N, v) = (.ofNat 8 (N + k), .ofFn fun i => noise η σ (N + i)) := by
  simp only [SamplePolyCBD_agrees, PRF_agrees]
  exact (List.foldl_hom Prod.swap (init := (v, _)) fun _ _ => rfl).trans
    (congrArg Prod.swap (foldl_counter (fun N => SamplePolyCBD η (PRF η σ N)) v N))

theorem NTT_ofFn {k : Spec.MLKEM.K} (g : Fin k → Rq) :
    Spec.MLKEM.PolyVector.NTT (.ofFn (α := Spec.MLKEM.Polynomial) g) = .ofFn fun i => NTT (g i) := NTT_agrees ▸ Vector.map_ofFn

/-! ## Encodings of polynomials and vectors, as K-PKE composes them -/

section
variable {d : Nat} [Modulus d (2 ^ d)] {k : Spec.MLKEM.K}

omit [Modulus d (2 ^ d)] in
theorem Compress_map (f : Spec.MLKEM.Polynomial) (h) (i : Fin 256) :
    (Spec.MLKEM.Polynomial.Compress d f h)[i].val = (Vector.map (Compress d) f)[i].val :=
  (congrArg ZMod.val (Vector.getElem_map ..)).trans
    ((Compress_agrees _ h).trans (congrArg Fin.val (Vector.getElem_map ..).symm))

omit [Modulus d (2 ^ d)] in
theorem Decompress_map (F : Spec.MLKEM.Polynomial (Spec.MLKEM.m d)) (F' : Vector (Z (2 ^ d)) 256)
    (e : ∀ i : Fin 256, F[i].val = F'[i].val) (h) :
    Spec.MLKEM.Polynomial.Decompress d F h = F'.map (Decompress d) :=
  Vector.ext fun i hi => (Vector.getElem_map ..).trans
    ((Decompress_agrees _ _ (e ⟨i, hi⟩) h).trans (Vector.getElem_map ..).symm)

theorem encode (f h h') : Spec.MLKEM.ByteEncode d (Spec.MLKEM.Polynomial.Compress d f h) h' =
    ByteEncode d (Vector.map (Compress d) f) := ByteEncode_agrees _ _ (Compress_map f h) h'

theorem decode (B : 𝔹 (32 * d)) (h h') : Spec.MLKEM.Polynomial.Decompress d (Spec.MLKEM.ByteDecode B h) h' =
    (ByteDecode d B).map (Decompress d) := Decompress_map _ _ (ByteDecode_agrees B h) h'

theorem encode_vec (u h h') : Spec.MLKEM.PolyVector.ByteEncode (k := k) d (Spec.MLKEM.PolyVector.Compress d u h) h' =
    (ByteEncode.vec d (Vector.map (α := Rq) (·.map (Compress d)) u)).cast (Nat.mul_comm ..) :=
  ByteEncode_vec_agrees _ _ (fun j i => (congrArg (fun F : Spec.MLKEM.Polynomial _ => F[i].val)
    (Vector.getElem_map ..)).trans ((Compress_map _ h i).trans
      (congrArg (fun F : Vector (Z _) 256 => F[i].val) (Vector.getElem_map (α := Rq) ..).symm))) h'

theorem decode_vec (B : 𝔹 (32 * d * k)) (h h') : Spec.MLKEM.PolyVector.Decompress d
    (Spec.MLKEM.PolyVector.ByteDecode d B h) h' = (ByteDecode.vec d B).map (·.map (Decompress d)) :=
  Vector.ext fun j hj => (Vector.getElem_map ..).trans
    ((Decompress_map _ _ (ByteDecode_vec_agrees B h ⟨j, hj⟩) h').trans (Vector.getElem_map ..).symm)

theorem encode12 (F h) : Spec.MLKEM.PolyVector.ByteEncode (k := k) 12 F h =
    (ByteEncode.vec 12 (m := q) F).cast (Nat.mul_comm ..) := ByteEncode_vec_agrees (m := q) _ _ (fun _ _ => rfl) h

theorem decode12 (B : 𝔹 (32 * 12 * k)) (h) : Spec.MLKEM.PolyVector.ByteDecode 12 B h = ByteDecode.vec 12 (m := q) B :=
  Vector.ext fun j hj => Vector.ext fun i hi => Fin.ext (ByteDecode_vec_agrees (m := q) B h ⟨j, hj⟩ ⟨i, hi⟩)
end

variable (p : Spec.MLKEM.ParameterSet)

theorem expand_agrees {ρ : 𝔹 32} {Â} (h : expand (P := params p) ρ = some Â) :
    (List.finRange _).foldl (fun A (i : Fin (Spec.MLKEM.k p)) => (List.finRange _).foldl
      (fun A (j : Fin (Spec.MLKEM.k p)) => Spec.MLKEM.PolyMatrix.update A i j (Spec.MLKEM.SampleNTT
        ((ρ.append #v[(j.val : BitVec 8)]).append #v[(i.val : BitVec 8)])) i.isLt j.isLt) A)
      (Spec.MLKEM.PolyMatrix.zero q _) = matrix Â := by
  refine (matrix_eq fun i j => Spec.MLKEM.SampleNTT ((ρ.append #v[(j : BitVec 8)]).append #v[(i : BitVec 8)])).trans ?_
  funext i j
  refine SampleNTT_agrees _ _ (.trans (congrArg _ ?_) ((expand_eq_some (P := params p) ..).1 h i j))
  exact Vector.append_assoc.trans rfl

/-! ## K-PKE -/

attribute [local irreducible] NTT NTTinv MultiplyNTTs SamplePolyCBD ByteEncode ByteDecode SHA3_256 SHA3_512
  Standards.Fips203.SHAKE256

instance : Modulus (Spec.MLKEM.dᵤ p) (2 ^ Spec.MLKEM.dᵤ p) := ⟨by cases p <;> decide⟩
instance : Modulus (Spec.MLKEM.dᵥ p) (2 ^ Spec.MLKEM.dᵥ p) := ⟨by cases p <;> decide⟩

theorem toList_append {α m n} (x : Vector α m) (y : Vector α n) : (x.append y).toList = x.toList ++ y.toList :=
  Vector.toList_append

/-- For every seed on which Algorithm 7 ends. -/
theorem K_PKE.KeyGen_agrees (d : 𝔹 32) (x) (h : K_PKE.KeyGen (P := params p) d = some x) :
    Spec.MLKEM.K_PKE.KeyGen p d = x := by
  obtain ⟨Â, hA, rfl⟩ := Option.map_eq_some_iff.1 ((KeyGen_eq (P := params p) d).symm.trans h)
  simp only [Spec.MLKEM.K_PKE.KeyGen, forIn'_range, pure_bind, Id.run_pure, G_agrees, toList_append,
    show (0 : BitVec 8) = .ofNat 8 0 from rfl, foldl_noise, Nat.zero_add]
  rw [expand_agrees p (Â := Â) ?_, encode12, encode12, mulVec_agrees]
  · simp only [NTT_ofFn, add_agrees]
    rfl
  · exact hA

/-- For every key, message and seed on which Algorithm 7 ends. -/
theorem K_PKE.Encrypt_agrees (ek m r c) (h : K_PKE.Encrypt (P := params p) ek m r = some c) :
    Spec.MLKEM.K_PKE.Encrypt p ek m r = c := by
  obtain ⟨Â, hA, rfl⟩ := Option.map_eq_some_iff.1 ((Encrypt_eq (P := params p) ..).symm.trans h)
  simp only [Spec.MLKEM.K_PKE.Encrypt, forIn'_range, pure_bind, show (0 : BitVec 8) = .ofNat 8 0 from rfl,
    foldl_noise, Nat.zero_add, ← Nat.two_mul]
  rw [expand_agrees p (Â := Â) ?_, encode, encode_vec, decode, decode12, transposeMulVec_agrees]
  · simp only [NTT_ofFn, add_agrees, Spec.MLKEM.PolyVector.NTTInv, NTTinv_agrees, dot_agrees, SamplePolyCBD_agrees, PRF_agrees]
    rfl
  · exact hA

/-- For every key and ciphertext. -/
theorem K_PKE.Decrypt_agrees (dk c) : Spec.MLKEM.K_PKE.Decrypt p dk c = K_PKE.Decrypt (P := params p) dk c := by
  simp only [Spec.MLKEM.K_PKE.Decrypt]
  rw [encode, decode, decode_vec, decode12]
  simp only [Spec.MLKEM.PolyVector.NTT, NTT_agrees, NTTinv_agrees, dot_agrees]
  rfl

/-! ## ML-KEM -/

/-- For all seeds on which Algorithm 7 ends. -/
theorem KeyGen_internal_agrees (d z x) (h : ML_KEM.KeyGen_internal (P := params p) d z = some x) :
    Spec.MLKEM.KeyGen_internal p d z = x := by
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (by simpa only [ML_KEM.KeyGen_internal, bind_pure_comp, Option.map_eq_map] using h)
  simp only [Spec.MLKEM.KeyGen_internal, K_PKE.KeyGen_agrees p d y hy, H_agrees]
  rfl

/-- For every key and message on which Algorithm 7 ends. -/
theorem Encaps_internal_agrees (ek m x) (h : ML_KEM.Encaps_internal (P := params p) ek m = some x) :
    Spec.MLKEM.Encaps_internal p ek m = x := by
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 (by simpa only [ML_KEM.Encaps_internal, bind_pure_comp, Option.map_eq_map] using h)
  simp only [Spec.MLKEM.Encaps_internal, H_agrees, G_agrees, toList_append, K_PKE.Encrypt_agrees p _ _ _ c hc]

/-- For every key and ciphertext on which Algorithm 7 ends. -/
theorem Decaps_internal_agrees (dk c K) (h : ML_KEM.Decaps_internal (P := params p) dk c = some K) :
    Spec.MLKEM.Decaps_internal p dk c = K := by
  simp only [ML_KEM.Decaps_internal] at h
  obtain ⟨c', hc, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Spec.MLKEM.Decaps_internal, J_agrees, G_agrees, toList_append, K_PKE.Decrypt_agrees]
  rw [K_PKE.Encrypt_agrees p _ _ _ c' ?_]
  · by_cases e : c ≠ c'
    · rw [if_pos e] at h ⊢; exact Option.some.inj h
    · rw [if_neg e] at h ⊢; exact Option.some.inj h
  · exact hc

/-- For every string of the length of a key. -/
theorem EncapsulationKeyCheck_agrees (ek : 𝔹 (384 * (params p).k + 32)) :
    EncapsulationKeyCheck (P := params p) ek = if Spec.MLKEM.Encaps.KeyCheck p ek then some ek else none := by
  have e : first _ ek.toList = ek := by ext1; simp
  simp only [EncapsulationKeyCheck, Spec.MLKEM.Encaps.KeyCheck, e, decide_eq_true_eq]
  rw [encode12, decode12, dif_neg (by simp), ite_not]
  exact if_congr (by simp only [← Vector.toList_inj]; rfl) rfl rfl

/-- For every string of the length of a key. -/
theorem DecapsulationKeyCheck_agrees (dk : 𝔹 (768 * (params p).k + 96)) :
    DecapsulationKeyCheck (P := params p) dk = if Spec.MLKEM.Decaps.KeyCheck p dk then some dk else none := by
  have e : first _ dk.toList = dk := by ext1; simp
  simp only [DecapsulationKeyCheck, Spec.MLKEM.Decaps.KeyCheck, e, decide_eq_true_eq, H_agrees]
  rw [dif_neg (by simp), ite_not]
  rfl

open Spec.MLKEM.RandomTape (readBytes)

/-- The outside algorithm reads `d` and `z` from a tape, which never fails. -/
theorem KeyGen_agrees (tape ek dk) (h : ML_KEM.KeyGen (P := params p) (some (readBytes tape 32).1)
    (some (readBytes (readBytes tape 32).2 32).1) = some (some (ek, dk))) :
    Spec.MLKEM.KeyGen p tape = (ek, dk, (readBytes (readBytes tape 32).2 32).2) := by
  obtain ⟨⟨_, _⟩, hx, e⟩ := Option.map_eq_some_iff.1 (by simpa only [ML_KEM.KeyGen, bind_pure_comp, Option.map_eq_map] using h)
  cases e
  simp only [Spec.MLKEM.KeyGen, KeyGen_internal_agrees p _ _ _ hx]

/-- The outside algorithm includes the check of 7.2 and reads `m` from a tape. -/
theorem Encaps_agrees (tape ek K c checked)
    (h : ML_KEM.Encaps (P := params p) ek (some (readBytes tape 32).1) checked = some (some (K, c))) :
    Spec.MLKEM.Encaps p ek tape = some (K, c, (readBytes tape 32).2) := by
  obtain ⟨⟨_, _⟩, hx, e⟩ := Option.map_eq_some_iff.1 (by simpa only [ML_KEM.Encaps, bind_pure_comp, Option.map_eq_map] using h)
  cases e
  rw [EncapsulationKeyCheck_agrees, Option.ite_none_right_eq_some] at checked
  simp only [Spec.MLKEM.Encaps, Encaps_internal_agrees p _ _ _ hx, checked.1, if_true]

theorem Encaps_refuses (tape ek) (h : EncapsulationKeyCheck (P := params p) ek.toList = none) :
    Spec.MLKEM.Encaps p ek tape = none := by
  rw [EncapsulationKeyCheck_agrees] at h
  simp only [Spec.MLKEM.Encaps]; split <;> simp_all

/-- The outside algorithm includes the check of 7.3. -/
theorem Decaps_agrees (dk c K checked) (h : ML_KEM.Decaps (P := params p) dk c checked = some K) :
    Spec.MLKEM.Decaps p dk c = some K := by
  have := Decaps_internal_agrees p dk c K (by simpa only [ML_KEM.Decaps, bind_pure] using h)
  rw [DecapsulationKeyCheck_agrees, Option.ite_none_right_eq_some] at checked
  simp only [Spec.MLKEM.Decaps, this, checked.1, if_true]

theorem Decaps_refuses (dk c) (h : DecapsulationKeyCheck (P := params p) dk.toList = none) :
    Spec.MLKEM.Decaps p dk c = none := by
  rw [DecapsulationKeyCheck_agrees] at h
  simp only [Spec.MLKEM.Decaps]; split <;> simp_all

end Agree.Fips203
