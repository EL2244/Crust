import Standards.Fips203.Lemmas
import VerifiedGarbage.Spec.MlKem
import Agree.Fips202
import Agree.Loops

/-! FIPS 203 and `Spec/MlKem.lean`. Their byte arrays are lists, so ours are compared through `toList`. Their
algorithms that sample take a bound on the iterations of Algorithm 7, and `Limit` says how they meet ours. -/
namespace Agree.Fips203
open Standards Standards.Fips203 VG.Spec

/-! ## Hash functions -/

theorem shake256 (M : Bytes) (d ℓ h) : Sha3.shake256 M ℓ = (SHAKE256 M d (ℓ := ℓ) h).toList := by
  subst h; exact Fips202.shake256 M ℓ

theorem prf (η : Nat) (s : 𝔹 32) (b : Byte) : MlKem.prf η s.toList b = (PRF η s b).toList := shake256 ..
theorem H_eq (s : Bytes) : MlKem.H s = (H s).toList := Fips202.sha3_256 s
theorem J_eq (s : Bytes) : MlKem.J s = (J s).toList := shake256 ..
theorem G_eq (c : Bytes) : MlKem.G c = ((G c).1.toList, (G c).2.toList) := by
  have : Sha3.sha3_512 c = (SHA3_512 c).toList := Fips202.sha3_512 c
  simp [MlKem.G, G, this, toList_slice, List.take_of_length_le]

theorem xof (B : Bytes) (ℓ : Nat) : MlKem.xof B ℓ = (List.range ℓ).map (stream B) := by
  have : MlKem.xof B ℓ = (SHAKE128 B (8 * ℓ) : 𝔹 ℓ).toList := Fips202.shake128 B ℓ
  rw [this]; exact List.ext_getElem (by simp) (by simp [getElem_SHAKE128])

/-! ## Conversion and compression -/

theorem sum_range {d : Nat} (f : Nat → Nat) (g : Fin d → Nat) (h : ∀ j, f j.val = g j) :
    ((List.range d).map f).sum = sum d g :=
  congrArg List.sum (List.ext_getElem (by simp) (by simp [← h]))

theorem getD_toArray {n} (b : Vector Bool n) (i : Nat) (h : i < n) : b.toArray.getD i false = b[i] := by simp [h]

theorem bitsToBytes {ℓ} (b : Vector Bool (8 * ℓ)) : MlKem.bitsToBytes b.toArray = (BitsToBytes b).toList := by
  refine List.ext_getElem (by simp [MlKem.bitsToBytes]) fun i _ hi => ?_
  have hi : i < ℓ := by simpa using hi
  simp only [MlKem.bitsToBytes, List.getElem_map, List.getElem_range, Vector.getElem_toList]
  rw [sum_range _ (fun j => b[8 * i + j.val].toNat * 2 ^ j.val) fun j => by rw [getD_toArray]]
  ext j hj
  rw [getElem_BitsToBytes _ _ _ hi, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_sum]
  simp [hj]

theorem bytesToBits {ℓ} (B : 𝔹 ℓ) : MlKem.bytesToBits B.toList = (BytesToBits B).toArray := by
  have : ∀ c : Byte, ((List.range 8).map fun j => decide (c.toNat / 2 ^ j % 2 = 1)) = (bitsLsb c).toList := by
    decide +kernel
  simp only [MlKem.bytesToBits, this]
  exact congrArg List.toArray (BytesToBits_eq B).symm

theorem round_div (a b : Nat) (hb : 0 < b) : round ((a : Rat) / b) = MlKem.roundDiv a b := by
  have pos : (0 : Rat) < b := by exact_mod_cast hb
  have h₁ := Nat.div_mul_le_self (2 * a + b) (2 * b)
  have h₂ := Nat.lt_div_mul_add (a := 2 * a + b) (show 0 < 2 * b by omega)
  unfold round MlKem.roundDiv
  generalize (2 * a + b) / (2 * b) = r at *
  have h₁ : (r : Rat) * (2 * b) ≤ 2 * a + b := by exact_mod_cast h₁
  have h₂ : (2 * a + b : Rat) < r * (2 * b) + 2 * b := by exact_mod_cast h₂
  have e : (a : Rat) / b + 1 / 2 = (2 * a + b) / (2 * b) := by grind
  have two : (0 : Rat) < 2 * b := by grind
  rw [e]
  refine Int.le_antisymm (Int.le_of_lt_add_one (Rat.floor_lt_iff.2 ?_)) (Rat.le_floor_iff.2 ?_)
  · rw [Rat.div_lt_iff two]; push_cast; grind
  · rw [← Rat.not_lt, Rat.div_lt_iff two]; push_cast; grind

theorem compress (d : Nat) (x : Z q) : MlKem.compress d x = (Compress d x).val := by
  have : (2 ^ d / q : Rat) * x.val = ((2 ^ d * x.val : Nat) : Rat) / q := by push_cast; grind
  rw [Compress, this, round_div _ _ (by decide), val_mod]; norm_cast

theorem decompress (d : Nat) (y : Z (2 ^ d)) : MlKem.decompress d y = Decompress d y := by
  have : (q / 2 ^ d : Rat) * y.val = ((q * y.val : Nat) : Rat) / (2 ^ d : Nat) := by push_cast; grind
  ext; rw [Decompress, this, round_div _ _ (Nat.two_pow_pos d), val_mod]; norm_cast

theorem getElem_flatMap {α β} (l : List α) (f : α → List β) {d} (h : ∀ a, (f a).length = d) (i j : Nat) (hj : j < d) :
    (l.flatMap f)[i * d + j]? = l[i]?.bind fun a => (f a)[j]? := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp [List.getElem?_append_left (h a ▸ hj)]
    | succ i => simp [List.getElem?_append_right, h, Nat.succ_mul, show i * d + d + j - d = i * d + j by omega,
        show d ≤ i * d + d + j by omega, ih]

section
variable {d m : Nat} [Modulus d m]

theorem byteEncode (F : Vector (Z m) 256) : MlKem.byteEncode d (F.map Fin.val) = (ByteEncode d F).toList := by
  have hd : 0 < d := by have := Modulus.valid (d := d) (m := m); omega
  rw [← BitsToBytes_BytesToBits (ByteEncode d F), ← bitsToBytes, MlKem.byteEncode]
  refine congrArg _ (Array.ext' (List.ext_getElem (by simp [List.map_const']; unfold MlKem.n; omega) fun t h ht => ?_))
  have hi : t / d < 256 := Nat.div_lt_of_lt_mul (by simp at ht; omega)
  have := getElem_flatMap (F.map Fin.val).toList (fun a => (List.range d).map fun j => decide (a / 2 ^ j % 2 = 1))
    (by simp) (t / d) _ (Nat.mod_lt t hd)
  have e := getElem_ByteEncode F _ _ hi (Nat.mod_lt t hd)
  simp only [Nat.div_add_mod'] at this e
  rw [List.getElem?_eq_getElem h] at this
  simpa [hi, Nat.mod_lt t hd, e, Nat.testBit_eq_decide_div_mod_eq] using this

theorem byteDecode (B : 𝔹 (32 * d)) : MlKem.byteDecode d B.toList = (ByteDecode d (m := m) B).map Fin.val := by
  have : (if d < 12 then 2 ^ d else MlKem.q) = m := by
    rcases Modulus.valid (d := d) (m := m) with ⟨_, h, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [*]
  ext i hi
  rw [Vector.getElem_map, val_ByteDecode, MlKem.byteDecode, bytesToBits, Vector.getElem_ofFn, this, segment,
    sum_range _ _ fun j => by rw [getD_toArray _ _ (index_lt hi j.isLt)]]
end

theorem encode12 (f : Tq) : MlKem.encode12 f = (ByteEncode 12 f).toList := byteEncode f

theorem decode12 (B : 𝔹 (32 * 12)) : MlKem.decode12 B.toList = ByteDecode 12 B := by
  rw [MlKem.decode12, byteDecode (m := q)]; ext; simp [MlKem.ofNat]

theorem compressEncode (d) [Modulus d (2 ^ d)] (f : Rq) :
    MlKem.compressEncode d f = (ByteEncode d (f.map (Compress d))).toList := by
  rw [← byteEncode, MlKem.compressEncode, Vector.map_map]; congr 2; funext x; exact compress d x

theorem decodeDecompress (d) [Modulus d (2 ^ d)] (B : 𝔹 (32 * d)) :
    MlKem.decodeDecompress d B.toList = (ByteDecode d B).map (Decompress d) := by
  rw [MlKem.decodeDecompress, byteDecode (m := 2 ^ d), Vector.map_map]; congr 1; funext y; exact decompress d y

/-! ## Sampling -/

theorem sampleLoop (M : Bytes) (u t : Nat) :
    MlKem.sampleLoop ((accepted M t).take 256) ((List.range' (3 * t) (3 * u)).map (stream M)) =
      if 256 ≤ (accepted M (t + u)).length then some ((accepted M (t + u)).take 256) else none := by
  have push (l : List (Z q)) (d : Nat) : (if d < q ∧ (l.take 256).length < 256 then l.take 256 ++ [MlKem.ofNat d] else
      l.take 256) = (l ++ [d].filterMap accept).take 256 := by
    by_cases hd : d < q
    · by_cases hl : l.length < 256
      · rw [List.take_of_length_le (Nat.le_of_lt hl), List.take_of_length_le (by simp [accept, hd]; omega)]
        simp [accept, MlKem.ofNat, Fin.ofNat, Nat.mod_eq_of_lt, *]
      · rw [List.take_append_of_le_length (by omega), if_no (by simp; omega)]
    · simp [accept, hd]
  have next (t) : accepted M (t + 1) = accepted M t ++ (candidates M t).filterMap accept := by
    simp [accepted, List.range_succ]
  have done (u t) (h : 256 ≤ (accepted M t).length) :
      256 ≤ (accepted M (t + u)).length ∧ (accepted M (t + u)).take 256 = (accepted M t).take 256 := by
    induction u with
    | zero => exact ⟨h, rfl⟩
    | succ u ih => rw [← Nat.add_assoc, next, List.take_append_of_le_length ih.1]; exact ⟨by simp; omega, ih.2⟩
  induction u generalizing t with
  | zero => rw [MlKem.sampleLoop.eq_def]; simp [MlKem.n, show ∀ a, min 256 a = 256 ↔ 256 ≤ a by omega]
  | succ u ih =>
    rw [Nat.mul_succ, List.range'_succ, List.range'_succ, List.range'_succ]
    simp only [List.map_cons, MlKem.sampleLoop]
    split
    next h => have := done (u + 1) t (by simp [MlKem.n] at h; omega); simp [this]
    next h =>
      have lt : ((accepted M t).take 256).length < 256 := by simp [MlKem.n] at h ⊢; omega
      have p (d) := push (accepted M t) d
      simp only [lt, and_true] at p
      rw [p, push, List.append_assoc, ← List.filterMap_append, ← Nat.add_assoc, Nat.add_right_comm t, ← ih, next]
      rfl

theorem sampleNTT_eq_some (B : 𝔹 34) (t : Nat) (â : Tq) :
    MlKem.sampleNTT t B.toList = some â ↔ â.toList <+: accepted B t := by
  have := sampleLoop B t 0
  rw [MlKem.sampleNTT, xof, List.range_eq_range']
  refine (congrArg (Option.map _ · = _) this).to_iff.trans ?_
  rw [Nat.zero_add, List.prefix_iff_eq_take, Vector.length_toList]
  split
  next h =>
    rw [Option.map_some, Option.some.injEq, eq_comm, ← Vector.toList_inj]
    refine iff_of_eq (congrArg _ (List.ext_getElem (by simp [MlKem.n]; omega) fun i _ hi => ?_))
    simp at hi; simp [show i < (accepted B t).length by omega]
  next h => exact ⟨nofun, fun e => by have := congrArg List.length e; simp at this; omega⟩

/-- Algorithm 7, for every input. -/
theorem sampleNTT (B : 𝔹 34) : Limit (MlKem.sampleNTT · B.toList) (SampleNTT B) := by
  simp only [Limit, sampleNTT_eq_some, SampleNTT_eq_some]
  refine ⟨fun t _ h => ⟨t, h⟩, fun y ⟨t, h⟩ => ⟨t, fun u (hu : t ≤ u) => h.trans ?_⟩⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hu
  simp [accepted, List.range_add]

theorem samplePolyCBD (η : Nat) (B : 𝔹 (64 * η)) : MlKem.samplePolyCBD η B.toList = SamplePolyCBD η B := by
  ext i (hi : i < 256)
  have := Nat.mul_le_mul_right η (show 2 * i ≤ 510 by omega)
  simp only [MlKem.samplePolyCBD, SamplePolyCBD, bytesToBits, Vector.getElem_ofFn]
  rw [sum_range _ _ fun j => by rw [getD_toArray _ _ (by omega)], sum_range _ _ fun j => by rw [getD_toArray _ _ (by omega)]]
  simp only [val_mod, MlKem.ofNat, Fin.val_sub, Fin.val_ofNat, MlKem.q, q]; omega

/-! ## The number-theoretic transform -/

theorem bitRev7 : ∀ r : Fin 128, MlKem.bitRev7 r = BitRev7 r := by decide +kernel

theorem pow_ζ (e : Nat) : MlKem.ζ ^ e = ζ ^ e mod q := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Lean.Grind.Semiring.pow_succ, ih]; ext
    simp only [Fin.val_mul, val_mod, Int.pow_succ, MlKem.q, q, ζ, show MlKem.ζ.val = 17 from rfl]; omega

theorem get_eq (f : Tq) (x : Nat) : f[x]! = entry f x := by
  by_cases h : x < 256 <;> simp [entry, h]; rfl

theorem entry_set! (f : Tq) (j v x) (h : j < 256) : entry (f.set! j v) x = if x = j then v else entry f x := by
  rw [← entry_set f j v h]; congr 1; ext1; simp [Vector.getElem_set, Vector.set!, Array.getElem_setIfInBounds, *]

/-- One pass over the blocks, for any butterfly and counter. -/
theorem pass {len} (hl : len ∈ [2, 4, 8, 16, 32, 64, 128]) (lo hi : Nat → Z q → Z q → Z q) (next : Nat → Nat)
    (i : Nat → Nat) (hi' : ∀ b < 128 / len, i (b + 1) = next (i b)) (f : Tq) (step : Nat → Tq → Nat → Tq)
    (hstep : ∀ c g j x, j + len < 256 → entry (step c g j) x = if x = j then lo c (entry g j) (entry g (j + len))
      else if x = j + len then hi c (entry g j) (entry g (j + len)) else entry g x) :
    (List.range' 0 (256 / (2 * len)) (2 * len)).foldl
      (fun s start => ((List.range' start len).foldl (step s.2) s.1, next s.2)) (f, i 0) =
      (layer len (lo <| i ·) (hi <| i ·) f, i (128 / len)) := by
  rw [range'_eq _ _ _ 256 (h := starts_end hl) (by
    simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega), ← List.foldl_attach]
  refine foldl_starts hl lo hi next i hi' f _ fun s start x => ?_
  rw [range'_eq _ _ _ (start + len) (μ := (start + len - ·)) (I := fun _ => True) (h := by bound) (by omega),
    ← List.foldl_attach]
  exact foldl_within _ _ _ _ (fun g j x => hstep _ _ _ _ (butterfly_lt hl (loop_cond start.2 :) (loop_cond j.2).2)) x

theorem layer_congr {len} (hl : len ∈ [2, 4, 8, 16, 32, 64, 128]) {lo hi lo' hi' : Nat → Z q → Z q → Z q}
    (h : ∀ b < 128 / len, lo b = lo' b ∧ hi b = hi' b) (f) : layer len lo hi f = layer len lo' hi' f := by
  ext1 x hx
  have := h (x / (2 * len)) (by simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
  simp only [layer, Vector.getElem_ofFn, this]

theorem zeta_eq (i : Nat) (h : i < 128) : MlKem.ζ ^ MlKem.bitRev7 i = zeta i := by
  rw [pow_ζ, bitRev7 ⟨i, h⟩, zeta]; congr 3; exact Fin.ext (Nat.mod_eq_of_lt h).symm

theorem ntt (f : Rq) : MlKem.ntt f = NTT f := by
  simp only [MlKem.ntt, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, NTT_eq]
  refine (?_ : ∀ F : Rq × Nat → Nat → Rq × Nat, (∀ g, ∀ len ∈ [2, 4, 8, 16, 32, 64, 128],
    F (g, 128 / len + 0) len = (forward g len, 128 / len + 128 / len)) → (List.foldl F _ _).1 = _) _ fun g len hl => ?_
  · intro F h
    simp only [List.foldl]
    rw [h f 128 (by simp), h _ 64 (by simp), h _ 32 (by simp), h _ 16 (by simp), h _ 8 (by simp), h _ 4 (by simp),
      h _ 2 (by simp)]
  · refine (Prod.eta _).trans ((pass hl (fun i x y => x + MlKem.ζ ^ MlKem.bitRev7 i * y)
      (fun i x y => x - MlKem.ζ ^ MlKem.bitRev7 i * y) (· + 1) (128 / len + ·) (fun _ _ => rfl) g
      (fun c g j => let t := MlKem.ζ ^ MlKem.bitRev7 c * g[j + len]!; let g := g.set! (j + len) (g[j]! - t)
        g.set! j (g[j]! + t)) fun c g j x h => ?_).trans ?_)
    rotate_left
    rw [forward, layer_congr hl fun b hb => ?_]
    rotate_left
    · have : 0 < len := by simp at hl; omega
      simp only [get_eq, entry_set! _ _ _ _ h, entry_set! _ _ _ _ (show j < 256 by omega)]; grind
    · rw [zeta_eq _ (by simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]; exact ⟨rfl, rfl⟩

theorem nttInv (f : Tq) : MlKem.nttInv f = NTTinv f := by
  simp only [MlKem.nttInv, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, NTTinv_eq]
  have (g : Rq) : (3303 : Z q) • g = g.map (· * 3303) := by
    ext1; rw [Vector.getElem_smul, Vector.getElem_map, Fin.mul_comm]; rfl
  rw [this]; refine congrArg _ ?_
  refine (?_ : ∀ F : Rq × Nat → Nat → Rq × Nat, (∀ g, ∀ len ∈ [2, 4, 8, 16, 32, 64, 128],
    F (g, 256 / len - 1 - 0) len = (backward g len, 256 / len - 1 - 128 / len)) → (List.foldl F _ _).1 = _) _
    fun g len hl => ?_
  · intro F h
    simp only [List.foldl]
    rw [h f 2 (by simp), h _ 4 (by simp), h _ 8 (by simp), h _ 16 (by simp), h _ 32 (by simp), h _ 64 (by simp),
      h _ 128 (by simp)]
  · refine (Prod.eta _).trans ((pass hl (fun _ x y => x + y) (fun i x y => MlKem.ζ ^ MlKem.bitRev7 i * (y - x))
      (· - 1) (256 / len - 1 - ·) (fun _ _ => rfl) g
      (fun c g j => let t := g[j]!; let g := g.set! j (t + g[j + len]!)
        g.set! (j + len) (MlKem.ζ ^ MlKem.bitRev7 c * (g[j + len]! - t))) fun c g j x h => ?_).trans ?_)
    rotate_left
    rw [backward, layer_congr hl fun b hb => ?_]
    rotate_left
    · have : 0 < len := by simp at hl; omega
      simp only [get_eq, entry_set! _ _ _ _ h, entry_set! _ _ _ _ (show j < 256 by omega)]; grind
    · rw [zeta_eq _ (by simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]; exact ⟨rfl, rfl⟩

theorem baseCaseMultiply : MlKem.baseCaseMultiply = BaseCaseMultiply := rfl

theorem multiplyNTTs (f g : Tq) : MlKem.multiplyNTTs f g = f ×T g := by
  ext1 x (hx : x < 256)
  have := getElem_MultiplyNTTs f g ⟨x / 2, by omega⟩
  have γ : MlKem.ζ ^ (2 * MlKem.bitRev7 (x / 2) + 1) = gamma ⟨x / 2, by omega⟩ := by
    rw [pow_ζ, gamma, ← bitRev7]
  rw [MlKem.multiplyNTTs, Vector.getElem_ofFn]
  simp only [← entry_eq] at this ⊢
  simp only [get_eq, baseCaseMultiply, γ, ← this]
  split <;> exact congrArg _ (by omega)

/-! ## Vectors and matrices -/

theorem add (f g : Rq) : MlKem.add f g = f + g := rfl
theorem sub (f g : Rq) : MlKem.sub f g = f - g := rfl

section
variable {k : Nat}

theorem addVec (u v : Vector Rq k) : MlKem.addVec u.toList v.toList = (u + v).toList :=
  List.ext_getElem (by simp [MlKem.addVec]) (by simp [MlKem.addVec, add])

theorem dot_eq (u v : Vector Tq k) : MlKem.dot u.toList v.toList = dot u v := by
  have (l : List Tq) (z) : l.foldl MlKem.add z = z + l.sum := by
    induction l generalizing z with
    | nil => ext1; simp
    | cons a l ih => rw [List.foldl_cons, ih, add, List.sum_cons]; ext1; simp [Lean.Grind.Semiring.add_assoc]
  rw [MlKem.dot, this, dot, sum, show List.zipWith MlKem.multiplyNTTs u.toList v.toList = (List.finRange k).map
    fun j => u[j] ×T v[j] from List.ext_getElem (by simp) (by simp [multiplyNTTs])]
  ext1; simp [MlKem.zero]

/-- A matrix as the list of its rows. -/
def rows (Â : Vector (Vector Tq k) k) : List (List Tq) := Â.toList.map Vector.toList

theorem mulMatVec (Â : Vector (Vector Tq k) k) (u) : MlKem.mulMatVec (rows Â) u.toList = (mulVec Â u).toList :=
  List.ext_getElem (by simp [MlKem.mulMatVec, rows]) (by simp [MlKem.mulMatVec, rows, dot_eq, mulVec, dot])

theorem mulMatTVec (Â : Vector (Vector Tq k) k) (u) :
    MlKem.mulMatTVec k (rows Â) u.toList = (transposeMulVec Â u).toList := by
  refine List.ext_getElem (by simp [MlKem.mulMatTVec]) fun i _ hi => ?_
  have hi : i < k := by simpa using hi
  have : (rows Â).map (·.getD i MlKem.zero) = (Â.map (·[i])).toList :=
    List.ext_getElem (by simp [rows]) (by simp [rows, hi])
  simp only [MlKem.mulMatTVec, List.getElem_map, List.getElem_range, this, dot_eq]
  simp [dot, transposeMulVec]

theorem sampleVec (η) (s : 𝔹 32) (N) :
    MlKem.sampleVec k η s.toList N = (Vector.ofFn fun i : Fin k => noise η s (N + i)).toList :=
  List.ext_getElem (by simp [MlKem.sampleVec]) (by simp [MlKem.sampleVec, prf, samplePolyCBD, noise])

theorem toList_vec (d) {m} [Modulus d m] (v : Vector (Vector (Z m) 256) k) :
    (ByteEncode.vec d v).toList = v.toList.flatMap fun f => (ByteEncode d f).toList := by
  rw [ByteEncode.vec, Vector.toList_cast]; rcases v with ⟨⟨v⟩, rfl⟩; simp [Vector.flatMap, Vector.toList]

theorem encodeVec (v : Vector Tq k) : MlKem.encodeVec v.toList = (ByteEncode.vec 12 v).toList := by
  rw [toList_vec, MlKem.encodeVec]; exact congrArg (List.flatMap · _) (funext encode12)

theorem take_drop {α ℓ} (B : Vector α ℓ) (a s b h) : (B.toList.drop a).take s = (slice B a b (s := s) h).toList := by
  rw [toList_slice, List.drop_take, ← h.1, Nat.add_sub_cancel_left]

theorem decodeVec (B : 𝔹 (32 * 12 * k)) : MlKem.decodeVec k B.toList = (ByteDecode.vec 12 B).toList :=
  List.ext_getElem (by simp [MlKem.decodeVec]) fun i _ hi => by
    simp only [MlKem.decodeVec, List.getElem_map, List.getElem_range, ByteDecode.vec, Vector.getElem_toList,
      Vector.getElem_ofFn, ← decode12, ← take_drop]
end

variable [P : ParameterSet]

theorem sampleMatrix (ρ : 𝔹 32) : Limit (MlKem.sampleMatrix k · ρ.toList) ((expand ρ).map rows) := by
  have := Limit.mapM (fun i => Limit.mapM (fun j => sampleNTT (ρ ++ #v[BitVec.ofNat 8 j, BitVec.ofNat 8 i]))
    (List.range k)) (List.range k)
  simp only [Vector.toList_append] at this
  refine cast (congrArg _ (Option.ext fun L => ?_)) this
  simp only [mapM_range, Option.map_eq_some_iff, expand_eq_some, Expands]
  constructor
  · rintro ⟨h, hL⟩
    refine ⟨.ofFn fun i => .ofFn fun j => L[i.val][j.val]'(by rw [(hL ..).1]; omega), fun i j => ?_, ?_⟩
    · simpa using (hL i _).2 j _
    · exact List.ext_getElem (by simp [rows, h]) fun i _ hi => List.ext_getElem (by simp [rows, (hL i hi).1]) (by simp [rows])
  · rintro ⟨A, h, rfl⟩
    refine ⟨by simp [rows], fun i hi => ⟨by simp [rows], fun j hj => ?_⟩⟩
    simpa [rows] using h ⟨i, by simpa [rows] using hi⟩ ⟨j, by simpa [rows] using hj⟩

/-! ## K-PKE and ML-KEM -/

/-- Our parameter set as theirs. -/
def params : MlKem.Params := ⟨k, η₁, η₂, du, dv⟩

omit P in
/-- They name two of the three sets of Table 2. The theorems below hold for all three. -/
theorem params_eq : params (P := ML_KEM_768) = MlKem.mlKem768 ∧ params (P := ML_KEM_1024) = MlKem.mlKem1024 :=
  ⟨rfl, rfl⟩

/-- Algorithm 13, for every seed. -/
theorem kpkeKeyGen (d : 𝔹 32) : Limit (MlKem.kpkeKeyGen params · d.toList)
    ((K_PKE.KeyGen d).map fun r => (r.1.toList, r.2.toList)) := by
  simp only [MlKem.kpkeKeyGen, params, G_eq, KeyGen_eq, Option.map_map, bind_pure_comp, Option.map_eq_map]
  refine (sampleMatrix _).map fun A => ?_
  simp only [sampleVec, ← Vector.toList_map, mulMatVec, addVec, encodeVec, funext ntt, Vector.map_ofFn,
    Function.comp_def, Vector.toList_append, Nat.zero_add]

/-- Algorithm 14, for every key, message and seed of the right lengths. -/
theorem kpkeEncrypt (ek : 𝔹 (384 * k + 32)) (m r : 𝔹 32) :
    Limit (MlKem.kpkeEncrypt params · ek.toList m.toList r.toList) ((K_PKE.Encrypt ek m r).map Vector.toList) := by
  have e : ek.toList.take (384 * k) = (slice ek 0 (384 * k) : 𝔹 (32 * 12 * k)).toList := take_drop ek 0 ..
  simp only [MlKem.kpkeEncrypt, params, Encrypt_eq, Option.map_map, bind_pure_comp, Option.map_eq_map, e,
    take_drop ek (384 * k) 32 (384 * k + 32) (by omega)]
  refine (sampleMatrix _).map fun A => ?_
  simp only [sampleVec, ← Vector.toList_map, mulMatTVec, addVec, decodeVec, funext ntt, funext nttInv, dot_eq, add,
    prf, samplePolyCBD, decodeDecompress 1 m, funext (compressEncode du), compressEncode, Vector.map_ofFn,
    Function.comp_def, Vector.toList_cast, Vector.toList_append, Nat.zero_add, toList_vec, noise]
  simp only [Vector.toList_map, List.flatMap_map]

/-- Algorithm 15, for every key and ciphertext of the right lengths. -/
theorem kpkeDecrypt (dk : 𝔹 (384 * k)) (c : 𝔹 (32 * (du * k + dv))) :
    MlKem.kpkeDecrypt params dk.toList c.toList = (K_PKE.Decrypt dk c).toList := by
  have e : c.toList.take (32 * du * k) = (slice c 0 (32 * du * k) : 𝔹 (32 * du * k)).toList := take_drop c 0 ..
  have u (B : 𝔹 (32 * du * k)) : ((List.range k).map fun i => MlKem.decodeDecompress du ((B.toList.drop (32 * du * i)).take
      (32 * du))) = ((ByteDecode.vec du B).map (·.map (Decompress du))).toList :=
    List.ext_getElem (by simp) fun i _ hi => by
      simp only [List.getElem_map, List.getElem_range, ByteDecode.vec, Vector.getElem_toList, Vector.getElem_map,
        Vector.getElem_ofFn, ← decodeDecompress, ← take_drop]
  simp only [MlKem.kpkeDecrypt, params, K_PKE.Decrypt, e, u, take_drop c (32 * du * k) (32 * dv) (32 * (du * k + dv))
    (by bound), decodeDecompress, decodeVec dk, ← Vector.toList_map, funext ntt, dot_eq, nttInv, sub, compressEncode]

/-- Algorithm 16, for all seeds. -/
theorem keyGenInternal (d z : 𝔹 32) : Limit (MlKem.keyGenInternal params · d.toList z.toList)
    ((ML_KEM.KeyGen_internal d z).map fun r => (r.1.toList, r.2.toList)) := by
  simp only [MlKem.keyGenInternal, ML_KEM.KeyGen_internal, Option.map_map, bind_pure_comp, Option.map_eq_map]
  exact (kpkeKeyGen d).map fun r => by simp [H_eq, Vector.toList_cast]; exact Vector.toList_append.symm

/-- Algorithm 17, for every key and message of the right lengths. -/
theorem encapsInternal (ek : 𝔹 (384 * k + 32)) (m : 𝔹 32) : Limit (MlKem.encapsInternal params · ek.toList m.toList)
    ((ML_KEM.Encaps_internal ek m).map fun r => (r.1.toList, r.2.toList)) := by
  simp only [MlKem.encapsInternal, ML_KEM.Encaps_internal, H_eq, G_eq, Option.map_map, bind_pure_comp,
    Option.map_eq_map]
  exact (kpkeEncrypt ..).map fun _ => rfl

/-- Algorithm 18, for every key and ciphertext of the right lengths. -/
theorem decapsInternal (dk : 𝔹 (768 * k + 96)) (c : 𝔹 (32 * (du * k + dv))) :
    Limit (MlKem.decapsInternal params · dk.toList c.toList) ((ML_KEM.Decaps_internal dk c).map Vector.toList) := by
  have e : dk.toList.take (384 * k) = (slice dk 0 (384 * k) : 𝔹 (384 * k)).toList := take_drop dk 0 ..
  have ite {c : Prop} [Decidable c] (a b : 𝔹 32) : (if c then pure a else pure b : IfEnds _) = pure (if c then a else b) := by
    split <;> rfl
  simp only [MlKem.decapsInternal, ML_KEM.Decaps_internal, show params.k = k from rfl, e,
    take_drop dk (384 * k) (384 * k + 32) (768 * k + 32) (by omega), take_drop dk (768 * k + 32) 32 (768 * k + 64)
    (by omega), take_drop dk (768 * k + 64) 32 (768 * k + 96) (by omega), kpkeDecrypt, G_eq, J_eq, ite, Option.map_map,
    bind_pure_comp, Option.map_eq_map]
  refine (kpkeEncrypt ..).map fun c' => ?_
  simp only [Function.comp, ne_eq, Vector.toList_inj]; split <;> rfl

/-- The check of 7.2, for every string of bytes. -/
theorem ekCheck (ek : Bytes) : MlKem.ekCheck params ek = (EncapsulationKeyCheck ek).isSome := by
  unfold MlKem.ekCheck EncapsulationKeyCheck
  split
  next h => simp [MlKem.Params.ekLen, params, h]
  next h =>
    have h : ek.length = 384 * k + 32 := by omega
    have e : ek.take (384 * k) = (slice (first (384 * k + 32) ek) 0 (384 * k) : 𝔹 (32 * 12 * k)).toList := by
      simp [toList_slice, List.take_take]
    simp only [MlKem.Params.ekLen, params, e, decodeVec, encodeVec, h]
    split <;> simp_all

end Agree.Fips203
