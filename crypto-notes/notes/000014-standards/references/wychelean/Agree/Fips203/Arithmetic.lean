import Standards.Fips203.Lemmas
import Wychelean.KEM.MLKEM.Encode
import Agree.Fips202
import Agree.Loops

/-! The conversions, the sampling from bytes and the arithmetic of FIPS 203, sections 4.1 to 4.3. -/
namespace Agree.Fips203
open Standards Standards.Fips203 Wychelean.KEM

theorem foldl_fill {α : Type} {n} (g : Fin n → α) (v : Vector α n) :
    (List.finRange n).foldl (fun v (i : Fin n) => v.set i (g i)) v = .ofFn g := foldl_set (fun i _ => g i) v

/-- Their elements of `R_q` and `T_q`, as ours. -/
def rq (f : MLKEM.Polynomial) : Rq := f.coeffs
def tq (f : MLKEM.Tq) : Tq := f.coeffs

theorem slice_agrees {ℓ} (B : Vector UInt8 ℓ) (k s m h h') :
    bytes (Wychelean.slice B k s h) = slice (bytes B) k m h' := by
  ext1; simp [Wychelean.slice, slice]

theorem append {m n} (x : Vector UInt8 m) (y : Vector UInt8 n) : bytes (x.append y) = bytes x ++ bytes y :=
  bytes_append x y
theorem toList_append {m n} (x : Vector UInt8 m) (y : Vector UInt8 n) :
    (bytes (x.append y)).toList = (bytes x).toList ++ (bytes y).toList := by rw [append, Vector.toList_append]

/-- 2.3. -/
theorem round_agrees : Wychelean.rat_round = Standards.Fips203.round := rfl
theorem bitRev_agrees (i : Nat) : Wychelean.bitRev 7 i = BitRev7 (Fin.ofNat 128 i) := by
  have : ∀ i : Fin 128, Wychelean.bitRev 7 i = BitRev7 i := by decide +kernel
  rw [← this]; unfold Wychelean.bitRev
  rw [show Nat.bitsn i 7 = Nat.bitsn (Fin.ofNat 128 i) 7 by
    ext j hj; simpa [Nat.bitsn, hj] using (Nat.testBit_mod_two_pow i 7 j).symm]

theorem val_intCast (x : Int) {m m' : Nat} [NeZero m'] (h : m = m') : (x : ZMod m).val = (x mod m').val := by
  subst h; rw [val_mod, ← ZMod.val_intCast]; rfl

theorem ζ_pow (e : Nat) : (MLKEM.ζ ^ e : ZMod 3329) = (ζ ^ e mod q : Z q) :=
  Fin.ext (.trans (by push_cast; rfl) (val_intCast (m := 3329) _ rfl))

variable {n : Nat}

/-- Equation 4.4, for every input, as are the theorems below that name no condition. -/
theorem H_agrees (s : Vector UInt8 n) : bytes (MLKEM.H s) = H (bytes s) := Agree.Fips202.sha3_256 s
theorem J_agrees (s : Vector UInt8 n) : bytes (MLKEM.J s) = J (bytes s) := Agree.Fips202.shake256 s 32

/-- Equation 4.5. -/
theorem G_agrees (s : Vector UInt8 n) : (MLKEM.G s).map bytes bytes = G (bytes s) := by
  simp only [MLKEM.G, Wychelean.split, Prod.map, G]
  rw [slice_agrees _ _ _ 32, slice_agrees _ _ _ 64, Agree.Fips202.sha3_512]; rfl

/-- Equation 4.3, for `η` equal to 2 or 3. -/
theorem PRF_agrees (η : MLKEM.Η) (s : Vector UInt8 32) (b : UInt8) :
    bytes (MLKEM.PRF η s b) = PRF η (bytes s) b.toBitVec := by
  rw [MLKEM.PRF, Agree.Fips202.shake256, PRF, Standards.Fips203.SHAKE256, toList_append]
  congr 1; ext i hi
  simp only [Vector.getElem_cast, Standards.Fips202.Functions.text_SHAKE256, Standards.Fips202.SHAKE256,
    Standards.Fips202.KECCAK, Standards.Fips202.getElem_SPONGE, bytes, Vector.toList_map]
  rfl

/-- Algorithms 3 and 4. -/
theorem BitsToBytes_agrees (b : Vector Bool (8 * n)) : bytes (Wychelean.bitsToBytes b) = BitsToBytes b := by
  rw [BitsToBytes_eq, bitsToBytes]
theorem BytesToBits_agrees (B : Vector UInt8 n) : Wychelean.bytesToBits B = BytesToBits (bytes B) :=
  Vector.toList_inj.1 ((bytesToBits B).trans (BytesToBits_eq _).symm)

/-- Equations 4.7 and 4.8, for `1 ≤ d < 12`. Elements of `ℤ_m` are compared by their values. -/
theorem Compress_agrees {d} (x : Z q) (h) : (MLKEM.Compress d x h).val = (Compress d x).val :=
  val_intCast _ (if_yes h.2 ..)
theorem Decompress_agrees {d} (y : ZMod (MLKEM.m d)) (y' : Z (2 ^ d)) (e : y.val = y'.val) (h) :
    MLKEM.Decompress d y h = Decompress d y' := by
  refine Fin.ext ((val_intCast (m := 3329) _ rfl).trans ?_)
  rw [e]; rfl

theorem sum_eq (n : Nat) (f : Fin n → Nat) : ∑ j, f j = sum n f := by
  rw [Finset.sum_eq_multiset_sum]; rfl

theorem m_eq (d m : Nat) [h : Modulus d m] : MLKEM.m d = m := by
  have := h.valid; unfold MLKEM.m; split <;> simp_all; omega

/-- Algorithms 5 and 6, for `1 ≤ d ≤ 12`. -/
theorem ByteEncode_agrees {d m} [Modulus d m] (F : Vector (ZMod (MLKEM.m d)) 256) (F' : Vector (Z m) 256)
    (e : ∀ i : Fin 256, F[i].val = F'[i].val) (h) : bytes (MLKEM.ByteEncode d F h) = ByteEncode d F' := by
  have bit (a : Nat) : Bool.ofNat (a % 2) = decide (a % 2 = 1) := by simp [Bool.ofNat]
  simp only [MLKEM.ByteEncode, ByteEncode, forIn'_finRange, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, BitsToBytes_agrees, bit, ← e]
  have len : 256 * d = 8 * (32 * d) := by omega
  refine congrArg _ ((List.foldl_hom (Vector.cast len) fun b i => ?_).symm.trans (by congr 1; ext1; simp))
  refine (congrArg Prod.fst (List.foldl_hom (Prod.map (Vector.cast len) id) (init := (b, F[i].val)) fun s j => ?_))
  refine Prod.ext ?_ (by simp)
  ext1; simp [Vector.getElem_set]
theorem ByteDecode_agrees {d m} [Modulus d m] (B : Vector UInt8 (32 * d)) (h) (i : Fin 256) :
    (MLKEM.ByteDecode B h)[i].val = (ByteDecode d (m := m) (bytes B))[i].val := by
  have := Modulus.neZero d m
  simp only [MLKEM.ByteDecode, ByteDecode, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure,
    BytesToBits_agrees, foldl_fill, Fin.getElem_fin, Vector.getElem_ofFn, ← sum_eq]
  rw [← val_intCast _ (m_eq d m)]; push_cast; rfl

/-- Algorithm 8, for `η` equal to 2 or 3. -/
theorem SamplePolyCBD_agrees {η : MLKEM.Η} (B : Vector UInt8 (64 * η)) :
    rq (MLKEM.SamplePolyCBD B) = SamplePolyCBD η (bytes B) := by
  simp only [rq, MLKEM.SamplePolyCBD, SamplePolyCBD, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, BytesToBits_agrees, foldl_fill, sum_eq]
  refine congrArg _ (funext fun i => Fin.ext (.trans ?_ (val_intCast (m := 3329) _ rfl)))
  push_cast; rfl

/-- Algorithm 12. -/
theorem BaseCaseMultiply_agrees : MLKEM.BaseCaseMultiply = BaseCaseMultiply := rfl

/-- Algorithm 11. -/
theorem MultiplyNTTs_agrees (f g : MLKEM.Tq) : tq (f * g) = tq f ×T tq g := by
  show (MLKEM.MultiplyNTTs f g).coeffs = _
  simp only [MLKEM.MultiplyNTTs, MultiplyNTTs, forIn'_finRange, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, ζ_pow, bitRev_agrees, Fin.ofNat_val_eq_self]
  rfl

theorem foldl_attach {σ} {l l' : List Nat} (e : l = l') (f : σ → {x // x ∈ l} → σ) (s : σ) :
    l.attach.foldl f s = l'.attach.foldl (fun s (x : {x // x ∈ l'}) => f s ⟨x, e ▸ x.2⟩) s := by subst e; rfl

theorem range_within (start len h) : List.range' start (Std.Legacy.Range.size ⟨start, start + len, 1, h⟩) =
    loop start (· < start + len) (· + 1) (start + len - ·) := range_eq_loop ⟨start, start + len, 1, h⟩

theorem range_starts {len} (hl : len ∈ [2, 4, 8, 16, 32, 64, 128]) (h) :
    List.range' 0 (Std.Legacy.Range.size ⟨0, 256, 2 * len, h⟩) (2 * len) =
      loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl) := range_eq_loop ⟨0, 256, 2 * len, h⟩

theorem entry_forward (g : Rq) {j len} (h : j + len < 256) (pos : 0 < len) (z x) :
    entry ((g.set (j + len) (g[j] - z * g[j + len])).set j
      ((g.set (j + len) (g[j] - z * g[j + len]))[j] + z * g[j + len])) x =
    if x = j then entry g j + z * entry g (j + len)
    else if x = j + len then entry g j - z * entry g (j + len) else entry g x := by
  simp only [← entry_eq, entry_set]; grind

theorem entry_backward (g : Rq) {j len} (h : j + len < 256) (pos : 0 < len) (z x) :
    entry ((g.set j (g[j] + g[j + len])).set (j + len) (z * ((g.set j (g[j] + g[j + len]))[j + len] - g[j]))) x =
    if x = j then entry g j + entry g (j + len)
    else if x = j + len then z * (entry g (j + len) - entry g j) else entry g x := by
  simp only [← entry_eq, entry_set]; grind

/-- A loop over `l` whose counter follows `c`. -/
theorem foldl_passes {σ} (l : List Nat) (c c' : Nat → Nat) (pass : σ → Nat → σ) (F : σ × Nat → {x // x ∈ l} → σ × Nat)
    (hF : ∀ g i len h, i = c len → F (g, i) ⟨len, h⟩ = (pass g len, c' len)) (s : σ) (i : Nat)
    (chain : (i :: l.map c').zip (l.map c) |>.all fun p => p.1 = p.2) :
    (l.attach.foldl F (s, i)).1 = l.foldl pass s := by
  induction l generalizing s i with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at chain
    rw [List.attach_cons, List.foldl_cons, hF _ _ _ _ chain.1, List.foldl_map]
    exact ih _ (fun g i len h => hF g i len _) _ _ chain.2

/-- Algorithm 9. -/
theorem NTT_agrees (f : MLKEM.Polynomial) : tq f.NTT = NTT (rq f) := by
  simp only [NTT_eq, tq, MLKEM.Polynomial.NTT, Std.Legacy.Range.forIn'_eq_forIn'_range',
    List.forIn'_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, ζ_pow, bitRev_agrees]
  refine foldl_passes _ (128 / ·) (256 / ·) forward _ (fun g i len hl hi => ?_) _ 1 (by decide)
  have hl : len ∈ [2, 4, 8, 16, 32, 64, 128] := by simp at hl ⊢; omega
  simp only [foldl_attach (range_starts hl _), foldl_attach (range_within _ _ _)]
  refine (foldl_starts hl (fun i x y => x + zeta i * y) (fun i x y => x - zeta i * y)
    (· + 1) (i + ·) (fun _ _ => rfl) g _
    fun s start => foldl_within (fun x y => x + zeta s.2 * y) (fun x y => x - zeta s.2 * y)
      _ _ fun g j x => ?_).trans ?_
  · exact entry_forward g (butterfly_lt hl (loop_cond start.2 :) (loop_cond j.2).2) (by simp at hl; omega) _ x
  · rw [forward, ← hi]; congr 1; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Algorithm 10. -/
theorem NTTinv_agrees (f : MLKEM.Tq) : rq f.NTTInv = NTTinv (tq f) := by
  simp only [NTTinv_eq, rq, MLKEM.Tq.NTTInv, Std.Legacy.Range.forIn'_eq_forIn'_range',
    List.forIn'_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, ζ_pow, bitRev_agrees]
  refine congrArg (fun g : Rq => (3303 : Z q) • g)
    (foldl_passes _ (256 / · - 1) (128 / · - 1) backward _ (fun g i len hl hi => ?_) _ 127 (by decide))
  simp only [foldl_attach (range_starts hl _), foldl_attach (range_within _ _ _)]
  refine (foldl_starts hl (fun _ x y => x + y) (fun i x y => zeta i * (y - x))
    (· - 1) (i - ·) (fun _ _ => rfl) g _
    fun s start => foldl_within (fun x y => x + y) (fun x y => zeta s.2 * (y - x))
      _ _ fun g j x => ?_).trans ?_
  · exact entry_backward g (butterfly_lt hl (loop_cond start.2 :) (loop_cond j.2).2) (by simp at hl; omega) _ x
  · rw [backward, ← hi]; congr 1; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Agree.Fips203
