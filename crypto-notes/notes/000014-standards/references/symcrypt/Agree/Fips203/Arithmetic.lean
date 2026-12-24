import Standards.Fips203.Lemmas
import Spec.MLKEM.Spec
import Agree.Fips202

/-! The conversions, the sampling from bytes and the arithmetic of FIPS 203, sections 4.1 to 4.3. -/
namespace Agree.Fips203
open Standards Standards.Fips203 Aeneas Aeneas.Notations.SRRange

/-- A loop from 0 below `n`, as a fold. -/
theorem forIn'_range {σ : Type} (n : Nat) (s : σ) (f : (i : Nat) → i ∈ [0:n] → σ → σ) :
    forIn' (m := Id) [0:n] s (fun i h s => pure (.yield (f i h s))) =
      pure ((List.finRange n).foldl (fun s (i : Fin n) => f i ⟨Nat.zero_le _, i.isLt, Nat.mod_one _⟩ s) s) := by
  have e : (List.range' 0 (SRRange.size [0:n]) 1) = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) (by simp)
  rw [SRRange.forIn'_eq_forIn'_range', List.forIn'_congr e rfl (fun _ _ _ => rfl), List.forIn'_map]
  simp only [List.forIn'_pure_yield_eq_foldl]
  rw [List.foldl_subtype (g := fun s (i : Fin n) => f i ⟨Nat.zero_le _, i.isLt, Nat.mod_one _⟩ s) fun _ _ _ => rfl,
    List.unattach_attach]

/-- A loop that sets every entry. -/
theorem foldl_set {α : Type} {n} (g : Fin n → α) (v : Vector α n) :
    (List.finRange n).foldl (fun v (i : Fin n) => v.set i (g i)) v = .ofFn g :=
  Vector.ext fun i h => by
    simpa using foldl_finRange (f := fun (v : Vector α n) (i : Fin n) => v.set i (g i)) (s := v)
      (fun t (v : Vector α n) => ∀ i (h : i < n), i < t → v[i] = g ⟨i, h⟩) (by simp)
      (fun t v ih i h _ => by rw [Vector.getElem_set]; grind) i h h

theorem slice_agrees {α ℓ} (B : Vector α ℓ) (k s m h h') : Spec.slice B k s h = Standards.slice B k m h' := rfl

theorem bitRev_agrees (i : Nat) : bitRev 7 i = BitRev7 (Fin.ofNat 128 i) := by
  have : ∀ i : Fin 128, _root_.bitRev 7 i = BitRev7 i := by decide +kernel
  rw [← this]; unfold _root_.bitRev
  rw [show Nat.bitsn i 7 = Nat.bitsn (Fin.ofNat 128 i) 7 by
    ext j hj; simpa [Nat.bitsn, hj] using (Nat.testBit_mod_two_pow i 7 j).symm]

theorem natCast (x : Nat) : ((x : ZMod 3329) : Z q) = x mod q :=
  Fin.ext ((ZMod.val_natCast 3329 x).trans (by rw [val_mod]; simp only; omega))

theorem ζ_pow (e : Nat) : (Spec.MLKEM.ζ ^ e : ZMod 3329) = (ζ ^ e mod q : Z q) := by
  rw [show ((ζ : Nat) : Int) ^ e = (ζ ^ e : Nat) by simp, ← natCast, Nat.cast_pow]; rfl

/-- For every input, as are the theorems below that name no condition. -/
theorem H_agrees {n} (s : 𝔹 n) : Spec.MLKEM.H s = H s := Agree.Fips202.sha3_256 s
theorem J_agrees {n} (s : 𝔹 n) : Spec.MLKEM.J s = J s := Agree.Fips202.shake256 s 32
theorem G_agrees {n} (s : 𝔹 n) : Spec.MLKEM.G s = G s := by
  simp only [Spec.MLKEM.G, Agree.Fips202.sha3_512]; rfl
theorem PRF_agrees (η : Spec.MLKEM.Η) (s : 𝔹 32) (b : BitVec 8) : Spec.MLKEM.PRF η s b = PRF η s b := by
  rw [Spec.MLKEM.PRF, Agree.Fips202.shake256, Standards.Fips203.PRF, Standards.Fips203.SHAKE256]
  congr 1; ext i hi
  simp only [Vector.getElem_cast, Standards.Fips202.Functions.text_SHAKE256, Standards.Fips202.SHAKE256,
    Standards.Fips202.KECCAK, Standards.Fips202.getElem_SPONGE]
  rw [show (Vector.append s #v[b]).toList = s.toList ++ [b] from Vector.toList_append]

theorem BitsToBytes_agrees {ℓ} (b : Vector Bool (8 * ℓ)) : Spec.MLKEM.BitsToBytes b = BitsToBytes b := by
  rw [BitsToBytes_eq]; exact Agree.Fips202.bitsToBytes b
theorem BytesToBits_agrees {ℓ} (B : 𝔹 ℓ) : Spec.MLKEM.BytesToBits B = BytesToBits B :=
  Vector.toList_inj.1 ((Agree.Fips202.bytesToBits B).trans (BytesToBits_eq B).symm)

/-- The outside file also has Algorithms 3 and 4 as loops. -/
theorem BitsToBytes_loop_agrees {ℓ} (b : Vector Bool (8 * ℓ)) : Spec.bitsToBytes_alg3 b = BitsToBytes b := by
  simp only [Spec.bitsToBytes_alg3, BitsToBytes, forIn'_range, List.forIn_pure_yield_eq_foldl]
  push_cast; rfl
theorem BytesToBits_loop_agrees {ℓ} (B : 𝔹 ℓ) : Spec.bytesToBits_alg4 B = BytesToBits B := by
  have bit : ∀ x : BitVec 8, decide (x % 2 ≠ 0) = decide (x % 2 = 1) := by decide +kernel
  simp only [Spec.bytesToBits_alg4, BytesToBits, forIn'_range, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, bit]
  refine congrArg Prod.fst (List.foldl_hom Prod.swap (init := (B, _)) fun s i => ?_).symm
  exact List.foldl_hom Prod.swap (init := s) fun _ _ => rfl

theorem val_intCast (x : Int) {m m' : Nat} [NeZero m'] (h : m = m') : (x : ZMod m).val = (x mod m').val := by
  subst h; rw [val_mod, ← ZMod.val_intCast]; rfl

/-- For `1 ≤ d < 12`. Elements of `ℤ_m` are compared by their values. -/
theorem Compress_agrees {d} (x : Z q) (h) : (Spec.MLKEM.Compress d x h).val = (Compress d x).val :=
  val_intCast _ (if_pos h.2)

theorem Decompress_agrees {d} (y : ZMod (Spec.MLKEM.m d)) (y' : Z (2 ^ d)) (e : y.val = y'.val) (h) :
    Spec.MLKEM.Decompress d y h = Decompress d y' := by
  refine Fin.ext ((val_intCast (m := 3329) _ rfl).trans ?_)
  rw [e]; rfl

theorem sum_eq (n : Nat) (f : Fin n → Nat) : ∑ j, f j = sum n f := by
  rw [Finset.sum_eq_multiset_sum]; rfl

theorem m_eq (d m : Nat) [h : Modulus d m] : Spec.MLKEM.m d = m := by
  have := h.valid; unfold Spec.MLKEM.m; split <;> simp_all; omega

/-- For `1 ≤ d ≤ 12`. -/
theorem ByteEncode_agrees {d m} [Modulus d m] (F : Spec.MLKEM.Polynomial (Spec.MLKEM.m d)) (F' : Vector (Z m) 256)
    (e : ∀ i : Fin 256, F[i].val = F'[i].val) (h) : Spec.MLKEM.ByteEncode d F h = ByteEncode d F' := by
  have bit (a : Nat) : Bool.ofNat (a % 2) = decide (a % 2 = 1) := by simp [Bool.ofNat]
  simp only [Spec.MLKEM.ByteEncode, ByteEncode, forIn'_range, List.forIn_pure_yield_eq_foldl, bind_pure_comp,
    map_pure, Id.run_pure, BitsToBytes_agrees, bit, ← e]
  have len : 256 * d = 8 * (32 * d) := by omega
  refine congrArg _ ((List.foldl_hom (Vector.cast len) fun b i => ?_).symm.trans (by congr 1; ext1; simp))
  refine (congrArg Prod.fst (List.foldl_hom (Prod.map (Vector.cast len) id) (init := (b, F[i].val)) fun s j => ?_))
  refine Prod.ext ?_ (by simp)
  ext1; simp [Vector.getElem_set]

theorem ByteDecode_agrees {d m} [Modulus d m] (B : 𝔹 (32 * d)) (h) (i : Fin 256) :
    (Spec.MLKEM.ByteDecode B h)[i].val = (ByteDecode d (m := m) B)[i].val := by
  have := Modulus.neZero d m
  simp only [Spec.MLKEM.ByteDecode, ByteDecode, forIn'_range, pure_bind, Id.run_pure, BytesToBits_agrees, foldl_set,
    Fin.getElem_fin, Vector.getElem_ofFn, ← sum_eq]
  rw [← val_intCast _ (m_eq d m)]; push_cast; rfl

/-- For `η` equal to 2 or 3. -/
theorem SamplePolyCBD_agrees {η : Spec.MLKEM.Η} (B : 𝔹 (64 * η)) : Spec.MLKEM.SamplePolyCBD B = SamplePolyCBD η B := by
  simp only [Spec.MLKEM.SamplePolyCBD, SamplePolyCBD, forIn'_range, pure_bind, Id.run_pure, BytesToBits_agrees,
    foldl_set, sum_eq]
  refine congrArg _ (funext fun i => Fin.ext (.trans ?_ (val_intCast (m := 3329) _ rfl)))
  push_cast; rfl

theorem BaseCaseMultiply_agrees : Spec.MLKEM.BaseCaseMultiply = BaseCaseMultiply := rfl

theorem MultiplyNTTs_agrees : Spec.MLKEM.MultiplyNTTs = MultiplyNTTs := by
  funext (f : Tq) (g : Tq)
  simp only [Spec.MLKEM.MultiplyNTTs, MultiplyNTTs, forIn'_range, List.forIn_pure_yield_eq_foldl, pure_bind,
    Id.run_pure, ζ_pow, bitRev_agrees, Fin.ofNat_val_eq_self]
  rfl

theorem foldl_attach {σ} {l l' : List Nat} (e : l = l') (f : σ → {x // x ∈ l} → σ) (s : σ) :
    l.attach.foldl f s = l'.attach.foldl (fun s (x : {x // x ∈ l'}) => f s ⟨x, e ▸ x.2⟩) s := by subst e; rfl

theorem range_within (start len h) : List.range' start (SRRange.size ⟨start, start + len, 1, h⟩) =
    loop start (· < start + len) (· + 1) (start + len - ·) := by
  have (n a) (e : a + n = start + len) : List.range' a n = loop a (· < start + len) (· + 1) (start + len - ·) := by
    induction n generalizing a with
    | zero => rw [loop, dif_neg (by omega)]; rfl
    | succ n ih => rw [loop, dif_pos (by omega), ← ih _ (by omega)]; rfl
  exact this _ _ (by simp)

theorem range_starts {len} (hl : len ∈ [2, 4, 8, 16, 32, 64, 128]) (h) :
    List.range' 0 (SRRange.size ⟨0, 256, 2 * len, h⟩) (2 * len) =
      loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end hl) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel +revert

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
    (chain : (i :: l.map c').zip (l.map c) |>.all fun p => p.1 = p.2) : (l.attach.foldl F (s, i)).1 = l.foldl pass s := by
  induction l generalizing s i with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at chain
    rw [List.attach_cons, List.foldl_cons, hF _ _ _ _ chain.1, List.foldl_map]
    exact ih _ (fun g i len h => hF g i len _) _ _ chain.2

theorem NTT_agrees : Spec.MLKEM.NTT = NTT := by
  funext (f : Rq)
  simp only [Spec.MLKEM.NTT, DivRange.forIn'_eq_forIn_divRange, SRRange.forIn'_eq_forIn'_range',
    List.forIn'_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, ζ_pow, bitRev_agrees, NTT_eq]
  rw [foldl_attach (show divRange 128 1 2 = [128, 64, 32, 16, 8, 4, 2] by decide +kernel)]
  refine foldl_passes _ (128 / ·) (256 / ·) forward _ ?_ f 1 (by decide)
  · rintro g i len hl hi
    have hl : len ∈ [2, 4, 8, 16, 32, 64, 128] := by simp at hl ⊢; omega
    simp only [foldl_attach (range_starts hl _), foldl_attach (range_within _ _ _)]
    refine (foldl_starts hl (fun i x y => x + zeta i * y) (fun i x y => x - zeta i * y)
      (· + 1) (i + ·) (fun _ _ => rfl) g _
      fun s start => foldl_within (fun x y => x + zeta s.2 * y) (fun x y => x - zeta s.2 * y)
        _ _ fun g j x => ?_).trans ?_
    · exact entry_forward g (butterfly_lt hl (loop_cond start.2 :) (loop_cond j.2).2) (by simp at hl; omega) _ x
    · rw [forward, ← hi]; congr 1; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem NTTinv_agrees : Spec.MLKEM.NTTInv = NTTinv := by
  funext (f : Tq)
  simp only [Spec.MLKEM.NTTInv, MulRange.forIn'_eq_forIn_MulRange, SRRange.forIn'_eq_forIn'_range',
    List.forIn'_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure, ζ_pow, bitRev_agrees, NTTinv_eq]
  rw [foldl_attach (show mulRange 256 2 _ 2 _ = [2, 4, 8, 16, 32, 64, 128] by decide +kernel)]
  refine (congrArg (Vector.map _) (foldl_passes _ (256 / · - 1) (128 / · - 1) backward _ ?_ f 127 (by decide))).trans
    (congrArg (Vector.map · _) (funext fun x : Z q => Fin.mul_comm x 3303))
  · rintro g i len hl hi
    simp only [foldl_attach (range_starts hl _), foldl_attach (range_within _ _ _)]
    refine (foldl_starts hl (fun _ x y => x + y) (fun i x y => zeta i * (y - x))
      (· - 1) (i - ·) (fun _ _ => rfl) g _
      fun s start => foldl_within (fun x y => x + y) (fun x y => zeta s.2 * (y - x))
        _ _ fun g j x => ?_).trans ?_
    · exact entry_backward g (butterfly_lt hl (loop_cond start.2 :) (loop_cond j.2).2) (by simp at hl; omega) _ x
    · rw [backward, ← hi]; congr 1; simp at hl; rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Agree.Fips203
