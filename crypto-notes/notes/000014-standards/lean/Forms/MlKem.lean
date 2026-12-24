import Standards.Fips203.Lemmas

/-! Facts about the library's FIPS 203 in the forms in which the notes write it: lists, and sums over ranges. -/
namespace Agree.MlKem
open Standards Standards.Fips203

theorem map_finRange {α} (n : Nat) (f : Nat → α) : (List.finRange n).map (f ·.val) = (List.range n).map f :=
  List.ext_getElem (by simp) (by simp)

theorem map_range_eq {α n} {f : Nat → α} {v : Vector α n} (h : ∀ i (h : i < n), f i = v[i]) :
    (List.range n).map f = v.toList :=
  List.ext_getElem (by simp) fun i hi _ => by simpa using h i (by simpa using hi)

/-- Pieces of one length, laid end to end. -/
theorem flatMap_range {α} (n d : Nat) (g : Nat → Nat → α) :
    ((List.range n).flatMap fun i => (List.range d).map (g i)) = (List.range (d * n)).map fun t => g (t / d) (t % d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_add, List.map_append, List.map_map,
      List.flatMap_singleton]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    have := List.mem_range.1 hj
    simp [Nat.mul_add_div (show 0 < d by omega), Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]

theorem toList_eq_map {α n} (v : Vector α n) (x : α) : v.toList = (List.range n).map (v.toList.getD · x) :=
  List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h]

theorem flatMap_eq {k α β} {f : Nat → List α} {v : Vector β k} {g : β → List α} (h : ∀ i : Fin k, f i = g v[i]) :
    (List.range k).flatMap f = v.toList.flatMap g := by
  rw [List.flatMap_def, map_range_eq (v := v.map g) fun i hi => by simpa using h ⟨i, hi⟩, Vector.toList_map,
    List.flatMap_def]

theorem sum_eq {n : Nat} {f : Nat → Nat} {g : Fin n → Nat} (h : ∀ j : Fin n, f j = g j) :
    ((List.range n).map f).sum = sum n g := by
  rw [← map_finRange, sum, funext h]

theorem flatMap_pairs {α} (v : Vector α 256) (f : Nat → List α)
    (h : ∀ i : Fin 128, f i = [v[2 * i.val], v[2 * i.val + 1]]) : (List.range 128).flatMap f = v.toList := by
  have e := flatMap_range 128 2 fun i j => v.toList.getD (2 * i + j) v[0]
  simp only [Nat.div_add_mod] at e
  refine Eq.trans ?_ (e.trans (toList_eq_map ..).symm)
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  have := List.mem_range.1 hi
  simp [h ⟨i, this⟩, List.range_succ, show 2 * i < 256 by omega, show 2 * i + 1 < 256 by omega]

/-- Layers of the transforms on another form `view` of the arrays. The roots have indices below 128. -/
theorem foldl_view {σ} {view : Rq → σ} {f : σ → Nat → σ} {g : Rq → Nat → Rq} {lens : List Nat}
    (hl : ∀ len ∈ lens, ∀ i < 256, 128 / len + i / (2 * len) < 128 ∧ 256 / len - 1 - i / (2 * len) < 128)
    (h : ∀ w len, (∀ i < 256, 128 / len + i / (2 * len) < 128 ∧ 256 / len - 1 - i / (2 * len) < 128) →
      f (view w) len = view (g w len)) (w : Rq) : lens.foldl f (view w) = view (lens.foldl g w) := by
  induction lens generalizing w with
  | nil => rfl
  | cons l ls ih => rw [List.foldl_cons, h w l (hl l (.head _)), ih (fun l h => hl l (.tail _ h)), List.foldl_cons]

theorem sum_last {k} (f : Fin (k + 1) → Tq) : sum (k + 1) f = sum k (f ·.castSucc) + f (.last k) := by
  induction k with
  | zero => ext1; simp [sum, List.finRange_succ]
  | succ k ih => rw [sum_succ, ih, sum_succ]; ext1; simp; grind

theorem round_div (a b : Nat) (hb : 0 < b) : round (a / b) = ((2 * a + b) / (2 * b) : Nat) := by
  have pos : (0 : Rat) < (2 * b : Nat) := Rat.natCast_pos.2 (by omega)
  have e : (a / b + 1 / 2 : Rat) = (2 * a + b : Nat) / (2 * b : Nat) := by
    have : (b : Rat) ≠ 0 := by simp; omega
    simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat]; grind
  have lt (x : Nat) : (round (a / b)) < x ↔ (2 * a + b) / (2 * b) < x := by
    rw [round, e, Rat.floor_lt_iff, Rat.div_lt_iff pos, Nat.div_lt_iff_lt_mul (by omega), Rat.intCast_natCast,
      ← Rat.natCast_mul, Rat.natCast_lt_natCast]
  have := lt ((2 * a + b) / (2 * b)); have := lt ((2 * a + b) / (2 * b) + 1); omega

theorem val_Compress (d : Nat) (x : Z q) : (Compress d x).val = (2 * (2 ^ d * x) + q) / (2 * q) % 2 ^ d := by
  have : (2 ^ d / q * x.val : Rat) = (2 ^ d * x.val : Nat) / q := by simp; grind
  rw [Compress, val_mod, this, round_div _ _ (by decide), ← Int.natCast_emod, Int.toNat_natCast]

theorem val_Decompress (d : Nat) (y : Z (2 ^ d)) : (Decompress d y).val = (2 * (q * y) + 2 ^ d) / (2 * 2 ^ d) % q := by
  have : (q / 2 ^ d * y.val : Rat) = (q * y.val : Nat) / (2 ^ d : Nat) := by simp; grind
  rw [Decompress, val_mod, this, round_div _ _ (Nat.two_pow_pos d), ← Int.natCast_emod, Int.toNat_natCast]

/-- The bits that Algorithm 5 packs. -/
theorem bits_ByteEncode (d : Nat) {m} [Modulus d m] (F : Vector (Z m) 256) :
    bitsOfBytesLsb (ByteEncode d F) = F.toList.flatMap fun a => (List.range d).map a.val.testBit := by
  have := Modulus.neZero d m
  have pos : 0 < d := by have := Modulus.valid (d := d) (m := m); omega
  rw [← BytesToBits_eq, toList_eq_map F 0, List.flatMap_map, flatMap_range]
  refine List.ext_getElem (by simp; omega) fun t h _ => ?_
  have h : t / d < 256 := Nat.div_lt_of_lt_mul (by simp at h; omega)
  have := getElem_ByteEncode F (t / d) (t % d) h (Nat.mod_lt _ pos)
  simp only [Nat.div_add_mod'] at this
  simp [this, h]

theorem toList_ByteEncode_vec (d : Nat) {m k} [Modulus d m] (F : Vector (Vector (Z m) 256) k) :
    (ByteEncode.vec d F).toList = F.toList.flatMap fun f => (ByteEncode d f).toList := by
  cases F; simp [ByteEncode.vec, Vector.toList_cast, Vector.flatMap, Vector.toList, Array.toList_flatMap]

theorem bitsOfBytesLsb_inj {X Y : Bytes} (h : bitsOfBytesLsb X = bitsOfBytesLsb Y) : X = Y := by
  have len : X.length = Y.length := by have := congrArg List.length h; simp at this; omega
  refine List.ext_getElem len fun i h₁ h₂ => BitVec.eq_of_getElem_eq fun j hj => ?_
  have := List.getElem_of_eq h (i := 8 * i + j) (by simp; omega)
  simpa [getElem_bitsOfBytesLsb, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega] using this

end Agree.MlKem
