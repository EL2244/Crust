import Standards.Fips202.Lemmas
import Standards.Rfc9861Second

/-! The permutation of A.1 is that of 2.2. -/
namespace Standards.Rfc9861Second
open Fips202

theorem testBit_bytes (X : Bytes) (k : Nat) :
    (natOfBytesLE X).testBit k = (X[k / 8]?.getD 0).getLsbD (k % 8) := by
  induction X generalizing k with
  | nil => simp [natOfBytesLE]
  | cons b X ih =>
    rw [show natOfBytesLE (b :: X) = 2 ^ 8 * natOfBytesLE X + b.toNat from Nat.add_comm ..,
      Nat.testBit_two_pow_mul_add _ b.isLt, ih]
    split
    next h => simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, BitVec.getLsbD]
    next h =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
      simp

theorem testBit_bits (X : Bits) (k : Nat) : (natOfBitsLsb X).testBit k = X[k]?.getD false := by
  induction X generalizing k with
  | nil => simp [natOfBitsLsb]
  | cons b X ih =>
    rw [show natOfBitsLsb (b :: X) = 2 ^ 1 * natOfBitsLsb X + b.toNat from Nat.add_comm ..,
      Nat.testBit_two_pow_mul_add _ (by cases b <;> decide), ih]
    cases k <;> cases b <;> simp

theorem getElem_bits (X : Bytes) (k : Nat) (h) :
    (bitsOfBytesLsb X)[k]'h = (X[k / 8]'(by simp at h; omega)).getLsbD (k % 8) := by
  induction X generalizing k with
  | nil => simp [bitsOfBytesLsb] at h
  | cons b X ih =>
    simp only [show bitsOfBytesLsb (b :: X) = (bitsLsb b).toList ++ bitsOfBytesLsb X from rfl,
      List.getElem_append, Vector.length_toList]
    split
    next h => simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, bitsLsb, BitVec.getLsbD_eq_getElem h]
    next h =>
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 8 := ⟨k - 8, by omega⟩
      simp [ih]

theorem getLsbD_bytes {n} (X : Vector Bool (8 * n)) (i j : Nat) (hi : i < n) (hj : j < 8) :
    (bytesOfBitsLsb X)[i].getLsbD j = X[8 * i + j] := by
  rw [bytesOfBitsLsb, Vector.getElem_ofFn, BitVec.getLsbD_ofNat, testBit_bits]; simp [hj]

namespace A

/-- Bit `z` of a lane. -/
def bit (v : Lane) (z : Fin (w 1600)) : Bool := (v[z.val / 8]'(by have : z.val < 64 := z.isLt; omega)).getLsbD (z % 8)

@[simp] theorem bit_xor (u v z) : bit (u ^^^ v) z = (bit u z ^^ bit v z) := by
  show bit (Vector.zipWith _ u v) z = _; simp [bit]

@[simp] theorem bit_and (u v z) : bit (u &&& v) z = (bit u z && bit v z) := by
  show bit (Vector.zipWith _ u v) z = _; simp [bit]

@[simp] theorem bit_not (u z) : bit (~~~u) z = !bit u z := by
  show bit (Vector.map _ u) z = _; simp only [bit, Vector.getElem_map, BitVec.getLsbD_not]; simp [Nat.mod_lt]

theorem bit_ROL64 (u y z) : bit (ROL64 u y) z = bit u ((z - y) mod w 1600) := by
  have hz : z.val < 64 := z.isLt
  have e (k : Fin (w 1600)) : bit u k = (BitVec.ofNat 64 (natOfBytesLE u)).getLsbD k := by
    have : k.val < 64 := k.isLt
    rw [BitVec.getLsbD_ofNat, testBit_bytes]; simp [bit, this, show k.val / 8 < 8 by omega]
  rw [e]
  simp only [bit, ROL64, bytesLE, Vector.getElem_ofFn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_rotateLeft,
    Nat.div_add_mod, val_mod, show w 1600 = 64 from rfl, Nat.mod_lt _ (show 0 < 8 by omega), hz, decide_true,
    Bool.true_and]
  by_cases c : z.val < y % (8 * 8) <;> simp only [c] <;> refine congrArg (BitVec.getLsbD _) ?_ <;> omega

theorem lanes_cases (l : Lanes) : ∃ a b c d e f g h i j k m n o p q r s t u v w x y z, l =
    #v[#v[a, b, c, d, e], #v[f, g, h, i, j], #v[k, m, n, o, p], #v[q, r, s, t, u], #v[v, w, x, y, z]] := by
  have five {α} (v : Vector α 5) : v = #v[v[0], v[1], v[2], v[3], v[4]] := by
    obtain ⟨⟨_ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩, h⟩ := v <;> first | rfl | simp at h
  rw [five l, five l[0], five l[1], five l[2], five l[3], five l[4]]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem rhoPi_eq (l : Lanes) : rhoPi l = .ofFn fun x => .ofFn fun y =>
    if x = 0 ∧ y = 0 then l[0][0] else ROL64 l[(x + 3 * y) mod 5][x] (offset ((x + 3 * y) mod 5) x) := by
  have ofFn5 {α : Type} (f : Fin 5 → α) : Vector.ofFn f = #v[f 0, f 1, f 2, f 3, f 4] := rfl
  have : List.finRange 24 =
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := lanes_cases l
  simp [rhoPi, ofFn5, this, setLane, offset, table2]
  repeat' apply And.intro
  all_goals rfl

theorem get_setLane (l : Lanes) (x y v) (x' y' : Fin 5) :
    (setLane l x y v)[x'][y'] = if x' = x ∧ y' = y then v else l[x'][y'] := by
  simp only [setLane, Fin.getElem_fin, Vector.getElem_set, Fin.ext_iff]
  by_cases hx : x.val = x'.val <;> by_cases hy : y.val = y'.val <;>
    simp [hx, hy, @eq_comm _ x'.val, @eq_comm _ y'.val]

/-- A loop over `x` that changes lane `(x, y)` only. -/
theorem row (f : Fin 5 → Lane → Lane) (y x' y' : Fin 5) (l : Lanes) :
    ((List.finRange 5).foldl (fun l x => setLane l x y (f x l[x][y])) l)[x'][y'] =
      if y' = y then f x' l[x'][y] else l[x'][y'] := by
  suffices ∀ xs : List (Fin 5), xs.Nodup → (xs.foldl (fun l x => setLane l x y (f x l[x][y])) l)[x'][y'] =
      if x' ∈ xs ∧ y' = y then f x' l[x'][y] else l[x'][y'] by simpa using this _ (List.nodup_finRange 5)
  intro xs h
  induction xs generalizing l with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (List.nodup_cons.1 h).2, get_setLane, get_setLane]
    by_cases x' = x <;> by_cases y' = y <;> simp_all

/-- A loop over `y` that changes row `y` only. -/
theorem rows (step : Lanes → Fin 5 → Lanes) (g : (Fin 5 → Lane) → Fin 5 → Lane)
    (hs : ∀ l y (x' y' : Fin 5), (step l y)[x'][y'] = if y' = y then g (l[·][y]) x' else l[x'][y'])
    (x' y' : Fin 5) (l : Lanes) : ((List.finRange 5).foldl step l)[x'][y'] = g (l[·][y']) x' := by
  suffices ∀ ys : List (Fin 5), ys.Nodup → (ys.foldl step l)[x'][y'] =
      if y' ∈ ys then g (l[·][y']) x' else l[x'][y'] by simpa using this _ (List.nodup_finRange 5)
  intro ys h
  induction ys generalizing l with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih _ (List.nodup_cons.1 h).2]
    simp only [hs]
    by_cases y' = y <;> simp_all

theorem get_theta (l : Lanes) (x y : Fin 5) : (theta l)[x][y] =
    let C (x : Fin 5) := l[x][0] ^^^ l[x][1] ^^^ l[x][2] ^^^ l[x][3] ^^^ l[x][4]
    l[x][y] ^^^ (C ((x + 4) mod 5) ^^^ ROL64 (C ((x + 1) mod 5)) 1) := by
  simp only [theta, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  have (D : Vector Lane 5) := rows _ (fun r x => r x ^^^ D[x])
    (fun l y x' y' => row (fun x v => v ^^^ D[x]) y x' y' l) x y l
  refine (this _).trans ?_
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]

theorem get_chi (l : Lanes) (x y : Fin 5) : (chi l)[x][y] =
    l[x][y] ^^^ (~~~l[(x + 1) mod 5][y] &&& l[(x + 2) mod 5][y]) := by
  simp only [chi, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [rows _ (fun r x => r x ^^^ (~~~r ((x + 1) mod 5) &&& r ((x + 2) mod 5))) fun l y x' y' => by
    simpa using row (fun x _ => l[x][y] ^^^ (~~~l[(x + 1) mod 5][y] &&& l[(x + 2) mod 5][y])) y x' y' l]

/-- The lanes as a state array of FIPS 202. -/
def bits (l : Lanes) : StateArray 1600 := array fun x y z => bit l[x][y] z

theorem bits_round (l : Lanes) (r : Fin 12) :
    bits (iota (chi (rhoPi (theta l))) r) = Rnd (bits l) (12 + r.val) := by
  have θ_eq (l) : bits (theta l) = θ (bits l) := StateArray.ext fun x y z => by
    have : (x + 4) mod 5 = (x - 1) mod 5 := by revert x; decide
    simp only [bits, θ, get_array, get_theta, bit_xor, bit_ROL64, this]; rfl
  have π_eq (l) : bits (rhoPi l) = π (ρ (bits l)) := StateArray.ext fun x y z => by
    have : (rhoPi l)[x][y] = if x = 0 ∧ y = 0 then l[0][0] else
        ROL64 l[(x + 3 * y) mod 5][x] (offset ((x + 3 * y) mod 5) x) := by
      rw [rhoPi_eq]; simp only [Fin.getElem_fin, Vector.getElem_ofFn]
    rw [bits, get_array, π, get_array, get_ρ, bits, get_array, this]
    split
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      rw [show ((0 : Fin 5) + 3 * (0 : Fin 5) : Int) mod 5 = 0 by decide, show offset 0 0 = 0 by decide]
      refine congrArg (bit l[0][0]) ?_; ext; rw [val_mod, Int.emod_eq_of_lt] <;> omega
    next => rw [bit_ROL64]
  have χ_eq (l) : bits (chi l) = χ (bits l) := StateArray.ext fun x y z => by
    simp only [bits, χ, get_array, get_chi, bit_xor, bit_and, bit_not, bit_one, Bool.xor_true]
  have ι_eq (l) : bits (iota l r) = ι (bits l) (12 + r.val) := StateArray.ext fun x y z => by
    have : ∀ (r : Fin 12) z, bit A.RC[r] z = Fips202.RC 1600 (12 + r.val) z := by decide +kernel
    simp only [get_ι]
    simp only [bits, get_array, iota, get_setLane]
    split
    next h => obtain ⟨rfl, rfl⟩ := h; rw [bit_xor, this]; rfl
    next => rfl
  rw [ι_eq, χ_eq, π_eq, θ_eq, Rnd]

theorem bits_in (s : Vector Byte 200) (h) : toStateArray (first 1600 (bitsOfBytesLsb s) h) =
    bits (.ofFn fun x => .ofFn fun y =>
      (slice s (8 * (x + 5 * y)) (8 * (x + 5 * y) + 8)).cast (by omega)) := StateArray.ext fun x y z => by
  have : z.val < 64 := z.isLt
  rw [toStateArray, get_array, bits, get_array, getElem_first, getElem_bits]
  simp only [bit, slice, Fin.getElem_fin, Vector.getElem_ofFn, Vector.getElem_cast, getElem_first,
    List.getElem_drop, show w 1600 = 64 from rfl]
  congr 1
  · congr 1; omega
  · omega

theorem bits_out (l : Lanes) : (Vector.ofFn fun y : Fin 5 => (Vector.ofFn fun x : Fin 5 => l[x][y]).flatten).flatten =
    bytesOfBitsLsb (n := 200) (toBitString (b := 1600) (bits l)) := by
  ext k hk j hj
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, getLsbD_bytes (n := 200) _ k j hk hj,
    getElem_toBitString (b := 1600) _ ⟨k % 40 / 8, by omega⟩ ⟨k / 40, by omega⟩ ⟨8 * (k % 8) + j, by show _ < 64; omega⟩ _
      (by show _ = 64 * _ + _; dsimp only; omega), bits, get_array,
    Vector.getElem_flatten, Vector.getElem_ofFn, Vector.getElem_flatten, Vector.getElem_ofFn]
  simp only [bit, Fin.getElem_fin]
  congr 1
  · congr 1; omega
  · omega

/-- A.1 computes the permutation of 2.2. -/
theorem KP_eq : A.KP = Rfc9861Second.KP := by
  funext s
  have loop (rs : List (Fin 12)) (l) : bits (rs.foldl (fun l r => iota (chi (rhoPi (theta l))) r) l) =
      (rs.map fun r => (12 + r.val : Int)).foldl Rnd (bits l) := by
    induction rs generalizing l with
    | nil => rfl
    | cons r rs ih => rw [List.foldl_cons, ih, bits_round, List.map_cons, List.foldl_cons]
  have rounds : fromTo (12 + 2 * l 1600 - (12 : Nat)) (12 + 2 * l 1600 - 1) =
      (List.finRange 12).map fun r => (12 + r.val : Int) := by decide
  simp only [A.KP, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure]
  rw [bits_out, loop, Rfc9861Second.KP, KECCAK_p_eq, rounds, bits_in]

end A
end Standards.Rfc9861Second
