import Standards.Basic.Lemmas
import Standards.Rfc7693

/-! BLAKE2b of the library in closed form, from any initial state, and on arrays of machine words. -/
namespace Agree.Blake2b
open Standards Standards.Rfc7693
attribute [local instance] BLAKE2b

abbrev W := BitVec 64

/-- Half of the mixing function `G`. -/
def half (v : Vector W 16) (a b c d : Fin 16) (x : W) (r s : Nat) : Vector W 16 :=
  let v := v.set a (v[a] + v[b] + x)
  let v := v.set d ((v[d] ^^^ v[a]).rotateRight r)
  let v := v.set c (v[c] + v[d])
  v.set b ((v[b] ^^^ v[c]).rotateRight s)

theorem rotr_eq (x : W) (n : Nat) (h : n < 64) (h0 : 0 < n) : rotr x n h = x.rotateRight n := by
  ext i hi
  simp only [rotr, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt h]
  by_cases c : i < 64 - n
  · simp [c]
  · simp [c, hi, BitVec.getLsbD_of_ge x (n + i) (by omega)]

theorem G_eq (v : Vector W 16) (a b c d : Fin 16) (x y : W) :
    G v a b c d x y = half (half v a b c d x 32 24) a b c d y 16 63 := by
  simp only [half, ← rotr_eq _ 32 (by omega) (by omega), ← rotr_eq _ 24 (by omega) (by omega),
    ← rotr_eq _ 16 (by omega) (by omega), ← rotr_eq _ 63 (by omega) (by omega)]
  rfl

/-- Entry `k` of the four on which call `j` of `G` in a round acts. -/
def place (j k : Nat) : Fin 16 := .ofNat 16 (4 * k + (j % 4 + k * (j / 4)) % 4)

/-- The message word that step `i` reads. -/
def order (i : Nat) : Fin 16 := SIGMA[Fin.ofNat 10 (i / 16)][Fin.ofNat 16 i]

/-- Step `i` of the 192 halves of `G` in the twelve rounds. -/
def step (m v : Vector W 16) (i : Nat) : Vector W 16 :=
  let p := place (i / 2 % 8)
  half v (p 0) (p 1) (p 2) (p 3) m[order i]
    (if i % 2 = 0 then 32 else 16) (if i % 2 = 0 then 24 else 63)

theorem round_eq (v m : Vector W 16) (r : Nat) :
    round v m r = (List.range 16).foldl (fun v i => step m v (16 * r + i)) v := by
  have e (i) (h : i < 16) : (16 * r + i) / 2 % 8 = i / 2 ∧ (16 * r + i) / 16 = r ∧ (16 * r + i) % 2 = i % 2 ∧
      Fin.ofNat 16 (16 * r + i) = Fin.ofNat 16 i := by simp [Fin.ext_iff]; omega
  have s : ((r : Int) mod 10) = Fin.ofNat 10 r := Fin.ext (by simp; omega)
  simp (disch := omega) only [round, G_eq, s, List.range, List.range.loop, List.foldl, step, order, e]
  rfl

/-- A round on the message words `x` in the order in which it reads them. -/
def mixing (v x : Vector W 16) : Vector W 16 :=
  let g (v : Vector W 16) (a b c d : Fin 16) (x y : W) := half (half v a b c d x 32 24) a b c d y 16 63
  g (g (g (g (g (g (g (g v 0 4 8 12 x[0] x[1]) 1 5 9 13 x[2] x[3]) 2 6 10 14 x[4] x[5]) 3 7 11 15 x[6] x[7])
    0 5 10 15 x[8] x[9]) 1 6 11 12 x[10] x[11]) 2 7 8 13 x[12] x[13]) 3 4 9 14 x[14] x[15]

theorem round_mixing (v m : Vector W 16) (r : Nat) : round v m r = mixing v ((SIGMA[r % 10]'(by omega)).map (m[·])) := by
  have s : ((r : Int) mod 10) = ⟨r % 10, by omega⟩ := Fin.ext (by simp; omega)
  simp only [round, G_eq, mixing, Vector.getElem_map, s]; rfl

/-- `G` on its four words. -/
def mix (a b c d x y : W) : W × W × W × W :=
  let a := a + b + x; let d := (d ^^^ a).rotateRight 32; let c := c + d; let b := (b ^^^ c).rotateRight 24
  let a := a + b + y; let d := (d ^^^ a).rotateRight 16; let c := c + d; let b := (b ^^^ c).rotateRight 63
  (a, b, c, d)

theorem half_eq (v : Vector W 16) {a b c d : Fin 16} (x : W) (r s : Nat)
    (h : a.val ≠ b ∧ a.val ≠ c ∧ a.val ≠ d ∧ b.val ≠ c ∧ b.val ≠ d ∧ c.val ≠ d) : half v a b c d x r s =
      let A := v[a] + v[b] + x; let D := (v[d] ^^^ A).rotateRight r; let C := v[c] + D
      (((v.set a A).set b ((v[b] ^^^ C).rotateRight s)).set c C).set d D := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  ext1 i hi
  simp only [half, Fin.getElem_fin, Vector.getElem_set, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm,
    h5.symm, h6.symm, if_true, if_false]
  repeat' split
  all_goals first | rfl | omega

theorem half_half (v : Vector W 16) {a b c d : Fin 16} (x y : W)
    (h : a.val ≠ b ∧ a.val ≠ c ∧ a.val ≠ d ∧ b.val ≠ c ∧ b.val ≠ d ∧ c.val ≠ d) :
    half (half v a b c d x 32 24) a b c d y 16 63 = let z := mix v[a] v[b] v[c] v[d] x y
      (((v.set a z.1).set b z.2.1).set c z.2.2.1).set d z.2.2.2 := by
  rw [half_eq _ _ _ _ h, half_eq _ _ _ _ h]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  ext1 i hi
  simp only [mix, Fin.getElem_fin, Vector.getElem_set, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm,
    h5.symm, h6.symm, if_true, if_false]
  repeat' split
  all_goals rfl

theorem mixing_eq (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : W) :
    mixing #v[v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15]
      #v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15] =
    let a := mix v0 v4 v8 v12 x0 x1; let b := mix v1 v5 v9 v13 x2 x3
    let c := mix v2 v6 v10 v14 x4 x5; let d := mix v3 v7 v11 v15 x6 x7
    let e := mix a.1 b.2.1 c.2.2.1 d.2.2.2 x8 x9; let f := mix b.1 c.2.1 d.2.2.1 a.2.2.2 x10 x11
    let g := mix c.1 d.2.1 a.2.2.1 b.2.2.2 x12 x13; let h := mix d.1 a.2.1 b.2.2.1 c.2.2.2 x14 x15
    #v[e.1, f.1, g.1, h.1, h.2.1, e.2.1, f.2.1, g.2.1, g.2.2.1, h.2.2.1, e.2.2.1, f.2.2.1,
      f.2.2.2, g.2.2.2, h.2.2.2, e.2.2.2] := by
  have val (n : Nat) : ((no_index (OfNat.ofNat n) : Fin 16) : Nat) = n % 16 := rfl
  simp (disch := decide) only [mixing, half_half, Vector.set_mk, List.set_toArray, List.set_cons_zero,
    List.set_cons_succ, Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, val, Nat.reduceMod]

/-- The working vector before the rounds. -/
def start (h : Vector W 8) (t : BitVec 128) (f : Bool) : Vector W 16 :=
  let v : Vector W 16 := h ++ BLAKE2b.IV
  let v := v.set 12 (v[12] ^^^ t.setWidth 64)
  let v := v.set 13 (v[13] ^^^ (t >>> 64).setWidth 64)
  if f then v.set 14 (~~~v[14]) else v

theorem F_rounds (h : Vector W 8) (m : Vector W 16) (t : BitVec 128) (f : Bool) : F h m t f =
    let v := (List.range 12).foldl (fun v r => round v m r) (start h t f)
    .ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8] := by
  have out (v : Vector W 16) : (List.finRange 8).foldl (fun h i => h.set i (h[i] ^^^ v[i] ^^^ v[i.val + 8])) h =
      .ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8] := by
    obtain ⟨⟨l⟩, hl⟩ := h
    match l, hl with
    | [_, _, _, _, _, _, _, _], _ => rfl
  have range : List.range 12 = (List.finRange 12).map Fin.val := by decide
  rw [range, List.foldl_map]
  simp only [← out, start, ← BitVec.xor_allOnes]
  cases f <;> simp only [F, List.forIn_pure_yield_eq_foldl, pure_bind, Id.run_pure, bind_pure_comp, map_pure] <;> rfl

theorem F_steps (h : Vector W 8) (m : Vector W 16) (t : BitVec 128) (f : Bool) : F h m t f =
    let v := (List.range 192).foldl (step m) (start h t f)
    .ofFn fun i => h[i] ^^^ v[i] ^^^ v[i.val + 8] := by
  have e (n : Nat) (v : Vector W 16) : (List.range n).foldl (fun v r => round v m r) v = (List.range (16 * n)).foldl (step m) v := by
    induction n with
    | zero => simp only [Nat.mul_zero, List.range_zero, List.foldl_nil]
    | succ n ih =>
      rw [List.range_succ (n := n), List.foldl_append, ih, Nat.mul_succ, List.range_add (n := 16 * n), List.foldl_append,
        List.foldl_map, List.foldl_cons, List.foldl_nil, round_eq]
  simp only [F_rounds, e, Nat.reduceMul]

/-- The initial state for unkeyed hashing to `nn` bytes, with a personal string of two words. The parameter block of
RFC 7693 has zeros in their place. -/
def personal (nn p₀ p₁ : W) : Vector W 8 :=
  ((BLAKE2b.IV.set 0 (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ nn)).set 6 (BLAKE2b.IV[6] ^^^ p₀)).set 7 (BLAKE2b.IV[7] ^^^ p₁)

/-- Block `i` of the data, filled with zeros. -/
def block (data : Bytes) (i : Nat) : Vector W 16 :=
  .ofFn fun j => .ofNat 64 (natOfBytesLE ((data.drop (128 * i + 8 * j)).take 8))

/-- The loop of 3.3 over the blocks of `data`, from the state `h`. -/
def chain (h : Vector W 8) (data : Bytes) : Vector W 8 :=
  let n := (data.length - 1) / 128
  (List.range (n + 1)).foldl (fun h i => F h (block data i) (.ofNat _ (min data.length (128 * i + 128))) (i = n)) h

/-- With zeros for the personal string, the chain is BLAKE2b without a key. -/
theorem digest_eq (nn : Nat) (data : Bytes) (h : Ranges data.length 0 nn) : (digest nn [] data h).toList =
    (bytes (chain (personal (.ofNat 64 nn) 0 0) data)).toList.take nn := by
  have n : dd 0 data.length = (data.length - 1) / 128 + 1 := by
    show (if _ then 1 else (0 + 127) / 128 + (data.length + 127) / 128) = _
    by_cases c : data.length = 0 <;> simp [c]; omega
  have zero (X : Bytes) (k : Nat) : natOfBytesLE (X ++ .replicate k 0) = natOfBytesLE X := by
    rw [natOfBytesLE, List.foldr_append]
    congr 1
    induction k <;> simp_all [List.replicate_succ]
  have bl (i) (hi : i < dd 0 data.length) : words (blocks [] data)[i] = block data i := by
    ext1 j hj
    obtain ⟨k, hk⟩ : ∃ k, (if ([] : Bytes).length = 0 ∧ data.length = 0 then .replicate bb 0 else pad [] ++ pad data) =
        data ++ .replicate k 0 := by
      split
      next h => exact ⟨bb, by rw [List.eq_nil_of_length_eq_zero h.2]; rfl⟩
      next => exact ⟨_, rfl⟩
    simp only [words, word, blocks, block, Vector.getElem_ofFn, toList_block, hk, List.drop_take, List.take_take,
      List.drop_drop, List.drop_append, List.take_append, List.drop_replicate, List.take_replicate, zero]
    congr 4 <;> simp [w, bb] <;> omega
  have init : BLAKE2b.IV.set 0 (BLAKE2b.IV[0] ^^^ 0x01010000 ^^^ (BitVec.ofNat 64 0 <<< 8) ^^^ .ofNat 64 nn) =
      personal (.ofNat 64 nn) 0 0 := by
    have z (x : W) : x ^^^ 0 = x := BitVec.xor_zero
    simp only [personal, z, show BitVec.ofNat 64 0 <<< 8 = 0 from rfl]
    ext1 i hi; simp only [Vector.getElem_set]; repeat' split
    all_goals first | rfl | omega | (subst i; rfl)
  have loop (h : Vector W 8) (c : 1 < dd 0 data.length) : (between 0 (dd 0 data.length - 2)).foldl (fun h i =>
      F h (words ((blocks [] data)[i.val]'(show _ < dd 0 data.length by have := i.2; omega))) (.ofNat _ ((i.val + 1) * 128)) false) h =
      (List.range ((data.length - 1) / 128)).foldl (fun h i => F h (block data i)
        (.ofNat _ (min data.length (128 * i + 128))) (i = (data.length - 1) / 128)) h := by
    have := foldl_between (a := 0) (b := dd 0 data.length - 2) (s := h) (fun k s => s = (List.range k).foldl (fun h i =>
      F h (block data i) (.ofNat _ (min data.length (128 * i + 128))) (i = (data.length - 1) / 128)) h)
      (fun h i => F h (words ((blocks [] data)[i.val]'(show _ < dd 0 data.length by have := i.2; omega)))
        (.ofNat _ ((i.val + 1) * 128)) false) (by omega) rfl
      fun i hi s e => by
        rw [List.range_succ, List.foldl_append, ← e, List.foldl_cons, List.foldl_nil, ← bl i (by omega),
          decide_eq_false (by omega), show min data.length (128 * i + 128) = (i + 1) * 128 by omega]
    rwa [show dd 0 data.length - 2 + 1 = (data.length - 1) / 128 by omega] at this
  rw [chain, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, decide_eq_true rfl,
    show min data.length _ = data.length by omega, ← bl _ (by omega), ← init]
  by_cases c : 1 < dd 0 data.length
  · erw [← loop _ c]
    simp only [digest, BLAKE2, List.length_nil, gt_iff_lt, c, dif_pos, if_pos, List.forIn_pure_yield_eq_foldl, pure_bind,
      Id.run_pure, toList_first]
    simp only [n, Nat.add_sub_cancel]
    rfl
  · rw [show List.range ((data.length - 1) / 128) = [] by simp; omega]
    simp only [digest, BLAKE2, List.length_nil, gt_iff_lt, c, dif_neg, not_false_eq_true, if_pos, pure_bind,
      Id.run_pure, toList_first]
    simp only [n, Nat.add_sub_cancel]
    rfl

/-! ## Machine words -/

def ro (x r : UInt64) : UInt64 := x >>> r ||| x <<< (64 - r)

theorem ro_eq (x : UInt64) (n : Nat) (h : 0 < n ∧ n < 64 := by decide) :
    (ro x (.ofNat n)).toBitVec = x.toBitVec.rotateRight n := by
  have : ∀ n < 64, 0 < n → ((UInt64.ofNat n).toBitVec % 64).toNat = n ∧
    ((64 - UInt64.ofNat n).toBitVec % 64).toNat = 64 - n := by decide
  simp only [ro, BitVec.rotateRight_eq_rotateRightAux_of_lt h.2, BitVec.rotateRightAux, UInt64.toBitVec_or,
    UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', this n h.2 h.1]

/-- `G` on four machine words. -/
def mixU (a b c d x y : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let a := a + b + x; let d := ro (d ^^^ a) 32; let c := c + d; let b := ro (b ^^^ c) 24
  let a := a + b + y; let d := ro (d ^^^ a) 16; let c := c + d; let b := ro (b ^^^ c) 63
  (a, b, c, d)

theorem mixU_eq (a b c d x y : UInt64) : let z := mixU a b c d x y
    let z' := mix a.toBitVec b.toBitVec c.toBitVec d.toBitVec x.toBitVec y.toBitVec
    z.1.toBitVec = z'.1 ∧ z.2.1.toBitVec = z'.2.1 ∧ z.2.2.1.toBitVec = z'.2.2.1 ∧ z.2.2.2.toBitVec = z'.2.2.2 := by
  simp only [mixU, mix, UInt64.toBitVec_add, UInt64.toBitVec_xor, show ∀ x, (ro x 32).toBitVec = _ from (ro_eq · 32),
    show ∀ x, (ro x 24).toBitVec = _ from (ro_eq · 24), show ∀ x, (ro x 16).toBitVec = _ from (ro_eq · 16),
    show ∀ x, (ro x 63).toBitVec = _ from (ro_eq · 63), and_self]

/-- The twelve rounds one after the other, on a type `σ` of sixteen words. -/
theorem twelve {σ : Type} (all : σ → Vector W 16) (rd : σ → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → σ)
    (h : ∀ v x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15,
      all (rd v x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) = mixing (all v)
        (#v[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15].map (·.toBitVec)))
    (s : σ) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt64) :
    (List.range 12).foldl (fun v r => round v
      (#v[w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15].map (·.toBitVec)) r) (all s) =
    let s := rd s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    let s := rd s w14 w10 w4 w8 w9 w15 w13 w6 w1 w12 w0 w2 w11 w7 w5 w3
    let s := rd s w11 w8 w12 w0 w5 w2 w15 w13 w10 w14 w3 w6 w7 w1 w9 w4
    let s := rd s w7 w9 w3 w1 w13 w12 w11 w14 w2 w6 w5 w10 w4 w0 w15 w8
    let s := rd s w9 w0 w5 w7 w2 w4 w10 w15 w14 w1 w11 w12 w6 w8 w3 w13
    let s := rd s w2 w12 w6 w10 w0 w11 w8 w3 w4 w13 w7 w5 w15 w14 w1 w9
    let s := rd s w12 w5 w1 w15 w14 w13 w4 w10 w0 w7 w6 w3 w9 w2 w8 w11
    let s := rd s w13 w11 w7 w14 w12 w1 w3 w9 w5 w0 w15 w4 w8 w6 w2 w10
    let s := rd s w6 w15 w14 w9 w11 w3 w0 w8 w12 w2 w13 w7 w1 w4 w10 w5
    let s := rd s w10 w2 w8 w4 w7 w6 w1 w5 w15 w11 w9 w14 w3 w12 w13 w0
    let s := rd s w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    all (rd s w14 w10 w4 w8 w9 w15 w13 w6 w1 w12 w0 w2 w11 w7 w5 w3) := by
  have val (n : Nat) : ((no_index (OfNat.ofNat n) : Fin 16) : Nat) = n % 16 := rfl
  simp only [h, List.range, List.range.loop, List.foldl, round_mixing, SIGMA, Vector.map_mk, List.map_toArray, List.map,
    Fin.getElem_fin, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, val,
    Nat.reduceMod]

/-- The first `n` words of an array. -/
def vec (n : Nat) (v : Array UInt64) : Vector W n := .ofFn fun i => v[i.val]!.toBitVec

theorem getElem_vec {n : Nat} (v : Array UInt64) (a : Fin n) : (vec n v)[a] = v[a.val]!.toBitVec := by simp [vec]

theorem vec_set {n : Nat} {v : Array UInt64} (hv : v.size = n) (a : Fin n) (x : UInt64) :
    vec n (v.set! a x) = (vec n v).set a x.toBitVec := by
  ext1 i hi
  by_cases e : a.val = i <;> simp [vec, e, hv, hi, Vector.getElem_set, Array.getElem_setIfInBounds]

theorem vec_half {v : Array UInt64} (hv : v.size = 16) (a b c d : Fin 16) (x : UInt64) {r s : Nat}
    (hr : 0 < r ∧ r < 64) (hs : 0 < s ∧ s < 64) :
    let v₁ := v.set! a (v[a.val]! + v[b.val]! + x); let v₂ := v₁.set! d (ro (v₁[d.val]! ^^^ v₁[a.val]!) (.ofNat r))
    let v₃ := v₂.set! c (v₂[c.val]! + v₂[d.val]!)
    vec 16 (v₃.set! b (ro (v₃[b.val]! ^^^ v₃[c.val]!) (.ofNat s))) = half (vec 16 v) a b c d x.toBitVec r s := by
  intro v₁ v₂ v₃
  have e₁ : vec 16 v₁ = _ := vec_set hv ..
  have e₂ : vec 16 v₂ = _ := vec_set (by simp [v₁, hv]) ..
  have e₃ : vec 16 v₃ = _ := vec_set (by simp [v₁, v₂, hv]) ..
  rw [vec_set (by simp [v₁, v₂, v₃, hv])]
  simp only [ro_eq _ _ hr, ro_eq _ _ hs, UInt64.toBitVec_xor, UInt64.toBitVec_add, ← getElem_vec] at *
  rw [e₃, e₂, e₁, half]

theorem vec_modify {n : Nat} {v : Array UInt64} (hv : v.size = n) (a : Nat) (h : a < n) (f : UInt64 → UInt64) :
    vec n (v.modify a f) = (vec n v).set a (f ⟨(vec n v)[a]⟩).toBitVec := by
  ext1 i hi
  by_cases e : a = i <;> simp [vec, e, hv, hi, Vector.getElem_set, Array.getElem_modify]

theorem vec_compress {h iv : Array UInt64} (hh : h.size = 8) (hiv : iv.size = 8 ∧ vec 8 iv = BLAKE2b.IV) {t : Nat}
    (ht : t < 2 ^ 64) (f : Prop) [Decidable f] (m : Vector W 16) {v : Array UInt64}
    (hv : vec 16 v = (List.range 192).foldl (step m)
      (vec 16 (((h ++ iv).modify 12 (· ^^^ .ofNat t)).modify 14 fun x => if f then ~~~x else x))) :
    vec 8 (h.mapIdx fun j x => x ^^^ v[j]! ^^^ v[j + 8]!) = F (vec 8 h) m (.ofNat _ t) f := by
  have hi : (BitVec.ofNat 128 t >>> 64).setWidth 64 = 0 :=
    BitVec.eq_of_toNat_eq (by simp [Nat.shiftRight_eq_div_pow]; omega)
  have lo : (BitVec.ofNat 128 t).setWidth 64 = (UInt64.ofNat t).toBitVec := BitVec.eq_of_toNat_eq (by simp)
  have app : vec 16 (h ++ iv) = vec 8 h ++ BLAKE2b.IV := by
    rw [← hiv.2]
    ext1 j hj
    rw [Vector.getElem_append (n := 8) (m := 8)]
    by_cases c : j < 8 <;> simp [vec, c, hj, hh, hiv.1, Array.getElem_append, show j - 8 < 8 by omega]
  have s : vec 16 (((h ++ iv).modify 12 (· ^^^ .ofNat t)).modify 14 fun x => if f then ~~~x else x) =
      start (vec 8 h) (.ofNat _ t) f := by
    have size : (h ++ iv).size = 16 := by simp [hh, hiv.1]
    rw [start, ← app, hi, lo, vec_modify (by simpa using size) 14 (by omega), vec_modify size 12 (by omega)]
    ext1 j hj
    by_cases c : f <;> simp [c, Vector.getElem_set] <;> repeat' split
    all_goals first | with_reducible rfl | omega | (subst j; with_reducible rfl)
  refine .trans ?_ (F_steps _ _ (.ofNat 128 t) _).symm
  rw [← s, ← hv]
  ext1 j hj
  simp [vec, hh, hj]

/-- The chain on arrays. `rounds i` are the twelve rounds on block `i`, and the counter is one word. -/
theorem chain_eq {data : Bytes} (hd : data.length < 2 ^ 64) {iv : Array UInt64} (hiv : iv.size = 8 ∧ vec 8 iv = BLAKE2b.IV)
    (rounds : Nat → Array UInt64 → Array UInt64) (hr : ∀ i v, v.size = 16 → vec 16 (rounds i v) =
      (List.range 192).foldl (step (block data i)) (vec 16 v)) (h : Array UInt64) (hh : h.size = 8) :
    let n := (data.length - 1) / 128
    let h' := (List.range (n + 1)).foldl (fun h i =>
      let v := rounds i (((h ++ iv).modify 12 (· ^^^ .ofNat (min data.length (128 * i + 128)))).modify 14
        fun x => if i = n then ~~~x else x)
      h.mapIdx fun j x => x ^^^ v[j]! ^^^ v[j + 8]!) h
    h'.size = 8 ∧ vec 8 h' = chain (vec 8 h) data := by
  intro n
  rw [chain]
  generalize List.range _ = L
  induction L generalizing h with
  | nil => exact ⟨hh, rfl⟩
  | cons i L ih =>
    refine (ih _ (by simpa using hh)).imp id fun e => e.trans (congrArg (List.foldl _ · L) ?_)
    exact vec_compress hh hiv (by omega) _ _ (hr _ _ (by simp [hh, hiv.1]))

theorem foldl_vec {f : Array UInt64 → Nat → Array UInt64} {g : Vector W 16 → Nat → Vector W 16} (L : List Nat)
    (h : ∀ v, v.size = 16 → ∀ i ∈ L, (f v i).size = 16 ∧ vec 16 (f v i) = g (vec 16 v) i) (v : Array UInt64)
    (hv : v.size = 16) : (L.foldl f v).size = 16 ∧ vec 16 (L.foldl f v) = L.foldl g (vec 16 v) := by
  induction L generalizing v with
  | nil => exact ⟨hv, rfl⟩
  | cons i L ih =>
    obtain ⟨h1, h2⟩ := h v hv i List.mem_cons_self
    rw [List.foldl_cons, List.foldl_cons, ← h2]
    exact ih (fun v hv i hi => h v hv i (List.mem_cons_of_mem _ hi)) _ h1

end Agree.Blake2b
