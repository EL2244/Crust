import Validator.ValidatorParts.Clm
import Validator.ValidatorParts.Turbo
/-! Faster code for the primitive functions, each proved equal (csimp); then the instance Mul F. -/
namespace ByteValidator
@[inline] def ubitF (x : UInt64) (i : Nat) : Bool := i < 64 && (x >>> .ofNat i) &&& 1 == 1
@[csimp] theorem ubit_eq : @ubit = @ubitF := by
  funext x i
  unfold ubit ubitF
  by_cases h : i < 64
  · have : i % 64 = i := by omega
    simp only [h, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
    rw [Bool.eq_iff_iff]
    simp [← UInt64.toNat_inj, this, Nat.shiftRight_eq_div_pow]
  · simp only [h, decide_false, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
namespace Fast
def laneGo : Nat → Str → UInt64
  | 0, _ => 0
  | _, [] => 0
  | n + 1, b :: s => .ofNat b + 256 * laneGo n s
theorem laneGo_eq : ∀ n s, laneGo n s = .ofNat (val (s.take n))
  | 0, _ => by simp [laneGo, val]
  | _ + 1, [] => rfl
  | n + 1, b :: s => by rw [laneGo, laneGo_eq n s, List.take_succ_cons, val, UInt64.ofNat_add, UInt64.ofNat_mul]; rfl
def laneF (s : Str) (i : Nat) : UInt64 := laneGo 8 (s.drop (8 * i))
@[csimp] theorem lane_fast : @lane = @laneF := by funext s i; exact (laneGo_eq _ _).symm
def le8 : Nat → UInt64 → Str
  | 0, _ => []
  | k + 1, x => x.toUInt8.toFin :: le8 k (x >>> 8)
theorem le8_eq : ∀ k x, le8 k x = le k x.toNat
  | 0, _ => rfl
  | k + 1, x => by rw [le8, le8_eq k, le, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
@[inline] def rt (x n : UInt64) : UInt64 := x <<< n ||| x >>> (64 - n)
/-- One round, written out. -/
def rndF (a : St) (k : UInt64) : St :=
  let a0 := a[0]!; let a1 := a[1]!; let a2 := a[2]!; let a3 := a[3]!; let a4 := a[4]!
  let a5 := a[5]!; let a6 := a[6]!; let a7 := a[7]!; let a8 := a[8]!; let a9 := a[9]!
  let a10 := a[10]!; let a11 := a[11]!; let a12 := a[12]!; let a13 := a[13]!; let a14 := a[14]!
  let a15 := a[15]!; let a16 := a[16]!; let a17 := a[17]!; let a18 := a[18]!; let a19 := a[19]!
  let a20 := a[20]!; let a21 := a[21]!; let a22 := a[22]!; let a23 := a[23]!; let a24 := a[24]!
  let c0 := a0 ^^^ a5 ^^^ a10 ^^^ a15 ^^^ a20; let d0 := rt c0 1
  let c1 := a1 ^^^ a6 ^^^ a11 ^^^ a16 ^^^ a21; let d1 := rt c1 1
  let c2 := a2 ^^^ a7 ^^^ a12 ^^^ a17 ^^^ a22; let d2 := rt c2 1
  let c3 := a3 ^^^ a8 ^^^ a13 ^^^ a18 ^^^ a23; let d3 := rt c3 1
  let c4 := a4 ^^^ a9 ^^^ a14 ^^^ a19 ^^^ a24; let d4 := rt c4 1
  let b0 := rt (a0 ^^^ c4 ^^^ d1) 0; let b1 := rt (a6 ^^^ c0 ^^^ d2) 44; let b2 := rt (a12 ^^^ c1 ^^^ d3) 43
  let b3 := rt (a18 ^^^ c2 ^^^ d4) 21; let b4 := rt (a24 ^^^ c3 ^^^ d0) 14; let b5 := rt (a3 ^^^ c2 ^^^ d4) 28
  let b6 := rt (a9 ^^^ c3 ^^^ d0) 20; let b7 := rt (a10 ^^^ c4 ^^^ d1) 3; let b8 := rt (a16 ^^^ c0 ^^^ d2) 45
  let b9 := rt (a22 ^^^ c1 ^^^ d3) 61; let b10 := rt (a1 ^^^ c0 ^^^ d2) 1; let b11 := rt (a7 ^^^ c1 ^^^ d3) 6
  let b12 := rt (a13 ^^^ c2 ^^^ d4) 25; let b13 := rt (a19 ^^^ c3 ^^^ d0) 8; let b14 := rt (a20 ^^^ c4 ^^^ d1) 18
  let b15 := rt (a4 ^^^ c3 ^^^ d0) 27; let b16 := rt (a5 ^^^ c4 ^^^ d1) 36; let b17 := rt (a11 ^^^ c0 ^^^ d2) 10
  let b18 := rt (a17 ^^^ c1 ^^^ d3) 15; let b19 := rt (a23 ^^^ c2 ^^^ d4) 56; let b20 := rt (a2 ^^^ c1 ^^^ d3) 62
  let b21 := rt (a8 ^^^ c2 ^^^ d4) 55; let b22 := rt (a14 ^^^ c3 ^^^ d0) 39; let b23 := rt (a15 ^^^ c4 ^^^ d1) 41
  let b24 := rt (a21 ^^^ c0 ^^^ d2) 2
  #v[b0 ^^^ (~~~b1 &&& b2) ^^^ k, b1 ^^^ (~~~b2 &&& b3), b2 ^^^ (~~~b3 &&& b4), b3 ^^^ (~~~b4 &&& b0), b4 ^^^ (~~~b0 &&& b1),
    b5 ^^^ (~~~b6 &&& b7), b6 ^^^ (~~~b7 &&& b8), b7 ^^^ (~~~b8 &&& b9), b8 ^^^ (~~~b9 &&& b5), b9 ^^^ (~~~b5 &&& b6),
    b10 ^^^ (~~~b11 &&& b12), b11 ^^^ (~~~b12 &&& b13), b12 ^^^ (~~~b13 &&& b14), b13 ^^^ (~~~b14 &&& b10), b14 ^^^ (~~~b10 &&& b11),
    b15 ^^^ (~~~b16 &&& b17), b16 ^^^ (~~~b17 &&& b18), b17 ^^^ (~~~b18 &&& b19), b18 ^^^ (~~~b19 &&& b15), b19 ^^^ (~~~b15 &&& b16),
    b20 ^^^ (~~~b21 &&& b22), b21 ^^^ (~~~b22 &&& b23), b22 ^^^ (~~~b23 &&& b24), b23 ^^^ (~~~b24 &&& b20), b24 ^^^ (~~~b20 &&& b21)]
theorem rndF_eq (a : St) (k) : rndF a k = (let b := chi (lin a); b.set 0 (b[0] ^^^ k)) := by
  have g : ∀ {n} (f : Fin n → UInt64) i (h : i < n), (Vector.ofFn f)[i]! = f ⟨i, h⟩ := fun f i h => by simp [h]
  have e : ∀ b : St, (chi b).set 0 ((chi b)[0] ^^^ k) = #v[
      b[0]! ^^^ (~~~b[1]! &&& b[2]!) ^^^ k, b[1]! ^^^ (~~~b[2]! &&& b[3]!), b[2]! ^^^ (~~~b[3]! &&& b[4]!),
      b[3]! ^^^ (~~~b[4]! &&& b[0]!), b[4]! ^^^ (~~~b[0]! &&& b[1]!), b[5]! ^^^ (~~~b[6]! &&& b[7]!),
      b[6]! ^^^ (~~~b[7]! &&& b[8]!), b[7]! ^^^ (~~~b[8]! &&& b[9]!), b[8]! ^^^ (~~~b[9]! &&& b[5]!),
      b[9]! ^^^ (~~~b[5]! &&& b[6]!), b[10]! ^^^ (~~~b[11]! &&& b[12]!), b[11]! ^^^ (~~~b[12]! &&& b[13]!),
      b[12]! ^^^ (~~~b[13]! &&& b[14]!), b[13]! ^^^ (~~~b[14]! &&& b[10]!), b[14]! ^^^ (~~~b[10]! &&& b[11]!),
      b[15]! ^^^ (~~~b[16]! &&& b[17]!), b[16]! ^^^ (~~~b[17]! &&& b[18]!), b[17]! ^^^ (~~~b[18]! &&& b[19]!),
      b[18]! ^^^ (~~~b[19]! &&& b[15]!), b[19]! ^^^ (~~~b[15]! &&& b[16]!), b[20]! ^^^ (~~~b[21]! &&& b[22]!),
      b[21]! ^^^ (~~~b[22]! &&& b[23]!), b[22]! ^^^ (~~~b[23]! &&& b[24]!), b[23]! ^^^ (~~~b[24]! &&& b[20]!),
      b[24]! ^^^ (~~~b[20]! &&& b[21]!)] := fun b => by
    apply Vector.toList_inj.mp
    simp [chi, List.ofFn_succ, Vector.toList_set, Vector.toList_ofFn]
  simp only [e, lin, g, Nat.reduceLT, Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul]
  rfl
def stF (a : St) : Nat → St
  | 0 => a
  | r + 1 => rndF (stF a r) RC[r]!
@[csimp] theorem st_fast : @st = @stF := by
  funext a r
  induction r with
  | zero => rfl
  | succ r ih => rw [stF, rndF_eq, ← ih, st_succ, chi_eq_fast, lin_eq_fast, RC_eq_fast]
def midF (a : St) (r : Nat) : St := chi (lin (stF a r))
@[csimp] theorem mid_fast : @mid = @midF := by funext a r; rw [mid, midF, chi_eq_fast, lin_eq_fast, st_fast]
def permF (a : St) : St := stF a 12
@[csimp] theorem perm_fast : @perm = @permF := funext fun a => by rw [perm_st, st_fast, permF]
def absorbF (a : St) (s : Str) : St := .ofFn fun i => a[i] ^^^ if i.1 < 17 then lane s i else 0
@[csimp] theorem absorb_fast : @absorb = @absorbF := rfl
def traceF : Nat → St → Str → List St × St
  | 0, a, _ => ([], a)
  | k + 1, a, s => let x := absorb a s; let r := traceF k (perm x) (s.drop 136); (x :: r.1, r.2)
@[csimp] theorem chain_fast : @chain = @traceF := by
  funext k a s
  induction k generalizing a s with
  | zero => rfl
  | succ k ih => rw [chain, traceF, ih]
def spongeF (s : Str) : List St × St := chain (s.length / 136 + 1) (.replicate 25 0) (ByteValidator.pad s)
@[csimp] theorem sponge_fast : @sponge = @spongeF := rfl
def chainF : Nat → St → Str → St
  | 0, a, _ => a
  | k + 1, a, s => chainF k (permF (absorb a s)) (s.drop 136)
theorem chainF_eq : ∀ k a s, chainF k a s = (chain k a s).2
  | 0, _, _ => rfl
  | k + 1, _, _ => by rw [chainF, chainF_eq k, ← perm_fast]; rfl
def HF (s : Str) : Str := let z := chainF (s.length / 136 + 1) (.replicate 25 0) (pad s); (List.range 8).flatMap fun i => le8 8 z[i]!
@[csimp] theorem H_fast : @H = @HF := by funext s; simp only [H_lanes, HF, sponge, chainF_eq, le8_eq, pad_eq_fast]
/-- The 17 lanes of a, of perm a and so on, k states in all. -/
def squeezeF : Nat → St → Str
  | 0, _ => []
  | k + 1, a => ((List.range 17).flatMap fun l => le8 8 a[l]!) ++ if k = 0 then [] else squeezeF k (perm a)
theorem squeezeF_eq : ∀ k a, squeezeF k a = (List.range (17 * k)).flatMap fun l => le 8 (Nat.repeat perm (l / 17) a)[l % 17]!.toNat
  | 0, _ => rfl
  | k + 1, a => by
    have r : ∀ n a, Nat.repeat perm (n + 1) a = Nat.repeat perm n (perm a) := fun n a => by
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg perm ih
    rw [squeezeF, show (if k = 0 then [] else squeezeF k (perm a)) = squeezeF k (perm a) by cases k <;> rfl, squeezeF_eq k,
      Nat.mul_succ, Nat.add_comm, List.range_add, List.flatMap_append, List.flatMap_map]
    simp only [le8_eq, Nat.add_div_left _ (show 0 < 17 by decide), Nat.add_mod_left, r]; rfl
def xofF (s : Str) (n : Nat) : Str := (squeezeF ((n + 135) / 136) (sponge s).2).take n
@[csimp] theorem xof_fast : @xof = @xofF := by funext s n; rw [xofF, squeezeF_eq, ← xof_lanes _ (by omega)]
end Fast
namespace F
open Fast
@[inline] def bitF (a : F) (i : Nat) : Bool := if i < 64 then ubit a.lo i else ubit a.hi (i - 64)
@[csimp] theorem bit_eq : @bit = @bitF := rfl
def wordF (s : Str) (i : Nat) : F := let t := s.drop (16 * i); ⟨laneGo 8 t, laneGo 8 (t.drop 8)⟩
@[csimp] theorem word_fast : @word = @wordF := by
  funext s i; simp only [word, wordF, lane, laneGo_eq, List.drop_drop]; congr 5 <;> omega
theorem top (x : UInt64) : x >>> 63 = if ubit x 63 then 1 else 0 := HoleProducts.top x
@[inline] def mulXF (a : F) : F := ⟨a.lo <<< 1 ^^^ if a.bit 127 then 0x87 else 0, a.hi <<< 1 ^^^ a.lo >>> 63⟩
@[csimp] theorem mulX_eq : @mulX = @mulXF := rfl
theorem ubit_shl (w : UInt64) {i} (h : i < 63) : ubit (w <<< 1) (i + 1) = ubit w i := by
  unfold ubit
  rw [UInt64.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  simp [show i + 1 < 64 by omega]
@[csimp] theorem mul_eq : @mul = @HoleProducts.mulK := funext fun a => funext (HoleProducts.mul_mulK a)
instance : Mul F := ⟨mul⟩
end F
end ByteValidator
