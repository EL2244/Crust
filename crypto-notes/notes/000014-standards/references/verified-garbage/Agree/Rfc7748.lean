import Standards.Rfc7748.Lemmas
import VerifiedGarbage.Spec.X25519
import VerifiedGarbage.Spec.X448

/-! RFC 7748, section 5. The outside functions take lists, and read missing bytes as zeros. -/
namespace Agree.Rfc7748
open Standards Standards.Rfc7748 VG.Spec
variable {p : Nat} [NeZero p]

theorem range_eq (n : Nat) : List.range n = (List.finRange n).map Fin.val := List.ext_getElem (by simp) (by simp)

omit [NeZero p] in
theorem encode (u : GF p) (n : Nat) (h) :
    ((List.range n).map fun i => BitVec.ofNat 8 (u.val >>> (8 * i))) = (u.bytesLE n h).toList := by
  refine List.ext_getElem (by simp) fun i _ _ => BitVec.eq_of_toNat_eq ?_
  simp [GF.bytesLE, bytesLE]

theorem decode (b : Bytes) {n} (h : b.length = n) :
    ((List.range n).map fun i => (b.getD i 0).toNat <<< (8 * i)).sum = natOfBytesLE b := by
  have scale {α} (L : List α) (g : α → Nat) : 256 * (L.map g).sum = (L.map fun i => 256 * g i).sum := by
    induction L <;> simp [Nat.mul_add, *]
  subst h
  induction b with
  | nil => rfl
  | cons a l ih =>
    rw [natOfBytesLE, List.foldr_cons, ← natOfBytesLE, ← ih, scale]
    simp [List.range_succ_eq_map, Nat.shiftLeft_eq, Nat.mul_add, Nat.pow_add, Function.comp_def, ← Nat.mul_assoc,
      Nat.mul_comm 256]

theorem pow_eq (f : GF p → Nat → GF p) (hf : ∀ a e, f a e =
    if e = 0 then 1 else if e % 2 = 0 then f (a * a) (e / 2) else a * f (a * a) (e / 2)) (a e) : f a e = a ^ e := by
  induction e using Nat.strongRecOn generalizing a with | _ e ih => ?_
  have (k : Nat) : ((a * a) ^ k).val = a.val ^ (2 * k) % p := by
    rw [GF.val_pow, GF.val_mul, ← Nat.pow_mod, Nat.pow_mul, Nat.pow_two]
  refine GF.ext ?_
  rw [GF.val_pow, hf]
  repeat' split
  · subst e; rfl
  · rw [ih _ (by omega), this, show 2 * (e / 2) = e by omega]
  · rw [ih _ (by omega), GF.val_mul, this, Nat.mul_mod_mod, ← Nat.pow_succ', show (2 * (e / 2)).succ = e by omega]

theorem sq (a : GF p) : a ^ 2 = a * a := GF.ext (by rw [GF.val_pow, GF.val_mul, Nat.pow_two])

abbrev State (p : Nat) := GF p × GF p × GF p × GF p × Nat

def swap (s : Nat) (a b : GF p) : GF p × GF p := if s = 1 then (b, a) else (a, b)

/-- The body of the loop, with a conditional for `cswap` and products for squares. -/
def step (a24 : GF p) (k : Nat) (u : GF p) (s : State p) (t : Nat) : State p :=
  let x := swap (s.2.2.2.2 ^^^ k >>> t &&& 1) s.1 s.2.2.1
  let z := swap (s.2.2.2.2 ^^^ k >>> t &&& 1) s.2.1 s.2.2.2.1
  let (A, B, C, D) := (x.1 + z.1, x.1 - z.1, x.2 + z.2, x.2 - z.2)
  (A * A * (B * B), (A * A - B * B) * (A * A + a24 * (A * A - B * B)), (D * A + C * B) * (D * A + C * B),
    u * ((D * A - C * B) * (D * A - C * B)), k >>> t &&& 1)

theorem ladder_eq {bits : Nat} (hp : p ≤ 2 ^ bits) (a24 : GF p) (k : Nat) (u : GF p) {s : State p}
    (hs : (List.range bits).reverse.foldl (step a24 k u) (1, 0, u, 1, 0) = s) : ladder bits a24 k u =
    (swap s.2.2.2.2 s.1 s.2.2.1).1 * (swap s.2.2.2.2 s.2.1 s.2.2.2.1).1 ^ (p - 2) := by
  have e {s : Nat} (h : s ≤ 1) (x y : GF p) : cswap bits s x y = swap s x y := by
    rw [cswap_eq hp h, swap]; obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    all_goals rfl
  simp only [ladder, bind_pure_comp, map_pure, List.forIn_pure_yield_eq_foldl, Id.run_pure]
  rw [range_eq, ← List.map_reverse, List.foldl_map] at hs
  generalize hf : (fun (b : State p) (a : Fin bits) => _) = f
  obtain ⟨h1, h2⟩ := List.foldl_rel (l := (List.finRange bits).reverse) (f := f) (g := (step a24 k u · ·.val))
    (a := (1, 0, u, 1, 0)) (r := fun a b => a = b ∧ b.2.2.2.2 ≤ 1) ⟨rfl, Nat.zero_le 1⟩ (by
      rintro t - s _ ⟨rfl, h⟩
      have h' : k >>> t.val &&& 1 ≤ 1 := Nat.and_le_right
      have := Nat.xor_lt_two_pow (n := 1) (Nat.lt_succ_of_le h) (Nat.lt_succ_of_le h')
      exact ⟨by subst hf; simp only [e (Nat.le_of_lt_succ this), sq]; rfl, h'⟩)
  subst hs; simp only [h1, e h2]

/-! ## X25519 -/

theorem x25519_decodeLittleEndian (b : Bytes) (h : b.length = 32) : X25519.decodeLittleEndian b = natOfBytesLE b :=
  decode b h

theorem x25519_decodeUCoordinate (u : Vector Byte 32) :
    GF.ofNat p25519 (X25519.decodeUCoordinate u.toList) = decodeUCoordinate25519 u := by
  simp [X25519.decodeUCoordinate, decodeUCoordinate25519, x25519_decodeLittleEndian, Vector.toList_set]

theorem x25519_decodeScalar (k : Vector Byte 32) :
    X25519.decodeScalar25519 k.toList = decodeScalar25519 k := by
  simp [X25519.decodeScalar25519, decodeScalar25519, x25519_decodeLittleEndian, Vector.toList_set]

theorem x25519_encodeUCoordinate (u : GF p25519) : X25519.encodeUCoordinate u = (u.bytesLE 32).toList := encode u 32 _

theorem x25519_pow (a : GF p25519) (e : Nat) : X25519.pow a e = a ^ e :=
  pow_eq X25519.pow (fun _ _ => X25519.pow.eq_def ..) a e

theorem x25519_ladder (k : Nat) (u : GF p25519) :
    let s := (List.range 255).reverse.foldl (X25519.ladderStep k u) ⟨1, 0, u, 1, 0⟩
    (X25519.cswap s.swap s.x2 s.x3).1 * X25519.pow (X25519.cswap s.swap s.z2 s.z3).1 (X25519.P - 2) =
      ladder 255 a24_25519 k u := by
  let tuple (s : X25519.Ladder) : State p25519 := (s.x2, s.z2, s.x3, s.z3, s.swap)
  have := List.foldl_hom tuple (g₁ := X25519.ladderStep k u) (g₂ := step a24_25519 k u)
    (l := (List.range 255).reverse) (init := ⟨1, 0, u, 1, 0⟩) fun _ _ => rfl
  rw [ladder_eq (by decide +kernel) _ k u this]
  generalize List.foldl _ _ _ = s
  exact congrArg ((swap (p := p25519) s.swap s.x2 s.x3).1 * ·) (x25519_pow _ (p25519 - 2))

/-- Every scalar and coordinate of 32 bytes. -/
theorem x25519 (k u : Vector Byte 32) : X25519.x25519 k.toList u.toList = (X25519 k u).toList := by
  rw [Rfc7748.X25519, ← x25519_encodeUCoordinate, ← x25519_decodeScalar, ← x25519_decodeUCoordinate]
  exact congrArg X25519.encodeUCoordinate (x25519_ladder ..)

theorem x25519_basePoint : X25519.basePoint = base25519.toList := by decide +kernel

/-! ## X448 -/

theorem x448_decodeLittleEndian (b : Bytes) (h : b.length = 56) : X448.decodeLittleEndian b = natOfBytesLE b :=
  decode b h

theorem x448_decodeUCoordinate (u : Vector Byte 56) :
    GF.ofNat p448 (X448.decodeUCoordinate u.toList) = decodeUCoordinate448 u := by
  simp [X448.decodeUCoordinate, decodeUCoordinate448, x448_decodeLittleEndian]

theorem x448_decodeScalar (k : Vector Byte 56) :
    X448.decodeScalar448 k.toList = decodeScalar448 k := by
  simp [X448.decodeScalar448, decodeScalar448, x448_decodeLittleEndian, Vector.toList_set]

theorem x448_encodeUCoordinate (u : GF p448) : X448.encodeUCoordinate u = (u.bytesLE 56).toList := encode u 56 _

theorem x448_pow (a : GF p448) (e : Nat) : X448.pow a e = a ^ e :=
  pow_eq X448.pow (fun _ _ => X448.pow.eq_def ..) a e

set_option exponentiation.threshold 448 in
theorem x448_ladder (k : Nat) (u : GF p448) :
    let s := (List.range 448).reverse.foldl (X448.ladderStep k u) ⟨1, 0, u, 1, 0⟩
    (X448.cswap s.swap s.x2 s.x3).1 * X448.pow (X448.cswap s.swap s.z2 s.z3).1 (X448.P - 2) =
      ladder 448 a24_448 k u := by
  let tuple (s : X448.Ladder) : State p448 := (s.x2, s.z2, s.x3, s.z3, s.swap)
  have := List.foldl_hom tuple (g₁ := X448.ladderStep k u) (g₂ := step a24_448 k u)
    (l := (List.range 448).reverse) (init := ⟨1, 0, u, 1, 0⟩) fun _ _ => rfl
  rw [ladder_eq (by decide +kernel) _ k u this]
  generalize List.foldl _ _ _ = s
  exact congrArg ((swap (p := p448) s.swap s.x2 s.x3).1 * ·) (x448_pow _ (p448 - 2))

/-- Every scalar and coordinate of 56 bytes. -/
theorem x448 (k u : Vector Byte 56) : X448.x448 k.toList u.toList = (X448 k u).toList := by
  rw [Rfc7748.X448, ← x448_encodeUCoordinate, ← x448_decodeScalar, ← x448_decodeUCoordinate]
  exact congrArg X448.encodeUCoordinate (x448_ladder ..)

theorem x448_basePoint : X448.basePoint = base448.toList := by decide +kernel

end Agree.Rfc7748
