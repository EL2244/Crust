import Vrf.Math.Ascon.Main
/-! # Ascon's rounds in the form that the C and Rust code evaluates

The boxes are Keccak's χ, or its inverse on bits, between two affine maps. On bits they are `sbox` and `unbox`. Over a
larger K they are other polynomials of the same degrees, since they keep squares of variables. -/
namespace Vrf.Ascon
variable {K K' : Type} [CommRing K] [CommRing K']

def chi (a b c : K) : K := a + (b + 1) * c
def chiBox (x : Fin 5 → K) : Fin 5 → K :=
  let a := x 0 + x 4; let b := x 1; let c := x 2 + x 1; let d := x 3; let e := x 4 + x 3
  ![chi a b c + chi e a b, chi b c d + chi a b c, chi c d e + 1, chi d e a + chi c d e, chi e a b]
def chiUnbox (x : Fin 5 → K) : Fin 5 → K :=
  let a := x 0 + x 4; let c := x 2 + 1; let e := x 4; let b := x 1 + a; let d := x 3 + c
  let a' := chi a b (chi c d e); let b' := chi b c (chi d e a); let c' := chi c d (chi e a b)
  let d' := chi d e (chi a b c); let e' := chi e a (chi b c d)
  ![a' + (e' + d'), b', c' + b', d', e' + d']
def chiRound (r : ℕ) (s : State K) : State K := lin (layer chiBox (s + const r))
def chiUnround (r : ℕ) (s : State K) : State K := layer chiUnbox (unlin s) + const r
/-- The rounds a, a + 1, …, a + n − 1. -/
def chiFwd (a : ℕ) : ℕ → State K → State K
  | 0, s => s
  | n + 1, s => chiRound (a + n) (chiFwd a n s)
/-- The rounds a + n − 1, …, a backwards. -/
def chiBack (a : ℕ) : ℕ → State K → State K
  | 0, s => s
  | n + 1, s => chiBack a n (chiUnround (a + n) s)

theorem chiBox_bits : (chiBox : (Fin 5 → ZMod 2) → _) = sbox := funext (by decide +kernel)
theorem chiUnbox_bits : (chiUnbox : (Fin 5 → ZMod 2) → _) = unbox := funext (by decide +kernel)
theorem chiFwd_bits (a n) (s : State (ZMod 2)) : chiFwd a n s = fwd a n s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chiFwd, fwd, ih, chiRound, chiBox_bits, round]
theorem chiBack_bits (a n) (s : State (ZMod 2)) : chiBack a n s = back a n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [chiBack, back, ih, chiUnround, chiUnbox_bits, unround]

variable (φ : K →+* K')
theorem map_chiBox (x : Fin 5 → K) (i) : φ (chiBox x i) = chiBox (fun i => φ (x i)) i := by
  fin_cases i <;> simp [chiBox, chi]
theorem map_chiUnbox (x : Fin 5 → K) (i) : φ (chiUnbox x i) = chiUnbox (fun i => φ (x i)) i := by
  fin_cases i <;> simp [chiUnbox, chi]
@[simp] theorem map_layer_chiBox (s : State K) : map φ (layer chiBox s) = layer chiBox (map φ s) := by
  ext i j; exact map_chiBox φ _ i
@[simp] theorem map_layer_chiUnbox (s : State K) : map φ (layer chiUnbox s) = layer chiUnbox (map φ s) := by
  ext i j; exact map_chiUnbox φ _ i
@[simp] theorem map_chiFwd (a n) (s : State K) : map φ (chiFwd a n s) = chiFwd a n (map φ s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chiFwd, chiRound, ih]
@[simp] theorem map_chiBack (a n) (s : State K) : map φ (chiBack a n s) = chiBack a n (map φ s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [chiBack, chiUnround, ih]
end Vrf.Ascon
