import Witness.Cases

/-! # Small curves, evaluated by the kernel on every input

The curves have odd order and p ≡ 7 mod 8, with traces of both signs. The last part has curves that miss one
condition each, on which a conclusion fails. -/
namespace HashToGroup.Small
open Standards

variable {p : Nat} [NeZero p] (E : Weierstrass (GF p))

def pairs (p : Nat) : List (GF p × GF p) := (GF.elements p).flatMap fun s => (GF.elements p).map (s, ·)
def onCurve (P : GF p × GF p) : Bool := P.2 ^ 2 = P.1 ^ 3 + E.a * P.1 + E.b
def finite : List (GF p × GF p) := (pairs p).filter (onCurve E)
def bad : Nat := (GF.elements p).countP fun s => !IS_SQUARE (g E (X0 E - ETA E * s ^ 2))

/-- The pairs (s, t) that form B sends to P. -/
def fibre (P : GF p × GF p) : List (GF p × GF p) := (pairs p).filter fun st => affine (formB E st) = some P

def total : Bool := (pairs p).all fun st => (affine (formB E st)).any (onCurve E)

def forms : Bool := (pairs p).all fun st =>
  formA E st = formB E st ∧ affine (formB E st) = some (formC E st) ∧ formC' E st = formC E st ∧ formAC E st = formC E st ∧
    (formD E st).2 ≠ 0 ∧ (formD E st).1 / (formD E st).2 = (formC E st).1

def counts : List Nat := (finite E).map fun P => (fibre E P).length

/-- The accepted coins give each preimage once. -/
def exact {Ω : Type} (coins : List Ω) (attempt : Ω → Option (GF p × GF p)) (S : List (GF p × GF p)) : Bool :=
  (coins.filterMap attempt).isPerm S

def bits : List (Bool × GF p) := [false, true].flatMap fun c => (GF.elements p).map (c, ·)
def slots : List (Fin 3 × GF p) := [0, 1, 2].flatMap fun c => (GF.elements p).map (c, ·)

def inverse : Bool :=
  (finite E).all (fun P => exact slots (TRY3 E P) (fibre E P) ∧ (P = P0 E ∨ exact bits (TRY E P) (fibre E P))) ∧
    exact bits (TRY E (P0 E)) ((fibre E (P0 E)).filter fun (s, t) => t ≠ 0 ∨ IS_SQUARE (g E (X0 E - ETA E * s ^ 2)))

theorem orders : [(finite (curve 7 1)).length, (finite (curve 7 6)).length, (finite (curve 23 15)).length,
    (finite (curve 23 8)).length, (finite (curve 31 3)).length, (finite (curve 31 6)).length] =
    [4, 10, 16, 30, 24, 40] := by decide +kernel

theorem not_good : [bad (curve 7 1), bad (curve 7 6), bad (curve 23 15), bad (curve 23 8), bad (curve 31 3),
    bad (curve 31 6)] = [3 + 3, 3 - 3, 11 + 7, 11 - 7, 15 + 7, 15 - 9] := by decide +kernel

theorem total_7 : total (curve 7 1) ∧ total (curve 7 6) := by decide +kernel
theorem total_23 : total (curve 23 15) ∧ total (curve 23 8) := by decide +kernel
theorem forms_7 : forms (curve 7 1) ∧ forms (curve 7 6) := by decide +kernel
theorem forms_23 : forms (curve 23 15) ∧ forms (curve 23 8) := by decide +kernel
theorem counts_7 : counts (curve 7 1) = counts7_1 ∧ counts (curve 7 6) = counts7_6 := by decide +kernel
theorem counts_23 : counts (curve 23 15) = counts23_15 ∧ counts (curve 23 8) = counts23_8 := by decide +kernel
theorem inverse_7 : inverse (curve 7 1) ∧ inverse (curve 7 6) := by decide +kernel
theorem inverse_23 : inverse (curve 23 15) ∧ inverse (curve 23 8) := by decide +kernel

/-- Without the third value of c, preimages of P0 are missed. -/
theorem misses_at_P0 : ¬exact bits (TRY (curve 7 1) (P0 (curve 7 1))) (fibre (curve 7 1) (P0 (curve 7 1))) := by
  decide +kernel

/-! ## The fourth-root map -/
section
open FourthRoot

/-- The homogeneous equation, and not (0 : 0 : 0). -/
def valid : Triple p → Bool
  | (X, Y, Z) => Y ^ 2 * Z = X ^ 3 + E.a * X * Z ^ 2 + E.b * Z ^ 3 ∧ (Y ≠ 0 ∨ Z ≠ 0)

def roots (p : Nat) [NeZero p] : Bool := (pairs p).all fun (s, q) =>
  let (sq, z, r) := ROOT s q
  s = 0 ∨ q = 0 ∨ sq = IS_SQUARE s ∧ z ^ 2 = (if sq then s else -s) ∧ r ^ 2 * q = z ∧ IS_SQUARE (q * r)

def sums : Bool := (pairs p).all fun uv =>
  let (P1, P2) := points E uv
  valid E P1 ∧ valid E P2 ∧ valid E (MAP E uv) ∧ affine (MAP E uv) = E.add (affine P1) (affine P2)

def additions : Bool :=
  let group := (0, 2, 0) :: (finite E).map fun (x, y) => (3 * x, 3 * y, 3)
  group.all fun S => group.all fun T => valid E (ADD E S T) ∧ affine (ADD E S T) = E.add (affine S) (affine T)

def unmapped (P : Option (GF p × GF p)) : Bool :=
  exact (bits.map Prod.swap) (FourthRoot.TRY E P) ((pairs p).filter fun uv => uv.2 ≠ 0 ∧ affine (MAP E uv) = P)

theorem roots_31 : roots 31 := by decide +kernel
theorem sums_31 : sums (curve 31 3) := by decide +kernel
theorem additions_23 : additions (curve 23 15) := by decide +kernel
theorem unmapped_31 : (none :: (finite (curve 31 3)).map some).all (unmapped (curve 31 3)) := by decide +kernel

end

/-! ## Curves that miss a condition -/

/-- Even order: p = 23, b = 4, with 30 points. -/
theorem even_order : ¬total (curve 23 4) ∧ ¬additions (curve 23 4) := by decide +kernel

/-- p ≡ 3 mod 8: p = 19, b = 3, with 25 points. -/
theorem three_mod_eight : ¬inverse (curve 19 3) := by decide +kernel

/-- a ≠ −3: y² = x³ + x + 4 over the field with 23 elements has 29 points. -/
theorem other_a : ¬total (p := 23) ⟨1, 4⟩ := by decide +kernel

/-- p ≡ 7 mod 16, for ROOT. -/
theorem seven_mod_sixteen : ¬roots 23 := by decide +kernel

end HashToGroup.Small
