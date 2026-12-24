import LossyFunctions.Definitions
import Shared.Complexity.Bits.Strings

/-!
# The three programs of the reference string

Shmueli and Zhandry's construction, with each coset written as the graph of an affine map. An input is permuted and
split into a *position* `J` of `n` bits and a further `n + 1` bits. These are padded and permuted again, which gives a
*name* `y`, just as in a lossy key. A pseudorandom function gives each name a coset. The first program outputs the name
and the point of its coset at the position `J`. The second inverts the first, and the third recognizes the vectors that
are orthogonal to a coset.
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Function Matrix

variable {n N l : ℕ}

/-- An input, or a point of a coset: a position and `n + 1` more bits. -/
abbrev Point (n : ℕ) : Type := Str (n + (n + 1))

/-- A name and a point. -/
abbrev Named (N n : ℕ) : Type := Str (N + (n + (n + 1)))

/-- The offset and the columns of an affine map. -/
abbrev Coset (n : ℕ) : Type := Str (n + 1) × (Fin n → Str (n + 1))

/-- The value of the affine map. -/
def Coset.value (c : Coset n) (J : Str n) : Str (n + 1) := c.1 + ∑ j, J j • c.2 j

/-- The inner products of `v` with a basis of the directions of the coset. -/
def Coset.syndrome (c : Coset n) (v : Point n) : Str n := fun j => left v j + c.2 j ⬝ᵥ right v

/-- The point at the position `J` of the coset named `y`. -/
def pointOf (cosets : Str N → Coset n) (y : Str N) (J : Str n) : Named N n :=
  Fin.append y (Fin.append J ((cosets y).value J))

/-- The third program. In the proof it also accepts the syndromes that pass the test `extra`. -/
def Orthogonal (cosets : Str N → Coset n) (extra : Str n → Prop) (s : Named N n) : Prop :=
  (cosets (left s)).syndrome (right s) = 0 ∨ extra ((cosets (left s)).syndrome (right s))

/-- A truth table that holds three programs side by side. -/
abbrev Table (N l : ℕ) : Type := Str (N + l) → Str (N + l + (l + 1))

open Classical in
/-- The table of `P`, of the test `D` and of the inverse `Q`, which is made to give zero outside the range of `P`. -/
def table (P : Str l → Str (N + l)) (Q : Str (N + l) → Str l) (D : Str (N + l) → Prop) (s : Str (N + l)) :
    Str (N + l + (l + 1)) :=
  Fin.append (P (right s)) (Fin.cons (if D s then 1 else 0) (if P (Q s) = s then Q s else 0) : Str (l + 1))

/-- The first program of a table. -/
def forward (t : Table N l) (x : Str l) : Str (N + l) := left (t (Fin.append 0 x))

/-- The second program of a table. -/
def backward (t : Table N l) (s : Str (N + l)) : Str l := Fin.tail (right (t s))

/-- The third program of a table. -/
def dual (t : Table N l) (s : Str (N + l)) : F2 := right (t s) 0

section
variable {P P' : Str l → Str (N + l)} {Q Q' : Str (N + l) → Str l} {D D' : Str (N + l) → Prop}

@[simp] theorem forward_table : forward (table P Q D) = P := funext fun x => by simp [forward, table]

theorem backward_table (h : LeftInverse Q P) (x : Str l) : backward (table P Q D) (P x) = x := by
  simp [backward, table, h x]

theorem dual_table (s : Str (N + l)) : dual (table P Q D) s = 1 ↔ D s := by simp [dual, table]

/-- It does not matter how the inverse is computed. -/
theorem table_congr (h : LeftInverse Q P) (h' : LeftInverse Q' P') (hP : P = P') (hD : D = D') :
    table P Q D = table P' Q' D' := by
  subst hP hD
  funext s
  by_cases mem : ∃ x, P x = s
  · obtain ⟨x, rfl⟩ := mem
    simp [table, h x, h' x]
  · simp [table, not_exists.1 mem]

end

@[simp] theorem append_left_right (x : Str (N + l)) : Fin.append (left x) (right x) = x :=
  Fin.append_castAdd_natAdd

/-- The three programs, for any way of permuting the input, of naming and of choosing cosets. -/
def programs (mix unmix : Point n → Point n) (name : Str (n + 1) → Str N) (unname : Str N → Str (n + 1))
    (cosets : Str N → Coset n) (extra : Str n → Prop) (s : Named N n) : Str (N + (n + (n + 1)) + (n + (n + 1) + 1)) :=
  table (fun x => pointOf cosets (name (right (mix x))) (left (mix x)))
    (fun s => unmix (Fin.append (left (right s)) (unname (left s)))) (Orthogonal cosets extra) s

/-- The table holds the three programs, for some permutation, names and cosets. This is all that signing needs. -/
def WellFormed (t : Table N (n + (n + 1))) : Prop := ∃ (π : Equiv.Perm (Point n)) (name unname cosets : _),
  LeftInverse unname name ∧ t = programs (fun x => π x) (fun x => π.symm x) name unname cosets fun _ => False

/-- Padding with zeros. -/
def pad (N : ℕ) (h : Str (n + 1)) : Str (N + 1) := Fin.cons 0 (fit N h)

/-- Removing the padding. -/
def unpad (n : ℕ) (y : Str (N + 1)) : Str (n + 1) := fit (n + 1) (Fin.tail y : Str N)

/-- **The programs of the scheme,** when `extra` accepts nothing. -/
def reference (π : Equiv.Perm (Point n)) (σ : Equiv.Perm (Str (N + 1))) (cosets : Str (N + 1) → Coset n)
    (extra : Str n → Prop) : Table (N + 1) (n + (n + 1)) :=
  programs (fun x => π x) (fun x => π.symm x) (fun h => σ.symm (pad N h)) (fun y => unpad n (σ y)) cosets extra

/-- The first bit of the position is the message. -/
def Says (message : Str 1) (s : Named N n) : Prop := fit 1 (left (right s)) = message

/-- **A signature** is a point of the coset whose name is the public key, at a position that begins with the message. -/
def Verifies (t : Table N (n + (n + 1))) (key : Str N) (message : Str 1) (s : Named N n) : Prop :=
  forward t (backward t s) = s ∧ left s = key ∧ Says message s

/-- A public key, with two messages and their signatures. -/
abbrev Forgery (N n : ℕ) : Type := Str N × (Str 1 × Named N n) × Str 1 × Named N n

/-- The messages differ, and both signatures are valid. -/
def Forgery.Valid (t : Table N (n + (n + 1))) (f : Forgery N n) : Prop :=
  f.2.1.1 ≠ f.2.2.1 ∧ Verifies t f.1 f.2.1.1 f.2.1.2 ∧ Verifies t f.1 f.2.2.1 f.2.2.2

/-- The difference of the positions of two inputs with the same name, and zero if their names differ. A forgery gives
two inputs for which it is not zero. -/
def difference (t : Table N (n + (n + 1))) (x : Point n × Point n) : Str n :=
  if left (forward t x.1) = left (forward t x.2) then left (right (forward t x.1)) + left (right (forward t x.2)) else 0

theorem Forgery.Valid.difference_ne_zero {t : Table N (n + (n + 1))} {f : Forgery N n} (h : f.Valid t) :
    difference t (backward t f.2.1.2, backward t f.2.2.2) ≠ 0 := by
  obtain ⟨ne, ⟨point, name, signed⟩, point', name', signed'⟩ := h
  rw [difference, point, point', name, name', ite_eq_left rfl, Ne, LinearBits.add_eq_zero]
  exact fun same => ne (Eq.trans (Eq.symm signed) ((congrArg (fit 1) same).trans signed'))

theorem leftInverse_programs {mix unmix : Point n → Point n} {name : Str (n + 1) → Str N} {unname : Str N → Str (n + 1)}
    (hmix : LeftInverse unmix mix) (hname : LeftInverse unname name) (cosets : Str N → Coset n) :
    LeftInverse (fun s : Named N n => unmix (Fin.append (left (right s)) (unname (left s))))
      fun x => pointOf cosets (name (right (mix x))) (left (mix x)) := fun x => by
  simp [pointOf, hname _, hmix x]

end LossyFunctions.OneShot
