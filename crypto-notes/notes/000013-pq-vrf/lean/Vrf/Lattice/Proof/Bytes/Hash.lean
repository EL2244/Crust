import Vrf.Lattice.Proof.Bytes.Pack
import Vrf.Lattice.Spec.Keys
/-! # The inputs of the hash: injectivity, and a parser into classes -/
namespace Vrf.Lattice
open Common (Bytes)
variable {P : Params}

theorem xofIn_inj {t t' : Fin 256} {d d' : Bytes} : xofIn P t d = xofIn P t' d' ↔ t = t' ∧ d = d' := by simp [xofIn]
theorem le_toLE_length (x : Input) : le (toLE 8 x.1.length) = x.1.length := le_toLE (x.2.trans_eq (by norm_num))
/-- Among keys of one length, the input of H fixes the key, the input, the tag and the data. -/
theorem hashIn_inj {pk pk' : Bytes} {x x' : Input} {t t' : Fin 256} {d d' : Bytes} (h : pk.length = pk'.length) :
    hashIn P pk x t d = hashIn P pk' x' t' d' ↔ pk = pk' ∧ x = x' ∧ t = t' ∧ d = d' := by
  refine ⟨fun e => ?_, fun ⟨a, b, c, e⟩ => by rw [a, b, c, e]⟩
  simp only [hashIn, xofIn_inj, true_and, List.append_assoc] at e
  obtain ⟨a, e⟩ := List.append_inj e h
  obtain ⟨l, e⟩ := List.append_inj e (by simp only [toLE_length])
  have l' := congrArg le l
  rw [le_toLE_length, le_toLE_length] at l'
  obtain ⟨b, e⟩ := List.append_inj e l'
  exact ⟨a, Subtype.ext b, List.cons.inj e⟩
theorem xofIn_ne_hashIn {t t' : Fin 256} {d d' pk : Bytes} {x : Input} (h : t ≠ 3) : xofIn P t d ≠ hashIn P pk x t' d' :=
  fun e => h (xofIn_inj.1 e).1
/-- The data of XOF(0, ·) for the matrix A_(i + 1). -/
def matrixData (i : Fin 6) : Bytes := [Fin.ofNat 256 (i.val + 1)]
theorem matrixData_injective : Function.Injective matrixData := by decide

/-! ## Classes -/
/-- What a string asks of the hash: XOF(0, LE_1(i + 1)), XOF(1, data), XOF(2, data), H(tag, data) for pk and x, or none
of these. -/
inductive Asked
  | matrix (i : Fin 6)
  | seed (data : Bytes)
  | bind (data : Bytes)
  | hash (pk : Bytes) (x : Input) (tag : Fin 256) (data : Bytes)
  | other (b : Bytes)
  deriving DecidableEq
/-- The string of a class. -/
def Asked.input (P : Params) : Asked → Bytes
  | matrix i => xofIn P 0 (matrixData i)
  | seed d => xofIn P 1 d
  | bind d => xofIn P 2 d
  | hash pk x t d => hashIn P pk x t d
  | other b => b
/-- The class is one of the four, and its key has `n` bytes. -/
def Asked.Fits (n : ℕ) : Asked → Prop
  | hash pk .. => pk.length = n
  | other _ => False
  | _ => True
instance (n : ℕ) : DecidablePred (Asked.Fits n) := fun c => by cases c <;> unfold Asked.Fits <;> infer_instance
/-- The class that the tag and the data suggest. -/
def guess (n : ℕ) (b : Bytes) : Asked :=
  let t := b.getD 10 0; let d := b.drop 11
  if t = 0 then .matrix (Fin.ofNat 6 ((d.getD 0 0).val - 1)) else if t = 1 then .seed d else if t = 2 then .bind d else
    let l := le ((d.drop n).take 8); let r := d.drop (n + 8)
    if h : (r.take l).length < 2 ^ 64 then .hash (d.take n) ⟨r.take l, h⟩ (r.getD l 0) (r.drop (l + 1)) else .other b
/-- The class of a string, for keys of `n` bytes. -/
def parseAt (P : Params) (n : ℕ) (b : Bytes) : Asked :=
  if (guess n b).Fits n ∧ (guess n b).input P = b then guess n b else .other b
/-- The class of a string, for keys of the right length. -/
def parse (P : Params) : Bytes → Asked := parseAt P (P.offset 7)
variable {n : ℕ}

theorem guess_input {c : Asked} (h : c.Fits n) : guess n (c.input P) = c := by
  cases c with
  | matrix i => clear h; revert i; simp only [guess, Asked.input, xofIn, matrixData]; simp; decide
  | seed d => simp [guess, Asked.input, xofIn]
  | bind d => simp [guess, Asked.input, xofIn]
  | other => exact h.elim
  | hash pk x t d =>
    obtain rfl : pk.length = n := h
    have t3 : (hashIn P pk x t d).getD 10 0 = 3 := by simp [hashIn, xofIn]
    have d3 : (hashIn P pk x t d).drop 11 = pk ++ (toLE 8 x.1.length ++ (x.1 ++ t :: d)) := by simp [hashIn, xofIn]
    have l : le (((pk ++ (toLE 8 x.1.length ++ (x.1 ++ t :: d))).drop pk.length).take 8) = x.1.length := by
      rw [List.drop_left, List.take_left' (toLE_length ..), le_toLE_length]
    have r : (pk ++ (toLE 8 x.1.length ++ (x.1 ++ t :: d))).drop (pk.length + 8) = x.1 ++ t :: d := by
      rw [← List.drop_drop, List.drop_left, List.drop_left' (toLE_length ..)]
    have : x.1.length < 18446744073709551616 := x.2
    simp only [guess, Asked.input, t3, d3, l, r]
    simp [this, ← List.drop_drop]
/-- Parsing the string of a class gives the class. -/
theorem parseAt_input {c : Asked} (h : c.Fits n) : parseAt P n (c.input P) = c := by simp [parseAt, guess_input h, h]

theorem parse_input {c : Asked} (h : c.Fits (P.offset 7)) : parse P (c.input P) = c := parseAt_input h
@[simp] theorem parse_matrix (i : Fin 6) : parse P (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) = .matrix i :=
  parse_input (c := .matrix i) trivial
@[simp] theorem parse_seed (d : Bytes) : parse P (xofIn P 1 d) = .seed d := parse_input (c := .seed d) trivial
@[simp] theorem parse_bind (d : Bytes) : parse P (xofIn P 2 d) = .bind d := parse_input (c := .bind d) trivial
theorem parse_hash {pk : Bytes} (h : pk.length = P.offset 7) (x : Input) (t : Fin 256) (d : Bytes) :
    parse P (hashIn P pk x t d) = .hash pk x t d := parse_input (c := .hash pk x t d) h

/-- A class with its data forgotten. -/
inductive Kind | matrix | seed | bind | hash (tag : Fin 256) | other deriving DecidableEq
def Asked.kind : Asked → Kind
  | matrix _ => .matrix
  | seed _ => .seed
  | bind _ => .bind
  | hash _ _ t _ => .hash t
  | other _ => .other
/-- The kind of a string. -/
def kind (P : Params) (b : Bytes) : Kind := (parse P b).kind
@[simp] theorem kind_matrix (i : Fin 6) : kind P (xofIn P 0 [Fin.ofNat 256 (i.val + 1)]) = .matrix := by rw [kind, parse_matrix]; rfl
@[simp] theorem kind_seed (d : Bytes) : kind P (xofIn P 1 d) = .seed := by rw [kind, parse_seed]; rfl
@[simp] theorem kind_bind (d : Bytes) : kind P (xofIn P 2 d) = .bind := by rw [kind, parse_bind]; rfl
theorem kind_hash {pk : Bytes} (h : pk.length = P.offset 7) (x : Input) (t : Fin 256) (d : Bytes) :
    kind P (hashIn P pk x t d) = .hash t := by rw [kind, parse_hash h]; rfl
end Vrf.Lattice
