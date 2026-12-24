import Vrf.Symmetric.Rows.Statement.Row
import Faest.Spec.AES
/-! # AES as constraints on bits (designs/d-symmetric/lean.py, classes Circuit and schedule; ref.py for the bytes)

The wires lie in any ring A over F₂, and w n is wire n. A byte is 8 entries, the lowest bit first. -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Vole Faest

/-! ## The cipher: AES of FIPS 197, on strings whose bit 8 i + j is bit j of byte i -/
def toVec {n : ℕ} (x : Bits (Fin n)) : BitVec n := bvOfFn n fun i => if h : i < n then decide (x ⟨i, h⟩ = 1) else false
def ofVec {n : ℕ} (x : BitVec n) : Bits (Fin n) := fun i => if x.getLsbD i then 1 else 0
def aes (n : ℕ) (k : Bits (Fin n)) (x : Bits (Fin 128)) : Bits (Fin 128) := ofVec (Faest.aes n (toVec k) (toVec x))

/-! ## Bytes -/
abbrev Byte (A : Type) := Fin 8 → A
abbrev Word (A : Type) := Fin 4 → Byte A
abbrev State (A : Type) := Fin 16 → Byte A
variable {A : Type} [CommRing A]
def gm (a b : ℕ) : ℕ := pmod (clmul a b) 0x11b
def const (c : ℕ) : Byte A := fun o => if c.testBit o then 1 else 0
/-- The matrix of an additive map f on bytes. -/
def lin (f : ℕ → ℕ) (x : Byte A) : Byte A := fun o => ∑ j : Fin 8, if (f (2 ^ j.val)).testBit o then x j else 0
def bmul (a b : Byte A) : Byte A := fun o => ∑ i : Fin 8, ∑ j : Fin 8, if (gm (2 ^ i.val) (2 ^ j.val)).testBit o then a i * b j else 0
def frob (n : ℕ) (x : Byte A) : Byte A := (lin fun x => gm x x)^[n] x
/-- x^254, at degree 7. -/
def binv (x : Byte A) : Byte A :=
  let x3 := bmul x (frob 1 x); frob 1 (bmul (bmul x3 (frob 2 x3)) (frob 4 (bmul x (frob 1 x3))))
/-- x² v + x. -/
def half (x v : Byte A) : Byte A := bmul (frob 1 x) v + x
def pair (x v : Byte A) : List A := List.ofFn (half x v) ++ List.ofFn (half v x)
/-- The element of the subfield of 16 elements with the coordinates h, and x^16 times it. -/
def norm (h : Fin 4 → A) : Byte A := fun o => ∑ j : Fin 4, if ((![1, 12, 80, 176] : Fin 4 → ℕ) j).testBit o then h j else 0
def hinted (x : Byte A) (h : Fin 4 → A) : Byte A := bmul (frob 4 x) (norm h)
def aff : Byte A → Byte A := lin fun x => pmod (clmul x 0x1f) 0x101
def unaff : Byte A → Byte A := lin fun x => pmod (clmul x 0x4a) 0x101
/-- MixColumns has the coefficients 2, 3, 1, 1 and its inverse 14, 11, 13, 9. -/
def mix (c : Fin 4 → ℕ) (s : State A) : State A := fun i => ∑ t : Fin 4, lin (gm (c t)) (s (Fin.ofNat 16 (4 * (i / 4) + (i + t) % 4)))
/-- The n entries from wire a on, as a list of strings of m. -/
def grid (w : ℕ → A) (a n m : ℕ) : Fin n → Fin m → A := fun i j => w (a + m * i + j)
def wire {n : ℕ} (x : Fin n → A) (i : ℕ) : A := if h : i < n then x ⟨i, h⟩ else 0
def flat {n : ℕ} (f : Fin n → List A) : List A := (List.ofFn f).flatten

/-! ## The key schedule -/
/-- Word i of the expanded key of n words. inv j gives the inverses of the j-th rotated word. -/
def words (n : ℕ) (key : ℕ → A) (inv : ℕ → Word A → Word A) (i : ℕ) : Word A :=
  if h : i < n ∨ n = 0 then grid key (32 * i) 4 8 else
    let t := words n key inv (i - 1)
    words n key inv (i - n) + if i % n = 0 then
      fun b => aff (inv (i / n - 1) (fun b => t (b + 1)) b) + const 0x63 + if b = 0 then const (pmod (2 ^ (i / n - 1)) 0x11b) else 0 else t
  decreasing_by all_goals omega
def keys (n : ℕ) (key : ℕ → A) (inv : ℕ → Word A → Word A) (r : ℕ) : State A :=
  fun i => words n key inv (4 * r + i / 4) (Fin.ofNat 4 i)
/-- The schedule, computed. -/
def plainKeys (n : ℕ) (key : ℕ → A) := keys n key fun _ t => binv ∘ t
/-- The schedule of AES-128 whose 40 inverses are the wires from a on, and their checks. -/
def wiredKeys (w : ℕ → A) (key : ℕ → A) (a : ℕ) := keys 4 key fun j _ => grid w (a + 32 * j) 4 8
def keyChecks (w : ℕ → A) (key : ℕ → A) (a : ℕ) : List A := flat fun j : Fin 10 => flat fun b : Fin 4 =>
  pair (wiredKeys w key a j (Fin.ofNat 16 (12 + (b + 1).val))) (grid w (a + 32 * j) 4 8 b)

/-! ## Rounds -/
variable (k : ℕ → State A) (R : ℕ)
/-- From the inverses in round r to the next state, and back. The last of the R rounds does not mix. -/
def up (r : ℕ) (x : State A) : State A :=
  let s : State A := fun i => aff (x (5 * i)); (if r + 1 = R then s else mix ![2, 3, 1, 1] s) + (fun _ => const 0x63) + k (r + 1)
def down (r : ℕ) (x : State A) : State A :=
  let s := x + (fun _ => const 0x63) + k (r + 1); fun i => unaff ((if r + 1 = R then s else mix ![14, 11, 13, 9] s) (13 * i))
/-- A word of a plan: layers that are evaluated (false, "0") or hinted (true, "4"), the checked layer "*", and perhaps one more "0". -/
structure Step where (before : List Bool) (after : Bool)
def Step.len (p : Step) : ℕ := p.before.length + 1 + p.after.toNat
variable (w : ℕ → A)
/-- The layers before the check, from round r and wire n: the state, and the checks of the hints. -/
def layers : List Bool → State A → ℕ → ℕ → State A × List A
  | [], x, _, _ => (x, [])
  | false :: l, x, r, n => layers l (up k R r (binv ∘ x)) (r + 1) n
  | true :: l, x, r, n =>
    let v := fun i => hinted (x i) (grid w n 16 4 i); let y := layers l (up k R r v) (r + 1) (n + 64)
    (y.1, (flat fun i => List.ofFn (half (x i) (v i))) ++ y.2)
/-- Circuit.encrypt from the state x of round r and wire n. Each step ends at a committed state, or at the given last state. -/
def encrypt (last : Option (State A)) : List Step → State A → ℕ → ℕ → State A × List A
  | [], x, _, _ => (x, [])
  | p :: l, x, r, n =>
    let e := r + p.len; let given := last.filter fun _ => e = R
    let t := given.getD (grid w n 16 8); let n := if given.isSome then n else n + 128
    let y := layers k R w p.before x r n
    let u := down k R (r + p.before.length) (if p.after then binv ∘ down k R (e - 1) t else t)
    let z := encrypt last l t e (n + 64 * p.before.count true)
    (z.1, y.2 ++ (flat fun i => pair (y.1 i) (u i)) ++ z.2)
/-- The number of wires that a plan for all rounds takes, and the number of its constraints. -/
def cost (given : Bool) (l : List Step) : ℕ := (l.map fun p => 128 + 64 * p.before.count true).sum - 128 * given.toNat
def checks (l : List Step) : ℕ := (l.map fun p => 256 + 128 * p.before.count true).sum

/-! ## The prover's wires -/
section
variable (k : ℕ → State F2)
/-- The state after m rounds from round r. -/
def run : ℕ → ℕ → State F2 → State F2 | 0, _, x => x | m + 1, r, x => run m (r + 1) (up k R r (binv ∘ x))
def spell {n m : ℕ} (s : Fin n → Fin m → F2) : List F2 := flat fun i => List.ofFn (s i)
/-- The coordinates of x^-17. -/
def hint (x : Byte F2) : Fin 4 → F2 := binv (bmul x (frob 4 x)) ∘ ![0, 2, 6, 7]
def hints : List Bool → State F2 → ℕ → List F2
  | [], _, _ => []
  | b :: l, x, r => (if b then spell (hint ∘ x) else []) ++ hints l (up k R r (binv ∘ x)) (r + 1)
def trace (given : Bool) : List Step → State F2 → ℕ → List F2
  | [], _, _ => []
  | p :: l, x, r => let t := run R k p.len r x
    (if given ∧ r + p.len = R then [] else spell t) ++ hints R k p.before x r ++ trace given l t (r + p.len)
def keyTrace (key : ℕ → F2) : List F2 := flat fun j : Fin 10 =>
  spell fun b : Fin 4 => binv (plainKeys 4 key j (Fin.ofNat 16 (12 + (b + 1).val)))
end
/-- The plans "0*0 0*0 04*0", and "0*0 " four times. -/
def deep : List Step := [⟨[false], true⟩, ⟨[false], true⟩, ⟨[false, true], true⟩]
def triples : List Step := List.replicate 4 ⟨[false], true⟩
end Vrf.Symmetric.Rows.Aes
