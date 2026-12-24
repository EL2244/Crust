import Authority.ApprovalTables.ApprovalTable
import Lean
/-! The approval's table in closed form, given hints: the forms of the key words, the inputs of the shared boxes, and which shared box each use takes.
The hints are numbers that compiled code prints (hint%). They are not trusted: ApprovalFacts.lean checks them in the kernel. -/
namespace ByteValidator.ApprovalTable.Closed
/-- Key words and shared inputs, 640 bits a form; shared boxes by use, a byte each; levels of shared boxes, 4 bits each; digests of the inputs, 32 bits each. -/
structure Hint where (w h a l d : Nat)
/-- Form i of n: a count in 6 bits, then terms of 20 bits. -/
def unpack (n i : Nat) : Fm := let x := n >>> (640 * i) % 2 ^ 640
  (List.range (x % 64)).map fun j => let t := x >>> (6 + 20 * j); (t / 256 % 4096, Fin.ofNat 256 t)
def pack (l : List Fm) : Nat := l.foldr (fun f s => s <<< 640 + (f.foldr (fun t s => s <<< 20 + (256 * t.1 + t.2.1)) 0 <<< 6 + f.length)) 0
def digest (f : Fm) : Nat := f.foldr (fun t s => (s * 1000003 + (256 * t.1 + t.2.1)) % 4294967291) 1
/-- The gate of shared box j, and a gate's output. -/
def slot (j : Nat) : Nat := if j = 192 then 571 else 1920 + j
def out (u : Nat) : Fm := [(u, 1), (2176, 0x63)]
/-- dbl, in the form that the kernel computes with. -/
def twice (a : Fm) : Fm := a.map fun t => (t.1, Fast.xt t.2)
theorem twice_eq : @twice = @dbl := by unfold dbl; rw [xt_eq_fast]; rfl
namespace Hint
variable (z : Hint)
def W (k i : Nat) : Fm := unpack z.w (240 * k + i)
def H (j : Nat) : Fm := unpack z.h j
def A (t : Nat) : Nat := z.a >>> (8 * t) % 256
/-- The number of shared boxes before use t. -/
def N (t : Nat) : Nat := t.rec 0 fun t n => max n (z.A t + 1)
/-- The key and the block of encryption q; the outputs of the boxes of round r; the state after round r. -/
def kq (q : Nat) : Nat := if q < 3 then 0 else 1
def jq (q : Nat) : Nat := if q < 3 then q else q - 3
def B (q r i : Nat) : Fm := if r < 3 then out (slot (z.A (104 + 32 * q + 16 * (r - 1) + i))) else
  if 192 * q + 16 * (r - 3) + i = 571 then [] else out (192 * q + 16 * (r - 3) + i)
def S (q r i : Nat) : Fm := if r = 0 then if i % 4 = 0 ∧ (jq q).testBit (i / 4) then xor (z.W (kq q) i) [(2176, 1)] else z.W (kq q) i else
  let t := fun e => z.B q r (5 * (i - i % 4 + (i + e) % 4) % 16)
  xor (z.W (kq q) (16 * r + i)) (if r = 14 then t 0 else xor (twice (xor (t 0) (t 1))) (xor (t 1) (xor (t 2) (t 3))))
/-- The input of gate u. -/
def F (u : Nat) : Fm := if u = 571 then z.H 192 else if u < 1920 then z.S (u / 192) (u % 192 / 16 + 2) (u % 16) else z.H (u - 1920)
/-- The pass in which wire u becomes known. -/
def L (u : Nat) : Nat := if u = 571 then z.l >>> 768 % 16 else if u < 1920 then u % 192 / 16 + 3 else if u < 2112 then z.l >>> (4 * (u - 1920)) % 16 else 0
def D (u : Nat) : Nat := z.d >>> (32 * u) % 4294967296
/-- What the key schedule boxes at word i, and the number of that use. -/
def X (k i : Nat) : Fm := z.W k (if i % 32 < 4 then i - i % 4 - 4 + (i + 1) % 4 else i - 4)
def use (k i : Nat) : Nat := 52 * k + 4 * ((i - 32) / 16) + min ((i - 32) % 16) 4
end Hint
def digits (b : Nat) (l : List Nat) : Nat := l.foldr (fun x s => s <<< b + x) 0
def hint (_ : Unit) : Hint :=
  let ((z, k), _) := (do let z ← keys 0; let k ← keys 1; pure (z, k) : M _) (.replicate 2112 [], ∅)
  let f := forms; let h := (List.range 193).map fun j => f[slot j]!
  let a : Hint := ⟨pack (z.toList ++ k.toList), pack h, 0, 0, digits 32 ((List.range 2112).map fun u => digest f[u]!)⟩
  let uses := fun (a : Hint) => digits 8 ((List.range 424).map fun t => h.idxOf (if t < 104 then a.X (t / 52) (32 + 16 * (t % 52 / 4) + t % 4)
    else a.S ((t - 104) / 32) ((t - 104) % 32 / 16) ((t - 104) % 16)))
  let a := {a with a := uses a}; let a := {a with a := uses a}
  let levels := fun (a : Hint) => digits 4 (h.map fun x => x.foldr (fun t s => max s (a.L t.1 + 1)) 1)
  (14).repeat (fun a => {a with l := levels a}) a
open Lean in
elab "hint%" : term => let z := hint (); pure (mkAppN (mkConst ``Hint.mk) (#[z.w, z.h, z.a, z.l, z.d].map mkRawNatLit))
end ByteValidator.ApprovalTable.Closed
