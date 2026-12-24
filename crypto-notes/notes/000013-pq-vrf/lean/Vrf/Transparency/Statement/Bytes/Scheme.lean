import Vrf.Transparency.Statement.Bytes.Builder
import Vrf.Transparency.Statement.Pieces
import Vrf.Transparency.Statement.AsconKeys
/-! # The alternating Ascon VRF on bytes

Keys, labels, direct proofs and rotations as rust/src computes them, for keys of 128 bits and (long) of 136 bits. -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Math Vrf.Vole Vrf.Ascon
open Nets (KeyBit E Bit)

/-! ## The constraints of a call -/
section
variable {A : Type} [Field A] [Algebra F2 A]
/-- Boxes on a public state c plus the words k in the lanes a: affine in them and in z, which stands for k₀k₁. -/
def keyed (f : (Fin 5 → F2) → Fin 5 → F2) (a : Fin 3 → Fin 5) (c : State F2) (k : Fin 3 → Lane A) (z : Lane A) : State A := fun i j =>
  let g (l : List (Fin 3)) : A := algebraMap F2 A (layer f (c + (l.map fun w => Pi.single (a w) 1).sum) i j)
  g [] + (g [0] + g []) * k 0 j + (g [1] + g []) * k 1 j + (g [1, 0] + g [0] + g [1] + g []) * z j + (g [2] + g []) * k 2 j
/-- The lanes of k₁, k₂ and k₃ before the first round. A short key has k₃ = 0. -/
def inLanes (long : Bool) : Fin 3 → Fin 5 := if long then ![0, 4, 2] else ![1, 2, 0]
/-- The 640 constraints of degree 9 for y = E_k(h), with m the state after six rounds. -/
def calls (long : Bool) (h y : State F2) (k : Fin 3 → Lane A) (z : Lane A) (m : State A) : Bool → State A
  | false => fwd 1 3 (lin (keyed Ascon.sbox (inLanes long) (h + const 0) k z)) + back 4 2 m
  | true => fwd 6 3 m + back 9 2 (keyed unbox ![3, 4, 0] (unlin y) ![k 0, k 1, 0] z + const 11)
end
abbrev Key (long : Bool) := KeyBit long → F2
/-- A public key with its hashes. The parity is the lowest bit of the 128-bit seed. -/
abbrev Pub := Alternating.Pub (Word 127) F320
def Pub.pair (p : Pub) : ℕ × ℕ := (2 * p.seed + p.odd.toNat, num320 p.c)
/-- The string of a key: k₁, k₂, k₁k₂, k₃, and the middle state of the public key's call. -/
abbrev Lifted (long : Bool) := Fin (keyBits long + 64 + 320)
def read {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) (i : ℕ) : β := if h : i < n then x ⟨i, h⟩ else 0
def keyWords {β : Type} [Zero β] {long : Bool} (x : Lifted long → β) : Fin 3 → Lane β :=
  ![fun j => read x j.val, fun j => read x (64 + j.val), fun j => if j.val < 8 * long.toNat then read x (192 + j.val) else 0]
def stateAt {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) (a : ℕ) : State β := fun i j => read x (a + 64 * i + j.val)
/-- Entry n of two states, written one after the other, lane by lane. -/
def flat {β : Type} (s : Bool → State β) (n : ℕ) : β := s (decide (320 ≤ n)) (.ofNat 5 (n % 320 / 64)) n
def middle {long : Bool} (k : Key long) (h : F320) : State F2 := fwd 0 6 (F320.lanes h + Nets.keyIn k)
def keys (long : Bool) : Keys K (Key long) Pub F320 F320 :=
  let check (a : F320 × F320) (x : Lifted long → K) (m : State K) :=
    flat (calls long (F320.lanes a.1) (F320.lanes a.2) (keyWords x) (fun j => read x (128 + j.val)) m)
  { X := Lifted long, M := Fin 320, J := KeyBit long, NK := Fin 704, NC := Fin 640
    opens p k := E k p.h = p.c
    label k p := label E ⟨p.odd, k, p.α, p.β⟩
    keyCheck p n x := if n.val < 64 then read x n * read x (64 + n) + read x (128 + n) else
      check (p.h, p.c) x (stateAt x (keyBits long + 64)) (n - 64)
    keyBit j x := read x (if j.val < 128 then j else j + 64)
    check p a n x m := check (asconCall p a) x (stateAt m 0) n
    bits := id
    key x j := read x (if j.val < 128 then j else j + 64)
    fill p k n := if n.val < 128 then read k n else if n.val < 192 then read k (n - 128) * read k (n - 64) else
      if n.val < keyBits long + 64 then read k (n - 64) else flat (fun _ => middle k p.h) (n - (keyBits long + 64))
    mid p k a n := flat (fun _ => middle k (asconCall p a).1) n }
/-- **The constraints are exact, of degree 9.** -/
def KeysExact : Prop := ∀ long, (keys long).Exact 9

/-! ## The three relations -/
variable {cap : ℕ} (long : Bool)
def stringBits : ℕ := keyBits long + 64 + 320
/-- Strings of a keys, then of n calls. -/
def witNo {κ : Type} {a n : ℕ} (e : κ ≃ Fin a) : Task.Tail (keys long) κ (Fin n) ≃ Fin (a * stringBits long + n * 320) :=
  (Equiv.sumCongr ((e.prodCongr (.refl _)).trans finProdFinEquiv) finProdFinEquiv).trans finSumFinEquiv
abbrev lookups (n : ℕ) := (direct Pub F320 F320 (keys long).J n).lists (keys long)
/-- The key's constraints, those of the calls, and then w² + w for each bit. A proof of knowledge has no list of pairs. -/
def lookup (n : ℕ) (knowledge : Bool) : Form cap (lookups long n) where
  ℓ := 1 * stringBits long + n * 320
  wit := witNo long finOneEquiv.symm
  con
    | .base (.inr (.inl (_, i))) => i.val
    | .base (.inr (.inr (a, i))) => 704 + 640 * a.val + i.val
    | .base (.inl k) => 704 + 640 * n + (witNo long finOneEquiv.symm k).val
    | _ => 704 + 640 * n + (1 * stringBits long + n * 320)
  stmt s := pure (if knowledge then .key (Pub.pair s.1) else
    .lookup (Pub.pair s.1) (List.ofFn fun i => (num320 (s.1.α * (s.2 i).1 + s.1.β), num320 (s.2 i).2)))
/-- Variable m is bit 9 + m of the row's number for m < 6, then come the bits 7, 8 and 0 to 6, and the others in order. -/
def bitOf (e : ℕ) : Fin (15 + e) ≃ Fin (15 + e) := finSumFinEquiv.symm.trans <| (Equiv.sumCongr
  ⟨![9, 10, 11, 12, 13, 14, 7, 8, 0, 1, 2, 3, 4, 5, 6], ![8, 9, 10, 11, 12, 13, 14, 6, 7, 0, 1, 2, 3, 4, 5], by decide, by decide⟩
  (.refl _)).trans finSumFinEquiv
def order (e : ℕ) : (Fin (15 + e) → Bool) ≃ Fin (2 ^ (15 + e)) := (Equiv.arrowCongr (bitOf e) (.refl _)).trans num
/-- The odd key, the even key, and the rows of an odd and an even label. -/
structure Shard (e : ℕ) where
  (odd even : Pub) (rows : Fin (2 ^ (15 + e)) → F320 × F320)
def remask (o e : Pub) : F320ˣ × F320 := (e.α / o.α, (e.α / o.α : F320ˣ) * o.β + e.β)
variable {long} (h : Builds long)
def check : Check (keys long).bits Bool (F320ˣ × F320) (F320 × F320) fun p k r => r.2 = E (k true) (p.1 * E (k false) r.1 + p.2) :=
  { R := Fin 640, W := Wire, outs := 320, top := 24, gates, circuit := circuit long, row := rowBits, top_eq := fun _ => rfl,
    outs_eq := h.outs, gates_eq := h.gates, spec := h.spec }
abbrev shards (e : ℕ) := ((check h).task F320 F320 (order e) (fun (s : Shard e) b => cond b s.even s.odd)
  (fun s => remask s.odd s.even) Shard.rows).lists (keys long)
def pairNo : Task.Tail (keys long) Bool Empty ≃ Fin (2 * stringBits long) :=
  (Equiv.sumEmpty _ _).trans ((finTwoEquiv.symm.prodCongr (.refl _)).trans finProdFinEquiv)
/-- The constraints of both keys, A·B = p′ from the greatest depth down, the last claim, and w² + w for each bit. -/
def shard (e : ℕ) : Form cap (shards h e) where
  ℓ := 2 * stringBits long
  wit := pairNo
  con
    | .base (.inr (.inl (b, i))) => 704 * b.toNat + i.val
    | .base (.inr (.inr (a, _))) => nomatch a
    | .product d => 1408 + (23 - d.val)
    | .last => 1432
    | .base (.inl k) => 1433 + (pairNo k).val
    | .format => 1433 + 2 * stringBits long
  stmt s := do
    let x := rotation long (remask s.odd s.even)
    let c ← H 256 (.circuit x.1 x.2)
    let r ← H 256 (.rows ((List.ofFn s.rows).flatMap fun y => le 40 (num320 y.1) ++ le 40 (num320 y.2)))
    pure (.shard (Pub.pair s.odd) (Pub.pair s.even) c (le 32 r))

/-! ## The calls of the crate -/
variable (long)
/-- A seed and an image, with their hashes. -/
def pub (seed : ℕ) (c : F320) : Run cap Pub := do
  let p := (seed % 2 ^ 128, num320 c)
  let α := el (← H 320 (.alpha p))
  pure ⟨seed.bodd, word 127 (seed / 2), c, el (← H 320 (.seed p.1)), if e : α = 0 then 1 else .mk0 α e, el (← H 320 (.beta p))⟩
def readPub (b : Bytes) : Run cap (Option Pub) :=
  if b.length = 56 then some <$> pub (number (b.take 16)) (el (number (b.drop 16))) else pure none
def writePub (p : Pub) : Bytes := le 16 p.pair.1 ++ le 40 p.pair.2
/-- The key pair of a key and a seed. -/
def secret (k : Key long) (seed : ℕ) : Run cap (Key long × Pub) := do
  (k, ·) <$> pub seed (E k (el (← H 320 (.seed (seed % 2 ^ 128)))))
def readSecret (b : Bytes) : Run cap (Option (Key long × Pub)) :=
  if b.length = keyBits long / 8 + 16 then some <$> secret long (bits Fin.val (number b)) (number (b.drop (keyBits long / 8)))
  else pure none
/-- Key generation from the bytes of the key and of the seed, whose lowest bit is replaced. -/
def keygen (odd : Bool) (k s : Bytes) : Run cap (Key long × Pub) :=
  secret long (bits Fin.val (number k)) (2 * (number s / 2) + odd.toNat)
def input (x : Bytes) : Run cap F320 := el <$> H 320 (.input x)
variable {long}
def eval (k : Key long × Pub) (x : Bytes) : Run cap F320 := (keys long).label k.1 k.2 <$> input x
/-- The new label of whichever input had the old label y. -/
def relabel (old new : Key long × Pub) (y : F320) : F320 :=
  (keys long).label new.1 new.2 (((if old.2.odd then E old.1 y else (E old.1).symm y) - old.2.β) / old.2.α)
variable (long)
def verifyKey (p : Pub) (π : Bytes) : Run cap Bool := (lookup long 0 true).verify (p, nofun) π
/-- The labels come before the proof, and there are at most 2^16. -/
def verifyLabels (p : Pub) {n : ℕ} (x : Fin n → Bytes) (π : Bytes) : Run cap (Option (Fin n → F320)) := do
  let y := fun i : Fin n => el (number ((π.drop (40 * i)).take 40))
  let u ← each n fun i => input (x i)
  let ok ← (lookup long n false).verify (p, fun i => (u i, y i)) (π.drop (40 * n))
  pure (if ok ∧ n ≤ 65536 then some y else none)
variable {long}
def proveKey (k : Key long × Pub) (coins : ℕ → Word 128) : Run cap (Option Bytes) :=
  (lookup long 0 true).prove coins (k.2, nofun) ((direct ..).fill (keys long) (k.2, nofun) fun _ => k.1)
def proveLabels (k : Key long × Pub) {n : ℕ} (x : Fin n → Bytes) (coins : ℕ → Word 128) : Run cap (Option Bytes) := do
  let u ← each n fun i => input (x i)
  let s := (k.2, fun i => (u i, (keys long).label k.1 k.2 (u i)))
  (fun π => if n ≤ 65536 then π.map (((List.ofFn s.2).flatMap fun a => le 40 (num320 a.2)) ++ ·) else none) <$>
    (lookup long n false).prove coins s ((direct ..).fill (keys long) s fun _ => k.1)
/-- The statement for old and new labels, with the odd side first. -/
def rotate (old new : Pub) {e : ℕ} (y y' : Fin (2 ^ (15 + e)) → F320) : Shard e :=
  if old.odd then ⟨old, new, fun i => (y i, y' i)⟩ else ⟨new, old, fun i => (y' i, y i)⟩
/-- A shard has 2^15 to 2^20 rows, and the parities differ. -/
def sized {β : Type 1} (old new : Pub) (y y' : List F320) (no : β) (yes : ∀ e, Shard e → β) : β :=
  let e := y.length.log2 - 15
  if old.odd ≠ new.odd ∧ e ≤ 5 ∧ y.length = 2 ^ (15 + e) ∧ y'.length = y.length then
    yes e (rotate old new (fun i => y[i.val]!) fun i => y'[i.val]!) else no
def verifyRotation (old new : Pub) (y y' : List F320) (π : Bytes) : Run cap Bool :=
  sized old new y y' (pure false) fun e s => (shard h e).verify s π
def proveRotation (old new : Key long × Pub) (y y' : List F320) (coins : ℕ → Word 128) : Run cap (Option Bytes) :=
  sized old.2 new.2 y y' (pure none) fun e s => (shard h e).prove coins s fun
    | .inl (b, a) => (keys long).fill (cond b s.even s.odd) (if b = old.2.odd then new.1 else old.1) a
    | .inr (a, _) => nomatch a
end Vrf.Transparency.Bytes
