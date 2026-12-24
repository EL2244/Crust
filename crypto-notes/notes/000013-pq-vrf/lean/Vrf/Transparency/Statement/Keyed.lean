import Vrf.Transparency.Statement.Wrapper
/-! # Key commitments, direct calls and lists under one roof

ref.py's `list_proof` and `lookup` use one wrapper. The witness holds one string for each key and one for each label that is proved
directly. A direct proof is the case with no row variable, no output and no depth. -/
noncomputable section
namespace Vrf.Transparency
open Vrf.Vole Transparency.Lists

/-- The constraints of a cipher: `key_check`, `key_bits` and `check` of ref.py, with the honest strings. -/
structure Keys (K Key Pub U Y : Type) where
  (X M J NK NC : Type) [finX : Fintype X] [finM : Fintype M] [finK : Fintype NK] [finC : Fintype NC]
  (opens : Pub → Key → Prop) (label : Key → Pub → U → Y)
  (keyCheck : Pub → NK → (X → K) → K) (keyBit : J → (X → K) → K) (check : Pub → U × Y → NC → (X → K) → (M → K) → K)
  (bits : Key → Bits J) (key : Bits X → Key) (fill : Pub → Key → Bits X) (mid : Pub → Key → U × Y → Bits M)
attribute [instance] Keys.finX Keys.finM Keys.finK Keys.finC
variable {K Key Pub U Y : Type} [Field K] [Algebra F2 K] (C : Keys K Key Pub U Y)
namespace Keys
/-- On bits the constraints say what they should, and they have degree `d`. -/
structure Exact (d : ℕ) : Prop where
  fill : ∀ p k, C.opens p k → (∀ n, C.keyCheck p n (inK K (C.fill p k)) = 0) ∧ C.key (C.fill p k) = k
  opens : ∀ p x, (∀ n, C.keyCheck p n (inK K x) = 0) →
    C.opens p (C.key x) ∧ ∀ j, C.keyBit j (inK K x) = inK K (C.bits (C.key x)) j
  mid : ∀ p k a, C.opens p k → C.label k p a.1 = a.2 → ∀ n, C.check p a n (inK K (C.fill p k)) (inK K (C.mid p k a)) = 0
  label : ∀ p x a m, (∀ n, C.keyCheck p n (inK K x) = 0) → (∀ n, C.check p a n (inK K x) (inK K m) = 0) →
    C.label (C.key x) p a.1 = a.2
  (degKey : ∀ p n, LineDeg d (C.keyCheck p n)) (degBit : ∀ j, LineDeg 1 (C.keyBit j))
  degCheck : ∀ p a n, LineDeg d fun x : C.X ⊕ C.M → K => C.check p a n (x ∘ .inl) (x ∘ .inr)
end Keys

/-- Statements on keys `κ`, with labels `N` proved directly and one list. -/
structure Task (Pub U Y J κ N R W : Type) (z : Size) where
  St : Type
  (pub : St → κ → Pub) (call : St → N → κ × U × Y)
  (circuit : St → Circuit R (κ × J) W) (rows : St → Fin (2 ^ z.ν) → Bits R)
  top : ∀ s, (circuit s).top = z.top
  outs : ∀ s, (circuit s).out.length = z.outs
  gates : ∀ s d, ((circuit s).ands d).length = z.gates d
namespace Task
variable {κ N R W : Type} [Fintype κ] [Fintype N] {z : Size} (A : Task Pub U Y C.J κ N R W z)
abbrev Tail (κ N : Type) := κ × C.X ⊕ N × C.M
def keyPart {β : Type} (x : Empty ⊕ Tail C κ N → β) (i : κ) : C.X → β := fun a => x (.inr (.inl (i, a)))
def midPart {β : Type} (x : Empty ⊕ Tail C κ N → β) (n : N) : C.M → β := fun a => x (.inr (.inr (n, a)))
/-- The constraints: `w² + w` for each bit, each key's check, and each call's. -/
def lists : Lists K (Empty ⊕ Tail C κ N) R (κ × C.J) W z where
  St := A.St
  NQ := Empty
  NH := Tail C κ N ⊕ κ × C.NK ⊕ N × C.NC
  quad _ := nofun
  high s
    | .inl a, x => x (.inr a) * x (.inr a) + x (.inr a)
    | .inr (.inl (i, n)), x => C.keyCheck (A.pub s i) n (keyPart C x i)
    | .inr (.inr (a, n)), x => C.check (A.pub s (A.call s a).1) (A.call s a).2 n (keyPart C x (A.call s a).1) (midPart C x a)
  key j x := C.keyBit j.2 (keyPart C x j.1)
  circuit := A.circuit
  rows := A.rows
  top := A.top
  outs := A.outs
  gates := A.gates
/-- The keys open the public keys and give the labels, and the circuit accepts every row. -/
def Means (s : A.St) (k : κ → Key) : Prop := (∀ i, C.opens (A.pub s i) (k i)) ∧
  (∀ a, C.label (k (A.call s a).1) (A.pub s (A.call s a).1) (A.call s a).2.1 = (A.call s a).2.2) ∧
  ∀ r, (A.circuit s).Accepts (fun j => C.bits (k j.1) j.2) (A.rows s r)
def fill (s : A.St) (k : κ → Key) : Bits (Tail C κ N)
  | .inl (i, a) => C.fill (A.pub s i) (k i) a
  | .inr (n, a) => C.mid (A.pub s (A.call s n).1) (k (A.call s n).1) (A.call s n).2 a
def keys (x : Bits (Tail C κ N)) (i : κ) : Key := C.key fun a => x (.inl (i, a))
/-- The constraints hold on the honest string, and a string that meets them holds keys with the meaning. -/
def Faithful : Prop :=
  (∀ s k, A.Means C s k → (A.lists C).True s (inK K (Sum.elim 0 (A.fill C s k))) ∧ keys C (A.fill C s k) = k) ∧
  ∀ s (x : Bits (Empty ⊕ Tail C κ N)), (A.lists C).True s (inK K x) → A.Means C s (keys C (x ∘ .inr))
end Task
end Vrf.Transparency
