import VrfRefine.AsconRing.Proof.Field
/-! # A parsed proof, and the order of opened nodes -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)

theorem set_self {α : Type} [Inhabited α] {l : List α} {i j : ℕ} {x : α} (h : i < l.length) (e : j = i) : (l.set i x)[j]! = x := by
  simp [e, h]
theorem set_ne {α : Type} [Inhabited α] {l : List α} {i j : ℕ} {x : α} (h : i ≠ j) : (l.set i x)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne h]
theorem bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} {h : i < l.length} {x : α} (e : x = l[i]) : x = l[i]! :=
  e.trans (getElem!_pos l i h).symm
theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem platform : 32 ≤ System.Platform.numBits := by have := System.Platform.numBits_eq; omega
/-- The list v holds the places that open the tree at c, in rising order. -/
def Rising (v : List Usize) (c : G.Chal) : Prop := (nats v).Pairwise (· < ·) ∧ (nats v).Perm (opened c)
/-- An allowed challenge. -/
def Allowed (c : G.Chal) : Prop := c ≠ 0 ∧ (opened c).length ≤ 106
/-- The first message. -/
structure Sends (f : proof.FirstMessage) (x : W.S.Fix) (y : G.E → Vrf.Vole.Bits W.S.Mask) : Prop where
  (short : ∀ a ∈ f.corrections.val, words a.val < 2 ^ 1195) (narrow : ∀ a ∈ f.garbled.val, a.val < 2 ^ 12)
  (fix : ∀ i, x.1 i = label f.corrections.val[i.1.val]!) (garbled : ∀ e m, y e m = bit f.garbled.val[Crt.index e]!.val (mask m))
/-- The opening. -/
structure Opens (o : voleith.tree.Opening) (c : G.Chal) (l : List (BitVec 128)) (h : Fin 11 → BitVec 256) : Prop where
  (chal : c = chal o.challenge.val 0) (allowed : Allowed c) (size : o.seeds.val.length = (opened c).length)
  (seeds : l = (opened c).map fun p => o.seeds.val[(opened c).countP (· < p)]!.bv)
  (hidden : ∀ i, h i = digest o.hidden_commitments.val[i.val]!)
/-- p holds the value v, the model's proof π and the spare bits e. -/
structure Shows (p : proof.Proof) (v : Block) (π : Proof W.ops) (e : BitVec 7) : Prop where
  (value : v = state p.value) (sent : π.sent = p.salt.bv) (first : Sends p.first_message π.fix π.garbled)
  (opening : Opens p.opening π.later.c π.opening π.hidden) (spare : e.toNat = p.opening.challenge.val / 2 ^ 121)
  (α : π.later.α = elements p.alpha.val) (a : π.later.a = fun k => elements p.polynomial.val (Fin.rev k))
  (ctr : π.later.ctr.val = p.counter.val)
end VrfRefine.AsconRing
