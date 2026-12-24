import AnyHardCode.Basic.Circuits
import Shared.Complexity.PolyTime.Circuit.Netlist
import Shared.Complexity.PolyTime.Tactic

/-! # Functions as data

The parties do not know the action in advance. They are given a circuit for it, which reads and writes codes. -/

noncomputable section
namespace AnyHardCode.Advice
open Complexity Cryptography

section
variable {X Y : Type} [Coded X] [Coded Y]

/-- No code is a prefix of another, so padding loses nothing. -/
theorem eq_of_codeBits_eq {m : ℕ} {x y : X} (hx : codeLength x ≤ m) (hy : codeLength y ≤ m)
    (same : codeBits m x = codeBits m y) : x = y :=
  enc_injective (Tree.word_append_inj <|
    (ofFn_firstBits _ m hx).symm.trans (congr(List.ofFn fun i => decide ($same i = 1)).trans (ofFn_firstBits _ m hy))).1

/-- A function, with a circuit that turns the code of the argument into the code of the value. -/
structure Program (X Y : Type) [Coded X] [Coded Y] where
  run : X → Y
  (inputs outputs : ℕ)
  netlist : Netlist (Fin inputs) (Fin outputs)
  short : ∀ x, codeLength (run x) ≤ outputs
  computes : ∀ x, codeBits outputs (run x) = netlist.run (codeBits inputs x)

/-- It is written as that circuit. -/
instance : Coded (Program X Y) where
  enc p := enc (⟨p.inputs, p.outputs, p.netlist⟩ : Σ m k, Netlist (Fin m) (Fin k))
  enc_injective := by
    rintro ⟨f, _, _, _, short, computes⟩ ⟨g, _, _, _, short', computes'⟩ same
    cases enc_injective same
    congr with x
    exact eq_of_codeBits_eq (short x) (short' x) ((computes x).trans (computes' x).symm)

end

variable {α : Type} {e : α → Tree} {X Y κ : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] [∀ a, Coded (κ a)]
  [∀ a, Finite (κ a)]

@[ptime] theorem Program.ptime_run {p : ∀ a, Program (X a) (Y a)} {x : ∀ a, X a} (hp : PTime e p) (hx : PTime e x) :
    PTime e fun a => (p a).run (x a) := by
  have inputs : PTime e fun a => (p a).inputs := PTree.fst hp
  have netlist : PTime e fun a => (p a).netlist := (PTree.snd hp).snd
  exact .of_codeBits ((netlist.netlistRun (by polytime)).congr fun a => (p a).computes (x a)) fun a => (p a).short _

theorem exists_codeLength_le (hX : Bounded e X) : ∃ m, PTime e m ∧ ∀ a (x : X a), codeLength x ≤ m a := by
  obtain ⟨b, polynomial, short⟩ := hX
  exact polynomial.exists_ptime.imp fun m => .imp_right fun le a x => (codeLength_eq x).trans_le ((short a x).trans (le a))

/-- Bits that are computed from `x` in polynomial time are computed from its padded code by a circuit. -/
theorem exists_netlist_on_codes {f : ∀ a, X a → κ a → F2} {m : α → ℕ} (hf : PTime (ext e X) fun p => f p.1 p.2)
    (hκ : Listed e κ) (hm : PTime e m) (short : ∀ a (x : X a), codeLength x ≤ m a) :
    ∃ N : ∀ a, Netlist (Fin (m a)) (κ a), PTime e N ∧ ∀ a x, (N a).run (codeBits (m a) x) = f a x := by
  let code (p : Σ a, X a) : Complexity.Tree := .node (e p.1) (enc (codeBits (m p.1) p.2))
  have input : PTree code code := .self
  have decoded : PTime code fun p => p.2 := .of_codeBits (m := fun p : Σ a, X a => m p.1) input.snd fun p => short p.1 p.2
  obtain ⟨s, C, uniform, computes⟩ := PTime.exists_uGates_on (val := fun a => codeBits (m a)) (f := f)
    (hf.pull (fun p => p) (input.fst.node decoded)) (.fin hm) hκ
  exact ⟨fun a => ⟨s a, C a⟩, .sigmaMk uniform.size (uniform.ptime hκ), computes⟩

/-- A program for a function that takes polynomial time can be written in polynomial time. -/
theorem exists_program (f : ∀ a, X a → Y a) (hf : PTime (ext e X) fun p => f p.1 p.2) (hX : Bounded e X) (hY : Bounded e Y) :
    ∃ p : ∀ a, Program (X a) (Y a), PTime e p ∧ ∀ a, (p a).run = f a := by
  obtain ⟨m, hm, short⟩ := exists_codeLength_le hX
  obtain ⟨k, hk, short'⟩ := exists_codeLength_le hY
  obtain ⟨N, hN, computes⟩ := exists_netlist_on_codes (f := fun a x => codeBits (k a) (f a x)) (by polytime) (.fin hk) hm short
  exact ⟨fun a => ⟨f a, m a, k a, N a, fun _ => short' a _, fun x => (computes a x).symm⟩, hm.node (hk.node hN), fun _ => rfl⟩

end AnyHardCode.Advice
