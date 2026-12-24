import QuantumIdealCipher.Definitions.Efficiency
import Shared.Complexity.Classes.Recognized
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Complexity.PolyTime.Circuit.Netlist

/-! # Writing data on qubits, in polynomial time

Throughout this folder, `a : α` stands for the parameters and `e a` for their code. `PTime e f` says that `f a` is
computed in time polynomial in the length of that code, and `ext e Z` is the code of the parameters together with one
more variable, of the type `Z a`. The tactic `ptime` proves such claims by following the shape of `f`, with the
hypotheses in its context as subroutines.

This file has the registers that fit on polynomially many qubits (`Stored`), the maps between them that can be applied
reversibly (`PEmbedding`), and the ways to write their values down (`Format`). -/

noncomputable section
namespace QuantumIdealCipher
open Complexity
variable {α α' : Type} {e : α → Complexity.Tree} {e' : α' → Complexity.Tree} {Z Z' R : α → Type}
  [∀ a, Coded (Z a)] [∀ a, Coded (Z' a)] [∀ a, Coded (R a)]

/-- A polynomial-time function of all the parameters, at parameters that are computed. -/
theorem _root_.Complexity.PTime.at [Coded α] {f : ∀ a, Z a} {g : α' → α} (hf : PTime enc f) (hg : PTime e' g) :
    PTime e' fun a => f (g a) :=
  hf.pull g hg

/-! ## Registers -/

/-- The values of `Z` have codes of polynomial length, which can be recognized in polynomial time. -/
structure Stored (e : α → Complexity.Tree) (Z : α → Type) [∀ a, Coded (Z a)] : Prop where
  bounded : Bounded e Z
  recognized : Recognized e Z

namespace Stored

theorem pull (h : Stored e Z) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Stored e' fun a => Z (φ a) :=
  ⟨h.bounded.pull φ hφ, h.recognized.pull φ hφ⟩

theorem of_listed [∀ a, Finite (Z a)] (h : Listed e Z) : Stored e Z := ⟨h.bounded, .of_listed h⟩

theorem const (Z : Type) [Coded Z] [Finite Z] : Stored e fun _ => Z := of_listed (.const Z)

@[ptime] theorem fin {n : α → ℕ} (h : PTime e n) : Stored e fun a => Fin (n a) := of_listed (.fin h)

@[ptime] theorem prod (h : Stored e Z) (h' : Stored e Z') : Stored e fun a => Z a × Z' a :=
  ⟨h.bounded.prod h'.bounded, h.recognized.prod h'.recognized⟩

@[ptime] theorem sum (h : Stored e Z) (h' : Stored e Z') : Stored e fun a => Z a ⊕ Z' a :=
  ⟨h.bounded.sum h'.bounded, h.recognized.sum h'.recognized⟩

@[ptime] theorem option (h : Stored e Z) : Stored e fun a => Option (Z a) := ⟨h.bounded.option, h.recognized.option⟩

@[ptime] theorem pi [∀ a, Finite (Z a)] {δ : ∀ a, Z a → Type} [∀ a i, Coded (δ a i)] (h : Listed e Z)
    (h' : Stored (ext e Z) fun p => δ p.1 p.2) : Stored e fun a => ∀ i, δ a i :=
  ⟨.pi h h'.bounded, .pi h h'.recognized⟩

end Stored

/-! ## Reversible maps -/

/-- An injection that is computed, and undone, in polynomial time. -/
structure PEmbedding (e : α → Complexity.Tree) (f : ∀ a, Z a → Z' a) : Prop where
  computed : PTime (ext e Z) fun p => f p.1 p.2
  undone : ∃ g : ∀ a, Z' a → Option (Z a), (PTime (ext e Z') fun p => g p.1 p.2) ∧ ∀ a z, g a (f a z) = some z

namespace PEmbedding
variable {f : ∀ a, Z a → Z' a}

theorem of_inverse (g : ∀ a, Z' a → Z a) (h : ∀ a z, g a (f a z) = z)
    (hf : PTime (ext e Z) fun p => f p.1 p.2 := by ptime) (hg : PTime (ext e Z') fun p => g p.1 p.2 := by ptime) :
    PEmbedding e f :=
  ⟨hf, fun a z => some (g a z), by ptime, fun a z => congrArg some (h a z)⟩

theorem refl : PEmbedding e fun a (z : Z a) => z := of_inverse (fun _ z => z) fun _ _ => rfl

theorem injective (h : PEmbedding e f) (a : α) : Function.Injective (f a) :=
  let ⟨g, _, undo⟩ := h.undone
  fun x y same => Option.some.inj (by rw [← undo, same, undo])

/-- First `f`, then `f'`. -/
theorem trans {f' : ∀ a, Z' a → R a} (h : PEmbedding e f) (h' : PEmbedding e f') :
    PEmbedding e fun a z => f' a (f a z) := by
  obtain ⟨hf, g, hg, undo⟩ := h
  obtain ⟨hf', g', hg', undo'⟩ := h'
  exact ⟨by ptime, fun a r => (g' a r).bind fun z => g a z, by ptime, by simp [undo, undo']⟩

theorem beside (h : PEmbedding e f) : PEmbedding e fun a (p : Z a × R a) => (f a p.1, p.2) := by
  obtain ⟨hf, g, hg, undo⟩ := h
  exact ⟨by ptime, fun a p => (g a p.1).map fun z => (z, p.2), by ptime, by simp [undo]⟩

/-- Regroups three registers, and applies `f` to the last two. -/
theorem on_last_two {Y : α → Type} [∀ a, Coded (Y a)] {f : ∀ a, Y a × Z a → Z' a} (h : PEmbedding e f) :
    PEmbedding e fun a (p : (R a × Y a) × Z a) => (p.1.1, f a (p.1.2, p.2)) := by
  obtain ⟨hf, g, hg, undo⟩ := h
  exact ⟨by ptime, fun a p => (g a p.2).map fun z => ((p.1, z.1), z.2), by ptime, by simp [undo]⟩

end PEmbedding

/-! ## Formats -/

/-- A way to write values as short strings, from which they can be read back whatever follows them. -/
structure Format (e : α → Complexity.Tree) (write : ∀ a, Z a → List Bool) : Prop where
  computed : PTime (ext e Z) fun p => write p.1 p.2
  short : ∃ b, PBound e b ∧ ∀ a z, (write a z).length ≤ b a
  read : ∃ read : ∀ a, List Bool → Option (Z a),
    (PTime (ext e fun _ => List Bool) fun p => read p.1 p.2) ∧ ∀ a z rest, read a (write a z ++ rest) = some z

/-- The standard code is a format. -/
theorem Stored.format (h : Stored e Z) : Format e fun a (z : Z a) => encode z where
  computed := PTime.var.encode
  short := by
    have length : PBound (ext e Z) fun p => (encode p.2).length := PTime.var.encode.length.pbound
    obtain ⟨b, hb, le⟩ := length.exists_forall_le h.bounded
    exact ⟨b, hb, fun a z => le ⟨a, z⟩⟩
  read :=
    ⟨fun a => ofPrefix (Z a), .ofPrefix (h.recognized.pull Sigma.fst ptree_ext) PTime.var, fun _ => ofPrefix_append⟩

namespace Format
variable {write : ∀ a, Z a → List Bool} {write' : ∀ a, Z' a → List Bool}

theorem pull (h : Format e write) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Format e' fun a => write (φ a) := by
  obtain ⟨hwrite, ⟨b, hb, le⟩, read, hread, read_write⟩ := h
  exact ⟨hwrite.pull _ (hφ.ext_map Z), ⟨_, hb.pull φ hφ, fun _ => le _⟩,
    fun a => read (φ a), hread.pull _ (hφ.ext_map fun _ => List Bool), fun _ => read_write _⟩

theorem exists_bound (h : Format e write) : ∃ b : α → ℕ, PTime e b ∧ ∀ a z, (write a z).length ≤ b a := by
  obtain ⟨b, hb, le⟩ := h.short
  obtain ⟨b', hb', le'⟩ := hb.exists_ptime
  exact ⟨b', hb', fun a z => (le a z).trans (le' a)⟩

theorem eq_of_append_eq (h : Format e write) {a : α} {x y : Z a} {l l' : List Bool}
    (same : write a x ++ l = write a y ++ l') : x = y := by
  obtain ⟨read, -, read_write⟩ := h.read
  exact Option.some.inj (by rw [← read_write a x l, same, read_write])

/-- Applies `f`, and writes the result. -/
theorem comp (h : Format e write') {f : ∀ a, Z a → Z' a} (hf : PEmbedding e f) :
    Format e fun a z => write' a (f a z) := by
  obtain ⟨hwrite, ⟨b, hb, le⟩, read, hread, read_write⟩ := h
  obtain ⟨hf, g, hg, undo⟩ := hf
  exact ⟨by ptime, ⟨b, hb, fun a _ => le a _⟩,
    fun a l => (read a l).bind fun z => g a z, by ptime, by simp [read_write, undo]⟩

/-- Writes two values, one after the other. -/
theorem append (h : Format e write) (h' : Format e write') :
    Format e fun a (p : Z a × Z' a) => write a p.1 ++ write' a p.2 := by
  obtain ⟨hwrite, ⟨b, hb, le⟩, read, hread, read_write⟩ := h
  obtain ⟨hwrite', ⟨b', hb', le'⟩, read', hread', read_write'⟩ := h'
  refine ⟨by ptime, ⟨_, hb.add hb', fun a p => List.length_append.trans_le (add_le_add (le a _) (le' a _))⟩, ?_⟩
  exact ⟨fun a l => (read a l).bind fun z => (read' a (l.drop (write a z).length)).map fun z' => (z, z'), by ptime,
    by simp [read_write, read_write']⟩

/-- Leaves some clean qubits in front. -/
theorem indent (h : Format e write) {o : α → ℕ} (ho : PTime e o) :
    Format e fun a z => List.replicate (o a) false ++ write a z := by
  obtain ⟨hwrite, ⟨b, hb, le⟩, read, hread, read_write⟩ := h
  exact ⟨by ptime, ⟨_, ho.pbound.add hb, by simpa using le⟩,
    fun a l => read a (l.drop (o a)), by ptime, by simp [read_write]⟩

/-- A type with one value needs no qubits. -/
theorem nothing {z : ∀ a, Z a} (hz : PTime e z) (only : ∀ a x, z a = x) : Format e fun a (_ : Z a) => [] :=
  ⟨by ptime, ⟨_, .const 0, fun _ _ => le_rfl⟩, fun a _ => some (z a), by ptime, fun a x _ => congrArg some (only a x)⟩

end Format

/-! ## The layouts of the statements are formats -/

/-- The layout of a register is written and read in polynomial time. -/
structure PLayout (e : α → Complexity.Tree) (Z : α → Type) [∀ a, Coded (Z a)] [∀ a, Layout (Z a)] : Prop where
  width : PTime e fun a => width (Z a)
  stored : Stored e Z
  format : Format e fun a (z : Z a) => List.ofFn (Layout.bits z)

namespace PLayout
variable [∀ a, Layout (Z a)] [∀ a, Layout (Z' a)] {n : α → ℕ}

theorem pull (h : PLayout e Z) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : PLayout e' fun a => Z (φ a) :=
  ⟨h.width.pull φ hφ, h.stored.pull φ hφ, h.format.pull φ hφ⟩

theorem injective (h : PLayout e Z) (a : α) : Function.Injective (Layout.bits (α := Z a)) :=
  fun _ _ same => h.format.eq_of_append_eq (congrArg (List.ofFn · ++ []) same)

/-- If there are polynomially many values, a string is read by trying them all. -/
theorem of_listed [∀ a, Finite (Z a)] (listed : Listed e Z) (hw : PTime e fun a => Layout.width (Z a))
    (hb : PTime (ext e Z) fun p => List.ofFn (Layout.bits p.2))
    (injective : ∀ a, Function.Injective (Layout.bits (α := Z a))) : PLayout e Z := by
  obtain ⟨write, eq⟩ : ∃ write : ∀ a, Z a → List Bool, ∀ a z, List.ofFn (Layout.bits z) = write a z :=
    ⟨_, fun _ _ => rfl⟩
  have hwrite : PTime (ext e Z) fun p => write p.1 p.2 := hb.congr fun _ => (eq _ _).symm
  refine ⟨hw, .of_listed listed, hb, ⟨_, hw.pbound, by simp⟩,
    fun a l => (allOf (Z a)).find? fun z => write a z = l.take (Layout.width (Z a)), by ptime, fun a z rest => ?_⟩
  simp only [List.take_left' List.length_ofFn]
  cases h : List.find? _ (allOf (Z a)) with
  | none => simpa [eq] using List.find?_eq_none.1 h z (mem_allOf z)
  | some x => simpa [← eq, (injective a).eq_iff] using List.find?_some h

theorem bool : PLayout e fun _ => Bool :=
  of_listed (.const _) (.const 1) (.of_finite fun b : Bool => List.ofFn (Layout.bits b))
    fun _ _ _ h => congrFun h (0 : Fin 1)

theorem fin (r : ℕ) : PLayout e fun _ => Fin r :=
  of_listed (.const _) (.const r) (.of_finite fun i : Fin r => List.ofFn (Layout.bits i))
    fun _ i j h => of_decide_eq_true ((congrFun h j).trans (decide_eq_true (rfl : j = j)))

theorem word (hn : PTime e n) : PLayout e fun a => Word (n a) := by
  have hwrite : PTime (ext e fun a => Word (n a)) fun p => List.ofFn fun i : Fin (n p.1) => decide (p.2 i = 1) := by
    ptime
  refine ⟨hn, by ptime, hwrite, ⟨n, hn.pbound, fun _ _ => List.length_ofFn.le⟩,
    fun a l => some fun i => if l.getD i.val false = true then 1 else 0, by ptime,
    fun a z rest => congrArg some (funext fun i => ?_)⟩
  change (if ((List.ofFn fun i : Fin (n a) => decide (z i = 1)) ++ rest).getD i.val false = true then 1 else 0) = z i
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp)]
  simp only [List.getElem?_ofFn, i.2, dite_eq_left, Option.getD_some]
  exact (by decide : ∀ c : F2, (if decide (c = 1) = true then 1 else 0) = c) _

theorem prod (h : PLayout e Z) (h' : PLayout e Z') : PLayout e fun a => Z a × Z' a := by
  refine ⟨h.width.addNat h'.width, h.stored.prod h'.stored, ?_⟩
  convert h.format.append h'.format using 3
  exact List.ofFn_fin_append _ _

end PLayout
end QuantumIdealCipher
