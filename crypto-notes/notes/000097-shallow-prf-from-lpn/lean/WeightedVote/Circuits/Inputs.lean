import WeightedVote.Circuits.Unrolling
import Shared.Complexity.PolyTime.Bits.Renaming

/-!
# Reading the input, and calling a given circuit

A network may read any part of its argument that a machine can locate (the library's `UProj`). It may also call any
explicit `NC¹` circuit, since such a circuit is itself a network. This is the converse of unrolling.
-/

noncomputable section
namespace WeightedVote
open Complexity

namespace Shallow
variable {α : Type} {e : α → Tree} {B : Basis} {X Y : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))]
  [∀ a, Bits (Y a)] [∀ a, Coded (Idx (Y a))] {d : α → ℕ}

/-- A bit of the argument. -/
theorem input {b : ∀ a, X a → F2} (h : UProj e b := by ptime) : ShallowOnBits e B b d := by
  obtain ⟨place, hplace, same⟩ := Described.iff_F2.1 h
  refine share (κ := fun _ => Unit) (v := fun a _ _ => place a = .inr 1) (.const _) const ?_
  exact wire (fun a => (place a).elim (fun i => .inl i) fun _ => .inr ()) (by ptime) fun a x => by
    cases is : place a <;> simp [same, Complexity.wire, is]

/-- A function of some parts of the argument. -/
theorem of_parts {f : ∀ a, Y a → F2} (h : ShallowOnBits e B f d) (φ : ∀ a, X a → Y a) (hφ : UProj e φ := by ptime)
    (hY : Listed e fun a => Idx (Y a) := by ptime) : ShallowOnBits e B (fun a x => f a (φ a x)) d :=
  h.comp φ hY (input (.bit .var (hφ.pull Sigma.fst ptree_ext)))

end Shallow

/-! ## A circuit as a network -/

/-- A gate of at most two arguments is an AND, up to negations. -/
theorem GateName.eq_and {W : Type} (name : GateName) {g : Gate} (is : g = name.gate) (binary : g.arity ≤ 2)
    (arg : Fin g.arity → W) (s : W → Bool) : g.fn (fun a => s (arg a)) =
      ((name.2.2 ^^ (name.1 && name.2.1.isEmpty)) ^^ Basis.nc.gate ((List.ofFn arg).zip name.2.1) s) := by
  obtain ⟨majority, neg, t⟩ := name
  have zip (arg : Fin neg.length → W) :
      Basis.nc.gate ((List.ofFn arg).zip neg) s = (List.ofFn fun a => neg.get a ^^ s (arg a)).all id :=
    congrArg (List.all · id) (List.ext_getElem (by simp) (by simp))
  have most (l : List Bool) (short : l.length ≤ 2) : Basis.tc.fires l = (l.isEmpty ^^ l.all id) := by
    obtain _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ := l <;> first | rfl | simp at short
  have empty (y : Fin neg.length → Bool) : (List.ofFn y).isEmpty = neg.isEmpty := by cases neg <;> simp
  rw [Bool.xor_assoc]
  cases majority <;> subst is <;> refine congrArg (t ^^ ·) (Eq.trans ?_ (congrArg (_ ^^ ·) (zip arg).symm))
  · exact (fires_and _).symm.trans (Bool.false_xor _).symm
  · exact (fires_majority _).symm.trans ((most _ (List.length_ofFn.trans_le binary)).trans (congrArg (· ^^ _) (empty _)))

section OneCircuit
variable {ι : Type} {n : ℕ}

/-- The network has two gates more than the circuit: `none` is its output, and `some none` is the constant 1. -/
abbrev WithTwoMore (n : ℕ) : Type := Option (Option (Fin n))

/-- A wire of the circuit, as a possibly negated wire of the network. -/
def literalOf (name : Fin n → GateName) (u : ι ⊕ Bool ⊕ Fin n) : (ι ⊕ WithTwoMore n) × Bool :=
  u.elim (fun i => (.inl i, false)) fun u => u.elim (fun b => (.inr (some none), !b)) fun j =>
    (.inr (some (some j)), (name j).2.2 ^^ ((name j).1 && (name j).2.1.isEmpty))

/-- The network that belongs to the text of a circuit. -/
def networkOf (name : Fin n → GateName) (reads : Fin n → List (ι ⊕ Bool ⊕ Fin n)) (out : ι ⊕ Bool ⊕ Fin n)
    (g : WithTwoMore n) : Args (ι ⊕ WithTwoMore n) :=
  g.elim [literalOf name out] fun g => g.elim [] fun j =>
    ((reads j).zip (name j).2.1).map fun q => ((literalOf name q.1).1, q.2 ^^ (literalOf name q.1).2)

theorem settles_networkOf (C : Circuit ι Unit) {name : Fin C.size → GateName} (named : ∀ j, C.gate j = (name j).gate)
    (binary : C.Over .binary) {d : ℕ} (depth : C.DepthAtMost d) (x : ι → Bool) :
    Settles .nc (networkOf name (fun j => List.ofFn fun a => wireName (C.arg j a)) (wireName (C.out ()))) none
      (x · = true) (C.eval x () = true) (d + 2) := by
  intro s run held
  let read (t : ℕ) (u : ι ⊕ Bool ⊕ Fin C.size) : Bool := (literalOf name u).2 ^^ s (t + 1) (literalOf name u).1
  have right : ∀ u, ∀ t ≥ d, read t (wireName u) = C.wire x u := by
    refine depth.induction (P := fun d u => ∀ t ≥ d, read t (wireName u) = C.wire x u) (fun _ i t _ => ?_)
      (fun _ b t _ => ?_) fun d j below t late => ?_
    · simp [read, literalOf, wireName, Bool.eq_iff_iff.2 (held (t + 1) i)]
    · simp [read, literalOf, wireName, run t, networkOf, Basis.gate, Basis.fires]
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have gate := (name j).eq_and (named j) (binary j) (fun a => wireName (C.arg j a)) (read t)
    simp only [fun a => below a t (by omega), ← Circuit.value_eq] at gate
    refine Eq.trans (congrArg (_ ^^ ·) ((run _ _).trans ?_)) gate.symm
    simp only [networkOf, Option.elim, Basis.gate, List.map_map, Function.comp_def, Bool.xor_assoc, read]
  rw [run, Circuit.eval_eq, ← right _ d le_rfl]
  exact Eq.congr_left (Basis.nc.fires_singleton _)

end OneCircuit

theorem ptime_networkOf {α : Type} {e : α → Tree} {ι : α → Type} [∀ a, Coded (ι a)] {n : α → ℕ}
    {name : ∀ a, Fin (n a) → GateName} {reads : ∀ a, Fin (n a) → List (ι a ⊕ Bool ⊕ Fin (n a))}
    {out : ∀ a, ι a ⊕ Bool ⊕ Fin (n a)} (written : PTime e fun a => (fun j => (name a j, reads a j), out a)) :
    PTime (ext e fun a => WithTwoMore (n a)) fun p => networkOf (name p.1) (reads p.1) (out p.1) p.2 := by
  have : PTime (ext e fun a => Fin (n a)) fun p => name p.1 p.2 := written.fst.unlam.fst
  have : PTime (ext e fun a => Fin (n a)) fun p => reads p.1 p.2 := written.fst.unlam.snd
  have : PTime e out := written.snd
  obtain ⟨literal, hliteral, same⟩ : ∃ literal : ∀ a, ι a ⊕ Bool ⊕ Fin (n a) → (ι a ⊕ WithTwoMore (n a)) × Bool,
      (PTime (ext e fun a => ι a ⊕ Bool ⊕ Fin (n a)) fun p => literal p.1 p.2) ∧ ∀ a, literalOf (name a) = literal a :=
    have := written.fst.listed
    ⟨fun a => literalOf (name a), by unfold literalOf; ptime, fun _ => rfl⟩
  simp only [networkOf, same]
  ptime

/-- **An explicit `NC¹` circuit is a network.** -/
theorem ExplicitNC1.shallow {X : ℕ → Type} [∀ N, Bits (X N)] [∀ N, Coded (Idx (X N))] {f : ∀ N, X N → F2}
    (h : ExplicitNC1 f) : ShallowOnBits enc .nc f Nat.log2 := by
  obtain ⟨c, C, ⟨name, named, written⟩, facts⟩ := h
  refine ⟨fun N => WithTwoMore (C N).size, inferInstance, inferInstance,
    fun N => networkOf (name N) (fun j => List.ofFn fun a => wireName ((C N).arg j a)) (wireName ((C N).out ())),
    fun _ => none, c + 2, written.ptime.fst.listed.option.option, ptime_networkOf written.ptime, .none, ?_, fun N x => ?_⟩
  · rintro - N (_ | _ | j)
    · exact one_le_two
    · exact zero_le_two
    · simpa [networkOf, GateSet.binary] using Or.inl ((facts N).1 j)
  · obtain ⟨binary, -, depth, computes⟩ := facts N
    refine Settles.mono (d := c * (N.log2 + 1) + 2) ?_ (by nlinarith)
    simpa only [computes, decide_eq_true_eq] using settles_networkOf (C N) (named N) binary depth fun i => bit i x = 1

end WeightedVote
