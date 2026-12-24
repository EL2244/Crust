import TriangleKeys.Models.Circuits.Size
import TriangleKeys.Models.Circuits.Wires
import Shared.Complexity.PolyTime.Bits.Renaming
import Shared.Complexity.PolyTime.Circuit.Netlist

/-!
# A circuit with coins is a circuit with more inputs

This file translates between the lists of gates in `HasCost` and the circuits of `HasCircuits`. A given family of circuits is
printed from itself as advice. If the family is explicit, then the advice can be computed.
-/

namespace TriangleKeys.Models.Circuits
open Complexity Filter

variable {explicit : Bool} {e e' : ℕ → Complexity.Tree} {a : ℝ} {k l r s N : ℕ → ℕ}

/-- The code `e n` contains `n`. For explicit circuits it is computed from `n` in polynomial time. -/
structure IsAdvice (explicit : Bool) (e : ℕ → Complexity.Tree) : Prop where
  size : PTree e enc
  computed : explicit → PTree enc e

namespace IsAdvice

theorem none : IsAdvice explicit enc := ⟨.self, fun _ => .self⟩

theorem of_computed (h : explicit → PTree enc e) : IsAdvice explicit fun n => .node (enc n) (e n) :=
  ⟨PTree.self.fst, fun yes => PTree.self.node (h yes)⟩

theorem join (h : IsAdvice explicit e) (h' : IsAdvice explicit e') : IsAdvice explicit fun n => .node (e n) (e' n) :=
  ⟨h.size.pull (fun n => n) PTree.self.fst, fun yes => (h.computed yes).node (h'.computed yes)⟩

theorem param (h : IsAdvice explicit e) (param : Param N a) : PTime e N := (ptime_of_param param).pull (fun n => n) h.size

end IsAdvice

/-! ## Lists of gates -/

theorem uCirc_of_gates {C : ∀ n, Gates (Fin (k n) ⊕ Fin (r n)) (Fin (l n)) (s n)} (h : UGates e C) :
    UCirc e (fun n (p : Str (k n) × Str (r n)) => (C n).run (Sum.elim p.1 p.2)) s := by
  let input (n : ℕ) : Fin (k n) ⊕ Fin (r n) → (Σ _ : Fin (k n), Unit) ⊕ (Σ _ : Fin (r n), Unit) :=
    Sum.elim (fun i => .inl ⟨i, ()⟩) fun j => .inr ⟨j, ()⟩
  have renamed := h.relabel (φ := input) (ψ := fun n (j : Σ _ : Fin (l n), Unit) => j.1) (by unfold input; ptime) (by ptime)
  refine ⟨s, _, renamed, fun n => ⟨le_rfl, fun p => (Gates.run_rename ..).trans (funext fun j => ?_)⟩⟩
  exact congrArg ((C n).run · j.1) (funext fun i => by cases i <;> rfl)

theorem exists_gates {g : ∀ n, Str (k n) × Str (r n) → Str (l n)} (h : UCirc e g s) :
    ∃ (t : ℕ → ℕ) (C : ∀ n, Gates (Fin (k n) ⊕ Fin (r n)) (Fin (l n)) (t n)), UGates e C ∧
      ∀ n, t n ≤ s n ∧ ∀ x coins, (C n).run (Sum.elim x coins) = g n (x, coins) := by
  obtain ⟨t, C, printed, spec⟩ := h
  let input (n : ℕ) : (Σ _ : Fin (k n), Idx F2) ⊕ (Σ _ : Fin (r n), Idx F2) → Fin (k n) ⊕ Fin (r n) :=
    Sum.elim (fun i => .inl i.1) fun j => .inr j.1
  refine ⟨t, _, printed.relabel (φ := input) (ψ := fun n j => ⟨j, ()⟩) (by unfold input; ptime)
    (PTime.var.sigmaMk (δ := fun _ _ => Idx F2) (.const ())), fun n => ⟨(spec n).1, fun x coins => ?_⟩⟩
  have fed : (fun i => Sum.elim x coins (input n i)) = Complexity.bits (x, coins) := funext fun i => by cases i <;> rfl
  exact (Gates.run_rename ..).trans (funext fun j => congrFun ((congrArg _ fed).trans ((spec n).2 _)) ⟨j, ()⟩)

/-! ## Randomized algorithms -/

variable {X Y : ℕ → Type} [∀ n, Written (X n)] [∀ n, Written (Y n)] {A : ∀ n, X n → Law (Y n)}

/-- Circuits with `Õ(n ^ a)` gates and coins, which are printed from `e n`, carry out `A n` for all large `n`. -/
def Implements (e : ℕ → Complexity.Tree) (a : ℝ) (A : ∀ n, X n → Law (Y n)) : Prop :=
  ∃ (r : ℕ → ℕ) (g : ∀ n, Str (length (X n)) × Str (r n) → Str (length (Y n))), PTime e r ∧ Grows a r ∧ HasCircuits e a g ∧
    ∀ᶠ n in atTop, ∀ x, (law fun coins => g n (wires x, coins)) = (A n x).map wires

/-- A given family of circuits is its own advice. -/
theorem exists_implements (h : HasExponent (.circuits explicit) a A) : ∃ e, IsAdvice explicit e ∧ Implements e a A := by
  obtain ⟨T, growth, C, uniform, spec⟩ := h
  have printed : PTime (fun n => .node (enc n) (enc (C n))) C := PTree.self.snd
  have small : Grows a fun n => (C n).1 + (C n).2.1 := growth.of_eventually_le (spec.mono fun _ => And.left)
  exact ⟨_, .of_computed fun yes => (uniform yes).ptime, _, _, printed.sigmaFst, small.of_le fun _ => Nat.le_add_right ..,
    ⟨_, small.of_le fun _ => Nat.le_add_left .., uCirc_of_gates printed.sigmaSnd.sigmaSnd.uGates⟩,
    spec.mono fun n h x => (output_eq_iff ..).1 (h.2 x)⟩

namespace Implements

theorem hasExponent (h : Implements e a A) (advice : IsAdvice explicit e) (output : PTime e fun n => length (Y n)) :
    HasExponent (.circuits explicit) a A := by
  obtain ⟨r, g, coins, few, ⟨s, small, circuits⟩, spec⟩ := h
  obtain ⟨t, C, printed, computes⟩ := exists_gates circuits
  have whole : PTime e fun n => (⟨r n, t n, C n⟩ : Circuit (X n) (Y n)) :=
    PTree.node coins (PTree.node printed.size (printed.ptime (.fin output)))
  refine ⟨_, few.add small, _, fun yes => (whole.pull (fun n => n) (advice.computed yes)).polyTime, ?_⟩
  filter_upwards [spec] with n spec
  exact ⟨Nat.cast_le.2 (Nat.add_le_add_left (computes n).1 _),
    fun x => (output_eq_iff ..).2 ((congrArg law (funext ((computes n).2 (wires x)))).trans (spec x))⟩

theorem more_advice (h : Implements e a A) (more : PTree e' e) : Implements e' a A :=
  let ⟨r, g, coins, few, circuits, spec⟩ := h
  ⟨r, g, coins.pull (fun n => n) more, few, circuits.more_advice more, spec⟩

/-- The coins may come in any shape, such as a pair or an array of strings. -/
theorem of_coins {R : ℕ → Type} [∀ n, Bits (R n)] [∀ n, Coded (Idx (R n))] [∀ n, AddCommGroup (R n)] [∀ n, LinearBits (R n)]
    [∀ n, Finite (R n)] {g : ∀ n, Str (length (X n)) × R n → Str (length (Y n))} (circuits : HasCircuits e a g)
    (coins : Listed e fun n => Idx (R n)) (few : Grows a fun n => len (R n))
    (spec : ∀ᶠ n in atTop, ∀ x, (law fun coins => g n (wires x, coins)) = (A n x).map wires) : Implements e a A := by
  obtain ⟨flat, -, unflatten, -⟩ := coins.exists_isRenaming
  exact ⟨_, _, .len coins, few, circuits.inputs _ (UProj.id.fst.prodMk (unflatten.comp UProj.id.snd)),
    spec.mono fun n spec x => (law_equiv (flat n).symm fun coins => g n (wires x, coins)).trans (spec x)⟩

end Implements
end TriangleKeys.Models.Circuits
