import LossyFunctions.Hybrids.Tactic
import LossyFunctions.Hybrids.Errors

/-!
# Attackers

The reductions only run independent copies of the attacker on classical inputs. So the proof is written for any class of
attackers that allows this, and it serves both for Boolean and for quantum circuits.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {α : Type} [Bits α]

/-- The bits of an element, in some order. -/
def toStr (x : α) : Str (len α) := fun j => bit ((Finite.equivFin (Idx α)).symm j) x

/-- The element with the given bits. -/
def ofStr [Coins α] (z : Str (len α)) : α := surjInv Coins.surjective fun j => z (Finite.equivFin (Idx α) j)

theorem isProj_toStr : IsProj (toStr (α := α)) := .pi fun _ => .bit _ .id

theorem toStr_injective [Faithful α] : Injective (toStr (α := α)) := fun x y h =>
  Faithful.inj (funext fun j => by
    obtain ⟨k, rfl⟩ := (Finite.equivFin (Idx α)).symm.surjective j
    exact congrFun h k)

theorem bit_ofStr [Coins α] (z : Str (len α)) (j : Idx α) : bit j (ofStr z) = z (Finite.equivFin (Idx α) j) :=
  congrFun (surjInv_eq (Coins.surjective (α := α)) _) j

theorem isProj_ofStr [Coins α] : IsProj (ofStr (α := α)) := fun j => by
  simp only [bit_ofStr]
  exact IsProj.apply (δ := fun _ => F2) (Finite.equivFin (Idx α) j) ()

theorem toStr_ofStr [Coins α] (z : Str (len α)) : toStr (ofStr z) = z :=
  funext fun j => (bit_ofStr z _).trans (congrArg z ((Finite.equivFin (Idx α)).apply_symm_apply j))

theorem law_ofStr [Coins α] : law (ofStr (α := α)) = unif α :=
  law_bijective ⟨LeftInverse.injective toStr_ofStr, fun x => ⟨toStr x, toStr_injective (toStr_ofStr _)⟩⟩

end

variable [Regime]

/-- A class of randomized maps that contains the circuits of size `poly(T)` and fair coins, and whose members can be run
one after another or many times. -/
class Attackers where
  Feasible {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] : (∀ i, X i → Law (Y i)) → Prop
  short {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] {A : ∀ i, X i → Law (Y i)} :
    Feasible A → Short ⊤ X ∧ Short ⊤ Y
  circuit {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Data (X i)] [∀ i, Data (Y i)] {m : Index → ℕ}
    {f : ∀ i, X i → Str (m i) → Y i} : Small₂ ⊤ f → Feasible fun i x => law (f i x)
  comp {X Y Z : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Bits (Z i)] [∀ i, Data (X i)] [∀ i, Data (Y i)]
    [∀ i, Data (Z i)] {A : ∀ i, Y i → Law (Z i)} {f : ∀ i, X i → Y i} :
    Feasible A → Small ⊤ f → Feasible fun i x => A i (f i x)
  bind {X Y Z : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Bits (Z i)] [∀ i, Data (X i)] [∀ i, Data (Y i)]
    [∀ i, Data (Z i)] {A : ∀ i, X i → Law (Y i)} {B : ∀ i, X i × Y i → Law (Z i)} :
    Feasible A → Feasible B → Feasible fun i x => (A i x).bind fun y => B i (x, y)
  iid {X Y : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Data (X i)] [∀ i, Data (Y i)]
    {A : ∀ i, X i → Law (Y i)} {m : Index → ℕ} : Feasible A → Poly ⊤ m → Feasible fun i x => (A i x).iid (Fin (m i))

export Attackers (Feasible)

variable [Attackers] {s t : Scale} {X Y Z R : Index → Type} [∀ i, Bits (X i)] [∀ i, Bits (Y i)] [∀ i, Bits (Z i)]
  [∀ i, Bits (R i)] {A : ∀ i, X i → Law (Y i)}

/-- No attacker tells `μ` from `ν`, up to an error that stays small over `2 ^ poly(s)` steps. -/
def Hidden (s : Scale) (μ ν : ∀ i, Law (X i)) : Prop :=
  ∀ A : ∀ i, X i → Law Bool, Feasible A →
    (fun i => ((μ i).bind (A i)).pr (· = true)) ~[s] fun i => ((ν i).bind (A i)).pr (· = true)

variable [∀ i, Data (X i)] [∀ i, Data (Y i)] [∀ i, Data (Z i)] [∀ i, Coins (R i)]

theorem Small.feasible {f : ∀ i, X i → Y i} (h : Small ⊤ f) : Feasible fun i x => Law.pure (f i x) := by
  simpa using Attackers.circuit (m := fun _ => 0) (f := fun i x _ => f i x) (by small)

theorem Small.feasible_law {f : ∀ i, X i → R i → Y i} (h : Small₂ ⊤ f) : Feasible fun i x => law (f i x) := by
  have read : Small ⊤ fun i => ofStr (α := R i) := .of_isProj (fun _ => isProj_ofStr) (by small) (by small)
  have := Attackers.circuit (f := fun i x z => f i x (ofStr z)) (by small)
  simpa only [law_comp law_ofStr (f _ _)] using this

namespace Attackers.Feasible

omit [∀ i, Data (X i)] [∀ i, Data (Y i)] in
theorem dom (h : Feasible A) : Short ⊤ X := (Attackers.short h).1

omit [∀ i, Data (X i)] [∀ i, Data (Y i)] in
theorem cod (h : Feasible A) : Short ⊤ Y := (Attackers.short h).2

theorem comp (h : Feasible A) {f : ∀ i, Z i → X i} (hf : Small ⊤ f) : Feasible fun i z => A i (f i z) :=
  Attackers.comp h hf

theorem bind (h : Feasible A) {B : ∀ i, X i → Y i → Law (Z i)} (hB : Feasible fun i (p : X i × Y i) => B i p.1 p.2) :
    Feasible fun i x => (A i x).bind (B i x) := Attackers.bind h hB

theorem map (h : Feasible A) {f : ∀ i, X i → Y i → Z i} (hf : Small₂ ⊤ f) : Feasible fun i x => (A i x).map (f i x) :=
  Attackers.bind h (Small.feasible hf)

end Attackers.Feasible

end LossyFunctions
