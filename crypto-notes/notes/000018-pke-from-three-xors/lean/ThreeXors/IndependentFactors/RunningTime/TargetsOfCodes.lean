import ThreeXors.ThinTables.RunningTime.ComputingSetSystems
import ThreeXors.ThinTables.Windows.NamedDisjointSets
import Foundations.Math.FixedOrder
import Foundations.PolyTime.Search.FewConst

/-! # Computing the target of a code

A code (Definition 21.8) is written down as its partition, its four parts and its four region codes. From these, its
literals and the sets of its target are computable in polynomial time. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors

open Pke.Keys Unif

noncomputable instance {C : Codes} [C.IsCoded] : Coded (Code C) :=
  .comap (fun κ => (κ.part, ⇑κ.cell, ⇑κ.region)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simp_all

namespace Time

variable {α : Type} {e : α → Unif.Tree} {Nd X : α → Type} {C : α → Codes} [∀ a, (C a).IsCoded] [∀ a, Coded (Nd a)]
  {κ : ∀ a, Code (C a)} {o : α → Option (Fin 3)} {s : α → Bool} {z : ∀ a, (C a).Area → (C a).Chunk}

/-- A code is computable if its partition, its four parts and its four region codes are. -/
theorem ptime_code (part : PTime e fun a => (κ a).part) (cell : ∀ o, PTime e fun a => (κ a).cell o)
    (region : ∀ o, PTime e fun a => (κ a).region o) : PTime e κ :=
  part.pair ((PTime.pi_const cell).pair (.pi_const region))

variable (hκ : PTime e κ)
include hκ

@[ptime] theorem ptime_codePart : PTime e fun a => (κ a).part := PTree.fst hκ
@[ptime] theorem ptime_codeCell (ho : PTime e o) : PTime e fun a => (κ a).cell (o a) :=
  .app (fun a => ⇑(κ a).cell) o (PTree.snd hκ).fst ho
@[ptime] theorem ptime_codeRegion (ho : PTime e o) : PTime e fun a => (κ a).region (o a) :=
  .app (fun a => ⇑(κ a).region) o (PTree.snd hκ).snd ho
@[ptime] theorem ptime_cellLit (ho : PTime e o) : PTime e fun a => ((κ a).cellLit (o a) : Lit (Nd a) (C a)) :=
  .litPart (.const _) (ptime_codePart hκ) (ptime_codeCell hκ ho)
@[ptime] theorem ptime_halfLit {j : ∀ a, (C a).Area} {x : ∀ a, (C a).Chunk} (hs : PTime e s) (ho : PTime e o)
    (hj : PTime e j) (hx : PTime e x) : PTime e fun a => ((κ a).halfLit (s a) (o a) (j a) (x a) : Lit (Nd a) (C a)) :=
  .litReg hs (ptime_codeRegion hκ ho) hj hx
variable [∀ a, Finite (Nd a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  {σ : ∀ a, System (Nd a) (C a) (X a)} (hσ : USystem e σ)
include hσ

/-- The set that a code gives to a name, within one of its four parts. -/
@[ptime] theorem ptime_named (hs : PTime e s) (ho : PTime e o) (hz : PTime e z) :
    PTime e fun a => (κ a).named (σ a) (s a) (o a) (z a) :=
  (hσ.real.app _ _ (ptime_cellLit hκ ho)).inter (hσ.coded hs (ptime_codeRegion hκ ho) hz)

/-- The primary set T¹ of a name. -/
@[ptime] theorem ptime_plus (hz : PTime e z) : PTime e fun a => ((κ a).target (σ a)).plus (z a) :=
  ptime_named hκ hσ (.const true) (.const none) hz

/-- The primary set T⁰ of a name. -/
@[ptime] theorem ptime_minus (hz : PTime e z) : PTime e fun a => ((κ a).target (σ a)).minus (z a) :=
  ptime_named hκ hσ (.const false) (.const none) hz
end Time

end Pke.IndependentFactors
