import ThreeXors.Compression.NoiseSpaces.FewLargeWindows
import ThreeXors.IndependentFactors.Shifts.Reduction.CountingErrorTerms

/-! # The index sets are finite

The reduction has finitely many valid leaves, wires, batches, bins, roots, unknown terms and terminals. This follows
from the bounds on their numbers, because every setting is small for some choice of the parameters. -/

open scoped Classical

noncomputable section

namespace Pke.IndependentFactors.Shift.Ledger

open Pke.Keys Noise

variable (S : Ledger)

instance : Finite (Sel S.toSetting) :=
  .of_surjective (fun x : _ × _ => Sel.mk x.1 x.2) fun s => ⟨(s.S, s.f), rfl⟩

instance (n) : Finite {s // S.IsSel s n} := inferInstance
instance : Finite {i // S.IsItem i} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_items h).finite
instance : Finite {l // S.IsLeaf l} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_leaves h).finite
instance : Finite {g // S.IsWire g} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_wires h).finite

instance : Finite (Edge S.toSetting) := let ⟨_, _, _, _, h⟩ := S.exists_small 0; h.edges.finite

instance (h e i) : Finite {π // S.IsPay h e i π} := by
  obtain ⟨_, _, _, _, hS⟩ := S.exists_small 0
  have := (hS.pairs S.juntaIndex).finite
  refine (Set.finite_range (Sum.elim (fun g : {g // Setting.RoughPair S.juntaIndex g} => Payee.pair g) .sel)).subset ?_
  rintro (g | s) hπ
  exacts [⟨.inl ⟨g, IsPay.rough_pair (i := i) hπ⟩, rfl⟩, ⟨.inr s, rfl⟩]

instance (h i) : Finite {k // S.IsFormat h i k} :=
  let ⟨_, _, _, le, hS⟩ := S.exists_small (i + 2 + S.sN i)
  (hS.formats.of_imp fun _ hk => hk.rough_of_le (by omega) (by omega)).finite

instance : Finite {u // S.IsUse u} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_batches h).finite

instance (u) : Finite {y // S.IsTg u y} :=
  .of_injective (β := {Y // ∃ π, S.A.IsCarrier π Y} × {π // S.IsPay u.chain u.level u.pass π})
    (fun y => (⟨_, y.2.car.rough⟩, ⟨_, y.2.pay⟩)) fun _ _ e =>
      Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))

instance : Finite {d // S.IsHead d} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_heads h).finite

instance : Finite {π // S.IsPlane π} :=
  .of_injective _ (Subtype.map_injective (p := S.IsPlane) (fun _ => And.left) Function.injective_id)

instance (n) : Finite {r // S.Before n r} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_before h n).finite
instance : Finite {r // S.IsBase r} := inferInstanceAs (Finite {r // S.Before 0 r})
instance : Finite {r // S.IsRoot r} := inferInstanceAs (Finite {r // S.Before _ r})
instance : Finite {d // S.IsDebt d} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_allUnknownTerms h).finite
instance : Finite {φ // S.IsFinal φ} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_terminals h).finite
instance : Finite {ν // S.IsNamed ν} := let ⟨_, _, _, _, h⟩ := S.exists_small 0; (cardLe_named h).finite

end Pke.IndependentFactors.Shift.Ledger
