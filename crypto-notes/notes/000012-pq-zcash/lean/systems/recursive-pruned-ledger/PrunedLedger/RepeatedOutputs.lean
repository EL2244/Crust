import PrunedLedger.DerivedChainWitness
import Ledger.FinderTransfer
/-! Derivations that may also repeat an earlier output unopened, or output 0, and open an ok at any anchor -/
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat) (r : Row)
def outC : Step ⊕ Nat → Nat | .inl s => s.out H dc | .inr v => v
def DerC : List (Step ⊕ Nat) → Prop
  | [] => True | .inr v :: ds => v ∈ 0 :: ds.map (outC H dc) ∧ DerC ds
  | .inl s :: ds => s.Ok T H S G dc r (ds.map (outC H dc)) ∧ DerC ds
/-- Dropping these steps leaves a derivation with the same outputs but 0; a root is a listed value, so not 0. -/
theorem copy_zero_free (ds : List (Step ⊕ Nat)) : let ps := ds.filterMap (·.getLeft?)
    UpTo H (derCalls T H dc r ps) (DerC (T := T) H S G dc r ds →
      Der T H S G dc r ps ∧ ds.map (outC H dc) ⊆ 0 :: ps.map (·.out H dc)) := upTo_iff.2 <| by
  induction ds with
  | nil => exact fun _ _ => ⟨trivial, nofun⟩
  | cons x ds ih =>
    intro c d
    cases x with
    | inr v => obtain ⟨a, b⟩ := ih c d.2
               exact ⟨a, List.cons_subset.2 ⟨List.cons_subset.2 ⟨.head _, b⟩ d.1, b⟩⟩
    | inl s =>
      obtain ⟨a, b⟩ := ih (c.mono (List.subset_append_right ..)) d.2
      refine ⟨⟨?_, a⟩, List.cons_subset.2 ⟨.tail _ (.head _), fun _ m => List.cons_subset_cons _ (List.subset_cons_self ..) (b m)⟩⟩
      have g : ∀ u ∈ s.calls T H dc r, u.val H ∈ ds.map (outC H dc) → _ := fun u m q =>
        (List.mem_cons.1 (b q)).resolve_left (c.2 u (List.mem_append_left _ m))
      have k := d.1
      match s, g, k with
      | .pay _ _ _ none, _, k | .cache (.read ..), _, k => exact k
      | .pay _ _ _ (some _), g, k => exact ⟨k.1, ⟨g (.cr, _) (by simp [Step.calls, Child.calls]) k.2.1.1, k.2.1.2⟩, k.2.2⟩
      | .node .., g, k => exact ⟨fun z m => ⟨g (.it, _) (.tail _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨z, m, .head _⟩)))
          (k.1 z m).1, (k.1 z m).2⟩, k.2⟩
      | .cache (.bind ..), g, k => exact ⟨⟨g (.cr, _) (by simp [Step.calls, CStep.calls, Child.calls]) k.1.1, k.1.2⟩, k.2⟩
      | .cache (.update ..), g, k => exact ⟨⟨g (.cr, _) (by simp [Step.calls, CStep.calls, Child.calls]) k.1.1, k.1.2⟩,
          ⟨g (.cr, _) (by simp [Step.calls, CStep.calls, Child.calls]) k.2.1.1, k.2.1.2⟩, k.2.2⟩
end PrunedLedger.LedgerResults
namespace PrunedLedger.LedgerResults
open M
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (dc : Nat)
theorem roots_free (r ds) (D : List Call) (s : derCalls T H dc r ds ⊆ D) (a) : UpTo H D (Der T H S G dc r ds →
    (∀ W, (.it, [W, a]) ∈ D → H .it [W, a] ∈ ds.map (·.out H dc) → Tru T H S G r D ds a W) ∧
    ∀ c ∈ D, Tru T H S G r D ds a (c.val H) → Clause T H S G r D ds a (Tru T H S G r D ds a) c) :=
  upTo_iff.2 fun C d => ⟨fun _ => root_true C d s, fun _ => Tru.inv C⟩
include hT
theorem supply_stamp_free (ch : Chain) (s : Stamp) : let D := anCalls T H ch ++ s.calls T H dc ch
    UpTo H D (s.Ok T H S G dc ch → ∀ Y ∈ s.forms, (∀ j < Y.eff.c, s.Pays T H ch Y j) ∧
      Backed T H S G (T.row s.h) D s.ds Y.eff (s.ot Y)) :=
  upTo_iff.2 fun C k _ m => ⟨fun _ => s.pays (env hT C (List.subset_append_left ..)) k (List.subset_append_right ..) m,
    s.backed C k (List.subset_append_right ..) m⟩
theorem supply_derived_free (d : DChain) : UpTo H (d.calls T H dc) (d.Ok T H S G dc →
    (d.wit T H).pub = d.ch ∧ M.Wd T H (d.wit T H) ∧ ∀ x ∈ forms d.ch, (∃ κ ∈ d.κs, IsMint H x.2 κ) ∨
      ∃ s ∈ d.st, s.h = x.1 ∧ Backed T H S G (T.row x.1) (d.calls T H dc) s.ds x.2.eff (s.ot x.2)) :=
  upTo_iff.2 fun C k => ⟨d.wit_pub, d.wd hT C k fun _ a => a, fun x m => (k.2.2.2 x m).imp_right
    fun ⟨_, s, ms, e, q⟩ => ⟨s, ms, e, e ▸ s.backed C (k.2.2.1 s ms) (d.sc (fun _ a => a) ms) q⟩⟩
end PrunedLedger.LedgerResults
