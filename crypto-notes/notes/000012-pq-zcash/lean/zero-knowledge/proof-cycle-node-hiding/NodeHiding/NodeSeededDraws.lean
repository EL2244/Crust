import NodeHiding.SeededDrawBounds
import NodeHiding.AllAttemptsBound
import NodeHiding.StepRequests
import NodeHiding.NodeBounds
/-! Seeded operations at the node, under its premises; that att is a function of input and draws is the form of Rows and Side.real. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {K F Id Rt Pf Dt Z As : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] [Finite K] [Finite F] [Finite Z]
  (S : Setup K F) (hZ : Nat.card Z = 2 ^ 256) {N : NodeFormat K F Id Rt Pf Dt Z As 8} (h : N.ZSC S)
  {Ω P V Rq Rq' Nm X Str Wd Dg Seed Sd Os Tb Key I J : Type}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key (Pads K F 8) (Dr (Mask K F) (Fin n0) K 55 8) 8)
  [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite I] [Finite J]
  (dec : X → (Id × Rt) × Inp Id Rt F Pf Dt)
include hZ h

theorem seeded_ops_node (g : Bool → Side Ω P V Rq _ Nm Str Os X 8) (hμ : (g true).μ = (g false).μ)
    (hh : (g true).h = (g false).h) (σ : I → Id × Rt) (A : Ω → Adv P V Rq' _ Bool) (s' : Bool → Rq' → I × J)
    (o : ∀ b, Ops (g b) (fun x => N.R.Valid (dec x).1 (dec x).2) (fun x => (dec x).1) σ A (s' b)) (Q : ℕ) :
    let att := fun x => (N.node S).two.att (dec x).1 (dec x).2
    (∀ q, σ (s' true q).1 = σ (s' false q).1) →
    (∀ ω, (A ω).Always (fun q' q => (s' false q' = s' false q ↔ s' true q' = s' true q) ∧
      (N.R.slots (σ (s' false q).1).1 ≠ [] →
        ((s' false q').1 = (s' false q).1 ↔ (s' true q').1 = (s' true q).1))) []) →
    (∀ b ω, ((o b).H ω).Reqs Q) → (∀ ω, ∃ n, (A ω).Reqs n) →
    adv ((g false).real R att) ((g true).real R att)
      ≤ ε Q + ∑ b, ((o b).fail R att + (g b).prfs R att + ((g b).col R att + (o b).col R att)) := by
  intro att hσ hp hQ hA
  obtain ⟨L₂, ok⟩ := wi_two_levels (words_card S) hZ (Nat.card_fin _) _ (node_premises S h)
  exact (seeded_ops R _ ok (by unfold δ; positivity) (by unfold δ; positivity) (fun s => N.R.slots s.1 ≠ [])
    (fun s i d _ c => (if_pos (not_not.mp c)).trans (congrArg _ (if_pos (not_not.mp c)).symm))
    (fun s c => ⟨_, if_pos (not_not.mp c)⟩) dec g hμ hh σ A s' o Q hσ hp hQ hA).trans
    (add_le_add (le_of_eq (by unfold ε; ring_nf)) le_rfl)
end NodeHiding.HidingResults
