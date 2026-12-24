import NodeHiding.OperationSide
import NodeHiding.SeededHops
/-! seeded_ops.  Q counts all hiding attempts. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {Ω P V Rq Rq' Rc Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ St In Pt Ob I J : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite D₁] [Nonempty D₁]
  [Finite D₂] [Nonempty D₂] [Finite I] [Finite J]

theorem seeded_ops (T : Two St In D₁ D₂ Pt Rc Ob) {L₁ L₂} {δ₁ δ₂ : ℝ} (ok : T.Ok L₁ L₂ δ₁ δ₂) (h₁ : 0 ≤ δ₁)
    (h₂ : 0 ≤ δ₂) (slot : St → Prop) (hs : ∀ st i d, T.Valid st i → ¬ slot st → L₁ st = ret (T.pt st i d))
    (hs' : ∀ st, ¬ slot st → ∃ p, L₁ st = ret p) (dec : X → St × In)
    (g : Bool → Side Ω P V Rq Rc Nm Str Os X cap) (hμ : (g true).μ = (g false).μ) (hh : (g true).h = (g false).h)
    (σ : I → St) (A : Ω → Adv P V Rq' Rc Bool) (s' : Bool → Rq' → I × J)
    (o : ∀ b, Ops (g b) (fun x => T.Valid (dec x).1 (dec x).2) (fun x => (dec x).1) σ A (s' b)) (Q : ℕ) :
    let att := fun x => T.att (dec x).1 (dec x).2
    (∀ q, σ (s' true q).1 = σ (s' false q).1) →
    (∀ ω, (A ω).Always (fun q' q => (s' false q' = s' false q ↔ s' true q' = s' true q) ∧
      (slot (σ (s' false q).1) → ((s' false q').1 = (s' false q).1 ↔ (s' true q').1 = (s' true q).1))) []) →
    (∀ b ω, ((o b).H ω).Reqs Q) → (∀ ω, ∃ n, (A ω).Reqs n) →
    adv ((g false).real R att) ((g true).real R att) ≤ √(2 * (Q * (δ₁ + δ₂)))
      + ∑ b, ((o b).fail R att + (g b).prfs R att + ((g b).col R att + (o b).col R att)) := by
  intro att hσ hp hQ hA
  have a := ops_side R T ok h₁ h₂ slot hs dec hs' (o false) (hQ false) hA
  have b := ops_side R T ok h₁ h₂ slot hs dec hs' (o true) (hQ true) hA
  simp only [hσ, hμ, hh] at a b
  simp only [fun ω => lz2_pat (g false).h _ _ _ _ _ (fun q => L₁ (σ (s' false q).1)) (fun q => L₂ (σ (s' false q).1))
    (A ω) [] [] (by simp) (hp ω)] at a
  have c := (adv_tr _ _ _).trans (add_le_add a ((adv_comm _ _).trans_le b))
  have d := (g false).seed_hop R att
  have e := (g true).seed_hop R att
  have f := adv_tr ((g false).real R att) ((g false).fresh R att) ((g true).real R att)
  have i := adv_tri ((g false).fresh R att) ((g true).fresh R att) ((g true).real R att)
  rw [Fintype.sum_bool, ← two_sqrt]
  linarith
end NodeHiding.HidingResults
