import NodeHiding.SecretSeedHops
import NodeHiding.NodeBounds
/-! The seeded swap and shared fold draws, with a branch secret outside in, and given strings that differ by side. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding
variable {Ω P V Rq Nm X Y Str Wd Dg Seed Sd Os Tb Key : Type} {cap : ℕ} (pub : X → Y)

/-- alike requests share the fold draws of attempt i, whatever their secrets -/
theorem seeded_share_secret {Rc D₁ D₂ : Type} (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (hs : R.Secret pub)
    (g : Side Ω P V Rq Rc Nm Str Os X cap) (κ : Nm → Wd) (q q' : Rq) (hi : g.idx q = g.idx q')
    (h : g.alike' R pub q = g.alike' R pub q') : let t := fun q => R.tab (R.sd (g.strs R κ q) (g.inp q))
    (R.draws (t q) (g.inp q) (g.os q) (g.idx q)).1 = (R.draws (t q') (g.inp q') (g.os q') (g.idx q')).1 := by
  simp only [Side.alike', Prod.mk.injEq] at h
  simp only [Side.sd_keyed, Rows.draws, h.1, h.2.1, hs.dg _ _ h.2.2, hi]

variable [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed]
  [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]

/-- side b gives the strings raw b and the inputs inp b; the point does not read the secret (hp) -/
theorem seeded_swap_secret {Rc D₁ D₂ St In Pt Ob : Type} [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂]
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (hs : R.Secret pub) (g₀ : Side Ω P V Rq Rc Nm Str Os X cap)
    (T : Two St In D₁ D₂ Pt Rc Ob) {L₁ L₂} {δ₁ δ₂ : ℝ} (ok : T.Ok L₁ L₂ δ₁ δ₂) (h₁ : 0 ≤ δ₁) (h₂ : 0 ≤ δ₂)
    (slot : St → Prop) (h0 : ∀ st i d, T.Valid st i → ¬ slot st → L₁ st = ret (T.pt st i d)) (dec : X → St × In)
    (hp : ∀ x x', pub x = pub x' → T.pt (dec x).1 (dec x).2 = T.pt (dec x').1 (dec x').2)
    (raw : Bool → Rq → Str × Str) (inp : Bool → Rq → X) (st : Rq → St) (Q : ℕ) :
    let att := fun x => T.att (dec x).1 (dec x).2
    let g : Bool → Side Ω P V Rq Rc Nm Str Os X cap := fun b => {g₀ with raw := raw b, inp := inp b}
    (∀ b q, (dec (inp b q)).1 = st q ∧ T.Valid (st q) (dec (inp b q)).2) →
    (∀ ω, (g₀.A ω).Always (fun q' q => ((g false).equal R q' = (g false).equal R q ↔ (g true).equal R q' = (g true).equal R q) ∧
      (slot (st q) → ((g false).alike' R pub q' = (g false).alike' R pub q ↔
        (g true).alike' R pub q' = (g true).alike' R pub q))) []) →
    (∀ ω, (g₀.A ω).Reqs Q) →
    adv ((g false).real R att) ((g true).real R att)
      ≤ √(2 * (Q * (δ₁ + δ₂))) + ∑ b, ((g b).prfs R att + (g b).col' R pub att) := by
  intro att g hv hA hQ
  have v : ∀ b q, T.Valid (dec (inp b q)).1 (dec (inp b q)).2 := fun b q => (hv b q).1 ▸ (hv b q).2
  have s := fun b ω => tab_dv g₀.h (fun q => slot (st q))
    (fun q => ((g b).alike' R pub q, g₀.idx q)) (fun q => ((g b).equal R q, g₀.idx q)) (fun q => att (inp b q))
    (fun q => L₁ (st q)) (fun q => L₂ (st q)) (fun q => T.pt (dec (inp b q)).1 (dec (inp b q)).2) h₁ h₂
    (fun q q' e => hp _ _ (congrArg (·.1.2.2) e))
    (fun q q' e => ⟨congrArg (fun a => ((a.1.1.1, a.1.1.2.1, pub a.1.1.2.2), a.2)) e, congrArg (fun a => att a.1.1.2.2) e⟩)
    (fun q => (hv b q).1 ▸ (ok.point _ _ (v b q)).dv) (fun q d => (hv b q).1 ▸ (ok.proof _ _ d (v b q)).dv)
    (fun q d n => (hv b q).1 ▸ h0 _ _ d (v b q) ((hv b q).1 ▸ n)) _ Q (hQ ω)
  have c : adv ((g false).fresh' R pub att) ((g true).fresh' R pub att) ≤ √(2 * (Q * (δ₁ + δ₂))) := by
    refine (adv_bind' _ _ _).trans (E_le _ fun ω => adv_two (s false ω) ?_)
    rw [lz2_pat _ _ _ _ (fun q => ((g true).alike' R pub q, g₀.idx q)) (fun q => ((g true).equal R q, g₀.idx q)) _ _ _ [] []
      (by simp) (always_mono (fun a b h => ?_) _ _ (hA ω))]
    · exact s true ω
    · simp only [Prod.mk.injEq, h.1]; exact ⟨trivial, fun c => by rw [h.2 c]⟩
  have a := (g false).seed_hop' R att hs
  have b := (g true).seed_hop' R att hs
  have d := adv_three ((g false).real R att) ((g true).real R att) ((g false).fresh' R pub att) ((g true).fresh' R pub att)
  rw [Fintype.sum_bool]
  linarith

end NodeHiding.HidingResults
