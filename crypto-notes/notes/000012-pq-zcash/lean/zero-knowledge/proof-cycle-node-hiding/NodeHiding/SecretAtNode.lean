import NodeHiding.SecretTables
import NodeHiding.BranchSecret
import NodeHiding.SeededDrawTests
/-! Classes of steps with a branch secret outside in, and a test of Rows.Secret. -/
open Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding Adv NodeHiding

/-- what the class term of col counts: in = mk (id, root, data) (children's bytes), sec is the secret -/
theorem seeded_ops_secret_same {Ω P V Rq Rc Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ I J Tm Sl Ob Dt Sc : Type} {cap : ℕ}
    (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm Str Os X cap) (pub : X → Y)
    (sec : X → Sc) (hx : ∀ x x', pub x = pub x' → sec x = sec x' → x = x') (kids : Tm → Sl → Ob ⊕ Tm) (out)
    (mk : Dt × (Sl → Ob) → Y) (hmk : Function.Injective mk) (q q' : Rq) (c c' : I × J) (t t' : Tm) (d d' : Dt) (bs bs')
    (m : Made kids out t bs) (m' : Made kids out t' bs') (e : pub (g.inp q) = mk (d, bs))
    (e' : pub (g.inp q') = mk (d', bs'))
    (h₁ : c.1 = c'.1 ↔ (g.name q, g.given R q, d, kids t) = (g.name q', g.given R q', d', kids t'))
    (h₂ : c.2 = c'.2 ↔ (g.os q, sec (g.inp q)) = (g.os q', sec (g.inp q'))) :
    ¬ ((g.equal R q = g.equal R q' ↔ c = c') ∧ (g.alike' R pub q = g.alike' R pub q' ↔ c.1 = c'.1)) →
      ∃ l, kids t l ≠ kids t' l ∧ bs l = bs' l := by
  refine fun D => by_contra fun n => D ?_
  have k : bs = bs' ↔ kids t = kids t' :=
    ⟨fun e => funext fun l => by_contra fun c => n ⟨l, c, congrFun e l⟩, fun k => m.unique k m'⟩
  have x : g.inp q = g.inp q' ↔ pub (g.inp q) = pub (g.inp q') ∧ sec (g.inp q) = sec (g.inp q') :=
    ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun e => hx _ _ e.1 e.2⟩
  rw [Prod.ext_iff (x := c), h₁, h₂]
  simp only [Side.equal, Side.alike, Side.alike', Prod.mk.injEq, x, e, e', hmk.eq_iff, k]
  tauto

set_option synthInstance.maxSize 1024 in
/-- Secret.tb is needed: without it, two alike requests share masks.  All other premises of
seeded_swap_secret hold with every term 0, and the advantage is 1. -/
theorem secret_needed :
    let g : Bool → Side Unit Unit Unit Bool _ Unit _ Unit (ZMod 3) 1 := fun b =>
      ⟨ret (), fun _ => .req false fun r => .req true fun r' => .done (decide (r'.2 = r.2 + 1)), id, fun _ => 2,
        fun _ => (), fun _ => (none, none), fun _ => (), fun _ => 0, fun q => if q then (if b then 2 else 1) else 0⟩
    padTwo.Ok (fun _ => unif _) (fun _ p => (unif _).map fun r => (p, r)) 0 0 ∧
    (∀ b q q', ((g b).equal blindRows q = (g b).equal blindRows q' ↔ q = q') ∧
      (g b).alike' blindRows (fun _ => ()) q = (g b).alike' blindRows (fun _ => ()) q') ∧
    (∀ b, (g b).prfs blindRows (padTwo.att ()) = 0 ∧ (g b).col' blindRows (fun _ => ()) (padTwo.att ()) = 0) ∧
    adv ((g false).real blindRows (padTwo.att ())) ((g true).real blindRows (padTwo.att ())) = 1 := by
  intro g
  have z : ∀ p : Law Bool, adv p p = 0 := fun p => by simp [adv]
  refine ⟨⟨fun _ i _ => ?_, fun _ i d _ => ?_⟩, fun b q q' => ⟨?_, rfl⟩, fun b => ⟨?_, ?_⟩, ?_⟩
  · convert (DV.refl _).kl using 1; exact (map_id' _).symm
  · convert (DV.refl _).kl using 1
    exact ext_E fun f => by simp only [padTwo, E_map, E_unif_add _ fun r => f (d, r)]
  · simp only [g, Side.equal, Side.alike, Side.given, Prod.mk.injEq, true_and, and_true]
    revert b q q'; decide
  · unfold Side.prfs prf prfI
    refine (congrArg₂ _ (congrArg₂ _ ((congrArg _ (ext_E fun f => ?_)).trans (z _)) (z _)) (z _)).trans (by norm_num)
    simp only [E_bind]
    rw [← E_unif_equiv (Equiv.curry _ _ _), ← E_inj (I := Unit)
      (ι := fun p => (p, ((none : Option Tab3), (none : Option Tab3)), ())) fun a b e => rfl]
    rfl
  · refine (E_congr _ fun ω => ?_).trans (E_const _ 0)
    exact (congrArg₂ _ (Pr_false _ fun F ⟨_, _, _, _, _, _, a, _⟩ => a rfl)
      (Pr_false _ fun F ⟨_, _, a⟩ => a (Function.injective_of_subsingleton _))).trans (add_zero _)
  · have e : ∀ b, (g b).real blindRows (padTwo.att ()) = ret (!b) := fun b => by
      refine ext_E fun f => ?_
      rw [Side.real, E_bind, E_ret]
      refine (E_congr _ fun κ => ?_).trans (E_const _ _)
      rw [E_map, E_ret]
      congr 1
      show decide ((if b then 2 else 1) + (κ ()).2 ((), (), ()) = 0 + (κ ()).2 ((), (), ()) + 1) = !b
      generalize (κ ()).2 _ = v
      revert b v; decide
    simp [e, adv, w_eq]
end NodeHiding.HidingResults
