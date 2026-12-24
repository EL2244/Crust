import NodeHiding.SeededDraws
import MaskedHiding.SeedHops
/-! the hops from seeded to true draws -/
open Finset Classical
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding Adv

section
variable {I J A B D : Type} [Finite I] [Finite J] [Finite A] [Nonempty A] [Finite B] [Finite D] [Nonempty D]
theorem tab_two (φ : (I → A × (B → D)) → ℝ) : (unif _).E φ
    = (unif (I → A)).E fun F => (unif (I × B → D)).E fun G => φ fun a => (F a, fun x => G (a, x)) := by
  let e : (I → A) × (I × B → D) ≃ (I → A × (B → D)) :=
    { toFun := fun p a => (p.1 a, fun x => p.2 (a, x))
      invFun := fun F => (fun a => (F a).1, fun x => (F x.1).2 x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← E_unif_equiv e, E_unif_prod]; rfl
theorem tab_snd (φ : (I × J → D) → ℝ) :
    ((unif (I → J → A × D)).E fun F => φ fun p => (F p.1 p.2).2) = (unif _).E φ := by
  let e : (I × J → D) × (I × J → A) ≃ (I → J → A × D) :=
    { toFun := fun p a i => (p.2 (a, i), p.1 (a, i))
      invFun := fun F => (fun x => (F x.1 x.2).2, fun x => (F x.1 x.2).1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← E_unif_equiv e, E_unif_prod]
  exact E_congr _ fun a => E_const _ (φ a)
end

namespace Side
variable {Ω P V Rq Rc Nm X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) (g : Side Ω P V Rq Rc Nm Str Os X cap)
  (att : X → D₁ → D₂ → Rc)

theorem sd_keyed (κ q) : R.sd (g.strs R κ q) (g.inp q)
    = R.keyed (g.ty (g.name q)) (κ (g.name q)) (g.given R q, R.dg (g.inp q)) := by
  unfold Rows.sd strs Rows.keyed given
  generalize g.ty (g.name q) = t
  fin_cases t <;> simp

variable [Finite Nm] [Finite X] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite D₁] [Nonempty D₁]
  [Finite D₂] [Nonempty D₂]

theorem prf_hop : adv (g.real R att) ((unif _).bind (g.on R att)) ≤ g.prfs R att := by
  unfold prfs prfI prf real
  simp only [sd_keyed]
  refine (adv_tr _ ((unif (_ → _ × (_ → Key))).bind fun Ψ =>
      g.on R att fun i => ((Ψ i).1, fun a => R.r5 ((Ψ i).2 a))) _).trans
    (add_le_add ((adv_tr _ _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))
  · congr 1
    refine ext_E fun f => ?_
    simp only [E_bind]
    exact (E_unif_equiv (Equiv.curry _ _ _) _).symm
  · congr 1 <;> refine ext_E fun f => ?_ <;> simp only [E_bind] <;> rw [tab_two, E_comm]

theorem col_hop : adv ((unif _).bind (g.on R att)) (g.fresh R att) ≤ g.col R att := by
  have e1 : (unif _).bind (g.on R att) = g.μ.bind fun ω => (unif (_ → Tab Sd Os Tb D₁ D₂ cap)).map fun Φ =>
      (g.A ω).eval g.h fun q => g.ans R att (Φ (g.name q, g.given R q, R.dg (g.inp q))) q :=
    ext_E fun f => by simp only [on, E_bind, E_map]; exact E_comm _ _ _
  rw [e1]
  refine (adv_bind' _ _ _).trans (E_mono _ fun ω => (adv_tr _ _ _).trans (add_le_add
    (reindex _ (g.alike R) (fun q t => g.ans R att t q) g.h (g.A ω) (fun q q' => g.name q = g.name q' ∧
      g.given R q = g.given R q' ∧ g.inp q ≠ g.inp q' ∧ R.dg (g.inp q) = R.dg (g.inp q')) fun q' q n => ?_) ?_))
  · simp only [alike, Prod.mk.injEq]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by tauto⟩, fun ⟨a, b, c⟩ => ⟨a, b, by rw [c]⟩⟩
  · let ι := fun (F : Nm × (Str × Str) × X → Fin cap → Sd × D₁) (j : ((Nm × (Str × Str) × X) × Os) × Fin cap) =>
      if Function.Injective fun i => (F j.1.1 i).1
      then Sum.inl (j.1.1, j.1.2, (F j.1.1 j.2).1, R.tb j.1.1.2.2 (F j.1.1 j.2).2) else Sum.inr j
    have hι : ∀ F, Function.Injective (ι F) := fun F ⟨⟨a, o⟩, i⟩ ⟨⟨a', o'⟩, i'⟩ e => by
      simp only [ι] at e
      split_ifs at e with c c' c'
      · simp only [Sum.inl.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl, e, -⟩ := e
        rw [c e]
      · simpa using e
    rw [adv_E]; unfold Pr
    simp only [E_map]
    rw [tab_two, tab_two (I := Nm × (Str × Str) × X), E_unif_prod, ← tab_snd (A := Sd) (J := Fin cap), ← E_sub]
    refine (abs_E_le _ _).trans (E_mono _ fun F => ?_)
    rw [← E_inj (hι F), ← E_inj (Sum.inl_injective (β := ((Nm × (Str × Str) × X) × Os) × Fin cap))
        (I := (Nm × (Str × Str) × X) × Os × Sd × Tb),
      ← E_inj (Sum.inl_injective (β := ((Nm × (Str × Str) × X) × Os) × Fin cap))
        (I := (Nm × (Str × Str) × X) × Os × Sd × Tb), ← E_sub]
    refine (abs_E_le _ _).trans (E_mono _ fun G => ?_)
    have := adv_ret _ _ _ fun n : ¬ ∃ q ∈ (g.A ω).asked g.h fun q =>
        g.ans R att (F (g.alike R q), fun x => G (.inl (g.alike R q, x))) q,
        ¬ Function.Injective fun i => (F (g.alike R q) i).1 => (eval_congr (g.A ω) (fun _ _ => rfl)
      (a' := fun q => att (g.inp q) (F (g.alike R q) (g.idx q)).2 (G (ι F (g.equal R q, g.idx q)))) fun q m => by
        have c : Function.Injective fun i => (F (g.alike R q) i).1 := by_contra fun c => n ⟨q, m, c⟩
        simp only [ι, equal, if_pos c]; rfl).1.symm
    simpa only [adv_E, E_ret] using this

theorem seed_hop : adv (g.real R att) (g.fresh R att) ≤ g.prfs R att + g.col R att :=
  (adv_tr _ _ _).trans (add_le_add (g.prf_hop R att) (g.col_hop R att))
end Side
end NodeHiding
