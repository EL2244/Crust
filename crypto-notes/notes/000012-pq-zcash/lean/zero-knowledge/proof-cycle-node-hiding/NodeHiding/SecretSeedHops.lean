import NodeHiding.SecretSeededDraws
import NodeHiding.SeededHops
open Finset Classical
noncomputable section
namespace NodeHiding.Side
open Reproofs Law MaskedHiding Adv
variable {Ω P V Rq Rc Nm X Y Str Wd Dg Seed Sd Os Tb Key D₁ D₂ : Type} {cap : ℕ}
  (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap) {pub : X → Y} (g : Side Ω P V Rq Rc Nm Str Os X cap)
  (att : X → D₁ → D₂ → Rc)
  [Finite Nm] [Finite X] [Finite Y] [Finite Str] [Finite Wd] [Nonempty Wd] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key] [Finite D₁] [Nonempty D₁]
  [Finite D₂] [Nonempty D₂]

theorem col_hop' (hs : R.Secret pub) : adv ((unif _).bind (g.on R att)) (g.fresh' R pub att) ≤ g.col' R pub att := by
  have e1 : (unif _).bind (g.on R att) = g.μ.bind fun ω => (unif (_ → Tab Sd Os Tb D₁ D₂ cap)).map fun Φ =>
      (g.A ω).eval g.h fun q => g.ans R att (Φ (g.name q, g.given R q, R.dg (g.inp q))) q :=
    ext_E fun f => by simp only [on, E_bind, E_map]; exact E_comm _ _ _
  rw [e1]
  refine (adv_bind' _ _ _).trans (E_mono _ fun ω => (adv_tr _ _ _).trans (add_le_add
    (reindex _ (g.alike' R pub) (fun q t => g.ans R att t q) g.h (g.A ω) (fun q q' => g.name q = g.name q' ∧
      g.given R q = g.given R q' ∧ pub (g.inp q) ≠ pub (g.inp q') ∧ R.dg (g.inp q) = R.dg (g.inp q')) fun q' q n => ?_) ?_))
  · simp only [alike', Prod.mk.injEq]
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, by tauto⟩, fun ⟨a, b, c⟩ => ⟨a, b, hs.dg _ _ c⟩⟩
  · let π := fun a : Nm × (Str × Str) × X => (a.1, a.2.1, pub a.2.2)
    let ι := fun (F : Nm × (Str × Str) × Y → Fin cap → Sd × D₁) (j : ((Nm × (Str × Str) × X) × Os) × Fin cap) =>
      if Function.Injective fun i => (F (π j.1.1) i).1
      then Sum.inl (π j.1.1, j.1.2, (F (π j.1.1) j.2).1, R.tb j.1.1.2.2 (F (π j.1.1) j.2).2) else Sum.inr j
    have hι : ∀ F, Function.Injective (ι F) := fun F ⟨⟨a, o⟩, i⟩ ⟨⟨a', o'⟩, i'⟩ e => by
      simp only [ι] at e
      split_ifs at e with c c' c'
      · obtain ⟨p, e⟩ := Prod.mk.inj (Sum.inl.inj e)
        rw [← p] at e
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, e, t⟩ := e
        obtain rfl := c e
        obtain ⟨n, s, x⟩ := a
        obtain ⟨n', s', x'⟩ := a'
        obtain rfl : x = x' := hs.tb _ _ _ (congrArg (·.2.2) p) t
        obtain rfl : n = n' := congrArg (·.1) p
        obtain rfl : s = s' := congrArg (·.2.1) p
        rfl
      · simpa using e
    rw [adv_E]; unfold Pr
    simp only [E_map]
    rw [tab_two, tab_two (I := Nm × (Str × Str) × Y), E_unif_prod, ← tab_snd (A := Sd) (J := Fin cap), ← E_sub]
    refine (abs_E_le _ _).trans (E_mono _ fun F => ?_)
    rw [← E_inj (hι F), ← E_inj (Sum.inl_injective (β := ((Nm × (Str × Str) × X) × Os) × Fin cap))
        (I := (Nm × (Str × Str) × Y) × Os × Sd × Tb),
      ← E_inj (Sum.inl_injective (β := ((Nm × (Str × Str) × X) × Os) × Fin cap))
        (I := (Nm × (Str × Str) × Y) × Os × Sd × Tb), ← E_sub]
    refine (abs_E_le _ _).trans (E_mono _ fun G => ?_)
    have := adv_ret _ _ _ fun n : ¬ ∃ q ∈ (g.A ω).asked g.h fun q =>
        g.ans R att (F (g.alike' R pub q), fun x => G (.inl (g.alike' R pub q, x))) q,
        ¬ Function.Injective fun i => (F (g.alike' R pub q) i).1 => (eval_congr (g.A ω) (fun _ _ => rfl)
      (a' := fun q => att (g.inp q) (F (g.alike' R pub q) (g.idx q)).2 (G (ι F (g.equal R q, g.idx q)))) fun q m => by
        have c : Function.Injective fun i => (F (π (g.alike R q)) i).1 := by_contra fun c => n ⟨q, m, c⟩
        simp only [ι, equal, if_pos c]; rfl).1.symm
    simpa only [adv_E, E_ret] using this

theorem seed_hop' (hs : R.Secret pub) : adv (g.real R att) (g.fresh' R pub att) ≤ g.prfs R att + g.col' R pub att :=
  (adv_tr _ _ _).trans (add_le_add (g.prf_hop R att) (g.col_hop' R att hs))
end NodeHiding.Side
