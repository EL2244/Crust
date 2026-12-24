import PaidTheft.UsePress
/-! For parties that use the device's answer: budgets, the three gaps, what the last game outputs. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog Prover
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash} {X : World is P} {G : Spec S}
  (Y : Raid X G) (lf : ∀ id, S.leaf id) {c0 : S.Cl} (hc : ∀ Ys τ, (X.Pv Ys).cl τ = c0) {p : (X.U → P.Yt) → Wp G.W G.A S.Rec} {e : ∀ Ys, (X.Pv Ys).Req} {nv}
  {q : (X.U → P.Yt) → S.Rec → S.Rec → Wp G.W G.A Unit} {out : (X.U → P.Yt) → S.Rec → S.Rec → Out F P} {idle : (X.U → P.Yt) → Out F P}
  (t : Y.t = fun Ys => .use (p Ys) (e Ys) nv (q Ys) (out Ys) (idle Ys)) {N} (off : ∀ Ys, (p Ys).Within (G.Off c0) N)
include lf t off
theorem Raid.uses (Ys) : Uses c0 (e Ys) (fun x => ∃ tr, x = Y.vet tr (idle Ys))
    (fun r x => ∃ tr o, (∃ g a, (X.Pv Ys).From (e Ys) nv r.1 a ∧ o = out Ys g a) ∧ x = Y.vet tr o) (Y.world.A Ys) := by
  show Uses _ _ _ _ ((Y.t Ys).flat _ _ _)
  rw [t]; exact use_flat _ _ _ _ _ _ lf _ _ (off _) _ _
/-- The device refused, or the run stopped, or the record used is the simulated one, which is not fresh. -/
theorem Raid.use_out (H) : ∃ Ys, let o := Y.world.game.out H; (∃ tr, o = X.fin Ys (some (Y.vet tr (idle Ys))) []) ∨ ∃ κ lv, let hs := [(e Ys, (X.Pv Ys).root (e Ys) κ lv)]
    o = X.fin Ys none hs ∨ ∃ tr g a, o = X.fin Ys (some (Y.vet tr (out Ys g a))) hs ∧ ∀ x : S.Rec, x.q 0 = a.q 0 → ¬ S.Fresh (Y.world.game.M.L H) x := by
  obtain ⟨_, r⟩ := runs Y.world.fl Y.world.last _ H
  refine ⟨_, ((Y.uses lf t off _).runs _ _ _ r).imp (fun ⟨_, ⟨tr, u⟩, v⟩ => ⟨tr, u ▸ v⟩) fun ⟨κ, lv, x⟩ => ⟨κ, lv, x.imp_right ?_⟩⟩
  rintro ⟨_, r, ρ, b, ⟨tr, _, ⟨g, a, f, rfl⟩, rfl⟩, u, v, w⟩
  refine ⟨tr, g, a, u, fun x z ⟨c, y⟩ => ?_⟩
  have k : a.q 0 = (X.Pv _).first (e _) lv κ := by
    rw [Rec.q, f.1.1, f.1.2.1, (Prod.mk.inj f.2.2.1).1, (Prod.mk.inj f.2.2.1).2, v]; rfl
  rw [z, k] at y
  cases List.inj_on_of_nodup_map (Y.world.game.M.fresh H) y w rfl
theorem Raid.use_fix (U : Flat (F.heads is).toBind Y.world.game.M) {n} (l : 2 * Y.Q ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : U.Fix Y.Q n a b :=
  ⟨Y.world.game.run.budget, by omega, fun s => (Y.world.game.run.flds_le (fun _ => (Y.uses lf t off _).late.asks _ (Y.world.asks _)) s).trans l, ha, hb⟩
include hc
theorem Raid.use_gaps (k0 : ∀ Ys tb tr, ¬ Y.world.Stolen tb (X.fin Ys (some (Y.vet tr (idle Ys))) []))
    (k1 : ∀ Ys tb tr g a rt, ¬ Y.world.Stolen tb (X.fin Ys (some (Y.vet tr (out Ys g a))) [(e Ys, rt)])) : Y.world.salts ≤ 0 ∧ Y.world.words ≤ 0 ∧
    ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf, Y.world.Hit (fun Ys => (Y.world.Pv Ys).kl) (fun Ys => (Y.world.Pv Ys).first) ≤ Y.world.Hit (α := α) ν qf := by
  have test : ∀ Ys impl, Calm' c0 Y.world.fl (fun tb o => ind (Y.world.Test tb o)) impl → Y.world.Pr Y.world.Test (Y.world.play Ys impl) ≤ 0 :=
    fun Ys impl c => (Y.uses lf t off Ys).val (by
      rintro tb _ ⟨tr, rfl⟩
      exact (ind_neg (Or.rec (k0 _ _ _) nofun)).le) (by
      rintro tb _ r rt ⟨tr, _, ⟨g, a, -, rfl⟩, rfl⟩
      exact (ind_neg (Or.rec (k1 _ _ _ _ _ _) nofun)).le) c _ fun _ _ _ _ => rfl
  have pos : ∀ p, 0 ≤ Y.world.Pr Y.world.Test p := fun p =>
    (Law.E_nonneg _ fun _ => ind_nonneg _).trans_eq (val_tree _ _ (fun tb o => ind (Y.world.Test tb o)) p _)
  exact ⟨sub_nonpos.2 ((Law.E_le _ fun _ => test _ _ (mid_calm' (hc _) _ _)).trans (Law.E_nonneg _ fun _ => pos _)),
    sub_nonpos.2 ((Law.E_le _ fun _ => test _ _ (sim_calm' (hc _))).trans (Law.E_nonneg _ fun _ => pos _)), fun ν qf => le_trans
      (Law.E_le _ fun _ => (Y.uses lf t off _).late.val (fun _ _ _ _ => (ind_neg not_false).le) (shadow_calm' (hc _)) _ fun _ _ _ _ => rfl)
      (Law.E_nonneg _ fun _ => W0 _ _)⟩
omit lf t off hc in
theorem Flat.plays' {S : Sys} {B : Bind S} {M : Main S} (U : Flat B M)
    (b : S.Hd → S.Body) (h : ∀ H π, U.Out H π → ∀ c ∈ U.gs π.rc.id π.rc.hd, π.bd c = b π.rc.hd) (H tp) : ¬ U.Dev H tp ∧ ¬ U.Col H tp := by
  constructor
  · rintro ⟨s, π, V, a, f, -⟩
    refine LoggedLedger.filt_one (fun H' v m => ?_) _ f
    obtain ⟨π', a', rfl⟩ := Flat.of_val m
    obtain ⟨x, y, -⟩ := a'.cand a
    refine (Flat.vl_eq x y).2 fun c g => ?_
    rw [h _ _ a'.2.1 c g, h _ _ a.2.1 c (x ▸ y ▸ g), y]
  · rintro ⟨π, s, π', c, p, f, t, g, z⟩
    obtain ⟨_, a', -⟩ := Flat.table_src t
    obtain ⟨x, y, -⟩ := f.1.cand a'
    rw [h _ _ a'.2.1 c (x ▸ y ▸ g.1), h _ _ f.1.2.1 c g.1, ← y, LoggedLedger.clash_same] at z
    exact z.1 rfl
end LoggedLedger
