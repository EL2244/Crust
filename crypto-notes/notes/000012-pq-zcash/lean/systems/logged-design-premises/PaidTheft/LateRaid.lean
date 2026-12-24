import PaidTheft.LatePress
import PayingToy.PaidJoin
/-! For parties that file no policy and press last: budgets, the three gaps, what the last game outputs; finders on bodies that follow the coins. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par Prog Prover
theorem Flat.plays {S : Sys} {B : Bind S} {M : Main S} (U : Flat B M) (play : S.Ty → (ℕ → S.Chal) → S.Body)
    (s1 : ∀ id ρ ρ' i, (∀ j < i, ρ j = ρ' j) → (play id ρ).τ i = (play id ρ').τ i)
    (s2 : ∀ id ρ ρ', (play id ρ).col = (play id ρ').col ∧ (play id ρ).salt = (play id ρ').salt ∧ (play id ρ).path = (play id ρ').path)
    (h : ∀ H π, U.Out H π → ∀ c ∈ U.gs π.rc.id π.rc.hd, π.bd c = play π.rc.id fun i => (π.rc.st i).ρ) (H tp) : ¬ U.Dev H tp ∧ ¬ U.Col H tp := by
  constructor
  · rintro ⟨s, π, V, a, f, -⟩
    refine filt_one (fun H' v m => ?_) _ f
    obtain ⟨π', a', rfl⟩ := Flat.of_val m
    obtain ⟨x, y, z, -⟩ := a'.cand a
    refine (Flat.vl_eq x y).2 fun c g => ?_
    rw [h _ _ a'.2.1 c g, h _ _ a.2.1 c (x ▸ y ▸ g), x]
    exact s1 _ _ _ _ fun j l => congrArg (·.ρ) (z j l)
  · rintro ⟨π, s, π', c, p, f, t, g, z⟩
    obtain ⟨_, a', -⟩ := Flat.table_src t
    obtain ⟨x, y, -⟩ := f.1.cand a'
    obtain ⟨u, v, w⟩ := s2 π.rc.id (fun i => (π'.rc.st i).ρ) fun i => (π.rc.st i).ρ
    rw [h _ _ a'.2.1 c (x ▸ y ▸ g.1), h _ _ f.1.2.1 c g.1, ← x, u, v, w, clash_same] at z
    exact z.1 rfl
theorem Flat.calm {S : Sys} {B : Bind S} {M : Main S} (U : Flat B M) (d : ∀ H tp, ¬ U.Dev H tp ∧ ¬ U.Col H tp) (w : ∀ H, ¬ U.Win H) {n a b : ℝ}
    (n0 : 0 ≤ n) (ha : 0 < a) (hb : 0 < b) : U.excess n a b ≤ 0 := by
  have z : ∀ {A : (H : M.Run) → _ → Prop} {x : ℝ}, (∀ H tp, ¬ A H tp) → 0 ≤ x → ((Flat.sp M).MeanU fun H tp => ind (A H tp)).toReal - x ≤ 0 :=
    fun h x => by rw [le_antisymm (never _ h 0) zero_le]; simpa using x
  exact add_nonpos (z (fun H tp => (d H tp).1) (by positivity)) (z (fun H tp ⟨_, h⟩ => h.elim (d H tp).2 fun h => w H h.1.1.2) (by positivity))
theorem Wp.val_nonneg {W A O : Type} [Fintype A] (μ : W → Law A) {k} (h : ∀ tr o, 0 ≤ k tr o) (p : Wp W A O) : ∀ tr, 0 ≤ p.val μ k tr := by
  induction p with
  | done o => exact fun _ => h _ _
  | coin _ ν _ ih => exact fun _ => ν.E_nonneg fun _ => ih _ _
  | ask w nx ih => intro tr; rw [val]; cases tr w; exacts [Law.E_nonneg _ fun _ => ih _ _, ih _ _]
variable {S : Sys} [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {F : Fmt S} {is : F.Is} {P : Par S.Hash} {X : World is P} {G : Spec S}
  (Y : Raid X G) (lf : ∀ id, S.leaf id) {c0 : S.Cl} (hc : ∀ Ys τ, (X.Pv Ys).cl τ = c0) {p : Wp G.W G.A (Out F P)} {e : ∀ Ys, (X.Pv Ys).Req}
  (t : Y.t = fun Ys => .thenPress p (e Ys)) {N} (off : p.Within (G.Off c0) N) {A : Out F P → Prop} (sh : p.Outs A)
include lf t off sh
theorem Raid.late (Ys) : Late c0 (fun x => ∃ tr o, A o ∧ x = Y.vet tr o) (Y.world.A Ys) := by
  show Late _ _ ((Y.t Ys).flat _ _ _)
  rw [t]; exact late_flat lf _ _ _ _ off sh _ _
theorem Raid.late_out (H) : ∃ Ys x hs, Y.world.game.out H = X.fin Ys x hs ∧ (∀ y ∈ x, ∃ tr o, A o ∧ y = Y.vet tr o) ∧
    (hs = [] ∨ ∃ e κ lv, hs = [(e, (X.Pv Ys).root e κ lv)]) := by
  obtain ⟨_, r⟩ := runs Y.world.fl Y.world.last _ H
  exact ⟨_, (Y.late lf t off sh _).runs _ _ _ r⟩
theorem Raid.late_fix (U : Flat (F.heads is).toBind Y.world.game.M) {n} (q : 2 * Y.Q ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : U.Fix Y.Q n a b :=
  ⟨Y.world.game.run.budget, by omega, fun s => (Y.world.game.run.flds_le (fun _ => (Y.late lf t off sh _).asks _ (Y.world.asks _)) s).trans q, ha, hb⟩
include hc
theorem Raid.late_gaps (fl : ∀ o, A o → o.files = []) : Y.world.salts ≤ 0 ∧ Y.world.words ≤ 0 ∧
    ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf, Y.world.Hit (fun Ys => (Y.world.Pv Ys).kl) (fun Ys => (Y.world.Pv Ys).first) ≤ Y.world.Hit (α := α) ν qf := by
  have test : ∀ Ys impl, Calm' c0 Y.world.fl (fun tb o => ind (Y.world.Test tb o)) impl → Y.world.Pr Y.world.Test (Y.world.play Ys impl) ≤ 0 :=
    fun Ys impl c => (Y.late lf t off sh Ys).val (by
      rintro tb _ hs ⟨tr, o, a, rfl⟩
      refine (ind_neg ?_).le
      rintro (⟨-, _, h, -⟩ | h)
      · exact List.ne_nil_of_mem h (fl o a)
      · cases h) c _ fun _ _ _ _ => rfl
  have pos : ∀ p, 0 ≤ Y.world.Pr Y.world.Test p := fun p =>
    (Law.E_nonneg _ fun _ => ind_nonneg _).trans_eq (val_tree _ _ (fun tb o => ind (Y.world.Test tb o)) p _)
  exact ⟨sub_nonpos.2 ((Law.E_le _ fun _ => test _ _ (mid_calm' (hc _) _ _)).trans (Law.E_nonneg _ fun _ => pos _)),
    sub_nonpos.2 ((Law.E_le _ fun _ => test _ _ (sim_calm' (hc _))).trans (Law.E_nonneg _ fun _ => pos _)), fun ν qf => le_trans
      (Law.E_le _ fun _ => (Y.late lf t off sh _).val (fun _ _ _ _ => (ind_neg not_false).le) (shadow_calm' (hc _)) _ fun _ _ _ _ => rfl)
      (Law.E_nonneg _ fun _ => W0 _ _)⟩
omit lf sh in
/-- Against real devices: what p reaches on every larger table is reached. -/
theorem Raid.late_real (ok : ∀ Ys, G.full ((X.Pv Ys).x (e Ys)) ∧ G.need ((X.Pv Ys).x (e Ys)) = []) (E : View P → (P.Yt → Prop) → Job P → Prop) {ε : ℝ}
    (h : ε ≤ p.val (fun _ => G.μ) (fun tb o => ind (∀ Ys tb' rt, Wp.Ext G.Plain tb tb' →
      let o' := X.fin Ys (some o) [(e Ys, rt)]; E (Y.view tb' o') o'.Hon o'.job)) fun _ => none) : ε ≤ Y.Pr E := by
  refine (X.μ0.E_const ε).ge.trans (Law.E_mono _ fun ω => h.trans ?_)
  rw [t]
  refine le_of_le_of_eq ?_ (Pw.lift_real (f := fun o => .press (e _) fun _ => .done o) p _).symm
  refine Wp.val_mono off fun tb o x => ind_le (Wp.val_nonneg _ (fun _ _ => ind_nonneg _) _ _) fun k => ?_
  exact press_real (hc _) _ o (ok _) (E := fun tr o => E (Y.view tr o) o.Hon o.job) (fun _ _ _ _ => x.2 _ fun n => n _ _ _ _ rfl) fun tb' rt => k _ tb' rt
end LoggedLedger
