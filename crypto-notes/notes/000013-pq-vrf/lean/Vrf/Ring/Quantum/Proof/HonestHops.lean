import Vrf.Ring.Quantum.Proof.HonestEnds
/-! # The real game, the reductions' games and the simulator's game, on the common host -/
noncomputable section
namespace Vrf.Ring.QHonest
open Common Classical Function Vrf.Qrom Vrf.Ideal Vrf.Nizk Vrf.Ring.Scheme
open Quantum (Tabled)
open scoped ENNReal
variable {W : Ideal.World} {K X M V Y α β τ : Type} {S : Scheme W K X M V} {U : ℕ} (g : (z : S.Z) → S.RZ z)
  (L : S.Listed) (T : S.Told) [Fintype K] [Nonempty K]
section
variable (ω : W.Ω) (H : X × V → Y) (k : Fin U → K)
omit [Fintype K] [Nonempty K] in
theorem tab_up (p : S.Base α) : fixed (tab ω g H) (up p) = fixed (Math.join (W.g ω) g) p := fixed_up ..
omit [Fintype K] [Nonempty K] in
theorem base_up (c : Calc W α) : fixed (Math.join (W.g ω) g) (up c.prog : S.Base α) = .pure (c.val ω) := (fixed_up ..).trans (c.runs ω)
theorem bare_step (c : L.Call' Y U) (s : Mid U X Unit) :
    (plain L (realP g ω k) ω (vals S ω k) H c s).map (fun r => (r.1, fun i => vals S ω k (i, none), k)) =
      fixed (tab ω g H) (((L.vrf Y).system U false).bare.host c (fun i => vals S ω k (i, none), k)) := by
  simp only [Core.System.bare]
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · simp only [plain, model, Math.fixed_map, Math.fixed_seq, tab_up, base_up, PMF.pure_bind, PMF.pure_map, out, Math.fixed_call]; rfl
  · simp only [plain, model]
    split <;> rename_i e
    · rcases e' : L.ring l with _ | g'
      · simp only [Option.elim, Math.fixed_map, Math.fixed_pure, PMF.pure_map]
      · simp only [Option.elim, Math.fixed_map, Math.fixed_seq, tab_up, base_up, PMF.pure_bind, Scheme.prove, fixed_own, realP,
          PMF.map_comp]; rfl
    · simp only [Math.fixed_map, Math.fixed_pure, PMF.pure_map]
  · exact PMF.pure_map ..
theorem start_law : fixed (tab ω g H) ((L.vrf Y).system U false).start =
    (unif (Fin U → K)).map fun k => (fun i => vals S ω k (i, none), k) := by
  have key (u : Unit) : lawWith (steady (tab ω g H)) (L.vrf Y).keygen u = (unif K).map fun k => (((S.F k none).val ω, k), u) := by
    rw [law_steady]; simp only [Math.fixed_seq, Math.fixed_sample, Math.fixed_map, tab_up, base_up, PMF.pure_map]
    exact PMF.map_comp ..
  rw [fixed_still]
  simp only [lawWith_map, lawWith_draws key, PMF.map_comp, ← unif_pi]; rfl
end
/-- The chance of a yes beside the host. -/
def yes {σ : Type} (h : (c : L.Call' Y U) → σ → PMF (L.Reply c × σ)) (p : Prog _ (L.Reply (Y := Y) (U := U)) Prop) (s : σ) : ℝ≥0∞ :=
  mean (lawWith h p s) fun r => ind r.1
variable [Fintype X] [Fintype V] [Fintype Y] [Nonempty Y] (A : L.Player Y U Prop)
theorem real_eq : ((L.vrf Y).system U false).real (S.upon (.fixed g) Y) A = across W fun ω H => mean (unif (Fin U → K)) fun k =>
    yes L (plain L (realP g ω k) ω (vals S ω k) H) (A fun i => vals S ω k (i, none)) ([], [], ()) := by
  rw [Core.System.real, upon_pr]; congr 1; funext ω H
  rw [Quantum.Code.run, Math.fixed_seq, mean_bind]
  erw [Math.fixed_map, start_law, mean_map, mean_map]
  congr 1; funext k
  erw [Math.fixed_seq, mean_bind, fixed_serve]
  exact (congrArg (mean · _) (lawWith_abs (fun _ => (fun i => vals S ω k (i, none), k)) (bare_step g L ω H k) _ ([], [], ())).symm).trans
    ((mean_map ..).trans (congrArg _ (funext fun r => mean_pure ..)))
theorem proving_eq : (S.wide (outerHash X V Y) (.fixed g)).Pr ((L.asker A).via S.proving) = across W fun ω H =>
    mean (unif (Fin U → K)) fun k => yes L (plain L (realP g ω k) ω (vals S ω k) H) (A fun i => vals S ω k (i, none)) ([], [], ()) := by
  rw [wide_pr]; congr 1; funext ω H
  rw [mean_via, Listed.asker, plays_eq]
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun k => ?_))
  exact (asker_real g L ω H k).law A () _
theorem host_eq (hT : T.Lifts) : (S.wide (outerHash X V Y) (.fixed g)).Pr (Prod.fst <$> (L.asker A).serve T.host (T.start, [])) =
    across W fun ω H => mean (unif (Fin U → K)) fun k =>
      yes L (plain L (testP g T ω k) ω (vals S ω k) H) (A fun i => vals S ω k (i, none)) ([], [], T.start, ⟨[], nofun⟩) := by
  rw [wide_pr]; congr 1; funext ω H
  rw [Math.fixed_map, mean_map, fixed_serve, Listed.asker, plays_eq]
  refine (mean_lawWith_sample_seq ..).trans (congrArg _ (funext fun k => ?_))
  exact (asker_test g L T ω H k hT).law A (T.start, ⟨[], nofun⟩) _
variable [Nonempty V]
theorem tellReal_eq (hT : T.Lifts) : tellReal S.F (Core.beside (.fixed g) (outerHash X V Y)) (L.teller T A) =
    across W fun ω H => mean (unif (Fin U → K)) fun k =>
      yes L (plain L (testP g T ω k) ω (vals S ω k) H) (A fun i => vals S ω k (i, none)) ([], [], T.start, ⟨[], nofun⟩) := by
  rw [tellReal, by_pr]; congr 1; funext ω H
  rw [Math.fixed_seq, Math.fixed_sample, mean_bind]; congr 1; funext k
  rw [mean_telling, Listed.teller, plays_eq]
  exact (teller_test g L T ω H k hT).law A (T.start, ⟨[], nofun⟩) _
theorem tellIdeal_eq (hT : T.Lifts) : tellIdeal (Core.beside (.fixed g) (outerHash X V Y)) (L.teller T A) =
    across W fun ω H => mean (unif (Fin U × Option X → V)) fun f =>
      yes L (plain L (idealP g T ω) ω f H) (A fun i => f (i, none)) ([], [], T.start, []) := by
  rw [tellIdeal, by_pr]; congr 1; funext ω H
  rw [Math.fixed_seq, Math.fixed_sample, mean_bind]
  refine congrArg₂ mean (by congr 1; exact Subsingleton.elim ..) (funext fun f => ?_)
  rw [mean_telling, Listed.teller, plays_eq]
  exact (teller_ideal g L T ω H hT f).law A (T.start, []) _
/-- The real game and the ideal world of the teller are within the two errors. -/
theorem two_errors (hT : T.Lifts) {E₀} (hE : Tabled E₀ all) : |((L.vrf Y).system U false).real (S.upon E₀ Y) A -
    tellIdeal (Core.beside E₀ (outerHash X V Y)) (L.teller T A)| ≤ L.hides T E₀ A := by
  have a := (rep_upon _).eq (rep_wide _ _) (fun g => (real_eq g L A).trans (proving_eq g L A).symm) hE
  have b := (rep_wide _ _).eq (rep_by _ _) (fun g => (host_eq g L T A hT).trans (tellReal_eq g L T A hT).symm) hE
  unfold Listed.hides Told.gap tell
  rw [← a, b]
  exact abs_sub_le ..

/-! ## The simulator's game -/
section
omit [Fintype X]
variable (ω : W.Ω) (pk : Fin U → V) (y : Fin U × X → Y) (b : X × V → Y) (t : X × Y → V)
def seen (s : Mid U X (T.τ × List (Fin U × S.St × S.T.Path))) : ((Fin U → V) × (L.told T Y U).τ) × Unit :=
  ((pk, s.2.2.1, s.2.1.map fun e => ((e.2, t (e.2, y e)), y e)), ())
theorem told_model (hT : T.Lifts) (c : L.Call' Y U) (s) :
    (model L (idealP g T ω) ω pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b) c s).map
      (fun r => (r.1, seen L T pk y t r.2)) = under (beside (V := Two (L.told T Y U).V fun _ : Fin U × X => Y) (steady (tab ω g b)) (join t y))
        ((L.told T Y U).game (unif Y)).host c (seen L T pk y t s) := by
  rcases c with ((z | z) | a) | e | ⟨i, l, x, m, a⟩ | i | p
  · refine Eq.trans ?_ (game_oracle (L.told T Y U) (unif Y) (steady (tab ω g b)) t y (.inl (.inl z)) (seen L T pk y t s)).symm
    simp only [model, Listed.told, below, lawWith_map, beside_up, law_steady, tab_up, fixed_up, Math.fixed_call, PMF.pure_map]; rfl
  · refine Eq.trans ?_ (game_oracle (L.told T Y U) (unif Y) (steady (tab ω g b)) t y (.inl (.inr z)) (seen L T pk y t s)).symm
    simp only [model, Listed.told, below, lawWith_map, beside_up, law_steady, tab_up, fixed_own, PMF.pure_map,
      Hop.fixed_eval g (ask_noDraw T hT ..)]; rfl
  · refine Eq.trans ?_ (game_oracle (L.told T Y U) (unif Y) (steady (tab ω g b)) t y (.inr a) (seen L T pk y t s)).symm
    simp only [model, Listed.told, seen, written, List.find?_map, PMF.pure_map]
    show _ = PMF.map _ (lawWith _ (_ <$> Option.elim (Option.map _ (List.find? (fun e => decide ((e.2, t (e.2, y e)) = a)) s.2.1)) _ _) _)
    rcases List.find? (fun e => decide ((e.2, t (e.2, y e)) = a)) s.2.1 with _ | e
    · simp only [Option.map, Option.elim, lawWith_map, beside_up, out, lawWith_call, steady, PMF.pure_map]; rfl
    · simp only [Option.map, Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]
  · exact (PMF.pure_map ..).trans (game_output (L.told T Y U) (unif Y) (steady (tab ω g b)) t y e (seen L T pk y t s)).symm
  · refine Eq.trans ?_ (game_prove (L.told T Y U) (unif Y) (steady (tab ω g b)) t y i l x m a (seen L T pk y t s)).symm
    simp only [model, seen, Listed.told]
    split <;> rename_i h
    · erw [if_pos h]
      rcases L.ring l with _ | g'
      · simp only [Option.elim, lawWith_pure, PMF.pure_map]
      · simp only [Option.elim, lawWith_seq, lawWith_call, beside, PMF.pure_bind, below, beside_up, law_steady, tab_up, base_up,
          PMF.pure_map, fixed_own, idealP, PMF.map_comp, lawWith_pure]
        rw [PMF.bind_map, PMF.map_bind]
        simp only [Function.comp, PMF.pure_map]; rfl
    · erw [if_neg h]; exact PMF.pure_map ..
  · refine (PMF.pure_map ..).trans (Eq.symm ?_)
    show (PMF.pure ((none, (seen L T pk y t s).1), (seen L T pk y t s).2)).map _ = _
    exact PMF.pure_map ..
end
theorem told_eq (hT : T.Lifts) : (S.upon (.fixed g) Y).Pr (((L.told T Y U).game (unif Y)).run A ()) = across W fun ω b =>
    mean (unif (Fin U × X → Y)) fun y => mean (unif (X × Y → V)) fun t => mean (unif (Fin U → V)) fun pk =>
      yes L (model L (idealP g T ω) ω pk (fun e => t (e.2, y e)) y (written (fun e => t (e.2, y e)) y b)) (A pk) ([], [], T.start, []) := by
  rw [upon_pr]; congr 1; funext ω b
  rw [fixed_still, mean_map, ← mean_unif_prod (g := fun a : (Fin U × X → Y) × (X × Y → V) => mean (unif (Fin U → V)) fun pk =>
    yes L (model L (idealP g T ω) ω pk (fun e => a.2 (e.2, a.1 e)) a.1 (written (fun e => a.2 (e.2, a.1 e)) a.1 b)) (A pk) ([], [], T.start, []))]
  refine (aside_whole (V := Two (L.told T Y U).V fun _ : Fin U × X => Y) _ _ (unif ((Fin U × X → Y) × (X × Y → V)))
    (fun a => join a.2 a.1) ?_ _ _ _).trans ?_
  · rintro (z | z) F
    · simp only [mean_unif_prod]
      refine Eq.trans ?_ (mean_comm (unif V) ..).symm; congr 1; funext y
      refine (mean_update (B := V) (ι := X × Y) z _).trans ?_; congr 1; funext v; congr 1; funext t
      exact congrArg F (join_left ..)
    · simp only [mean_unif_prod]
      refine (mean_update (B := Y) z _).trans ?_; congr 1; funext v; congr 1; funext y; congr 1; funext t
      exact congrArg F (join_right ..)
  congr 1; funext a
  erw [mean_lawWith_seq, game_first (L.told T Y U) (unif Y) (steady (tab ω g b)) a.2 a.1, mean_map]
  erw [mean_lawWith_map, mean_lawWith_sample]
  congr 1; funext pk
  erw [mean_lawWith_seq, mean_lawWith_serve,
    ← lawWith_abs (seen L T pk a.1 a.2) (told_model g L T ω pk a.1 b a.2 hT) (A pk) ([], [], T.start, []), mean_map]
  exact congrArg _ (funext fun r => mean_pure ..)
end Vrf.Ring.QHonest
