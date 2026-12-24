import Vrf.Combiner.Proof.Cut
import Vrf.Core.Proof.Delta
/-! # A guess in time tells the real game from an ideal one -/
noncomputable section
namespace Vrf.Combiner
open Classical Vrf.Core Vrf.Core.Proof Function System
open Common hiding right
open Quantum (Tabled Code)
open scoped ENNReal
variable {Q α : Type} {R : Q → Type}

section
variable {S : System Q R} (μ : S.Entry → PMF S.Out) {M : S.Sim} (E : Env Q R) {ε : ℝ≥0∞} (hμ : ∀ e y, μ e y ≤ ε)
abbrev Cells (M : S.Sim) := Tab (Two M.V fun _ : S.Entry => S.Out)
/-- The chance left to the guesses. -/
def left' (ε : ℝ≥0∞) (w : List (S.Entry × S.Out)) (T : Cells M) : ℝ≥0∞ := (w.map (pot ε fun e => T (.inr e))).sum
theorem cells_up (T : Cells M) (e v) : (fun e' => @update _ _ (dec _) T (.inr e) v (.inr e')) = update (fun e' => T (.inr e')) e v := by
  funext e'; by_cases h : e' = e
  · subst h; simp only [up_self]
  · simp only [up_ne (Sum.inr_injective.ne h), up_ne h]
theorem under_keeps {H : S.Entry → Prop} {l} (h : ∀ e, Opened l e → H e) (p : S.Reads M.V α) {u : E.σ × Cells M} (i : ∀ e, u.2 (.inr e) ≠ none → H e) :
    ∀ r ∈ (lawWith (priv E (nu μ M)) (M.under l p) u).support, ∀ e, r.2.2 (.inr e) ≠ none → H e := by
  rw [Sim.under, lawWith_via]
  refine lawWith_inv (Inv := fun u : E.σ × Cells M => ∀ e, u.2 (.inr e) ≠ none → H e) ?_ p i
  rintro ((x | z) | e) ⟨s, T⟩ i r m
  · simp only [lawWith_call, priv_inl] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact i
  · simp only [lawWith_call, priv_inr] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    simpa only [up_ne Sum.inr_ne_inl] using i
  · by_cases o : Opened l e
    · simp only [if_pos o, lawWith_map, lawWith_call, priv_inr, PMF.map_comp] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      intro e' n; by_cases q : e' = e
      exacts [q ▸ h e o, i e' (by simpa only [comp_def, up_ne (Sum.inr_injective.ne q)] using n)]
    · simp only [if_neg o] at m; rw [mem_lawWith_pure.1 m]; exact i
include hμ
theorem quiet (w) (p : M.Below α) (u : E.σ × Cells M) : mean (lawWith (priv E (nu μ M)) p u) (fun r => left' ε w r.2.2) ≤ left' ε w u.2 := by
  induction p generalizing u with
  | ret a => exact (mean_pure ..).le
  | draw d k ih => exact (mean_bind ..).trans_le (mean_le _ fun b _ => ih b u)
  | ask x k ih =>
    refine (mean_bind ..).trans_le ((mean_mono _ fun r _ => ih r.1 r.2).trans ?_)
    obtain ⟨s, T⟩ := u
    rcases x with x | z | e
    · simp only [priv_inl, mean_map, mean_const, le_refl]
    · simp only [priv_inr, mean_map, left', up_ne Sum.inr_ne_inl, mean_const, le_refl]
    · simp only [priv_inr, mean_map, left', cells_up, mean_list]
      exact List.sum_le_sum fun x _ => cell_pot μ hμ (fun e => T (.inr e)) e x
theorem after (w) (p : M.Below α) (u : E.σ × Cells M) {f : _ → ℝ≥0∞} {c} (h : ∀ r ∈ (lawWith (priv E (nu μ M)) p u).support, f r ≤ left' ε w r.2.2 + c) :
    mean (lawWith (priv E (nu μ M)) p u) f ≤ left' ε w u.2 + c :=
  (mean_mono _ h).trans (by rw [mean_add_const]; exact add_le_add (quiet μ E hμ w p u) le_rfl)
theorem audit_ideal (p : Prog _ (Two R S.guessing.Reply) α) (q : ℕ) (l w t) (u : E.σ × Cells M) (hp : Law.Calls (guessed S) p q)
    (i : ∀ e, u.2 (.inr e) ≠ none → ¬ Fresh l e) :
    mean (lawWith (priv E (nu μ M)) ((audit l w p).serve (mh μ M) (t, acts l)) u) (fun r => ind r.1.1) ≤ left' ε w u.2 + q * ε := by
  have keep {β : Type} (l) (p : S.Reads M.V β) {u} := under_keeps μ E (H := (¬ Fresh l ·)) (fun e o f => f.1 o) p (u := u)
  induction p generalizing q l w t u with
  | ret a =>
    clear i hp; rw [audit]; generalize (t, acts l) = s
    induction w generalizing u with
    | nil => simp [anyOf]
    | cons x w ih =>
      simp only [anyOf_cons, serve_seq, serve_map, serve_call, serve_pure, mh_output, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
      refine after μ E hμ _ _ _ fun ⟨d, u⟩ _ => after μ E hμ _ _ _ fun r m => ?_
      refine (mean_ind_or_le ..).trans ?_
      rw [mean_const, left', List.map_cons, List.sum_cons, add_assoc]
      cases d
      · rw [mem_lawWith_pure.1 m]; exact add_le_add (by simp) (ih _)
      · obtain ⟨a, T⟩ := u
        simp only [if_true, lawWith_map, lawWith_call, priv_inr, PMF.map_comp] at m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
        exact add_le_add (by simp [pot]) (ih _)
  | draw d k ih => rw [audit]; exact (mean_bind ..).trans_le (mean_le _ fun b hb => ih b q l w t u (hp b hb) i)
  | ask x k ih =>
    rcases x with x | e | (a | g) | p <;> rw [audit]
    on_goal 4 =>
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q from hp.1)
      refine (ih () q l _ t u (hp.2 ()) i).trans ?_
      rw [Nat.cast_succ, add_one_mul, add_comm _ ε, ← add_assoc]
      refine add_le_add ?_ le_rfl
      split_ifs with f
      · simp [left', pot, not_not.1 (mt (i _) (not_not.2 f)), add_comm]
      · exact le_self_add
    all_goals simp only [Prog.serve, ← Prog.bind_eq, mh_inl, mh_output, mh_act, mh_peek, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
    · exact after μ E hμ _ _ _ fun r m => ih _ q l w _ _ (hp.2 _) (keep l _ i r m)
    · refine after μ E hμ _ _ _ fun ⟨d, a, T⟩ m => after μ E hμ _ _ _ fun r m' => ?_
      have j := keep l _ i _ m
      cases d
      · rw [mem_lawWith_pure.1 m']; exact ih _ q (_ :: l) w _ _ (hp.2 _) fun e' n f => j e' n (fresh_output.1 f).1
      · simp only [if_true, lawWith_map, lawWith_call, priv_inr, PMF.map_comp] at m'; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
        exact ih _ q (_ :: l) w _ _ (hp.2 _) fun e' n f =>
          j e' (by simpa only [comp_def, up_ne (Sum.inr_injective.ne (fresh_output.1 f).2)] using n) (fresh_output.1 f).1
    · refine after μ E hμ _ _ _ fun b m => after μ E hμ _ _ _ fun r m' => ?_
      have d : S.done a r.1.1 = b.1.1 := lawWith_leaves (leaves_via (lawWith_leaves (leaves_via (M.keeps a t) _) _ b m) _) _ r m'
      rw [← d] at m' ⊢
      exact ih _ q (⟨.act a, r.1.1⟩ :: l) w _ _ (hp.2 _) (keep (⟨.act a, r.1.1⟩ :: l) _ (fun e n f => keep l _ i b m e n (fresh_act.1 f).1) r m')
    · exact after μ E hμ _ _ _ fun r m => ih _ q l w _ _ (hp.2 _) (keep l _ i r m)
end

variable {S : Scheme Q R} {n : ℕ}
theorem audit_real (s : Total S) (g) (pk : Fin n → S.PK) (f : Fin n → S.SK) (p : Prog _ (Two R (G S n).Reply) Unit) (σ l w) (hσ : ∀ i, (σ i).1 = f i)
    (c : Calm l) (hw : Won (fun e => Hop.eval g (S.eval (pk e.1) (f e.1) e.2)) l → ∃ u ∈ w, Hop.eval g (S.eval (pk u.1.1) (f u.1.1) u.1.2) = some u.2) :
    mean (fixed g (p.serve (G S n).host (pk, σ, l))) (fun r => mean (fixed g (foretells _ r.1 r.2)) ind) ≤
      mean (fixed g ((audit (strip l) w p).serve (bh (owners S n)) (pk, σ))) fun r => ind r.1 := by
  induction p generalizing σ l w with
  | ret a =>
    erw [mean_pure, fx_foretells g (pk, σ, l) _ (fun e => by dsimp only; rw [hσ]; exact Hop.fixed_eval _ (s ..).1) c, mean_pure]
    refine (ind_mono hw).trans_eq ?_
    have : fixed g ((audit (strip l) w (.ret a)).serve (bh (owners S n)) (pk, σ)) =
        .pure (∃ u ∈ w, Hop.eval g (S.eval (pk u.1.1) (f u.1.1) u.1.2) = some u.2, pk, σ) := by
      rw [audit]; clear hw
      induction w with
      | nil => simp [anyOf]
      | cons x w ih =>
        simp only [anyOf_cons, serve_seq, serve_map, serve_call, serve_pure, fx_bind, fx_map]
        simp only [bh, bare, fx_map, hσ, Hop.fixed_eval _ (s ..).1, PMF.pure_map, PMF.pure_bind] at ih ⊢
        simp only [ih, PMF.pure_bind, fx_pure, List.exists_mem_cons_iff]
    rw [this, mean_pure]
  | draw d k ih => simp only [audit, Prog.serve, fixed, mean_bind]; exact mean_mono d fun b _ => ih b σ l w hσ c hw
  | ask x k ih =>
    rcases x with x | e | ((⟨i, x, a⟩ | i) | u) | p <;> rw [audit]
    · exact ih _ σ l w hσ c hw
    · simp only [Prog.serve, ← Prog.bind_eq, host, bh, bare, fx_bind, fx_map, mean_bind, mean_map]
      exact mean_mono _ fun y _ => ih y σ (_ :: l) w hσ (c.cons nofun) hw
    · simp only [Prog.serve, ← Prog.bind_eq, host, bh, bare, fx_bind, fx_map, mean_bind, mean_map]
      exact mean_mono _ fun y _ => ih y.1 _ (_ :: l) w (fun j => (first_keeps ..).trans (hσ j)) (c.cons nofun) hw
    · exact ih none σ (_ :: l) w hσ (c.cons fun _ _ e => by cases e; rfl) hw
    · refine ih () σ (⟨.act (.inr u), ()⟩ :: l) _ hσ (c.cons nofun) fun h => h.elim (fun h => ⟨u, ?_, h.2⟩) fun h => (hw h).imp fun v m => ⟨?_, m.2⟩
      · rw [if_pos (fresh_strip ((fresh_iff c _).2 h.1))]; exact .head _
      · split_ifs; exacts [.tail _ m.1, m.1]
    · exact p.elim
theorem foretells_delta (s : Total S) {E} (hE : Tabled E fun _ => true) (B : (G S n).Player Unit) (q : ℕ) (hB : ∀ k, Law.Calls (guessed (owners S n)) (B k) q)
    (η : PMF S.Out) (M : (owners S n).Sim) (ε : ℝ) (h0 : 0 ≤ ε) (hη : Spread η ε) : (G S n).chance E (foretells _) B ≤
      M.delta E (fun _ => η) (fun k => audit [] [] (B k)) + q * ε := by
  have real : (G S n).chance E (foretells _) B ≤ (owners S n).real E fun k => audit [] [] (B k) := pr_le hE fun g => by
    simp only [Code.run, game, bare, fx_bind, fx_map, ← mean_ind_true, mean_bind, mean_map, fx_pure, mean_pure]
    exact mean_mono _ fun k _ => audit_real s g _ (fun i => (k i).2) _ _ [] [] (fun _ => rfl) calm_nil nofun
  have ideal : E.Pr ((M.game fun _ => η).run (fun k => audit [] [] (B k)) ()) ≤ q * ε := by
    have hμ : ∀ (_ : (owners S n).Entry) y, η y ≤ .ofReal ε := fun _ y => (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) h0).2 (hη y)
    rw [show (M.game fun _ => η).run (fun k => audit [] [] (B k)) () = aside (nu (fun _ => η) M) (M.under [] M.start >>= fun y =>
      Prod.fst <$> (audit [] [] (B y.1)).serve (mh (fun _ => η) M) (y.2, [])) from congrArg (aside _) (bind_map_left _ _ _), pr_aside]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun a _ => ?_)
    simp only [mean_lawWith_seq, mean_lawWith_map]
    refine mean_le _ fun y m => (audit_ideal _ E hμ _ q [] [] _ _ (hB _)
      (under_keeps _ E (H := (¬ Fresh [] ·)) (fun e o f => f.1 o) _ (fun _ n => absurd rfl n) y m)).trans_eq ?_
    simp [left', ENNReal.ofReal_mul]
  have := le_abs_self ((owners S n).real E (fun k => audit [] [] (B k)) - E.Pr ((M.game fun _ => η).run (fun k => audit [] [] (B k)) ()))
  rw [Sim.delta]; linarith
end Vrf.Combiner
