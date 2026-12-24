import StatelessSigner.DeviceGame
import StatelessSigner.PreimageCounting
/-! The bound on forgeries against devices with derived seeds. -/
set_option linter.unusedSectionVars false
open Finset BigOperators Classical
namespace HashSigs.Seed
open RandomFunctionGame (Ty)
open _root_.HashSigs.MarkingChances Setup
namespace Dv
variable {t : Ty} {s : DT} {Tw Γ Sig C : Type} (D : Dv t s Tw Γ Sig C) [Inhabited t.U] (d : s.Dev) (j : ℕ)
abbrev Evt (t : Ty) (s : DT) (C : Type) := Co t (Ic s C) → t.K × t.K × t.P → Prop
/-- The event reads the coins only through the run on the key and the output. -/
def Resp (E : Evt t s C) : Prop := ∀ c c', (∀ κ, (D.inner d j).hU default c' κ = (D.inner d j).hU default c κ ∧
  (D.inner d j).out c'.1 ((D.inner d j).hU default c' κ) = (D.inner d j).out c.1 ((D.inner d j).hU default c κ)) →
  E c' = E c
def co (c : Dc s C) (F : Tab s) (y : t.Seed × s.X4) : Co t (Ic s C) := (((c, F), y.2), fun _ => y.1)
/-- The two further distinguishers, for h3 and for h4. -/
def D3 (E : Evt t s C) (c : Dc s C) (F : Tab s) : Prop :=
  ∃ l, D.lab d j c F = some l ∧ E (co c F (D.h4 (F.1 l))) (D.Z.B11 (D.h4 (F.1 l)).1)
def D4 (E : Evt t s C) (c : Dc s C × Tab s) (y : t.Seed × s.X4) : Prop :=
  (D.lab d j c.1 c.2).isSome ∧ E (co c.1 c.2 y) (D.Z.B11 y.1)
variable {d j} {E : Evt t s C}
theorem resp_rr (hE : D.Resp d j E) {c c' sd} (e : c'.1.1.1 = c.1.1.1)
    (h : ∀ f, ∀ i ≤ D.n, D.rr d j c' f i = D.rr d j c f i) : E (c', sd) = E (c, sd) := hE _ _ fun κ => by
  refine ⟨D.inner_congr d j e _ fun i hi => h _ i hi.le, ?_⟩
  have a := D.replay_run d j c ((D.inner d j).ansU default sd κ) D.n
  have b := D.replay_run d j c' ((D.inner d j).ansU default sd κ) D.n
  rw [h _ _ le_rfl, ← a] at b
  show (ite (D.onAcct d j _ (D.replay d j c' _)) _ _, (D.out _ (D.replay d j c' _)).2) = _
  erw [b, e]; rfl
theorem resp_sd (hE : D.Resp d j E) (c sd sd') : E (c, sd') = E (c, sd) := hE _ _ fun κ => by
  have : (D.inner d j).hU default (c, sd') κ = (D.inner d j).hU default (c, sd) κ := by
    apply MarkingChances.run_congr
    intro q hq
    rcases D.asked_inner d j hq with rfl | ⟨_, _, rfl, _⟩ <;> simp only [ansU, if_true]
  exact ⟨this, by rw [this]⟩
theorem resp_of (hE : ∀ c c', (∀ κ, (D.inner d j).hU default c' κ = (D.inner d j).hU default c κ) →
    (∀ κ, (D.inner d j).fm default c' κ = (D.inner d j).fm default c κ) →
    (∀ κ, (D.inner d j).fs default c' κ = (D.inner d j).fs default c κ) → E c' = E c) : D.Resp d j E :=
  fun c c' h => hE c c' (fun κ => (h κ).1) (fun κ => by unfold fm; rw [(h κ).2])
    (fun κ => by unfold fs; rw [(h κ).2])
/-- Coins of the one-key forger that match the real run. -/
noncomputable def cI (c : Dc s C) : Co t (Ic s C) :=
  let a := (D.out c.1 (D.hist c)).1
  co c (D.h3 (c.2 a.1)) (D.h4 ((D.h3 (c.2 a.1)).1 a.2))
theorem lab_on {c : Dc s C} (h : D.onAcct d j c.1 (D.hist c)) :
    D.lab d j c (D.h3 (c.2 d)) = some (D.out c.1 (D.hist c)).1.2 := by
  rw [lab, D.loc_real h.2.2]; exact h.2.1
theorem inner_win {c : Dc s C} (h : D.WinAt j c) : let d := (D.out c.1 (D.hist c)).1.1
    (D.inner d j).Win (D.cI c) ∧ ((D.inner d j).out (D.cI c).1 ((D.inner d j).hist (D.cI c))).1 = default ∧
      (D.inner d j).redCr (D.cI c) = D.redCr c := by
  intro d
  have on : D.onAcct d j c.1 (D.hist c) := ⟨rfl, h.2.2.2, h.2.1⟩
  have r := (D.rr_real (D.lab_on on)).trans (D.loc_real h.2.1)
  have e : D.replay d j (D.cI c).1 ((D.inner d j).hist (D.cI c)) = D.hist c := (D.replay_run d j _ _ _).trans r
  have o : (D.inner d j).out (D.cI c).1 ((D.inner d j).hist (D.cI c)) = (default, (D.out c.1 (D.hist c)).2) := by
    show (ite (D.onAcct d j _ (D.replay d j _ _)) _ _, (D.out _ (D.replay d j _ _)).2) = _
    rw [e]; exact congrArg (·, _) (if_pos on)
  refine ⟨?_, by rw [o], by unfold Setup.redCr; rw [o]; rfl⟩
  unfold Setup.Win; rw [o]
  refine ⟨h.1, fun g => ?_, fun x g => ?_⟩
  · rcases D.asked_inner d j g with g | ⟨_, _, g, _⟩ <;> cases g
  · rcases D.asked_inner d j g with g | ⟨l, ⟨_, _⟩, g, a, b⟩ <;> cases g
    erw [r] at a b
    cases a.symm.trans h.2.2.2; exact h.2.2.1 _ b
theorem d3_on {c : Dc s C} (h : D.WinAt j c) (g : E (D.cI c) (D.Z.B11 ((D.cI c).2 default))) :
    D.D3 (D.out c.1 (D.hist c)).1.1 j E c (D.h3 (c.2 (D.out c.1 (D.hist c)).1.1)) :=
  ⟨_, D.lab_on ⟨rfl, h.2.2.2, h.2.1⟩, g⟩

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O] [Fintype t.M]
  [Fintype t.R] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val] [Fintype Tw] [Fintype C] [Inhabited t.Val]
  [Inhabited t.R] [Nonempty t.Seed] [Nonempty t.K] [Fintype s.Dev] [Fintype s.Lab] [Fintype s.Ms] [Fintype s.Sk]
  [Fintype s.X3] [Fintype s.X4] [Nonempty s.Ms] [Nonempty s.Sk]
theorem inner_budget {Q} (h : D.Budget Q) : (D.inner d j).Budget Q := by
  intro c f u
  cases g : (lst d (D.rr d j c f D.n))[j]? with
  | none =>
    rw [Set.eq_empty_of_forall_notMem (s := {x | _}) fun x hx => ?_]; · simp
    rcases D.asked_inner d j hx with a | ⟨_, _, _, a, _⟩
    · cases a
    · cases g.symm.trans a
  | some l =>
    refine le_trans (Set.ncard_le_ncard (fun x hx => ?_) (Set.toFinite _))
      (h c.1.1.1 (fun η q => D.ansR d j c η q (f (fw d j η q))) d l)
    rcases D.asked_inner d j hx with a | ⟨_, ⟨_, _⟩, e, a, b⟩
    · cases a
    · cases g.symm.trans a; cases e; exact b
variable (d j E) in
noncomputable def hop34 : ℝ := prf D.h3 (D.D3 d j E) + prf D.h4 (D.D4 d j E)
/-- Two hops from the real run to a uniform seed for the account of rank j on device d. -/
theorem hops34 (hE : D.Resp d j E) :
    |pr (fun c : Dc s C => D.D3 d j E c (D.h3 (c.2 d))) - pr fun c : Co t (Ic s C) =>
      (D.lab d j c.1.1.1 c.1.1.2).isSome ∧ E c (D.Z.B11 (c.2 default))| ≤ D.hop34 d j E := by
  have a : pr (fun c : Dc s C => D.D3 d j E c (D.h3 (c.2 d))) =
      pr fun ω : Dc s C × s.Ms => D.D3 d j E ω.1 (D.h3 ω.2) := by
    rw [pr_upd d, pr_prod]
    refine expect_congr rfl fun c _ => pr_congr fun m => ?_
    have : ∀ F y, E (co (c.1, Function.update c.2 d m) F y) = E (co c F y) := fun F y =>
      D.resp_rr hE rfl fun f i _ => by unfold rr ansR; simp only [loc_ms]
    simp only [D3, lab, loc_ms, this, Function.update_self]
  have b : pr (fun ω : Dc s C × Tab s => D.D3 d j E ω.1 ω.2) =
      pr fun ω : (Dc s C × Tab s) × s.Sk => D.D4 d j E ω.1 (D.h4 ω.2) := by
    let Φ : (Dc s C × Tab s) × s.Sk → (Dc s C × Tab s) × s.Sk := fun ω => match D.lab d j ω.1.1 ω.1.2 with
      | some l => ((ω.1.1, Function.update ω.1.2.1 l ω.2, ω.1.2.2), ω.1.2.1 l)
      | none => ω
    rw [← pr_fst (Ω' := s.Sk), ← pr_inj Φ (Function.Involutive.injective fun ω => ?_)]
    · refine pr_congr fun ω => ?_
      cases g : D.lab d j ω.1.1 ω.1.2 with
      | none => simp [Φ, g, D3, D4]
      | some l =>
        have : ∀ y, E (co ω.1.1 (Function.update ω.1.2.1 l ω.2, ω.1.2.2) y) = E (co ω.1.1 ω.1.2 y) :=
          fun y => D.resp_rr hE rfl fun f i hi => D.rr_update g _ _ _ hi
        simp [Φ, g, D3, D4, D.lab_update g, this]
    · cases g : D.lab d j ω.1.1 ω.1.2 with
      | none => simp [Φ, g]
      | some l => simp [Φ, g, D.lab_update g]
  have c : pr (fun c : Co t (Ic s C) => (D.lab d j c.1.1.1 c.1.1.2).isSome ∧ E c (D.Z.B11 (c.2 default))) =
      pr fun ω : (Dc s C × Tab s) × (t.Seed × s.X4) => D.D4 d j E ω.1 ω.2 := by
    rw [pr_upd default, ← pr_fst (Ω' := t.U → t.Seed), ← pr_equiv (⟨fun ω => ((ω.1.1.1, ω.2, ω.1.1.2), ω.1.2),
      fun ω => (((ω.1.1, ω.1.2.2), ω.2), ω.1.2.1), fun _ => rfl, fun _ => rfl⟩ : Co t (Ic s C) × t.Seed ≃ _), pr_prod]
    refine expect_congr rfl fun c _ => pr_congr fun x => ?_
    simp only [Function.update_self, D.resp_sd hE c.1 (fun _ => x)]
    exact and_congr_right fun _ => iff_of_eq rfl
  rw [a, c]
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl (le_of_eq (by rw [b]; rfl)))
theorem hop_le (hE : D.Resp d j E) : pr (fun c : Dc s C => D.D3 d j E c (D.h3 (c.2 d))) ≤
    D.hop34 d j E + pr fun c : Co t (Ic s C) => E c (D.Z.B11 (c.2 default)) := by
  have := MarkingChances.pr_mono (E := fun c : Co t (Ic s C) => (D.lab d j c.1.1.1 c.1.1.2).isSome ∧
    E c (D.Z.B11 (c.2 default))) fun c h => h.2
  linarith [(abs_le.1 (D.hops34 hE)).2]
theorem resp_D1 : D.Resp d j ((D.inner d j).D1 default) := D.resp_of fun c c' a b e => funext fun k => by
  unfold D1 E1 E2 E3 Hit Cover LeafEq ChainE opened tr; rw [a, b, e]
/-- Forgeries against devices: the terms of forgery_sum_keys and two more PRF terms, for each pair of device and rank. -/
theorem derived_seeds_std (Y : Skip D.Z.X) (hw : 0 < D.Z.X.w) (r : ℕ) {Q : ℕ} (hQ : D.Budget Q) :
    pr (D.Win r) ≤ cr D.Z.Htop D.redCr + ∑ x : s.Dev × Fin r,
      (D.hop34 x.1 x.2 ((D.inner x.1 x.2).D1 default) + (D.inner x.1 x.2).terms default Y) ∧
    ∀ d j, (D.inner d j).Rules Y Q := by
  refine ⟨?_, fun d j => ((D.inner d j).forgery_sum_keys Y hw (D.inner_budget hQ)).2⟩
  have k : ∀ d j, pr (fun c : Dc s C => D.D3 d j ((D.inner d j).D1 default) c (D.h3 (c.2 d))) ≤
      D.hop34 d j ((D.inner d j).D1 default) + (D.inner d j).terms default Y := fun d j => by
    have a : pr (fun c : Co t (Ic s C) => (D.inner d j).D1 default c (D.Z.B11 (c.2 default))) ≤ _ :=
      (D.inner d j).one_key default Y hw
    linarith [D.hop_le (D.resp_D1 (d := d) (j := j))]
  refine le_trans (MarkingChances.pr_mono (F := fun c => _ ∨ ∃ x : s.Dev × Fin r,
    D.D3 x.1 x.2 ((D.inner x.1 x.2).D1 default) c (D.h3 (c.2 x.1))) ?_) ((MarkingChances.pr_or _ _).trans
      (add_le_add_right ((MarkingChances.pr_exists _).trans (sum_le_sum fun x _ => k _ _)) _))
  rintro c ⟨j, h⟩
  obtain ⟨a, b, e⟩ := D.inner_win h
  have := Setup.win_split _ _ a
  rw [e, b] at this
  exact this.imp_right fun g => ⟨(_, j), D.d3_on h g⟩
end Dv
end HashSigs.Seed
