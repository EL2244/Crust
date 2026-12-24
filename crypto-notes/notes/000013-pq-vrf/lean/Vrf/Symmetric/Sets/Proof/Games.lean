import Vrf.Symmetric.Sets.Proof.Model
import Vrf.Vole.AesHide.Proof.Given
/-! # The real and the simulated game as runs of the player under the two hosts -/
noncomputable section
namespace Vrf.Symmetric.Sets
open Common hiding Agrees
open Classical Nizk Vole Vole.Cipher Gadget Shape Fintype Finset Function
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {F : Sets} {G α : Type} {RG : G → Type} (E : Env G RG) (t : ℕ) (g : (z : Z F) → V F z)

/-- What the checks do with the answer to a request. -/
def after (s : F.St) (u : List F.St × List F.St × Prop) :
    Option F.Proofs → Asker RG (V F) F.St F.Wit F.Proofs (Option F.Proofs × List F.St × List F.St × Prop)
  | some π => do
    let _ ← (check s π).via fun z => call (Ask.hash z)
    pure (some π, u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1)
  | none => pure (none, u)
theorem host_prove (s w u) : F.wary.host (RG := RG) (.prove s w) u = call (R := Reply F RG) (Ask.prove s w) >>= after s u := by
  rw [Watch.host]; congr 1; funext π; cases π <;> rfl
theorem real_check (p : Prog (Z F) (V F) α) (h : NoDraw p) (u) :
    lawWith (Common.under (Cipher.outer E g) (F.system t).realHost) (p.via fun z => call (Ask.hash z)) u = .pure (val g p, u) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask z k ih =>
    refine (lawWith_call_seq (R := Reply F RG) _ (Ask.hash z) (fun v => (k v).via fun z => call (R := Reply F RG) (Ask.hash z)) u).trans ?_
    have : Common.under (Cipher.outer E g) (F.system t).realHost (Ask.hash z) u = .pure (g z, u) := by
      simp only [Common.under, System.realHost, lawWith_map, lawWith_call, Cipher.outer, PMF.pure_map]
    rw [this, PMF.pure_bind]; exact ih _ (h _)
theorem fixed_prove (s w) : fixed g ((F.system t).prove s w) = .pure (some (honest g s w)) :=
  (fixed_eq_val g (noDraw_map _ (noDraw_allD fun a => noDraw_on a (noDraw_prove (P := F.P a) (say s) w)))).trans
    (congrArg _ ((val_map ..).trans (congrArg some (val_allD ..))))
theorem real_eq (B : Asker RG (V F) F.St F.Wit F.Proofs Prop) (e : E.σ) :
    mean (lawWith (Cipher.outer E g) ((F.system t).real (F.wary.run B)) e) (fun r => ind r.1) =
      mean (lawWith (realStep E g) B (start e).b) fun r => ind (r.1 ∨ r.2.stale) := by
  rw [System.real, mean_lawWith_map, mean_lawWith_serve, Watch.run, mean_lawWith_map, mean_lawWith_serve]
  refine mean_rel (fun s b => s = ((b.salted, b.proved, b.stale), b.L, b.e)) ?_ B rfl (by rintro a _ u rfl; rfl)
  rintro (x | z | ⟨s, w⟩) _ b rfl ψ ψ' h
  · simp only [Common.under, Watch.host, System.realHost, realStep, mean_map, mean_lawWith_map, lawWith_call, Cipher.outer]
    exact mean_congr _ fun r _ => h _ _ _ rfl
  · simp only [Common.under, Watch.host, System.realHost, realStep, mean_map, mean_lawWith_map, lawWith_call, Cipher.outer, mean_pure]
    exact h _ _ _ rfl
  · have : Common.under (Cipher.outer E g) (F.system t).realHost (Ask.prove s w) (b.L, b.e) = .pure
        (if Admits b.L s w then (some (honest g s w), (s, w) :: b.L, b.e) else (none, b.L, b.e)) := by
      simp only [Common.under, System.realHost]
      by_cases ad : Admits b.L s w
      · rw [if_pos ad, if_pos (show (F.system t).Admits b.L s w from ad)]
        simp only [lawWith_map, outer_own, fixed_prove, PMF.pure_map]
      · rw [if_neg ad, if_neg (show ¬ (F.system t).Admits b.L s w from ad)]
        simp only [lawWith_pure, PMF.pure_map]
    rw [Common.under, mean_map, host_prove, mean_lawWith_call_seq, this, mean_pure, realStep, mean_pure]
    by_cases ad : Admits b.L s w
    · rw [if_pos ad, if_pos ad]
      dsimp only [after]
      rw [mean_lawWith_seq, real_check E t g _ (noDraw_check s _), mean_pure]
      exact (mean_pure _ _).trans (h _ _ _ rfl)
    · rw [if_neg ad, if_neg ad]
      exact (mean_pure _ _).trans (h _ _ _ rfl)

/-! ## The simulator is `fakes` with less remembered -/
theorem fake_one (a : F.I) (s : F.St) (w) (φ : Option (Kept a) → ℝ≥0∞) :
    mean (fixed g (inSet a ((ops _).fake (wide a) (say s)))) φ = mean (fixed g (fake a s w)) fun m => φ (m.map plain) := by
  rw [fixed_on, fake_parts (wide a) (steps.parts _) (view a g) (say s) (sent := ()) (σ := view a g (.inl (.salt s))) rfl rfl,
    mean_fixed _ _ [], mean_fake, mean_unif_prod]
  refine mean_congr (unif Wide) fun p _ => ?_
  change ((faker (F.P a)).found (narrow a p)).elim _ _ = mean _ fun x => ((faker (F.P a)).found (narrow a p)).elim _ _
  generalize (faker (F.P a)).found (narrow a p) = y
  rcases y with _ | y
  · exact (mean_const _ _).symm
  · rw [Option.elim_some, mean_unif_prod]
    refine mean_congr (unif (Open _)) fun o _ => mean_congr (unif (F.P a).S.Draws) fun d _ => ?_
    refine (congrArg (mean · φ) (?_ : _ = PMF.pure _)).trans (mean_pure _ _)
    rw [fixed_eq_val]
    · simp only [tail, rest, val_bind, val_pure, ops, leanTrees, val_map]; rfl
    · refine noDraw_bind (noDraw_map _ (cost_trees free ..).1) fun y => ?_
      split
      · exact noDraw_bind (cost_look free ..).1 fun _ => noDraw_bind (cost_note free ..).1 fun _ => trivial
      · trivial
theorem fake_all (s : F.St) (w) (l : List F.I) (φ : F.Batch → ℝ≥0∞) :
    mean (fixed g (l.mapM fun a => (⟨a, ·⟩) <$> inSet a ((ops _).fake (wide a) (say s)))) φ = mean (fixed g (fakes s w l)) fun y => φ y.batch := by
  induction l generalizing φ with
  | nil => exact (mean_pure [] φ).trans (mean_pure ([] : Lot F) fun y => φ (Lot.batch y)).symm
  | cons a l ih =>
    simp only [fakes, List.mapM_cons, Math.fixed_seq, Math.fixed_map, mean_bind, mean_map, Math.fixed_pure, mean_pure] at ih ⊢
    rw [fake_one g a s w]
    exact mean_congr _ fun m _ => ih _
theorem light_check (p : Prog (Z F) (V F) α) (n : NoDraw p) (u : State F E.σ) (L ps A e) :
    lawWith (light (F.system t) E g) (p.via fun z => call (Ask.hash z)) (L, (u.sim, ps), A, e) =
      .pure (val (u.atop g) p, L, (u.sim, ps), trace (u.atop g) p ++ A, e) := by
  induction p generalizing A with
  | ret a => rfl
  | draw => exact n.elim
  | ask z k ih =>
    refine (lawWith_call_seq (R := Reply F RG) _ (Ask.hash z) (fun v => (k v).via fun z => call (R := Reply F RG) (Ask.hash z)) _).trans ?_
    exact (PMF.pure_bind ..).trans ((ih _ (n _) _).trans (by rw [trace, List.append_assoc]; rfl))
theorem find_sim {σ : Type} (u : State F σ) (s : F.St) :
    u.sim.find? (·.1 = s) = (u.made.find? (·.1 = s)).map fun y => (y.1, y.2.batch) := List.find?_map ..
theorem mean_padLaw (n : ℕ) (φ) : mean (padLaw F (n + 1)) φ = mean (unif F.Pads) fun p => mean (padLaw F n) fun ps => φ (p :: ps) :=
  (mean_bind ..).trans (mean_congr _ fun _ _ => mean_map ..)
theorem ideal_eq (B : Asker RG (V F) F.St F.Wit F.Proofs Prop) (e : E.σ) :
    mean (lawWith (Cipher.outer E g) (Prod.fst <$> (F.system t).ideal true ((F.system t).orGuessed (F.wary.run B))) e) (fun r => ind r.1) =
      mean (run g (B.serve (step E) (start e)) []) fun r => mean (padLaw F r.1.2.made.length) fun ps =>
        ind (r.1.1 ∨ r.1.2.b.stale ∨ r.1.2.Guessed t ps) := by
  rw [mean_lawWith_map, System.ideal, mean_lawWith_serve, System.orGuessed, mean_lawWith_seq, System.forget, mean_lawWith_serve]
  let φ (r : Prop × List (F.St × F.Wit) × (F.system t).σ × Log (V F) × E.σ) :=
    ind (r.1 ∨ ∃ x ∈ r.2.1, (x.1, x.2 ∘ .inl) ∈ r.2.2.2.1.flatMap ((F.system t).guess r.2.2.1))
  refine Eq.trans (mean_congr _ fun r _ => ?_) ((light_eq (F.system t) E g (F.wary.run B) [] _ e φ).trans ?_)
  · simp only [mean_lawWith_call_seq, Common.under, System.idealHost, lawWith_pure, mean_map, mean_pure]; rfl
  rw [Watch.run, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  let κ (u : State F E.σ × Log (V F)) : PMF ((List F.St × List F.St × Prop) × List (F.St × F.Wit) × (F.system t).σ × Log (V F) × E.σ) :=
    (padLaw F u.1.made.length).map fun ps => ((u.1.b.salted, u.1.b.proved, u.1.b.stale), u.1.b.L, (u.1.sim, ps), u.1.asked, u.1.b.e)
  have d := mean_defer (h' := Common.under (light (F.system t) E g) F.wary.host) (h := Common.under (reads g) (step E)) κ ?_ B (start e, [])
    fun r => φ (r.1 ∨ r.2.1.2.2, r.2.2)
  · refine .trans ?_ (d.trans (mean_congr _ fun r _ => (mean_map ..).trans ?_))
    · simp only [κ, start, List.length_nil, padLaw, PMF.pure_map, mean_pure]; rfl
    exact mean_congr _ fun ps _ => by rw [← or_assoc]; rfl
  rintro (x | z | ⟨s, w⟩) ⟨u, D⟩ ψ
  · simp only [κ, Common.under, Watch.host, step, light, mean_map, mean_lawWith_map, lawWith_call, mean_lawWith_sample]
    exact mean_comm ..
  · refine .trans ?_ ((mean_map ..).trans ((congrArg (mean · _) (run_hash E g u z D)).trans (mean_pure ..))).symm
    simp only [κ, Common.under, Watch.host, light, mean_map, mean_lawWith_map, lawWith_call, mean_pure]; rfl
  have fin (v : State F E.σ) (hb : v.b = u.b) (π D') : (mean (padLaw F v.made.length) fun ps =>
      mean (lawWith (light (F.system t) E g) (after s (u.b.salted, u.b.proved, u.b.stale) (some π)) ((s, w) :: u.b.L, (v.sim, ps), v.asked, u.b.e))
        fun r => ψ (r.1.1, r.1.2, r.2)) = mean (run g (v.audit s w π) D') fun r => mean (κ (r.1.2, r.2)) fun y => ψ (r.1.1, y) := by
    rw [run_audit, mean_pure]
    refine (mean_congr _ fun ps _ => ?_).trans (mean_map ..).symm
    rw [after, mean_lawWith_seq, light_check E t g _ (noDraw_check s π), mean_pure]
    exact (mean_pure ..).trans (by rw [← hb]; rfl)
  simp only [κ, Common.under, mean_map, host_prove, mean_lawWith_call_seq, step, light]
  by_cases ad : Admits u.b.L s w
  swap
  · simp only [if_neg ad, if_neg (show ¬ (F.system t).Admits u.b.L s w from ad), mean_pure, lawWith_pure, after]
  simp only [if_pos ad, if_pos (show (F.system t).Admits u.b.L s w from ad), mean_map]
  cases f : u.made.find? (·.1 = s) with
  | some y =>
    have sm (ps) : (F.system t).simulate s (u.sim, ps) = pure (some y.2.batch.proofs, u.sim, ps) := by simp only [system, find_sim, f]; rfl
    simp only [sm]
    exact (mean_congr _ fun ps _ => mean_pure ..).trans <| (fin u rfl _ D).trans (mean_congr _ fun r _ => mean_map ..)
  | none =>
    have sm (ps) (χ) : mean (fixed g ((F.system t).simulate s (u.sim, ps))) χ = mean (fixed g (fakes s w univ.toList)) fun l =>
        mean (unif F.Pads) fun p => χ (some l.batch.proofs, (u.add s l).sim, p :: ps) := by
      simp only [system, find_sim, f, Option.map_none]
      refine ((congrArg (mean · χ) (Math.fixed_seq ..)).trans (mean_bind ..)).trans ((fake_all g s w _ _).trans (mean_congr _ fun l _ => ?_))
      exact (congrArg (mean · χ) (Math.fixed_seq ..)).trans ((mean_bind ..).trans (by rw [Math.fixed_sample]; exact mean_congr _ fun p _ => mean_pure ..))
    simp only [sm]
    refine (mean_comm ..).trans ((mean_fixed g _ D _).trans (.trans (mean_congr _ fun r _ => ?_) (mean_lawWith_seq ..).symm))
    refine .trans ?_ ((fin (u.add s r.1) rfl _ r.2).trans (mean_congr _ fun r _ => mean_map ..))
    exact (mean_comm ..).trans (Eq.symm (mean_padLaw u.made.length _))
end Vrf.Symmetric.Sets
