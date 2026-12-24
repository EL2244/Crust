import Vrf.Transparency.Statement.Even
import Vrf.Transparency.Proof.Alternating
/-! # One generation of the anchored directory is the weak PRF game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Function Vrf.Transparency.Random Alternating
open scoped ENNReal
variable {X Key S F C Sd Z P σ : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] [Fintype Sd] [Nonempty Sd] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)) (j : ℕ)
local notation "Hs" => All.Ans X S F C P Sd V
local notation "Pts" => All X S F C P Sd Z
local notation "Ar" => Arg X S F Sd
local notation "Out" => Prog (Pts ⊕ Unit) (Two Hs fun _ => F × F)
local notation "St" => (Tab (Ora.Ans S F C P Sd) × Tab fun _ : Ar => F ⊕ F) × Tab V

def oraLaw : (c : Ora S F C P) → PMF (Ora.Ans S F C P Sd c)
  | .inl c => keyLaw c | .inr (.inl _) => unif _ | .inr (.inr _) => unif _
def argLaw : Ar → PMF (F ⊕ F) | .name _ => (unif F).map .inl | _ => (unif F).map .inr
theorem world_eq : world (X := X) (S := S) (F := F) (C := C) (P := P) (Sd := Sd) ν =
    Transparency.world (.random oraLaw) argLaw ν := by
  unfold world; congr 1
def row (a : Fˣ × F) (x : Ar) (T : List (Ar × (F ⊕ F) × F)) : Out (((F ⊕ F) × F) × List (Ar × (F ⊕ F) × F)) :=
  match T.find? (·.1 = x) with
  | some r => pure (r.2, T)
  | none => (fun w : F × F => ((hashAt a w.1 x, w.2), (x, hashAt a w.1 x, w.2) :: T)) <$> call (Sum.inr ())
def host (s : S) (a : Fˣ × F) (z : F × F) :
    (c : Tell Pts Ar) → List (Ar × (F ⊕ F) × F) → Out (c.Reply Hs F (Pub S F) × List (Ar × (F ⊕ F) × F))
  | .pass (.inl (.inl (.inl (.inl t)))), T =>
      if t = (false, s) then pure (z.1, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl t)))))
  | .pass (.inl (.inl (.inl (.inr t)))), T =>
      if t = ((false, s), z.2) then pure (a, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr t)))))
  | .pass (.inl (.inl (.inr t))), T => (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))
  | .pass (.inl (.inr x)), T => (fun r => (r.1.1, r.2)) <$> row a x T
  | .pass (.inr y), T => (·, T) <$> call (Sum.inl (Sum.inr y))
  | .pub, T => pure (⟨false, s, z.2, z.1, a.1, a.2⟩, T)
  | .label x, T => (fun r => (r.1.2, r.2)) <$> row a x T
variable (D : Teller (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F) F (Pub S F) V Prop) (φ : Prop → ℝ≥0∞)
theorem reduction_eq : reduction D = (do
    let s ← sample (unif S); let a ← sample (unif (Fˣ × F)); let z : F × F ← call (Sum.inr ())
    Prod.fst <$> D.serve (host s a z) []) := by
  unfold reduction; congr 1
def pairs (l : PMF (F × F)) : (c : Pts ⊕ Unit) → Prog Pts Hs (Two Hs (fun _ => F × F) c)
  | .inl c => call c | .inr _ => sample l
theorem out_reduction (h : Host Hs σ) (l : PMF (F × F)) (t) :
    out h ((reduction D).via (pairs l)) t φ = mean (unif S) fun s => mean (unif (Fˣ × F)) fun a => mean l fun z =>
      out (under h fun c T => (host s a z c T).via (pairs l)) D ([], t) φ := by
  simp only [reduction_eq, via_bind, via_sample, via_call, pairs, via_map, via_serve, out_sample, out_serve]
def plant (s : S) (a : Fˣ × F) (z : F × F) (T : Tab (Ora.Ans S F C P Sd)) : Tab (Ora.Ans S F C P Sd) :=
  set (set T (.inl (.inl (false, s))) z.1) (.inl (.inr ((false, s), z.2))) a
theorem reduction_mid (l : PMF (F × F)) (s a z) :
    out (under (hashes oraLaw argLaw ν) fun c T => (host s a z c T).via (pairs l)) D
      ([], (fun _ => none, fun _ => none), fun _ => none) φ =
    out (mid oraLaw ν ⟨false, s, z.2, z.1, a.1, a.2⟩ fun x => l.map fun w => (hashAt a w.1 x, w.2)) D
      (fun _ => none, plant s a z fun _ => none, fun _ => none) φ := by
  refine (abs (fun u : List (Ar × (F ⊕ F) × F) × St => (column u.1, plant s a z u.2.1.1, u.2.2)) (fun _ => True) (by simp) ?_
    D φ _ trivial).symm
  rintro c ⟨T, ⟨KT, XT⟩, W⟩ - ψ
  have hrow : ∀ x (ψ : (F ⊕ F) × F → (Tab fun _ : Ar => (F ⊕ F) × F) → St → ℝ≥0∞),
      mean (ro (fun x => l.map fun w => (hashAt a w.1 x, w.2)) x (column T)) (fun r => ψ r.1 r.2 ((KT, XT), W)) =
      mean (lawWith (hashes oraLaw argLaw ν) ((row a x T).via (pairs l)) ((KT, XT), W)) fun r =>
        ψ r.1.1 (column r.1.2) r.2 := fun x ψ => by
    unfold row; split <;> rename_i e
    · rw [ro_some _ (by simp [column, e]; rfl)]; simp
    · rw [ro_none _ (by simp only [column, e]; rfl)]; simp [pairs, mean_lawWith_map, lawWith_sample, column_cons]
  simp only [mean_under]
  rcases c with ((((c | c) | c) | x) | c) | _ | x <;> simp only [host, mid, mean_map]
  · split_ifs with e
    · subst e; rw [ro_some _ (by simp [plant]; rfl)]; simp
    · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
      exact set_step _ KT _ _ (c := .inl (.inl c)) (by simpa using e) (by simp) fun v K => ψ v (column T, K, W)
  · split_ifs with e
    · subst e; rw [ro_some _ (by simp [plant]; rfl)]; simp
    · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
      exact set_step _ KT _ _ (c := .inl (.inr c)) (by simp) (by simpa using e) fun v K => ψ v (column T, K, W)
  · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
    exact set_step _ KT _ _ (c := .inr c) (by simp) (by simp) fun v K => ψ v (column T, K, W)
  · simp only [via_map, mean_lawWith_map]; exact hrow x fun r T u => ψ r.1 (T, plant s a z u.1.1, u.2)
  · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
  · simp
  · simp only [via_map, mean_lawWith_map]; exact hrow x fun r T u => ψ r.2 (T, plant s a z u.1.1, u.2)
theorem split_real (k : Key) (p : Pub S F) (x : Ar) :
    ((unif F).map fun b => (b, E k b)).map (fun w => (hashAt (p.α, p.β) w.1 x, w.2)) =
    (argLaw x).map fun u => (u, (labelling (C := C) (P := P) (Sd := Sd) E).label k p u) := ext_mean fun ψ => by
  cases x <;> simp only [argLaw, mean_map, labelling, hashAt]
  rw [← mean_unif_equiv (affine (p.α, p.β))]; simp [affine]
theorem split_ideal (a : Fˣ × F) (x : Ar) : (unif (F × F)).map (fun w => (hashAt a w.1 x, w.2)) =
    (argLaw x).bind fun u => (unif F).map (u, ·) := ext_mean fun ψ => by
  cases x <;> simp only [argLaw, mean_map, mean_bind, hashAt, mean_unif_prod]
  rw [← mean_unif_equiv (affine a)]; simp [affine]
theorem real_eq : mean (unif Key) (fun k => out (hashes oraLaw argLaw ν)
      ((reduction D).via (pairs ((unif F).map fun a => (a, E k a)))) ((fun _ => none, fun _ => none), fun _ => none) φ) =
    out (hashes oraLaw argLaw ν) (Prod.fst <$> D.serve ((labelling E).realHost j) none)
      ((fun _ => none, fun _ => none), fun _ => none) φ := by
  rw [real_mid]
  simp only [out_reduction, reduction_mid, ← split_real]
  simp only [labelling, Alternating.labelling, left_bind', left_sample, left_call', left_pure', mean_lawWith_sample_seq,
    mean_lawWith_call_seq, mean_lawWith_pure, mean_map]
  refine mean_congr _ fun k _ => mean_congr _ fun s _ => ?_
  rw [mean_comm, ro_none _ rfl, mean_map]
  refine mean_congr _ fun b _ => ?_
  rw [ro_none _ (by simp), mean_map]; rfl
theorem ideal_eq : out (hashes oraLaw argLaw ν) ((reduction D).via (pairs (unif (F × F))))
      ((fun _ => none, fun _ => none), fun _ => none) φ =
    out (hashes oraLaw argLaw ν) (Prod.fst <$> D.serve ((labelling E).idealHost j) (none, []))
      ((fun _ => none, fun _ => none), fun _ => none) φ := by
  rw [ideal_mid _ _ _ _ _ _ _ (μ := unif F) fun _ _ => rfl]
  simp only [out_reduction, reduction_mid, split_ideal, labelling, Alternating.labelling, left_bind', left_sample, left_call',
    left_pure', mean_lawWith_sample_seq, mean_lawWith_call_seq, mean_lawWith_pure]
  refine mean_congr _ fun s _ => ?_
  rw [mean_comm, ro_none _ rfl, mean_map, mean_unif_prod]
  refine mean_congr _ fun b _ => mean_congr _ fun c _ => ?_
  rw [ro_none _ (by simp), mean_map]; rfl

theorem fresh : Fresh := by
  intro X Key S F C Sd Z P V _ _ _ _ _ _ _ _ E ν
  refine ⟨fun σ h s j => ?_, fun j D => ⟨?_, fun m c => ?_, fun m c => ?_⟩⟩
  · have := Alternating.stray (S := S) E σ (fun c => h (.inl c)) s 0
    simp only [labelling, left, lawWith_via, lawWith_call]; exact this
  · rw [Labelling.fresh_hosts, weakPrf]
    simp only [world_eq, pr_world, out_sample]
    congr 2
    · rw [← real_eq E]; refine mean_congr _ fun k _ => ?_
      simp only [out_via]; congr 1; funext c t; cases c <;> simp [pairs, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · rw [← ideal_eq E]; congr! 2; funext c; cases c <;> rfl
  · rw [reduction_eq]
    refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ [] c)⟩
    rintro (((((c | c) | c) | x) | c) | _ | x) T n <;> simp only [host, row] <;> (try split) <;>
      simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
  · rw [reduction_eq]
    refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ [] c)⟩
    rintro (((((c | c) | c) | x) | c) | _ | x) T n <;> simp only [host, row] <;> (try split) <;>
      simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
end Vrf.Transparency.Anchored
