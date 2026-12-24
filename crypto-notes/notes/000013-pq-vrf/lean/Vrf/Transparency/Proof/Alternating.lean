import Vrf.Transparency.Proof.Random
/-! # One generation of the alternating VRF is the weak PRF game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Alternating
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Function Vrf.Transparency.Random
open scoped ENNReal
variable {X Z Key S F α σ : Type} {V : Z → Type} [Field F] [Fintype F] [Fintype Key] [Nonempty Key] [Fintype S]
  [Nonempty S] (E : Key → Equiv.Perm F) (ν : (z : Z) → PMF (V z)) (j : ℕ)
local notation "Hs" => Hashes (KeyHash S F) X F V
local notation "Pts" => (((Bool × S) ⊕ (Bool × S) × F) ⊕ X) ⊕ Z
local notation "Out" => Prog (Pts ⊕ Unit) (Two Hs fun _ => F × F)
local notation "St" => (Tab (KeyHash S F) × Tab fun _ : X => F) × Tab V

/-- The hash and the label that one pair gives. -/
def split (a : Fˣ × F) (w : F × F) : F × F := if j.bodd then ((w.2 - a.2) / a.1, w.1) else ((w.1 - a.2) / a.1, w.2)
def row (a : Fˣ × F) (x : X) (T : List (X × F × F)) : Out ((F × F) × List (X × F × F)) :=
  match T.find? (·.1 = x) with
  | some r => pure (r.2, T)
  | none => (fun w : F × F => (split j a w, (x, split j a w) :: T)) <$> call (Sum.inr ())
def host (s : S) (a : Fˣ × F) (z : F × F) :
    (c : Tell Pts X) → List (X × F × F) → Out (c.Reply Hs F (Pub S F) × List (X × F × F))
  | .pass (.inl (.inl (.inl t))), T =>
      if t = (j.bodd, s) then pure (z.1, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inl t))))
  | .pass (.inl (.inl (.inr t))), T =>
      if t = ((j.bodd, s), z.2) then pure (a, T) else (·, T) <$> call (Sum.inl (Sum.inl (Sum.inl (Sum.inr t))))
  | .pass (.inl (.inr x)), T => (fun r => (r.1.1, r.2)) <$> row j a x T
  | .pass (.inr y), T => (·, T) <$> call (Sum.inl (Sum.inr y))
  | .pub, T => pure (⟨j.bodd, s, z.2, z.1, a.1, a.2⟩, T)
  | .label x, T => (fun r => (r.1.2, r.2)) <$> row j a x T
theorem reduction_eq (D : Teller (KeyHash S F) X F F (Pub S F) V Prop) : reduction j D = (do
    let s ← sample (unif S); let a ← sample (unif (Fˣ × F)); let z : F × F ← call (Sum.inr ())
    Prod.fst <$> D.serve (host j s a z) []) := by
  unfold reduction; congr 1
/-- Pairs are drawn from `l`. -/
def pairs (l : PMF (F × F)) : (c : Pts ⊕ Unit) → Prog Pts Hs (Two Hs (fun _ => F × F) c)
  | .inl c => call c | .inr _ => sample l
theorem out_reduction (h : Host Hs σ) (l : PMF (F × F)) (D : Teller (KeyHash S F) X F F (Pub S F) V Prop) (t φ) :
    out h ((reduction j D).via (pairs l)) t φ = mean (unif S) fun s => mean (unif (Fˣ × F)) fun a => mean l fun z =>
      out (under h fun c T => (host j s a z c T).via (pairs l)) D ([], t) φ := by
  simp only [reduction_eq, via_bind, via_sample, via_call, pairs, via_map, via_serve, out_sample, out_serve]
/-- The table of key hashes with the two programmed points. -/
def plant (s : S) (a : Fˣ × F) (z : F × F) (T : Tab (KeyHash S F)) : Tab (KeyHash S F) :=
  set (set T (.inl (j.bodd, s)) z.1) (.inr ((j.bodd, s), z.2)) a

variable (D : Teller (KeyHash S F) X F F (Pub S F) V Prop) (φ : Prop → ℝ≥0∞)
theorem reduction_mid (l : PMF (F × F)) (s a z) :
    out (under (hashes keyLaw (fun _ => unif F) ν) fun c T => (host j s a z c T).via (pairs l)) D ([], (fun _ => none, fun _ => none), fun _ => none) φ =
    out (mid keyLaw ν ⟨j.bodd, s, z.2, z.1, a.1, a.2⟩ fun _ => l.map (split j a)) D
      (fun _ => none, plant j s a z fun _ => none, fun _ => none) φ := by
  refine (abs (fun u : List (X × F × F) × St => (column u.1, plant j s a z u.2.1.1, u.2.2)) (fun _ => True) (by simp) ?_
    D φ _ trivial).symm
  rintro c ⟨T, ⟨KT, XT⟩, W⟩ - ψ
  have hrow : ∀ x (ψ : F × F → (Tab fun _ : X => F × F) → St → ℝ≥0∞),
      mean (ro (fun _ => l.map (split j a)) x (column T)) (fun r => ψ r.1 r.2 ((KT, XT), W)) =
      mean (lawWith (hashes keyLaw (fun _ => unif F) ν) ((row j a x T).via (pairs l)) ((KT, XT), W)) fun r => ψ r.1.1 (column r.1.2) r.2 := fun x ψ => by
    unfold row; split <;> rename_i e
    · rw [ro_some _ (by simp [column, e]; rfl)]; simp
    · rw [ro_none _ (by simp only [column, e]; rfl)]; simp [pairs, mean_lawWith_map, lawWith_sample, column_cons]
  simp only [mean_under]
  rcases c with (((c | c) | x) | c) | _ | x <;> simp only [host, mid, mean_map]
  · split_ifs with e
    · subst e; rw [ro_some _ (by simp [plant]; rfl)]; simp
    · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
      exact set_step _ KT _ _ (c := .inl c) (by simpa using e) (by simp) fun v K => ψ v (column T, K, W)
  · split_ifs with e
    · subst e; rw [ro_some _ (by simp [plant]; rfl)]; simp
    · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
      exact set_step _ KT _ _ (c := .inr c) (by simp) (by simpa using e) fun v K => ψ v (column T, K, W)
  · simp only [via_map, mean_lawWith_map]; exact hrow x fun r T u => ψ r.1 (T, plant j s a z u.1.1, u.2)
  · simp only [via_map, via_call, pairs, mean_lawWith_map, lawWith_call, hashes, mean_map]
  · simp
  · simp only [via_map, mean_lawWith_map]; exact hrow x fun r T u => ψ r.2 (T, plant j s a z u.1.1, u.2)
/-- The affine map of a generation. -/
def affine (a : Fˣ × F) : F ≃ F := (Equiv.mulLeft₀ (a.1 : F) a.1.ne_zero).trans (Equiv.addRight a.2)
theorem split_real (k : Key) (a : Fˣ × F) : ((unif F).map fun b => (b, E k b)).map (split j a) =
    (unif F).map fun u => (u, label E ⟨j.bodd, k, a.1, a.2⟩ u) := ext_mean fun ψ => by
  simp only [mean_map]
  cases h : j.bodd
  · rw [← mean_unif_equiv (affine a)]; simp [split, label, h, affine]
  · rw [← mean_unif_equiv ((affine a).trans (E k).symm)]; simp [split, label, h, affine]
theorem split_ideal (a : Fˣ × F) : (unif (F × F)).map (split j a) = unif (F × F) := ext_mean fun ψ => by
  simp only [mean_map]
  cases h : j.bodd
  · rw [← mean_unif_equiv ((affine a).prodCongr (.refl F))]; simp [split, h, affine]
  · rw [← mean_unif_equiv (((affine a).prodCongr (.refl F)).trans (.prodComm F F))]; simp [split, h, affine]
theorem real_eq : mean (unif Key) (fun k => out (hashes keyLaw (fun _ => unif F) ν) ((reduction j D).via (pairs ((unif F).map fun a => (a, E k a))))
      ((fun _ => none, fun _ => none), fun _ => none) φ) =
    out (hashes keyLaw (fun _ => unif F) ν) (Prod.fst <$> D.serve ((labelling E).realHost j) none) ((fun _ => none, fun _ => none), fun _ => none) φ := by
  rw [real_mid]
  simp only [out_reduction, reduction_mid, split_real, labelling, mean_lawWith_sample_seq, mean_lawWith_call_seq,
    mean_lawWith_pure, mean_map]
  refine mean_congr _ fun k _ => mean_congr _ fun s _ => ?_
  rw [mean_comm, ro_none _ rfl, mean_map]
  refine mean_congr _ fun b _ => ?_
  rw [ro_none _ (by simp), mean_map]; rfl
theorem ideal_eq : out (hashes keyLaw (fun _ => unif F) ν) ((reduction j D).via (pairs (unif (F × F)))) ((fun _ => none, fun _ => none), fun _ => none) φ =
    out (hashes keyLaw (fun _ => unif F) ν) (Prod.fst <$> D.serve ((labelling E).idealHost j) (none, []))
      ((fun _ => none, fun _ => none), fun _ => none) φ := by
  rw [ideal_mid _ _ _ _ _ _ _ (μ := unif F) fun _ _ => rfl]
  simp only [out_reduction, reduction_mid, split_ideal, labelling, mean_lawWith_sample_seq, mean_lawWith_call_seq,
    mean_lawWith_pure, ← unif_prod]
  refine mean_congr _ fun s _ => ?_
  rw [mean_comm, ro_none _ rfl, mean_map, mean_unif_prod]
  refine mean_congr _ fun b _ => mean_congr _ fun c _ => ?_
  rw [ro_none _ (by simp), mean_map]; rfl

theorem stray : (labelling (S := S) E).Stray (Fintype.card Key / Fintype.card F) := by
  intro σ h s j
  refine (mass_le (ε := (Fintype.card Key : ℕ) / Fintype.card F) (by simp [ENNReal.div_eq_top]) ?_).trans_eq (by simp)
  simp only [labelling, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_pure, mean_const]
  refine mean_le _ fun a _ => mean_le _ fun r _ => mean_unif_set (Set.range fun k => E k r.1) _ ?_
  simpa using Set.encard_image_le (fun k => E k r.1) Set.univ

theorem fresh : Fresh := by
  intro X Z Key S F V _ _ _ _ _ _ E ν
  refine ⟨stray E, fun j D => ⟨?_, fun m c => ?_, fun m c => ?_⟩⟩
  · rw [Labelling.fresh_hosts, weakPrf]
    simp only [world, pr_world, out_sample]
    congr 2
    · rw [← real_eq E]; refine mean_congr _ fun k _ => ?_
      simp only [out_via]; congr 1; funext c t; cases c <;> simp [pairs, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
    · rw [← ideal_eq E]; congr! 2; funext c; cases c <;> rfl
  · rw [reduction_eq]
    refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ [] c)⟩
    rintro ((((c | c) | x) | c) | _ | x) T n <;> simp only [host, row] <;> (try split) <;>
      simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
  · rw [reduction_eq]
    refine fun s _ a _ => ⟨by simp, fun z => calls_map _ (calls_serve (fun _ => 0) ?_ [] c)⟩
    rintro ((((c | c) | x) | c) | _ | x) T n <;> simp only [host, row] <;> (try split) <;>
      simp [Law.Spends, call, Prog.map_eq, Prog.pure_eq, Prog.bind]
end Vrf.Transparency.Alternating
