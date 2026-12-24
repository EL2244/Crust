import Vrf.Transparency.Proof.Hidden.World
import Vrf.Transparency.Proof.Hidden.Run
import Vrf.Transparency.Proof.Hidden.True
import Vrf.Transparency.Proof.Hidden.Many
/-! # The chain of games -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Transparency.Anchored
open Classical Common Vrf.Nizk Vrf.Core Vrf.Early Alternating Function
open scoped ENNReal
variable {X Key S F Sh C Sd Z P K α β ρ : Type} [Field F] [Fintype F] [AddCommGroup Sh] {V : Z → Type} {N : ℕ}
variable [Fintype Key] [Nonempty Key] [Fintype S] [Nonempty S] [Fintype Sd] [Nonempty Sd] [Inhabited C] [NeZero N] (c : Cipher Key F Sh)
  (Γ : System (c.rel (S := S)) V P K) (ν : (z : Z) → PMF (V z)) (dig : Placed S F C → F) (le : F → F → Bool)
  (cutA : List (AnchorRow F) → List (List (AnchorRow F))) (cut : List (CarryRow F Sh) → List (List (CarryRow F Sh)))
  (first : ℕ) (hidden : X → Prop) (b : Bool) (A : Attacker X Key S F Sh C P Sd V N)

theorem sup_law (x : Arg X S F Sd) : ∀ u ∈ (argLaw x).support, sup x u := fun u h => by
  cases x <;> (obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h; exact ⟨v, rfl⟩)
abbrev below := W hidden (flat (C := C) (Sd := Sd) (N := N) c Γ ν (Labelling.plan false N False) (Transparency.sim Γ False))
/-- The value of a program on the back. -/
def val (B : Below X Key S F Sh C P Sd V N α) (φ : α → ℝ≥0∞) : ℝ≥0∞ := out (below c Γ ν hidden) B
  (((Labelling.Held.empty, Γ.start, Γ.first, []), (fun _ => none, fun _ => none), fun _ => none), fun _ => none) φ
variable (h0 : ∀ z, Γ.set Γ.start z = none)
include h0
theorem ideal_val {B : Below X Key S F Sh C P Sd V N Prop} (hB : (orderB Key V hidden).Keeps (fun _ _ => True) B ([], [])) :
    out (orc ν) ((labelling c.E).allIdeal Γ B) ((fun _ => none, fun _ => none), fun _ => none) ind = val c Γ ν hidden B ind := by
  rw [val, ← flat_W c Γ ν _ _ hidden Labelling.plan_last hB, flat, ← out_serve, out_map]
  exact ((labelling c.E).allIdeal_twin Γ h0 B).mean_eq _ (fun _ _ _ e => by rw [e]) _
omit h0
theorem pr_eq (p : World (Pubs (Ora.Ans S F C P Sd) (Arg X S F Sd) (F ⊕ F)) V Prop) :
    (world ν).Pr p = (out (orc ν) p ((fun _ => none, fun _ => none), fun _ => none) ind).toReal := by rw [world_eq, Random.pr_world]
/-- The game in which the first `i` counted entries are random. -/
def hop (i : ℕ) : ℝ :=
  (val c Γ ν hidden (Prod.fst <$> (run c dig le cutA cut first hidden b A).serve (gen c (hyb c i)) (0, [])) ind).toReal
def ends : ℝ≥0∞ := val c Γ ν hidden (Prod.fst <$> (run c dig le cutA cut first hidden b A).serve (loose c) []) ind
include h0
theorem abs_sub_ends {m} (hm : Law.Calls (· matches .inr (_, true, true, _)) (run c dig le cutA cut first hidden b A) m) :
    |(world ν).Pr ((labelling c.E).allIdeal Γ (sealed c (run c dig le cutA cut first hidden b A))) -
      (ends c Γ ν dig le cutA cut first hidden b A).toReal| =
    dist (hop c Γ ν dig le cutA cut first hidden b A 0) (hop c Γ ν dig le cutA cut first hidden b A m) := by
  rw [Real.dist_eq, pr_eq, ideal_val c Γ ν hidden h0 (keeps_sealed c _ (run_once c dig le cutA cut first A) ⟨fun _ => id, fun _ => id⟩)]
  congr 3
  · conv_lhs => rw [← wipe_run c dig le cutA cut first hidden A]
    exact sealed_gen ..
  · simp only [ends, val, out_serve]; exact (gen_loose c _ _ _ m m 0 _ _ hm (by simp)).symm
omit h0
theorem fours_unif : fours (fun _ => unif (Fin 4 → F)) = unif (Fin 4 → F × F) := ext_mean fun ψ => by
  rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow _ (fun _ => F) fun _ => F).symm, mean_unif_prod]
  simp only [fours, mean_bind, mean_map]; rfl
theorem fours_keyed (hc : (unif F).map c.cut = unif Key) : fours (keyed c) = newPairs (fun k => c.E k) 4 := ext_mean fun ψ => by
  simp only [fours, keyed, newPairs, ← hc, mean_bind, mean_map]; exact mean_comm ..
theorem each_unif {Q σ : Type} {R : Q → Type} (h : Host R σ) [Fintype β] [Nonempty β] (s : σ) : ∀ (n : ℕ) (ψ : _ → ℝ≥0∞),
    mean (lawWith h (each n fun _ => sample (unif β)) s) ψ = mean (unif (Fin n → β)) fun v => ψ (v, s)
  | 0, ψ => by rw [each_zero, mean_lawWith_pure, ← mean_const (unif (Fin 0 → β)) (ψ _)]; exact mean_congr _ fun _ _ => by congr!
  | n + 1, ψ => by
    rw [← mean_unif_congr (Fin.consEquiv fun _ => β), mean_unif_prod]
    simp only [each_succ, mean_lawWith_seq, mean_lawWith_sample, each_unif h s n, mean_lawWith_pure]; rfl
include h0
theorem planted_val (i κ) : mean (fours κ) (fun w => out (orc ν) ((labelling c.E).allIdeal Γ
      (planted c i w (run c dig le cutA cut first hidden b A))) ((fun _ => none, fun _ => none), fun _ => none) ind) =
    val c Γ ν hidden (Prod.fst <$> (run c dig le cutA cut first hidden b A).serve (gen c (mix c i κ)) (0, [])) ind := by
  conv_lhs => rw [← wipe_run c dig le cutA cut first hidden A]
  simp only [planted_wipe, ideal_val c Γ ν hidden h0 (keeps_plant c i _ (run_once c dig le cutA cut first A)), val, out_serve]
  exact plant_gen hidden _ c _ _ i κ 0 [] _ (Nat.zero_le _) fun _ _ => rfl
theorem step_eq (hc : (unif F).map c.cut = unif Key) (i) :
    dist (hop c Γ ν dig le cutA cut first hidden b A i) (hop c Γ ν dig le cutA cut first hidden b A (i + 1)) =
    |weakPrf (world ν) (fun k => c.E k) (sealer c Γ i (run c dig le cutA cut first hidden b A))| := by
  rw [Real.dist_eq, hop, hop, ← mix_keyed, ← mix_unif, ← planted_val c Γ ν dig le cutA cut first hidden b A h0,
    ← planted_val c Γ ν dig le cutA cut first hidden b A h0, fours_keyed c hc, fours_unif, weakPrf, pr_eq, pr_eq]
  simp only [sealer, via_bind, via_each, via_call, left, via_via, via_self, out_seq, mean_lawWith_sample, each_map, mean_lawWith_map, each_unif,
    newPairs, mean_bind, mean_map]
theorem many_eq (hc : (unif F).map c.cut = unif Key) (m) :
    dist (hop c Γ ν dig le cutA cut first hidden b A 0) (hop c Γ ν dig le cutA cut first hidden b A m) =
    |manyWeak (world ν) (fun k => c.E k) (sealerAll c Γ m (run c dig le cutA cut first hidden b A))| := by
  have key κ : out (orc ν) ((sealerAll c Γ m (run c dig le cutA cut first hidden b A)).via fun | .inl c => call c | .inr _ => sample (fours κ))
      ((fun _ => none, fun _ => none), fun _ => none) ind =
      val c Γ ν hidden (Prod.fst <$> (run c dig le cutA cut first hidden b A).serve (gen c (upto c m κ)) (0, [])) ind := by
    have loop (μ : PMF (Fin 4 → F × F)) (m : ℕ) (s) (ψ : _ → ℝ≥0∞) :
        mean (lawWith (orc (X := X) (S := S) (F := F) (C := C) (P := P) (Sd := Sd) ν) ((List.replicate m ()).mapM fun _ => sample μ) s) ψ =
        mean (many μ m) fun ws => ψ (ws, s) := by
      induction m generalizing ψ with
      | zero => simp [many]
      | succ m ih => simp [List.replicate_succ, many, mean_lawWith_seq, mean_lawWith_sample, mean_lawWith_map, ih]
    simp only [sealerAll, via_bind, via_mapM, via_call, left, via_via, via_self, out_seq, loop]
    conv_lhs => rw [← wipe_run c dig le cutA cut first hidden A]
    simp only [plantedAll_wipe, ideal_val c Γ ν hidden h0 (keeps_sowAll c _ (run_once c dig le cutA cut first A)), val, out_serve]
    exact sowAll_gen hidden _ c _ _ m κ 0 [] _ _ fun _ _ => ⟨rfl, rfl⟩
  rw [Real.dist_eq, manyWeak, pr_eq, pr_eq, ← fours_keyed c hc, ← fours_unif, hop, hop,
    ← show upto c m (keyed c) = hyb c 0 from funext fun n => by simp [upto, hyb], ← key,
    ← show upto c m (fun _ => unif _) = hyb c m from rfl, ← key]
  congr 6 <;> (funext x; cases x <;> rfl)
omit h0
theorem last_step (set : Setting F Sh) {a q'} (hq : A.Fits a q') :
    |(ends c Γ ν dig le cutA cut first hidden false A).toReal - (ends c Γ ν dig le cutA cut first hidden true A).toReal| ≤
    2 * (a * N) * (q' + a * N) / Fintype.card F := by
  let H := under (below (X := X) (C := C) (Sd := Sd) (N := N) c Γ ν hidden) (loose c)
  let S' : Server X Key S F Sh C P Sd V N Prop := back' (.pub 0 (first ≤ 0)) >>= fun p : Pub S F =>
    Prod.fst <$> A.serve (sim c dig le cutA cut first hidden (c.cut 0)) ⟨0, p, [], [], fun _ => [], false⟩
  have N1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.pos_of_neZero N)
  have e : a + (N - 1) * a = a * N := by rw [← N1, Nat.add_sub_cancel]; ring
  have key b (φ : Prop → ℝ≥0∞) (h1 : ∀ r, φ r ≤ 1) u (hu : u.1 = []) : out H (run c dig le cutA cut first hidden b A) u φ ≤
      out H S' u φ + (a * N : ℕ) * ((q' + a * N : ℕ) / Fintype.card F) := by
    simp only [run, S', out_seq]; rw [← mean_add_const]
    refine mean_mono _ fun r hr => ?_
    have s : r.2.1 = [] := ((nice_loose c Γ ν _ _ hidden).grow (.inl (.pub ..)) u r (by rwa [back', lawWith_call] at hr)).trans hu
    have := last_run c dig le cutA cut (b := b) (first := first) (H := H) (nice_loose c Γ ν _ _ hidden) set a (q' + a * N) h1 A a q' []
      (fun _ => ⟨0, r.1, [], [], fun _ => [], false⟩) ⟨0, r.1, [], [], fun _ => [], false⟩ r.2 hq.1 hq.2
      (fun _ => ⟨by simp [Desk.blank], ⟨.nil, rfl, by simp⟩, by simp⟩) (by simp) (by simp [s, Desk.left, add_assoc, e])
    simpa [Desk.left, e] using this
  have real b : |(ends c Γ ν dig le cutA cut first hidden b A).toReal - (out H S' ([], ((Labelling.Held.empty, Γ.start, Γ.first, []),
      (fun _ => none, fun _ => none), fun _ => none), fun _ => none) ind).toReal| ≤ (a * N) * (q' + a * N) / Fintype.card F := by
    rw [ends, val, out_serve]
    generalize hu : (([] : List (Pk S F × F)), _) = u
    have top : ((a * N : ℕ) * ((q' + a * N : ℕ) / Fintype.card F) : ℝ≥0∞) ≠ ⊤ := by finiteness [Fintype.card_ne_zero (α := F)]
    have k φ (h1 : ∀ r, φ r ≤ 1) := toReal_le_add (mean_ne_top _ fun _ => h1 _) top (key b φ h1 u (by rw [← hu]))
    have sum (p : Server X Key S F Sh C P Sd V N Prop) : (out H p u ind).toReal + (out H p u fun r => ind ¬ r).toReal = 1 := by
      rw [out, out, ← ENNReal.toReal_add (mean_ne_top _ fun _ => ind_le_one _) (mean_ne_top _ fun _ => ind_le_one _)]
      exact (congrArg _ (mean_ind_add_not (lawWith H p u) Prod.fst)).trans ENNReal.toReal_one
    have k₁ := k ind ind_le_one
    have k₂ := k (fun r => ind ¬ r) fun _ => ind_le_one _
    have := sum S'; have := sum (run c dig le cutA cut first hidden b A)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ← mul_div_assoc] at k₁ k₂
    push_cast at k₁ k₂
    change |(out H _ u ind).toReal - _| ≤ _
    simp only [out] at *
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have := real false; have := real true
  rw [abs_le] at *
  rw [mul_assoc, mul_div_assoc]
  constructor <;> linarith [this.1, this.2]
end Vrf.Transparency.Anchored
