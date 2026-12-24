import Vrf.Qrom.Proof.Normal.Plan
import Vrf.Math.Tables
import Quantum.Puncture.Proof.More
import Common.OracleGames.Proof.Relabel
/-! # Mixtures of tables, and the overlay of H′ -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function MeasureTheory Vrf.Math
open Quantum (Still Mixture Tabled)
open Common hiding right
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {E : Env Q R}

/-- The table that a still environment holds in a state. -/
def held (hs : Still all E.answer) (s : E.σ) (x : Q) : R x := (hs x s rfl).choose
theorem lawWith_held (hs : Still all E.answer) (s : E.σ) (p : Prog Q R α) :
    lawWith E.answer p s = (fixed (held hs s) p).map (·, s) := by
  induction p with
  | ret a => simp only [lawWith, fixed, PMF.pure_map]
  | draw p f ih => simp only [lawWith, fixed, ih, PMF.map_bind]
  | ask x f ih => rw [lawWith, (hs x s rfl).choose_spec, PMF.pure_bind]; exact ih _
theorem mean_held (hs : Still all E.answer) (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    mean (E.law p) φ = mean E.start fun s => mean (fixed (held hs s) p) φ := by
  simp only [Env.mean_law, lawWith_held hs, mean_map]
theorem mean_mix (M : Mixture E all) (p : Prog Q R α) (φ : α → ℝ≥0∞) :
    mean (E.law p) φ = ∫⁻ ω, mean ((M.part ω).law p) φ ∂M.μ := M.mean α p φ
/-- Bounds on means at fixed tables hold in mixtures. -/
theorem mix_le {γ : Type} (hE : Tabled E all) {p : Prog Q R α} {p' : Prog Q R β} {p'' : Prog Q R γ} {φ φ' φ''} {c : ℝ≥0∞}
    (h : ∀ g, mean (fixed g p) φ ≤ mean (fixed g p') φ' + mean (fixed g p'') φ'' + c) :
    mean (E.law p) φ ≤ mean (E.law p') φ' + mean (E.law p'') φ'' + c := by
  obtain ⟨M⟩ := hE
  have two : Quantum.Puncture.IsMean fun E : Env Q R => mean (E.law p') φ' + mean (E.law p'') φ'' :=
    Quantum.Puncture.IsMean.add ⟨_, p', φ', fun _ => rfl⟩ ⟨_, p'', φ'', fun _ => rfl⟩
  have one : c = ∫⁻ _, c ∂M.μ := by simp
  rw [mean_mix M, two.mix M, one, ← lintegral_add_right _ measurable_const]
  refine lintegral_mono fun ω => ?_
  simp only [mean_held (M.still ω)]
  rw [← mean_add, ← mean_add_const]
  exact mean_mono _ fun s _ => h _
theorem mix_eq (hE : Tabled E all) {p p' : Prog Q R α} (h : ∀ g, fixed g p = fixed g p') : E.law p = E.law p' := by
  obtain ⟨M⟩ := hE
  exact ext_mean fun φ => by simp only [mean_mix M, mean_held (M.still _), h]
theorem mix_pr (hE : Tabled E all) {p p' p'' : Prog Q R Prop} {c : ℝ≥0∞}
    (h : ∀ g, fixed g p True ≤ fixed g p' True + fixed g p'' True + c) : E.law p True ≤ E.law p' True + E.law p'' True + c := by
  simp only [← mean_ind_true] at h ⊢; exact mix_le hE h

/-! ## A random oracle beside a mixture -/
theorem aemeasurable_part (M : Mixture E all) (p : Prog Q R Prop) : AEMeasurable (fun ω => mean ((M.part ω).law p) ind) M.μ := by
  obtain ⟨f, mf, lf, ef⟩ := exists_measurable_le_lintegral_eq M.μ fun ω => mean ((M.part ω).law p) ind
  obtain ⟨f', mf', lf', ef'⟩ := exists_measurable_le_lintegral_eq M.μ fun ω => mean ((M.part ω).law p) fun a => ind (¬ a)
  have one (ω) := mean_ind_add_not ((M.part ω).law p) id
  have sum : ∫⁻ ω, f ω + f' ω ∂M.μ = ∫⁻ _, 1 ∂M.μ := by
    rw [lintegral_add_left mf, ← ef, ← ef', ← mean_mix, ← mean_mix]; simpa using mean_ind_add_not (E.law p) id
  have le (ω) : f ω + f' ω ≤ 1 := (add_le_add (lf ω) (lf' ω)).trans (one ω).le
  have := ae_eq_of_ae_le_of_lintegral_le (.of_forall le) (by rw [sum]; simp) aemeasurable_const sum.ge
  refine ⟨f, mf, this.mono fun ω e => le_antisymm ?_ (lf ω)⟩
  have : mean ((M.part ω).law p) ind + f' ω ≤ f ω + f' ω := (add_le_add le_rfl (lf' ω)).trans ((one ω).le.trans e.ge)
  exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top (mean_ind_ne_top _ _) (lf' ω))).1 this
theorem mean_tsum {ι : Type} (μ : PMF α) (g : ι → α → ℝ≥0∞) : mean μ (fun ω => ∑' i, g i ω) = ∑' i, mean μ (g i) := by
  unfold mean; simp only [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem sum_support (q : PMF α) (F : α → ℝ≥0∞) : mean q F = ∑' b : q.support, q b * F b :=
  (tsum_subtype_eq_of_support_subset (s := q.support) (f := fun b => q b * F b) fun b h e => h (by simp [e])).symm
theorem sum_at (S : Set α) {a : α} (h : a ∈ S) (F : α → ℝ≥0∞) : F a = ∑' b : S, ind (a = b) * F b := by
  rw [tsum_eq_single ⟨a, h⟩ fun b e => by rw [ind_neg fun e' => e (Subtype.ext e'.symm), zero_mul], ind_pos rfl, one_mul]
theorem aemeasurable_join (M : Mixture E all) {Ω : Type} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    {ν : (z : Z) → PMF (V z)} (val : Ω → (z : Z) → V z) (hv : ∀ g z, val g z ∈ (ν z).support)
    (mv : ∀ z v, Measurable fun g => ind (val g z = v)) (p : Prog _ (Two R V) α) (φ : α → ℝ≥0∞) (c : Prog Q R Prop) (hc : NoDraw c) :
    AEMeasurable (fun u : M.Ω × Ω => mean (M.part u.1).start fun s => ind (Hop.eval (held (M.still u.1) s) c) *
      mean (fixed (Math.join (held (M.still u.1) s) (val u.2)) p) φ) (M.μ.prod π) := by
  have ev (ω) (c : Prog Q R Prop) (hc : NoDraw c) : mean ((M.part ω).law c) ind =
      mean (M.part ω).start fun s => ind (Hop.eval (held (M.still ω) s) c) := by
    simp only [mean_held (M.still ω), Hop.fixed_eval _ hc, mean_pure]
  induction p generalizing c with
  | ret a =>
    simp only [fixed, mean_pure, mean_mul_const, ← ev _ c hc]
    exact ((aemeasurable_part M c).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul_const _
  | draw q k ih =>
    have := q.support_countable.to_subtype
    simp only [fixed, mean_bind, sum_support q, ← ENNReal.tsum_mul_left, mean_tsum, mul_left_comm _ (q _), mean_mul]
    exact AEMeasurable.tsum fun b => (ih b c hc).const_mul _
  | ask x k ih =>
    rcases x with x | z
    · let S := (E.law (call x)).support
      have := (E.law (call x)).support_countable.to_subtype
      have z : ∀ᵐ ω ∂M.μ, mean ((M.part ω).law ((· ∉ S) <$> call x)) ind = 0 := by
        refine (lintegral_eq_zero_iff' (aemeasurable_part M _)).1 ?_
        rw [← mean_mix, Env.law_map, mean_map]; exact (mean_ind_eq_zero ..).2 fun a h e => e h
      refine (AEMeasurable.tsum (L := .unconditional _) fun r : S => ih r (call x >>= fun a => (a = r ∧ ·) <$> c)
        fun _ => Hop.noDraw_map _ hc).congr ((Measure.quasiMeasurePreserving_fst.ae z).mono fun u e => ?_)
      rw [ev _ _ (Hop.noDraw_map _ (Hop.noDraw_call x)), mean_ind_eq_zero] at e
      simp only [← mean_tsum]
      refine mean_congr _ fun s hs => ?_
      have m : held (M.still u.1) s x ∈ S := by simpa using e s hs
      simp only [Hop.eval_bind, Hop.eval_map, Hop.eval_call, ind_and, mul_assoc]
      exact (sum_at S m fun r => _ * mean (fixed _ (k r)) φ).symm
    · have := (ν z).support_countable.to_subtype
      refine (AEMeasurable.tsum (L := .unconditional _) fun v : (ν z).support => ((mv z v).comp measurable_snd).aemeasurable.mul (ih v c hc)).congr
        (.of_forall fun u => ?_)
      refine Eq.trans (tsum_congr fun v => (mean_mul ..).symm) ((mean_tsum ..).symm.trans ?_)
      exact mean_congr _ fun s _ => (sum_at _ (hv u.2 z) fun r => _ * mean (fixed _ (k r)) φ).symm
theorem tabled_beside (hE : Tabled E all) (ν : (z : Z) → PMF (V z)) : Tabled (beside E (.random ν)) all := by
  obtain ⟨M⟩ := hE
  obtain ⟨Ω, m, π, one, val, hv, law⟩ := Quantum.Hiding.tables Z V ν
  have mv (z v) : Measurable fun g => ind (val g z = v) := by
    simpa only [fixed_call, avg_pure] using (law _ (call z) fun a => ind (a = v)).1
  let part (u : M.Ω × Ω) : Env _ (Two R V) := ⟨_, (M.part u.1).start, fun x s => .pure (Math.join (held (M.still u.1) s) (val u.2) x, s)⟩
  have still (u) : Still all (part u).answer := fun _ _ _ => ⟨_, rfl⟩
  have hd (u s) : held (still u) s = Math.join (held (M.still u.1) s) (val u.2) := funext fun x => by
    have := congrArg PMF.support (still u x s rfl).choose_spec
    simp only [part, PMF.support_pure, Set.singleton_eq_singleton_iff, Prod.mk.injEq, and_true] at this
    exact this.symm
  refine ⟨{ Ω := M.Ω × Ω, μ := M.μ.prod π, part := part, still := still, mean := fun α p φ => ?_ }⟩
  have meas := aemeasurable_join M π val hv mv p φ (pure True) trivial
  simp only [Hop.eval_pure, ind_true, one_mul] at meas
  change mean _ φ = ∫⁻ u, mean _ φ ∂_
  simp only [mean_held (still _), hd]
  rw [law_beside, mean_mix M, lintegral_prod _ meas]
  refine lintegral_congr fun ω => ?_
  have := (M.part ω).start.support_countable.to_subtype
  have ms (g) : Measurable fun u => mean (fixed (Math.join g (val u)) p) φ := by
    simpa only [fixed_fill, avg_eq_mean] using (law _ (p.via (Math.fill g)) φ).1
  simp only [mean_held (M.still ω), sum_support (M.part ω).start]
  rw [lintegral_tsum fun s : (M.part ω).start.support => ((ms (held (M.still ω) s)).const_mul _).aemeasurable]
  refine tsum_congr fun s => ?_
  rw [lintegral_const_mul _ (ms _), fixed_aside, Env.law_random]
  simpa only [fixed_fill, avg_eq_mean] using congrArg _ (law _ (p.via (Math.fill _)) φ).2
theorem tabling : Tabling := fun _ _ _ _ _ E ν => ⟨law_beside E ν, fun hE => ⟨tabled_beside hE ν, fun _ _ => mix_eq hE,
  fun p p' p'' c hc h => by
    have t (p : PMF Prop) := p.apply_ne_top True
    have := toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨t _, t _⟩) hc (mix_pr hE (p := p) (p' := p') (p'' := p'') fun g => by
      rw [← ENNReal.ofReal_toReal (t (fixed g p)), ← ENNReal.ofReal_toReal (t (fixed g p')), ← ENNReal.ofReal_toReal (t (fixed g p'')),
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ← ENNReal.ofReal_add (by positivity) hc]
      exact ENNReal.ofReal_le_ofReal (h g))
    rwa [ENNReal.toReal_add (t _) (t _)] at this⟩⟩

/-! ## The overlay -/
theorem via_noDraw {Q' : Type} {R' : Q' → Type} (g : (x : Q) → R x) {p : Prog Q R α} (h : NoDraw p) :
    p.via (fun x => (pure (g x) : Prog Q' R' _)) = pure (Hop.eval g p) := by
  induction p with
  | ret a => rfl
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem left_fill {Z : Type} {V : Z → Type} (g : (x : Q) → R x) (p : Prog Q R α) :
    (left p).via (Math.fill (R' := V) g) = p.via fun x => pure (g x) := via_via ..
theorem right_fill {Z : Type} {V : Z → Type} (g : (x : Q) → R x) (p : Prog Z V α) : (right p).via (Math.fill g) = p :=
  (via_via ..).trans (via_self p)
/-- A random oracle read through a one-to-one map of points. -/
theorem lazy_via {P P' Y : Type} (μ : PMF Y) {e : P → P'} (he : Injective e) (p : Prog P (fun _ => Y) α) :
    (Env.random fun _ => μ).law (p.via fun z => call (R := fun _ => Y) (e z)) = (Env.random fun _ => μ).law p := by
  rw [Env.law_random, Env.law_random, ← lazy_renamed (ν' := fun _ => μ) (m := fun _ => id) he (fun _ => PMF.map_id _) p (fun _ => none)
    (fun _ => none) fun _ => rfl, renamed]
  exact congrArg (lazy _ · _) (by simpa using (congrArg (Prod.fst <$> ·) (serve_still (fun z => call (R := fun _ => Y) (e z)) p ())).symm)
/-- The point of the two tables that answers H′ at z. -/
def spot {J O En : Type} (own : J → Option En) (v : En → Option O) (z : J × O) : (J × O) ⊕ En :=
  (own z.1).elim (.inl z) fun e => if v e = some z.2 then .inr e else .inl z
theorem spot_injective {J O En : Type} {own : J → Option En} (v : En → Option O)
    (h : ∀ j j' e, own j = some e → own j' = some e → j = j') : Injective (spot own v) := fun z z' e => by
  unfold spot at e
  cases a : own z.1 <;> cases a' : own z'.1 <;> simp only [a, a', Option.elim] at e <;> try split_ifs at e 
  all_goals first | exact Sum.inl.inj e | skip
  rename_i b b'
  obtain rfl := Sum.inr.inj e
  exact Prod.ext (h _ _ _ a a') (Option.some.inj (b.symm.trans b'))
theorem overlaid : Overlay := fun Z J O En Y α V own val μ p g h hv => by
  rw [fixed_aside, fixed_aside, ← lazy_via μ (spot_injective (fun e => Hop.eval g (val e)) h), via_via, via_via]
  congr 2; funext c
  rcases c with x | z
  · rfl
  · refine (via_call ..).trans ?_
    simp only [overlay, spot]
    cases own z.1 with
    | none => rfl
    | some e => simp only [Option.elim, via_bind, left_fill, via_noDraw g (hv e), pure_bind]; split_ifs <;> rfl
end Vrf.Qrom.Normal
