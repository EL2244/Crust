import Common.Tools.OracleTable
import Common.Hops.Proof.LawVia
import Common.Hops.Proof.Basic
import Quantum.Lift.Proof.Layers
import Vrf.Core.Statement.Laws
/-! # Environments: sides, tables and means -/
noncomputable section
namespace Vrf.Core.Proof
open Classical Common MeasureTheory Finset
open Quantum (Tabled Mixture Still)
open scoped ENNReal
variable {Q Q' Z Ω α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem up_self {ι : Type} {W : ι → Type} {d : DecidableEq ι} {f : (i : ι) → W i} {a : ι} {v : W a} :
    @Function.update _ _ d f a v a = v := Function.update_self ..
theorem up_ne {ι : Type} {W : ι → Type} {d : DecidableEq ι} {f : (i : ι) → W i} {a b : ι} {v : W a} (h : b ≠ a) :
    @Function.update _ _ d f a v b = f b := Function.update_of_ne h ..

/-! ## Sides -/
/-- The host of `beside`, on pairs of states. -/
def both' (E : Env Q R) (E' : Env Q' R') : (x : Q ⊕ Q') → E.σ × E'.σ → PMF (Two R R' x × E.σ × E'.σ) := (beside E E').answer
theorem lawWith_left (E : Env Q R) (E' : Env Q' R') (p : Prog Q R α) (s : E.σ) (t : E'.σ) :
    lawWith (both' E E') (left p) (s, t) = (lawWith E.answer p s).map fun r => (r.1, r.2, t) := by
  induction p generalizing s with
  | ret a => symm; apply PMF.pure_map
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (PMF.bind_map _ _ _).trans (.trans ?_ (PMF.map_bind ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem lawWith_right (E : Env Q R) (E' : Env Q' R') (p : Prog Q' R' α) (s : E.σ) (t : E'.σ) :
    lawWith (both' E E') (right p) (s, t) = (lawWith E'.answer p t).map fun r => (r.1, s, r.2) := by
  induction p generalizing t with
  | ret a => symm; apply PMF.pure_map
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b t)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine (PMF.bind_map _ _ _).trans (.trans ?_ (PMF.map_bind ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem mean_beside (E : Env Q R) (E' : Env Q' R') (p : Prog (Q ⊕ Q') (Two R R') α) (φ : α → ℝ≥0∞) :
    mean ((beside E E').law p) φ = mean E.start fun s => mean E'.start fun t =>
      mean (lawWith (both' E E') p (s, t)) fun r => φ r.1 := by
  rw [Env.mean_law]; exact (mean_bind _ _ _).trans (congrArg _ (funext fun s => mean_map _ _ _))
theorem law_left (E : Env Q R) (E' : Env Q' R') (p : Prog Q R α) : (beside E E').law (left p) = E.law p :=
  ext_mean fun φ => by rw [mean_beside]; simp only [lawWith_left, mean_map, mean_const, Env.mean_law]
theorem law_right (E : Env Q R) (E' : Env Q' R') (p : Prog Q' R' α) : (beside E E').law (right p) = E'.law p :=
  ext_mean fun φ => by rw [mean_beside]; simp only [lawWith_right, mean_map, mean_const, Env.mean_law]
theorem law_aside (E : Env Q R) (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) :
    E.law (aside ν p) = (beside E (.random ν)).law p := ext_mean fun φ => by
  rw [mean_beside, aside, Env.law_serve, Env.mean_law]
  refine (mean_map _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine .trans ?_ (mean_pure _ _).symm
  have := lawWith_abs (h := under E.answer (keeps ν)) Prod.swap (h' := both' E (.random ν)) (fun x u => by
    rcases x with x | z
    · simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · show _ = PMF.map _ (ro ν z u.1)
      rcases e : u.1 z with _ | v
      · simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp, ro_none ν e]; exact .trans (by rfl) (PMF.map_comp _ _ _).symm
      · simp only [under, keeps, e, lawWith_pure, PMF.pure_map, ro_some ν e]; symm; apply PMF.pure_map) p (fun _ => none, s)
  exact .trans (mean_map _ (fun r : α × Tab V × E.σ => (r.1, r.2.swap)) fun r => φ r.1).symm (congrArg (mean · _) this)
theorem law_via (E : Env Q R) (h : (x : Q') → Prog Q R (R' x)) (p : Prog Q' R' α) : E.law (p.via h) = (read E h).law p := by
  simp only [Env.law, lawWith_via]; rfl
theorem calls_left {m : Q ⊕ Q' → Bool} {n} {p : Prog Q R α} : Law.Calls m (left (R' := R') p) n ↔ Law.Calls (m ∘ .inl) p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem calls_right {m : Q ⊕ Q' → Bool} {n} {p : Prog Q' R' α} : Law.Calls m (right (R := R) p) n ↔ Law.Calls (m ∘ .inr) p n := by
  induction p generalizing n with
  | ret a => rfl
  | draw l k ih => exact forall₂_congr fun b _ => ih b
  | ask x k ih => exact and_congr_right fun _ => forall_congr' fun r => ih r
theorem sides : Laws.Sides := fun _ _ _ _ _ E =>
  ⟨fun E' => ⟨law_left E E', law_right E E'⟩, law_aside E, law_via E, fun _ _ => ⟨fun _ => calls_left, fun _ => calls_right⟩⟩

/-! ## Whole environments -/
theorem lawWith_fixedAt {h : (x : Q) → σ → PMF (R x × σ)} {g : (x : Q) → R x} {s : σ} (e : ∀ x, h x s = .pure (g x, s))
    (p : Prog Q R α) : lawWith h p s = (fixed g p).map (·, s) := by
  induction p with
  | ret a => symm; apply PMF.pure_map
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => rw [lawWith, e, PMF.pure_bind]; exact ih _
theorem law_table (ω : PMF Ω) (g : Ω → (x : Q) → R x) (p : Prog Q R α) : (table ω g).law p = ω.bind fun w => fixed (g w) p := by
  refine congrArg ω.bind (funext fun w => ?_)
  rw [lawWith_fixedAt (g := g w) (fun _ => rfl), PMF.map_comp]; exact PMF.map_id _
theorem law_via_pure (E : Env Q' R') (g : (x : Q) → R x) (p : Prog Q R α) : E.law (p.via fun x => pure (g x)) = fixed g p := by
  rw [law_via, ← PMF.bind_const E.start (fixed g p)]; exact law_table E.start (fun _ => g) p
theorem fixed_via (g : (z : Z) → V z) {h : (x : Q) → Prog Z V (R x)} (hh : ∀ x, NoDraw (h x)) (p : Prog Q R α) :
    fixed g (p.via h) = fixed (fun x => Hop.eval g (h x)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact (Hop.fixed_bind g _ _).trans (by rw [Hop.fixed_eval g (hh x), PMF.pure_bind]; exact ih _)
theorem whole_table (ω : PMF Ω) (g : Ω → (x : Q) → R x) : Whole (table ω g) :=
  ⟨Ω, Empty, fun _ => Unit, ω, fun _ => .pure (), fun w x => pure (g w x), fun _ _ => trivial, fun _ p => by
    simp only [law_table, law_via_pure]⟩
theorem whole_random (ν : (x : Q) → PMF (R x)) : Whole (.random ν) :=
  ⟨Unit, Q, R, .pure (), ν, fun _ => call, fun _ _ _ => trivial, fun _ p => by rw [PMF.pure_bind, via_self]⟩
theorem whole_read {E : Env Q R} (hE : Whole E) {h : (x : Q') → Prog Q R (R' x)} (hh : ∀ x, NoDraw (h x)) : Whole (read E h) := by
  obtain ⟨Ω, Z, V, ω, ν, r, nd, e⟩ := hE
  exact ⟨Ω, Z, V, ω, ν, fun w x => (h x).via (r w), fun w x => Hop.noDraw_via (hh x) (nd w), fun _ p => by
    simp only [← law_via, e, via_via]⟩
theorem whole_tabled {E : Env Q R} (hE : Whole E) (o : Q → Bool) : Tabled E o := by
  obtain ⟨Ω, Z, V, ω, ν, r, nd, e⟩ := hE
  obtain ⟨Ω', m, μ, one, val, -, law⟩ := Quantum.Hiding.tables Z V ν
  refine ⟨{ Ω := Ω', μ := μ, part := fun g => table ω fun w x => Hop.eval (val g) (r w x), still := fun g x w _ => ⟨_, rfl⟩
            mean := fun α p φ => ?_ }⟩
  simp only [e, law_table, tsum_bind_mul, Env.law_random, ← fixed_via _ (nd _), tsum_support ω]
  have := ω.support_countable.to_subtype
  refine .trans ?_ (lintegral_tsum fun w : ω.support => (((law α (p.via (r w)) φ).1).const_mul _).aemeasurable).symm
  exact tsum_congr fun w => by rw [lintegral_const_mul _ (law α (p.via (r w)) φ).1, ← (law α (p.via (r w)) φ).2]; rfl
/-- The second environment as draws of a program. -/
def inline (E' : Env Q' R') (p : Prog (Q ⊕ Q') (Two R R') α) : Prog Q R α := sample E'.start >>= fun t => Prod.fst <$> p.serve
  (fun | .inl x, t => (·, t) <$> call x | .inr x, t => sample (E'.answer x t)) t
theorem law_inline (E : Env Q R) (E' : Env Q' R') (p : Prog (Q ⊕ Q') (Two R R') α) : E.law (inline E' p) = (beside E E').law p :=
  ext_mean fun φ => by
  rw [mean_beside, mean_comm, inline, Env.law_sample_seq, mean_bind]
  refine congrArg _ (funext fun t => ?_)
  rw [Env.law_serve, Env.mean_law]
  refine (mean_map _ _ _).trans (congrArg _ (funext fun s => ?_))
  have := lawWith_abs (h := under E.answer fun | .inl x, t => (·, t) <$> call x | .inr x, t => sample (E'.answer x t)) Prod.swap
    (h' := both' E E') (fun x u => by
    rcases x with x | z
    · simp only [under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    · simp only [under, lawWith_sample, PMF.map_comp]; rfl) p (t, s)
  exact .trans (mean_map _ (fun r : α × E'.σ × E.σ => (r.1, r.2.swap)) fun r => φ r.1).symm (congrArg (mean · _) this)
/-- Routines on the first side alone. -/
def onLeft (h : (x : Q) → Prog Z V (R x)) : (x : Q ⊕ Q') → Prog (Z ⊕ Q') (Two V R') (Two R R' x)
  | .inl x => left (h x) | .inr x => call (R := Two V R') (.inr x)
theorem inline_via (E' : Env Q' R') (h : (x : Q) → Prog Z V (R x)) (p : Prog (Q ⊕ Q') (Two R R') α) :
    (inline E' p).via h = inline E' (p.via (onLeft h)) := by
  simp only [inline, via_bind, via_sample, via_map, via_serve, serve_via]
  congr 1; funext t; congr 2; funext x t
  rcases x with x | x
  · simp only [onLeft, left, serve_via, serve_call, via_map, via_call, serve_still, via_self]
  · simp only [onLeft, serve_call, via_sample]
def swap : (x : Q ⊕ Q') → Prog (Q' ⊕ Q) (Two R' R) (Two R R' x)
  | .inl x => call (R := Two R' R) (.inr x) | .inr x => call (R := Two R' R) (.inl x)
theorem law_swap (E : Env Q R) (E' : Env Q' R') (p : Prog (Q ⊕ Q') (Two R R') α) :
    (beside E E').law p = (beside E' E).law (p.via swap) := ext_mean fun φ => by
  rw [mean_beside, mean_beside, mean_comm]
  refine congrArg _ (funext fun t => congrArg _ (funext fun s => ?_))
  rw [lawWith_via]
  have := lawWith_abs (h := both' E E') Prod.swap (h' := fun x t => lawWith (both' E' E) (swap x) t) (fun x u => by
    rcases x with x | x <;> simp only [swap, lawWith_call] <;> exact PMF.map_comp _ _ _) p (s, t)
  exact .trans (mean_map _ (fun r : α × E.σ × E'.σ => (r.1, r.2.swap)) fun r => φ r.1).symm (congrArg (mean · _) this)
def twoLaws {Z' : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z)
  | .inl z => ν z | .inr z => ν' z
abbrev dec (ι : Type) : DecidableEq ι := fun a b => propDecidable (a = b)
theorem split_inl {Z' : Type} {V' : Z' → Type} (T : Tab (Two V V')) (z : Z) (v : V z) :
    ((fun y => @Function.update _ _ (dec _) T (.inl z) (some v) (.inl y), fun y => @Function.update _ _ (dec _) T (.inl z) (some v) (.inr y)) :
      Tab V × Tab V') = (Function.update (fun y => T (.inl y)) z (some v), fun y => T (.inr y)) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => up_ne Sum.inr_ne_inl)
  by_cases h : y = z
  · subst h; exact up_self.trans (by simp)
  · exact (up_ne (Sum.inl_injective.ne h)).trans (by simp [h])
theorem split_inr {Z' : Type} {V' : Z' → Type} (T : Tab (Two V V')) (z : Z') (v : V' z) :
    ((fun y => @Function.update _ _ (dec _) T (.inr z) (some v) (.inl y), fun y => @Function.update _ _ (dec _) T (.inr z) (some v) (.inr y)) :
      Tab V × Tab V') = (fun y => T (.inl y), Function.update (fun y => T (.inr y)) z (some v)) := by
  refine Prod.ext (funext fun y => up_ne Sum.inl_ne_inr) (funext fun y => ?_)
  by_cases h : y = z
  · subst h; exact up_self.trans (by simp)
  · exact (up_ne (Sum.inr_injective.ne h)).trans (by simp [h])
theorem law_random_two {Z' : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z))
    (p : Prog (Z ⊕ Z') (Two V V') α) :
    (beside (.random ν) (.random ν')).law p = (Env.random (twoLaws ν ν')).law p :=
  ext_mean fun φ => by
  rw [mean_beside, Env.mean_law]
  refine (mean_pure _ _).trans ((mean_pure _ _).trans (.trans ?_ (mean_pure _ _).symm))
  have := lawWith_abs (h := ro (twoLaws ν ν'))
    (fun T : Tab (Two V V') => ((fun z => T (.inl z), fun z => T (.inr z)) : Tab V × Tab V'))
    (h' := both' (.random ν) (.random ν')) (fun x T => by
    rcases x with z | z
    · show _ = PMF.map _ (ro ν z _)
      rcases e : T (.inl z) with _ | v
      · rw [ro_none _ e, ro_none ν e, PMF.map_comp]
        refine .trans ?_ (PMF.map_comp _ _ _).symm
        congr 1; funext v; exact congrArg (Prod.mk v) (split_inl T z v)
      · rw [ro_some _ e, ro_some ν e, PMF.pure_map]; symm; apply PMF.pure_map
    · show _ = PMF.map _ (ro ν' z _)
      rcases e : T (.inr z) with _ | v
      · rw [ro_none _ e, ro_none ν' e, PMF.map_comp]
        refine .trans ?_ (PMF.map_comp _ _ _).symm
        congr 1; funext v; exact congrArg (Prod.mk v) (split_inr T z v)
      · rw [ro_some _ e, ro_some ν' e, PMF.pure_map]; symm; apply PMF.pure_map) p fun _ => none
  exact .trans (congrArg (mean · _) this.symm) (mean_map _ _ _)
theorem whole_beside {E : Env Q R} {E' : Env Q' R'} (hE : Whole E) (hE' : Whole E') : Whole (beside E E') := by
  obtain ⟨Ω, Z, V, ω, ν, r, nd, e⟩ := hE
  obtain ⟨Ω', Z', V', ω', ν', r', nd', e'⟩ := hE'
  refine ⟨Ω × Ω', Z' ⊕ Z, Two V' V, ω.bind fun w => ω'.map (w, ·), twoLaws ν' ν,
    fun w x => ((onLeft (r w.1) x).via swap).via (onLeft (r' w.2)), fun w x => ?_, fun α p => ?_⟩
  · have l {Q Q' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {h : (x : Q) → Prog Z V (R x)} (n : ∀ x, NoDraw (h x)) :
        ∀ x, NoDraw (onLeft (R' := R') h x)
      | .inl x => Hop.noDraw_via (n x) fun _ _ => trivial
      | .inr _ => fun _ => trivial
    exact Hop.noDraw_via (Hop.noDraw_via (l (nd _) x) fun y => by cases y <;> exact fun _ => trivial) (l (nd' _))
  · rw [← law_inline, e, PMF.bind_bind]
    refine congrArg _ (funext fun w => ?_)
    rw [inline_via, law_inline, law_swap, ← law_inline, e', PMF.bind_map]
    refine congrArg _ (funext fun w' => ?_)
    rw [inline_via, law_inline, law_random_two, via_via, via_via]
    simp only [via_via]; rfl
theorem whole_fixed (g : (x : Q) → R x) : Whole (.fixed g) := whole_table (.pure ()) fun _ => g
theorem tables : Laws.Tables :=
  ⟨fun _ _ => ⟨whole_random, whole_fixed, fun _ => whole_table, fun _ => whole_tabled,
    fun _ _ _ hE => ⟨fun _ => whole_beside hE, fun _ => whole_read hE⟩⟩, fun _ _ _ _ => ⟨whole_table _ _, whole_table _ _⟩⟩

/-! ## Means -/
theorem aemeasurable_part {E : Env Q R} {o} (M : Mixture E o) (p : Prog Q R Prop) :
    AEMeasurable (fun ω => (M.part ω).law p True) M.μ := by
  have a := M.mean _ p ind
  have b := M.mean _ p fun x => ind (¬ x)
  have s (l : PMF Prop) : mean l ind + mean l (fun x => ind (¬ x)) = 1 := mean_ind_add_not l id
  obtain ⟨f, mf, lf, ef⟩ := exists_measurable_le_lintegral_eq M.μ fun ω => mean ((M.part ω).law p) ind
  obtain ⟨g, mg, lg, eg⟩ := exists_measurable_le_lintegral_eq M.μ fun ω => mean ((M.part ω).law p) fun x => ind (¬ x)
  have t : ∫⁻ ω, f ω + g ω ∂M.μ = ∫⁻ _, 1 ∂M.μ := by
    rw [lintegral_add_left mf, ← ef, ← eg, lintegral_one, measure_univ]
    exact (congrArg₂ (· + ·) a b).symm.trans (s _)
  have u := ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun ω => (add_le_add (lf ω) (lg ω)).trans (s _).le)
    (by rw [t]; simp) aemeasurable_const t.ge
  refine ⟨f, mf, u.mono fun ω e => ?_⟩
  refine (mean_ind_true _).symm.trans (le_antisymm ?_ (lf ω))
  have : mean ((M.part ω).law p) ind + mean ((M.part ω).law p) (fun x => ind (¬ x)) ≤
      f ω + mean ((M.part ω).law p) fun x => ind (¬ x) := (s _).trans_le (e.ge.trans (add_le_add le_rfl (lg ω)))
  exact (ENNReal.add_le_add_iff_right (mean_ind_ne_top _ _)).1 this
theorem pr_eq_integral {E : Env Q R} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω → Env Q R} {p : Prog Q R Prop}
    (m : AEMeasurable (fun ω => (F ω).law p True) μ) (e : ∑' a, E.law p a * ind a = ∫⁻ ω, ∑' a, (F ω).law p a * ind a ∂μ) :
    Integrable (fun ω => (F ω).Pr p) μ ∧ E.Pr p = ∫ ω, (F ω).Pr p ∂μ := by
  have e' : E.law p True = ∫⁻ ω, (F ω).law p True ∂μ := by simp only [← mean_ind_true]; exact e
  refine ⟨integrable_toReal_of_lintegral_ne_top m (e' ▸ PMF.apply_ne_top _ _), ?_⟩
  rw [Env.Pr, e']
  exact (integral_toReal m (ae_of_all _ fun _ => PMF.apply_lt_top _ _)).symm
theorem hasSum_mean (l : PMF α) {φ : α → ℝ≥0∞} (h : ∀ a, φ a ≤ 1) :
    HasSum (fun a => (l a).toReal * (φ a).toReal) (mean l φ).toReal := by
  have := ENNReal.hasSum_toReal (mean_ne_top l h)
  rw [← ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (h a))] at this
  simp only [ENNReal.toReal_mul] at this
  exact this
theorem linear {ι : Type} (s : Finset ι) (c : ι → ℝ) (p : ι → Prog Q R Prop) (b : ℝ) {E : Env Q R} (hE : Tabled E fun _ => true)
    (h : ∀ g, ∑ i ∈ s, c i * (Env.fixed g).Pr (p i) ≤ b) : ∑ i ∈ s, c i * E.Pr (p i) ≤ b := by
  obtain ⟨M⟩ := hE
  have I i := pr_eq_integral (aemeasurable_part M (p i)) (M.mean _ (p i) ind)
  have part ω : ∑ i ∈ s, c i * (M.part ω).Pr (p i) ≤ b := by
    choose g hg using fun t x => M.still ω x t rfl
    have e i : HasSum (fun t => ((M.part ω).start t).toReal * (Env.fixed (g t)).Pr (p i)) ((M.part ω).Pr (p i)) := by
      have := hasSum_mean (M.part ω).start (φ := fun t => fixed (g t) (p i) True) fun _ => PMF.coe_le_one _ _
      simp only [Env.Pr, Env.law_fixed, Env.law_true, lawWith_fixedAt (hg _), mean_map, mean_ind_true]
      exact this
    have one := (hasSum_mean (M.part ω).start (φ := fun _ => 1) fun _ => le_rfl).mul_right b
    simp only [mean_const, ENNReal.toReal_one, mul_one, one_mul] at one
    refine hasSum_le (fun t => ?_) (hasSum_sum fun i _ => (e i).mul_left (c i)) one
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h (g t)) ENNReal.toReal_nonneg)
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [fun i => (I i).2, ← integral_const_mul]
  rw [← integral_finset_sum s fun i _ => (I i).1.const_mul (c i)]
  simpa using integral_mono (integrable_finset_sum s fun i _ => (I i).1.const_mul (c i)) (integrable_const b) part
theorem means : Laws.Means := fun _ _ => ⟨fun _ s c p b _ => linear s c p b, fun ν p =>
  pr_eq_integral (by simp only [Env.law_fixed, ← mean_ind_true]; exact (measurable_fixed p ind).aemeasurable)
    (Quantum.Lifting.mixtures.2.1 _ _ _ ν p ind)⟩
/-- The forms in use: one chance against one, and against a sum. -/
theorem pr_le_sum {ι : Type} [Fintype ι] {E : Env Q R} (hE : Tabled E fun _ => true) (p : Prog Q R Prop) (p' : ι → Prog Q R Prop)
    (h : ∀ g, fixed g p True ≤ ∑ i, fixed g (p' i) True) : E.Pr p ≤ ∑ i, E.Pr (p' i) := by
  have := linear univ (fun i : Option ι => i.elim 1 fun _ => -1) (fun i => i.elim p p') 0 hE fun g => by
    have := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (h g)
    rw [ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at this
    simpa [Fintype.sum_option, Env.Pr, Env.law_fixed] using this
  simpa [Fintype.sum_option] using this
theorem pr_le {E : Env Q R} (hE : Tabled E fun _ => true) {p p' : Prog Q R Prop} (h : ∀ g, fixed g p True ≤ fixed g p' True) :
    E.Pr p ≤ E.Pr p' := by simpa using pr_le_sum hE p (fun _ : Unit => p') (by simpa using h)
theorem pr_eq {E : Env Q R} (hE : Tabled E fun _ => true) {p p' : Prog Q R Prop} (h : ∀ g, fixed g p True = fixed g p' True) :
    E.Pr p = E.Pr p' := le_antisymm (pr_le hE fun g => (h g).le) (pr_le hE fun g => (h g).ge)
end Vrf.Core.Proof
