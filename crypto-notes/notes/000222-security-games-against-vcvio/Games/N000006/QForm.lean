import Faest.Spec.QProb
import Faest.Proof.ProbBasic
import Games.N000006.Rom
import Games.Layer.Within
import Games.Layer.Coins
/-! Note 000006: with the hash function fixed, the weight of a quantum program is a quadratic form in the state. -/
open Sylvanite Faest Finset
namespace Games.N000006
variable {m d : ℕ} {α β : Type} (H : Query → BitVec m)

abbrev Vec (d : ℕ) := Fin d → ℝ
def nrm (v : Vec d) : ℝ := ∑ w, v w * v w
def app (U : Fin d → Fin d → ℝ) (v : Vec d) : Vec d := fun i => ∑ w, U i w * v w
def cast (ψ : QState d) : Vec d := fun w => ψ w

theorem nrm_nonneg (v : Vec d) : 0 ≤ nrm v := sum_nonneg fun _ _ => mul_self_nonneg _
theorem nrm_cast (ψ : QState d) : nrm (cast ψ) = qnorm ψ := by simp [nrm, cast, qnorm, sumFin_eq]
theorem app_cast (U) (ψ : QState d) : app (fun i w => U i w) (cast ψ) = cast (applyGate U ψ) := by
  funext i; simp [app, cast, applyGate, sumFin_eq]

/-- A rational matrix that shrinks rational vectors shrinks real ones. -/
theorem short_real {U : Fin d → Fin d → ℚ} (h : ∀ ψ, qnorm (applyGate U ψ) ≤ qnorm ψ) (v : Vec d) : nrm (app (fun i w => U i w) v) ≤ nrm v := by
  have dense : DenseRange (cast (d := d)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine dense.induction_on v (isClosed_le ?_ ?_) fun ψ => by rw [app_cast, nrm_cast, nrm_cast]; exact_mod_cast h ψ
  all_goals unfold nrm; try unfold app
  all_goals fun_prop

/-- The bilinear form. -/
noncomputable def form : QProg (RO m) m d Bool → Vec d → Vec d → ℝ
  | .pure b, u, v => if b then ∑ w, u w * v w else 0
  | .unif n k, u, v => (∑ i, form (k i) u v) / (n + 1)
  | .query q k, u, v => form (k (H q)) u v
  | .gate U _ k, u, v => form k (app (fun i w => U i w) u) (app (fun i w => U i w) v)
  | .measure b k, u, v => form (k true) (fun w => if b w then u w else 0) (fun w => if b w then v w else 0) +
      form (k false) (fun w => if b w then 0 else u w) fun w => if b w then 0 else v w
  | .qquery x put _ k, u, v => form k (fun w => u (put (H (x w)) w)) fun w => v (put (H (x w)) w)

theorem form_comm (p : QProg (RO m) m d Bool) (u v) : form H p u v = form H p v u := by
  induction p generalizing u v with
  | pure b => simp [form, mul_comm]
  | unif n k ih => simp only [form, fun i => ih i u v]
  | query q k ih => exact ih ..
  | gate U h k ih => exact ih ..
  | measure b k ih => exact congrArg₂ (· + ·) (ih ..) (ih ..)
  | qquery x put h k ih => exact ih ..

theorem form_lin (p : QProg (RO m) m d Bool) (s t : ℝ) (u u' v) :
    form H p (fun w => s * u w + t * u' w) v = s * form H p u v + t * form H p u' v := by
  induction p generalizing u u' v with
  | pure b => cases b <;> simp [form, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  | unif n k ih => simp only [form, ih, sum_add_distrib, ← mul_sum]; ring
  | query q k ih => exact ih ..
  | gate U h k ih =>
    rw [form, form, form, ← ih]; congr; funext i; simp only [app, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  | measure b k ih =>
    rw [form, form, form, mul_add, mul_add, add_add_add_comm, ← ih, ← ih]; congr <;> funext w <;> split <;> simp
  | qquery x put h k ih => exact ih ..

theorem form_bounds (p : QProg (RO m) m d Bool) (v) : 0 ≤ form H p v v ∧ form H p v v ≤ nrm v := by
  induction p generalizing v with
  | pure b => cases b <;> simp [form, nrm_nonneg, nrm] <;> exact nrm_nonneg v
  | unif n k ih =>
    refine ⟨div_nonneg (sum_nonneg fun i _ => (ih i v).1) (by positivity), ?_⟩
    rw [form, div_le_iff₀ (by positivity)]
    exact (sum_le_card_nsmul _ _ _ fun i _ => (ih i v).2).trans_eq (by simp [mul_comm])
  | query q k ih => exact ih ..
  | gate U h k ih => exact ⟨(ih _).1, (ih _).2.trans (short_real h v)⟩
  | measure b k ih =>
    refine ⟨add_nonneg (ih ..).1 (ih ..).1, (add_le_add (ih ..).2 (ih ..).2).trans_eq ?_⟩
    simp only [nrm, ← sum_add_distrib]; exact sum_congr rfl fun w _ => by split <;> simp
  | qquery x put h k ih =>
    refine ⟨(ih _).1, (ih _).2.trans_eq ?_⟩
    have inv : Function.Involutive fun w => put (H (x w)) w := fun w => by simp only [(h _ w).1, (h _ w).2]
    exact Equiv.sum_comp inv.toPerm fun w => v w * v w

theorem form_smul (p : QProg (RO m) m d Bool) (t : ℝ) (v) : form H p (fun w => t * v w) (fun w => t * v w) = t ^ 2 * form H p v v := by
  have h (u u') := form_lin H p t 0 u u u'
  simp only [zero_mul, add_zero] at h
  rw [h, form_comm, h]; ring

/-- Near states have near weights. -/
theorem form_near (p : QProg (RO m) m d Bool) {u v : Vec d} {δ : ℝ} (hδ : 0 < δ) (hu : nrm u ≤ 1) (hv : nrm v ≤ 1)
    (h : nrm (fun w => u w - v w) ≤ δ ^ 2) : |form H p u u - form H p v v| ≤ 3 * δ := by
  have sq (s t : ℝ) : form H p (fun w => s * u w + t * v w) (fun w => s * u w + t * v w) =
      s ^ 2 * form H p u u + 2 * s * t * form H p u v + t ^ 2 * form H p v v := by
    rw [form_lin, form_comm H p u, form_comm H p v, form_lin, form_lin, form_comm H p v u]; ring
  have a := (form_bounds H p fun w => 1 * u w + -1 * v w).2
  have h1 := (form_bounds H p fun w => (1 + δ) * u w + (δ - 1) * v w).1
  have h2 := (form_bounds H p fun w => (1 - δ) * u w + (-δ - 1) * v w).1
  have h3 := (form_bounds H p fun w => 1 * u w + -1 * v w).1
  rw [sq] at a h1 h2 h3
  replace a := a.trans (show _ ≤ δ ^ 2 by simpa [sub_eq_add_neg] using h)
  have bu := (form_bounds H p u).2.trans hu
  have bv := (form_bounds H p v).2.trans hv
  rw [abs_le]; constructor <;> refine le_of_mul_le_mul_left ?_ (show 0 < 2 * δ by positivity) <;> nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) h3]

/-- The mean of `f` over the outputs of a classical program. -/
noncomputable def mean : Prog (RO m) β → (β → ℝ) → ℝ
  | .pure a, f => f a
  | .unif n k, f => (∑ i, mean (k i) f) / (n + 1)
  | .query q k, f => mean (k (H q)) f

theorem form_ofProg (p : Prog (RO m) β) (f : β → QProg (RO m) m d Bool) (u v) :
    form H ((QProg.ofProg p).bind f) u v = mean H p fun b => form H (f b) u v := by
  induction p <;> simp_all [QProg.ofProg, QProg.bind, form, mean]

theorem mean_eval (p : Prog (RO m) β) (g : β → PMF Bool) :
    ((((dice p).eval H).bind g) true).toReal = mean H p fun b => (g b true).toReal := by
  induction p with
  | pure a => simp [dice, Comp.eval, mean]
  | query q k ih => exact ih _
  | unif n k ih =>
    simp only [dice, Comp.eval, mean, PMF.bind_bind, ← ih]
    rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_div]
    exact sum_congr rfl fun i _ => by simp [div_eq_inv_mul, ENNReal.toReal_add]

theorem avg_near {n} {f g : Fin (n + 1) → ℝ} {ε} (h : ∀ i, |f i - g i| ≤ ε) : |(∑ i, f i) / (n + 1) - (∑ i, g i) / (n + 1)| ≤ ε := by
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (show (0 : ℝ) < n + 1 by positivity), div_le_iff₀ (by positivity)]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp [mul_comm]))

theorem mean_near (p : Prog (RO m) β) {f g : β → ℝ} {ε} (h : ∀ b, |f b - g b| ≤ ε) : |mean H p f - mean H p g| ≤ ε := by
  induction p with
  | pure a => exact h a
  | query q k ih => exact ih _
  | unif n k ih => exact avg_near ih

theorem mean_bind (p : Prog (RO m) β) (g : β → Prog (RO m) α) (f) : mean H (p.bind g) f = mean H p fun b => mean H (g b) f := by
  induction p <;> simp_all [Prog.bind, mean]
theorem mean_add (p : Prog (RO m) β) (f : β → ℝ) (c) : mean H p (fun b => c + f b) = c + mean H p f := by
  induction p with
  | pure a => rfl
  | query q k ih => exact ih _
  | unif n k ih => simp only [mean, ih, sum_add_distrib]; simp; field_simp
theorem mean_asks (l : List Query) (f) : mean H (Prog.mapList (fun x => Prog.ask (S := RO m) x) l) f = f (l.map H) := by
  induction l generalizing f <;> simp_all [Prog.mapList, mean_bind, mean, Prog.ask]
theorem mapList_map {γ} {S : Faest.Sig} (f : β → Prog S γ) (x : α → β) (l : List α) : Prog.mapList (fun w => f (x w)) l = Prog.mapList f (l.map x) := by
  induction l <;> simp_all [Prog.mapList]

theorem mean_weight (p : QProg (RO m) m d Bool) (ψ) : mean H (p.weight ψ) (↑) = form H p (cast ψ) (cast ψ) := by
  induction p generalizing ψ with
  | pure b => cases b <;> simp [QProg.weight, mean, form, ← nrm_cast, nrm]
  | unif n k ih => simp only [QProg.weight, mean, form, ih]
  | query q k ih => exact ih ..
  | gate U h k ih => rw [QProg.weight, ih, form, app_cast]
  | measure b k ih =>
    simp only [QProg.weight, mean_bind, mean, Rat.cast_add, mean_add, ih, form]
    conv_lhs => arg 3; intro b; rw [add_comm]
    rw [mean_add, ih, add_comm]; congr <;> funext w <;> simp only [cast] <;> split <;> simp
  | qquery x put h k ih =>
    rw [QProg.weight, mean_bind, mapList_map (fun x => Prog.ask (S := RO m) x), mean_asks, ih, form]
    congr <;> funext w <;> simp [cast]

theorem within_dice {I : Type} (p : Prog (RO m) β) {f : β → I → Comp Query (fun _ => BitVec m) α} (h : ∀ b, ∃ S, ∀ i, Within S (f b i)) :
    ∃ S, ∀ i, Within S ((dice p).bind (f · i)) := by
  classical
  induction p with
  | pure a => exact h a
  | unif n k ih =>
    choose S hS using ih
    exact ⟨univ.biUnion S, fun i j => (hS j i).mono (subset_biUnion_of_mem S (mem_univ j))⟩
  | query q k ih =>
    choose S hS using ih
    exact ⟨insert q (univ.biUnion S), fun i => ⟨mem_insert_self .., fun j =>
      (hS j i).mono ((subset_biUnion_of_mem S (mem_univ j)).trans (subset_insert ..))⟩⟩

/-- A real mean over a program with dice, from its law. -/
theorem expect_law (p : Prog Sig.empty α) (f : α → ℚ) : (p.expect f : ℝ) = ∑' a, (law p a).toReal * f a ∧ (law p).support.Finite := by
  classical
  induction p with
  | pure a => exact ⟨by rw [law_pure, tsum_eq_single a] <;> simp +contextual [PMF.pure_apply, Prog.expect], by simp [law_pure]⟩
  | query q => exact nomatch q
  | unif n k ih =>
    refine ⟨?_, by rw [law_unif, PMF.support_bind]; exact (Set.toFinite _).biUnion fun i _ => (ih i).2⟩
    simp only [law_unif, PMF.bind_apply, tsum_fintype, Prog.expect, sumFin_eq]
    simp only [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_mul]
    rw [Summable.tsum_finsetSum fun i _ => summable_of_hasFiniteSupport ((ih i).2.subset fun a h e => h (by simp [e]))]
    push_cast
    simp only [(ih _).1, sum_div, ENNReal.toReal_mul, mul_assoc, tsum_mul_left]
    exact sum_congr rfl fun i _ => by simp [div_eq_inv_mul, ENNReal.toReal_add]

theorem mean_eq (p : Prog (RO m) β) (f : β → ℚ) : mean H p (fun b => f b) = (p.lift (S' := Sig.empty) fun q => .pure (H q)).expect f := by
  induction p <;> simp_all [mean, Prog.lift, Prog.expect, Prog.bind, sumFin_eq]

/-- `probQROM` is the mean of the form over the functions on a finite set. -/
theorem probQROM_eq (p : QProg (RO m) m d Bool) {S : Finset Query} (hS : Within S (dice (p.weight (qinit d)))) :
    (probQROM p : ℝ) = (∑ g : S → BitVec m, form (beyond S g) p (cast (qinit d)) (cast (qinit d))) / Fintype.card (S → BitVec m) := by
  classical
  have : probQROM p = (((p.weight (qinit d)).simulate lazyRO []).bind fun r => .pure r.1).expect id := by rw [Prog.expect_bind]; rfl
  rw [this, (expect_law ..).1, law_bind]
  have lazy := law_lazy (p.weight (qinit d))
  rw [PMF.map] at lazy
  erw [lazy, rom_within hS]
  have h (g : S → BitVec m) := expect_law ((p.weight (qinit d)).lift (S := RO m) (S' := Sig.empty) fun q => .pure (beyond S g q)) id
  simp only [law_fixed (S := RO m), ← mean_eq, id, mean_weight] at h
  simp only [PMF.bind_apply, tsum_fintype, id]
  simp only [ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), sum_mul]
  rw [Summable.tsum_finsetSum fun i _ => summable_of_hasFiniteSupport ((h i).2.subset fun a h e => h (by simp [e]))]
  simp only [(h _).1, sum_div, ENNReal.toReal_mul, mul_assoc, tsum_mul_left]
  exact sum_congr rfl fun i _ => by simp [div_eq_inv_mul]

end Games.N000006
