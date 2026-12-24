import Vrf.Math.Query.Trees
import Common.Tools.Mean
import Common.Tools.Product
import Common.Tools.Prog
import LowerBounds.Common.Average
/-! # Real means of bounded functions

`ex p f` is the mean of a bounded real function under any distribution. `chance` is the mean of an indicator. Instance search
proves the side conditions. -/
noncomputable section
namespace Vrf.Math
open Classical Common Finset Function Vrf.Bounds Common.Subgaussian
variable {α β γ : Type}

def ex (p : PMF α) (f : α → ℝ) : ℝ := ∑' a, (p a).toReal * f a
def Bdd (f : α → ℝ) : Prop := ∃ C, ∀ a, |f a| ≤ C
/-- The real indicator. -/
abbrev I (p : Prop) : ℝ := LowerBounds.Oracle.ind p

theorem abs_I (p : Prop) : |I p| ≤ 1 := by
  rw [abs_of_nonneg LowerBounds.Oracle.ind_nonneg]; exact LowerBounds.Oracle.ind_le_one
theorem I_pos {p : Prop} (h : p) : I p = 1 := if_pos h
theorem I_neg {p : Prop} (h : ¬ p) : I p = 0 := if_neg h
theorem I_nonneg (p : Prop) : 0 ≤ I p := LowerBounds.Oracle.ind_nonneg
theorem I_le_one (p : Prop) : I p ≤ 1 := LowerBounds.Oracle.ind_le_one
theorem I_not (p : Prop) : I (¬ p) = 1 - I p := LowerBounds.Oracle.ind_not
theorem I_mono {p q : Prop} (h : p → q) : I p ≤ I q := LowerBounds.Oracle.ind_mono h
theorem I_def (p : Prop) : I p = if p then 1 else 0 := rfl
namespace Bdd
variable {f g : α → ℝ}
theorem const (c : ℝ) : Bdd fun _ : α => c := ⟨|c|, fun _ => le_rfl⟩
theorem ind (E : α → Prop) : Bdd fun a => I (E a) := ⟨1, fun _ => abs_I _⟩
theorem add (hf : Bdd f) (hg : Bdd g) : Bdd fun a => f a + g a :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg; ⟨a + b, fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩
theorem neg (hf : Bdd f) : Bdd fun a => -f a := let ⟨a, ha⟩ := hf; ⟨a, fun x => by rw [abs_neg]; exact ha x⟩
theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd fun a => f a - g a := by simpa only [sub_eq_add_neg] using hf.add hg.neg
theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd fun a => f a * g a :=
  let ⟨a, ha⟩ := hf; let ⟨b, hb⟩ := hg
  ⟨a * b, fun x => by rw [abs_mul]; exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))⟩
theorem div (hf : Bdd f) (c : ℝ) : Bdd fun a => f a / c := by simpa only [div_eq_mul_inv] using hf.mul (const _)
theorem abs (hf : Bdd f) : Bdd fun a => |f a| := let ⟨a, ha⟩ := hf; ⟨a, fun x => by rw [abs_abs]; exact ha x⟩
theorem comp (hf : Bdd f) (k : β → α) : Bdd fun b => f (k b) := let ⟨a, ha⟩ := hf; ⟨a, fun _ => ha _⟩
theorem of_finite [Finite α] (f : α → ℝ) : Bdd f := by
  obtain ⟨C, h⟩ := (Set.finite_range fun a => |f a|).bddAbove
  exact ⟨C, fun a => h ⟨a, rfl⟩⟩
theorem sum {ι : Type} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i, Bdd (F i)) : Bdd fun a => ∑ i ∈ s, F i a := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih => simpa only [sum_insert hi] using (h i).add ih
theorem summable (p : PMF α) (hf : Bdd f) : Summable fun a => (p a).toReal * f a := by
  obtain ⟨C, h⟩ := hf
  have s : Summable fun a => (p a).toReal := ENNReal.summable_toReal (by rw [p.tsum_coe]; simp)
  refine Summable.of_norm_bounded (s.mul_right C) fun a => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
end Bdd

variable (p : PMF α) {f g : α → ℝ}
theorem tsum_toReal : ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
@[simp] theorem ex_const (c : ℝ) : ex p (fun _ => c) = c := by rw [ex, tsum_mul_right, tsum_toReal, one_mul]
theorem ex_add (hf : Bdd f) (hg : Bdd g) : ex p (fun a => f a + g a) = ex p f + ex p g := by
  simp only [ex, mul_add]; exact (hf.summable p).tsum_add (hg.summable p)
theorem ex_sub (hf : Bdd f) (hg : Bdd g) : ex p (fun a => f a - g a) = ex p f - ex p g := by
  simp only [ex, mul_sub]; exact (hf.summable p).tsum_sub (hg.summable p)
theorem ex_mul_left (c : ℝ) (f : α → ℝ) : ex p (fun a => c * f a) = c * ex p f := by
  simp only [ex, ← tsum_mul_left]; exact tsum_congr fun a => by ring
theorem ex_mul_right (c : ℝ) (f : α → ℝ) : ex p (fun a => f a * c) = ex p f * c := by
  simp only [mul_comm _ c, ex_mul_left]
theorem ex_div (c : ℝ) (f : α → ℝ) : ex p (fun a => f a / c) = ex p f / c := by simp only [div_eq_mul_inv, ex_mul_right]
theorem ex_neg (f : α → ℝ) : ex p (fun a => -f a) = -ex p f := by simpa using ex_mul_left p (-1) f
theorem ex_affine (hf : Bdd f) (a b : ℝ) : (ex p fun x => a + b * f x) = a + b * ex p f := by
  rw [ex_add p (.const a) ((Bdd.const b).mul hf), ex_const, ex_mul_left]
theorem ex_congr (h : ∀ a ∈ p.support, f a = g a) : ex p f = ex p g := tsum_congr fun a => by
  by_cases c : a ∈ p.support
  · rw [h a c]
  · rw [(p.apply_eq_zero_iff a).2 c]; simp
theorem ex_mono (hf : Bdd f) (hg : Bdd g) (h : ∀ a ∈ p.support, f a ≤ g a) : ex p f ≤ ex p g :=
  (hf.summable p).tsum_le_tsum (fun a => by
    by_cases c : a ∈ p.support
    · exact mul_le_mul_of_nonneg_left (h a c) ENNReal.toReal_nonneg
    · rw [(p.apply_eq_zero_iff a).2 c]; simp) (hg.summable p)
theorem ex_le (hf : Bdd f) {c : ℝ} (h : ∀ a ∈ p.support, f a ≤ c) : ex p f ≤ c :=
  (ex_mono p hf (.const c) h).trans (ex_const p c).le
theorem le_ex (hf : Bdd f) {c : ℝ} (h : ∀ a ∈ p.support, c ≤ f a) : c ≤ ex p f :=
  (ex_const p c).ge.trans (ex_mono p (.const c) hf h)
theorem ex_nonneg (h : ∀ a, 0 ≤ f a) : 0 ≤ ex p f := tsum_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg (h a)
theorem abs_ex_le {c : ℝ} (h : ∀ a, |f a| ≤ c) : |ex p f| ≤ c :=
  abs_le.2 ⟨le_ex p ⟨c, h⟩ fun a _ => (abs_le.1 (h a)).1, ex_le p ⟨c, h⟩ fun a _ => (abs_le.1 (h a)).2⟩
theorem abs_ex_le_ex (hf : Bdd f) : |ex p f| ≤ ex p fun a => |f a| :=
  abs_le.2 ⟨by rw [← ex_neg]; exact ex_mono p hf.abs.neg hf fun a _ => neg_abs_le _, ex_mono p hf hf.abs fun a _ => le_abs_self _⟩
theorem ex_sum {ι : Type} (s : Finset ι) {F : ι → α → ℝ} (h : ∀ i, Bdd (F i)) :
    ex p (fun a => ∑ i ∈ s, F i a) = ∑ i ∈ s, ex p (F i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp only [sum_insert hi]; rw [ex_add p (h i) (.sum s h), ih]
theorem Bdd.ex {F : β → α → ℝ} (q : β → PMF α) (h : Bdd fun z : β × α => F z.1 z.2) : Bdd fun b => ex (q b) (F b) :=
  let ⟨C, hC⟩ := h; ⟨C, fun b => abs_ex_le _ fun a => hC (b, a)⟩
theorem Bdd.ex' {A : β → Type} {F : (b : β) → A b → ℝ} (q : (b : β) → PMF (A b)) (h : Bdd fun z : Σ b, A b => F z.1 z.2) :
    Bdd fun b => Math.ex (q b) (F b) :=
  let ⟨C, hC⟩ := h; ⟨C, fun b => abs_ex_le _ fun a => hC ⟨b, a⟩⟩
theorem ex_eq_mean (h0 : ∀ a, 0 ≤ f a) : ex p f = (mean p fun a => .ofReal (f a)).toReal := by
  rw [mean, ENNReal.tsum_toReal_eq fun a => ENNReal.mul_ne_top (p.apply_ne_top a) ENNReal.ofReal_ne_top]
  exact tsum_congr fun a => by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 a)]
@[simp] theorem ex_pure (a : α) (f : α → ℝ) : ex (PMF.pure a) f = f a := by
  rw [ex, tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]; simp
@[simp] theorem ex_pure' (a : α) (f : α → ℝ) : ex (pure a) f = f a := ex_pure a f
theorem ex_bind (q : α → PMF β) {f : β → ℝ} (hf : Bdd f) : ex (p.bind q) f = ex p fun a => ex (q a) f := by
  obtain ⟨C, h⟩ := hf
  have h0 : ∀ b, 0 ≤ f b + C := fun b => by linarith [(abs_le.1 (h b)).1]
  have e : ∀ r : PMF β, ex r f = ex r (fun b => f b + C) - C := fun r => by rw [ex_add r ⟨C, h⟩ (.const C)]; simp
  have b1 : Bdd fun a => ex (q a) fun b => f b + C := Bdd.ex q ((Bdd.comp ⟨C, h⟩ Prod.snd).add (.const C))
  simp only [e]
  rw [ex_sub p b1 (.const C), ex_const, ex_eq_mean _ h0, ex_eq_mean p fun a => ex_nonneg _ h0, mean_bind]
  congr 3; funext a
  rw [ex_eq_mean _ h0, ENNReal.ofReal_toReal]
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C + C))
    (mean_le _ fun b _ => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (h b)).2]))
theorem ex_bind' (q : α → PMF β) {f : β → ℝ} (hf : Bdd f) : ex (p >>= q) f = ex p fun a => ex (q a) f := ex_bind p q hf
theorem ex_map (k : α → β) {f : β → ℝ} (hf : Bdd f) : ex (p.map k) f = ex p fun a => f (k a) := by
  rw [PMF.map, ex_bind p _ hf]; simp
theorem ex_map' (k : α → β) {f : β → ℝ} (hf : Bdd f) : ex (k <$> p) f = ex p fun a => f (k a) := ex_map p k hf
theorem ex_comm (q : PMF β) {F : α → β → ℝ} (h : Bdd fun z : α × β => F z.1 z.2) :
    (ex p fun a => ex q (F a)) = ex q fun b => ex p fun a => F a b := by
  have e := congrArg (ex · fun z : α × β => F z.1 z.2) (PMF.bind_comm p q fun a b => PMF.pure (a, b))
  simpa only [ex_bind _ _ h, ex_pure] using e
theorem chance_eq (E : α → Prop) : chance p E = ex p fun a => I (E a) := by
  rw [ex_eq_mean p fun _ => LowerBounds.Oracle.ind_nonneg, chance, PMF.toOuterMeasure_apply, mean]
  congr 2; funext a
  by_cases h : E a <;> simp [h, LowerBounds.Oracle.ind, Set.indicator]
theorem ex_fintype [Fintype α] (f : α → ℝ) : ex p f = ∑ a, (p a).toReal * f a := tsum_fintype _
theorem ex_unif [Fintype α] [Nonempty α] (f : α → ℝ) : ex (unif α) f = LowerBounds.Oracle.avg f := by
  simp [ex_fintype, LowerBounds.Oracle.avg, ← mul_sum, div_eq_inv_mul]
theorem ex_unif_update {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] [d : DecidableEq X] {i : Fintype (X → Y)} (x : X)
    (f : (X → Y) → ℝ) : ex (unif (X → Y)) f = ex (unif (X → Y)) fun H => ex (unif Y) fun y => f (update H x y) := by
  obtain rfl : d = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  simp only [ex_unif]; exact LowerBounds.Oracle.avg_update x f
theorem ex_unif_at {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {i : Fintype (X → Y)} (x : X) (f : Y → ℝ) :
    (ex (unif (X → Y)) fun v => f (v x)) = ex (unif Y) f := by
  rw [ex_unif_update x]; simp
theorem unif_eq_each {n : ℕ} [Fintype α] [Nonempty α] {i : Fintype (Fin n → α)} : unif (Fin n → α) = each n fun _ => unif α := by
  obtain rfl : i = Pi.instFintype := Subsingleton.elim _ _
  ext v; rw [← pi_eq_each, pi_apply]; simp [ENNReal.inv_pow]
theorem each_castLE {m n : ℕ} (h : m ≤ n) : ((each n fun _ => p).map fun v j => v (Fin.castLE h j)) = each m fun _ => p := by
  induction m generalizing n with
  | zero => exact (congrArg (PMF.map · _) (funext fun _ => Subsingleton.elim _ Fin.elim0)).trans (PMF.map_const _ _)
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [each, ← ih (n := n) (by omega), bind, pure, PMF.map_bind, PMF.bind_map, PMF.pure_map, comp_def]
    congr 1; funext a; congr 1; funext v; congr 1; funext j
    cases j using Fin.cases <;> rfl
theorem ex_unif_eq [Fintype α] [Nonempty α] (a : α) : (ex (unif α) fun b => I (a = b)) = 1 / Fintype.card α := by
  simp [ex_unif, LowerBounds.Oracle.avg, LowerBounds.Oracle.ind]
theorem ex_unif_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) (f : β → ℝ) :
    (ex (unif α) fun a => f (e a)) = ex (unif β) f := by
  simp only [ex_unif, LowerBounds.Oracle.avg, Fintype.card_congr e, e.sum_comp f]
theorem ex_unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α × β → ℝ) :
    ex (unif (α × β)) f = ex (unif α) fun a => ex (unif β) fun b => f (a, b) := by
  simp only [ex_unif, LowerBounds.Oracle.avg_prod]
theorem ex_each_succ {n : ℕ} (q : Fin (n + 1) → PMF α) {f : (Fin (n + 1) → α) → ℝ} (hf : Bdd f) :
    ex (each (n + 1) q) f = ex (q 0) fun a => ex (each n fun i => q i.succ) fun v => f (Fin.cons a v) := by
  simp only [each, ex_bind' _ _ hf, ex_pure']
@[simp] theorem ex_each_zero (q : Fin 0 → PMF α) (f : (Fin 0 → α) → ℝ) : ex (each 0 q) f = f Fin.elim0 := ex_pure _ _
theorem each_update {n : ℕ} (q : Fin n → PMF α) (i : Fin n) :
    each n q = (q i).bind fun a => (each n q).map fun v => update v i a :=
  ext_mean fun g => by rw [mean_each_update q i g]; simp
theorem ex_each_update {n : ℕ} (q : Fin n → PMF α) (i : Fin n) {f : (Fin n → α) → ℝ} (hf : Bdd f) :
    ex (each n q) f = ex (q i) fun a => ex (each n q) fun v => f (update v i a) := by
  conv_lhs => rw [each_update q i]
  simp only [ex_bind _ _ hf, ex_map _ _ hf]
theorem ex_each_at {n : ℕ} (q : Fin n → PMF α) (i : Fin n) {f : α → ℝ} (hf : Bdd f) :
    ex (each n q) (fun v => f (v i)) = ex (q i) f := by
  rw [ex_each_update q i (hf.comp _)]; simp
theorem ex_each_prod {n : ℕ} (q : Fin n → PMF α) {F : Fin n → α → ℝ} (h : ∀ i, Bdd (F i)) :
    ex (each n q) (fun v => ∏ i, F i (v i)) = ∏ i, ex (q i) (F i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b : ∀ {m} (F : Fin m → α → ℝ), (∀ i, Bdd (F i)) → Bdd fun v : Fin m → α => ∏ i, F i (v i) := by
      intro m; induction m with
      | zero => intro F _; simpa using Bdd.const 1
      | succ m ih => intro F h; simpa only [Fin.prod_univ_succ] using
          ((h 0).comp _).mul ((ih (fun i => F i.succ) fun i => h _).comp fun (v : Fin (m + 1) → α) i => v i.succ)
    rw [ex_each_succ q (b F h)]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ex_mul_left, ex_mul_right, ih _ fun i => h i.succ]
theorem each_bind {n : ℕ} (q : Fin n → PMF α) (k : Fin n → α → PMF β) :
    ((each n q).bind fun v => each n fun i => k i (v i)) = each n fun i => (q i).bind (k i) := by
  simp only [← pi_eq_each]; exact (pi_bind q k).symm
theorem each_map {n : ℕ} (q : Fin n → PMF α) (k : Fin n → α → β) :
    ((each n q).map fun v i => k i (v i)) = each n fun i => (q i).map (k i) := by
  simp only [← pi_eq_each]; exact (pi_map q k).symm
theorem mem_each {n : ℕ} {q : Fin n → PMF α} {v : Fin n → α} (h : v ∈ (each n q).support) (i : Fin n) : v i ∈ (q i).support := by
  rw [← pi_eq_each, PMF.mem_support_iff, pi_apply] at h
  exact prod_ne_zero_iff.1 h i (mem_univ i)
/-- The square of the mean is at most the mean of the square. -/
theorem ex_sq_le (hf : Bdd f) : ex p f ^ 2 ≤ ex p fun a => f a * f a := by
  have h := ex_nonneg p (f := fun a => f a * f a - (2 * ex p f * f a - ex p f ^ 2)) fun a => by nlinarith [sq_nonneg (f a - ex p f)]
  rw [ex_sub p (hf.mul hf) (((Bdd.const _).mul hf).sub (.const _)), ex_sub p ((Bdd.const _).mul hf) (.const _), ex_mul_left,
    ex_const] at h
  nlinarith
theorem ex_le_sqrt (hf : Bdd f) {c : ℝ} (h : (ex p fun a => f a * f a) ≤ c) : ex p f ≤ √c :=
  Real.le_sqrt_of_sq_le ((ex_sq_le p hf).trans h)

/-- Independent centred terms: the squares add. -/
theorem ex_each_sq {n : ℕ} (q : Fin n → PMF α) {g : Fin n → α → ℝ} (h : ∀ i, Bdd (g i)) (h0 : ∀ i, ex (q i) (g i) = 0) :
    ex (each n q) (fun v => (∑ i, g i (v i)) * ∑ i, g i (v i)) = ∑ i, ex (q i) fun a => g i a * g i a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have b : ∀ {m} (g : Fin m → α → ℝ), (∀ i, Bdd (g i)) → Bdd fun v : Fin m → α => ∑ i, g i (v i) :=
      fun g h => .sum _ fun i => (h i).comp _
    have b' := b (fun i => g i.succ) fun i => h _
    have e : ∀ x y : ℝ, (x + y) * (x + y) = x * x + (2 * x * y + y * y) := fun x y => by ring
    rw [ex_each_succ q ((b g h).mul (b g h))]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e, ex_add _ (Bdd.const _) (((Bdd.const _).mul b').add (b'.mul b')),
      ex_add _ ((Bdd.const _).mul b') (b'.mul b'), ex_const, ex_mul_left, ih _ (fun i => h i.succ) fun i => h0 i.succ,
      ex_sum _ _ fun i => (h (Fin.succ i)).comp fun v : Fin n → α => v i, ex_each_at _ _ (h _), h0, sum_const_zero, mul_zero,
      zero_add, ex_add _ ((h 0).mul (h 0)) (Bdd.const _)]

/-! ## Programs under a fixed oracle -/
namespace Fixed
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (H : (x : Q) → R x)
theorem fixed_pure (a : α) : fixed H (pure a : Prog Q R α) = PMF.pure a := rfl
theorem fixed_bind (P : Prog Q R α) (k : α → Prog Q R β) : fixed H (P >>= k) = (fixed H P).bind fun a => fixed H (k a) := by
  induction P with
  | ret a => exact (PMF.pure_bind a fun a => fixed H (k a)).symm
  | draw p k' ih => simp only [Prog.draw_seq, fixed, PMF.bind_bind]; congr 1; funext b; exact ih b
  | ask x k' ih => exact ih _
theorem fixed_map (P : Prog Q R α) (k : α → β) : fixed H (k <$> P) = (fixed H P).map k := fixed_bind H P fun a => pure (k a)
theorem fixed_sample (p : PMF α) : fixed H (sample p) = p := PMF.bind_pure p
theorem fixed_call (x : Q) : fixed H (call x) = PMF.pure (H x) := rfl
theorem fixed_each {n : ℕ} (P : Fin n → Prog Q R α) : fixed H (each n P) = each n fun i => fixed H (P i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fixed_bind, ih, fixed_pure]; rfl
theorem fixed_via (H' : (x : Q') → R' x) (h : (x : Q) → Prog Q' R' (R x)) (e : ∀ x, fixed H' (h x) = PMF.pure (H x))
    (P : Prog Q R α) : fixed H' (P.via h) = fixed H P := by
  induction P with
  | ret a => rfl
  | draw p k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih => exact (fixed_bind H' _ _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_tree (t : Tree Q R α) : fixed H t.toProg = PMF.pure (t.run H) := by
  induction t with
  | leaf a => rfl
  | node p k ih => exact ih _
end Fixed
export Fixed (fixed_pure fixed_bind fixed_map fixed_sample fixed_call fixed_each fixed_via fixed_tree)

/-! ## Side conditions by instance search -/
/-- `Bdd` as a class. -/
class Auto (f : α → ℝ) : Prop where out : Bdd f
theorem bdd {f : α → ℝ} [h : Auto f] : Bdd f := h.out
section Instances
variable {f g : α → ℝ}
instance {A : β → Type} {F : (b : β) → A b → ℝ} (q : (b : β) → PMF (A b)) [h : Auto fun z : Σ b, A b => F z.1 z.2] : Auto fun b => ex (q b) (F b) := ⟨h.out.ex' q⟩
instance {ι : Type} (s : Finset ι) {F : ι → α → ℝ} [h : ∀ i, Auto (F i)] : Auto fun a => ∑ i ∈ s, F i a := ⟨.sum s fun i => (h i).out⟩
instance [hf : Auto f] : Auto fun a => |f a| := ⟨hf.out.abs⟩
instance [hf : Auto f] : Auto fun a => -f a := ⟨hf.out.neg⟩
instance [hf : Auto f] (c : ℝ) : Auto fun a => f a / c := ⟨hf.out.div c⟩
instance [hf : Auto f] [hg : Auto g] : Auto fun a => f a * g a := ⟨hf.out.mul hg.out⟩
instance [hf : Auto f] [hg : Auto g] : Auto fun a => f a - g a := ⟨hf.out.sub hg.out⟩
instance [hf : Auto f] [hg : Auto g] : Auto fun a => f a + g a := ⟨hf.out.add hg.out⟩
instance [Finite α] : Auto f := ⟨.of_finite f⟩
instance (E : α → Prop) : Auto fun a => I (E a) := ⟨.ind E⟩
instance (c : ℝ) : Auto fun _ : α => c := ⟨.const c⟩
end Instances

end Vrf.Math
