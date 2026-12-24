import Vrf.Select.Proof.Name
import Quantum.Proof.BaseForm
/-! # Norms of families of vectors, and the factor W for one name -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B N I α : Type} {V : X → Type}
set_option linter.unusedSectionVars false

def rt (x : ℝ≥0∞) : ℝ≥0∞ := x ^ (1 / 2 : ℝ)
theorem rt_mono {x y : ℝ≥0∞} (h : x ≤ y) : rt x ≤ rt y := ENNReal.rpow_le_rpow h (by norm_num)
theorem le_of_rt {x y : ℝ≥0∞} (h : rt x ≤ rt y) : x ≤ y := (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h
theorem rt_mul (x y : ℝ≥0∞) : rt (x * y) = rt x * rt y := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
theorem rt_ofReal {x : ℝ} (h : 0 ≤ x) : rt (.ofReal x) = .ofReal √x := by
  rw [rt, ENNReal.ofReal_rpow_of_nonneg h (by norm_num), Real.sqrt_eq_rpow]
theorem rt_sq {x : ℝ} (h : 0 ≤ x) : rt (.ofReal (x ^ 2)) = .ofReal x := by rw [rt_ofReal (sq_nonneg _), Real.sqrt_sq h]
theorem rt_nat (n : ℕ) : rt n = .ofReal √n := by rw [← ENNReal.ofReal_natCast, rt_ofReal (Nat.cast_nonneg _)]
variable [Fintype B]
theorem rt_add_le (w : I → ℝ≥0∞) (a b : I → Vec B) :
    rt (∑' i, w i * nsq (a i + b i)) ≤ rt (∑' i, w i * nsq (a i)) + rt (∑' i, w i * nsq (b i)) := by
  have e : ∀ a : I → Vec B, ∑' i, w i * nsq (a i) = ∑' p : I × B, w p.1 * ‖a p.1 p.2‖ₑ ^ 2 := fun a => by
    simp only [ENNReal.tsum_prod', nsq, tsum_fintype, Finset.mul_sum]
  rw [e, e, e]
  refine le_trans (rt_mono (ENNReal.tsum_le_tsum fun p => ?_)) (Quantum.tsum_sq_add_le (fun p : I × B => w p.1) _ _)
  exact mul_le_mul_right (pow_le_pow_left' (enorm_add_le _ _) 2) _
theorem nsq_neg (a : Vec B) : nsq (-a) = nsq a := by simp [nsq]
theorem rt_sum_le {ι : Type} (s : Finset ι) (w : I → ℝ≥0∞) (a : ι → I → Vec B) :
    rt (∑' i, w i * nsq (∑ j ∈ s, a j i)) ≤ ∑ j ∈ s, rt (∑' i, w i * nsq (a j i)) := by
  induction s using Finset.induction_on with
  | empty => simp [rt]
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (rt_add_le w _ _).trans (add_le_add_right ih _)
/-- Jensen's inequality for weights of sum 1 at most. -/
theorem nsq_mean_le {ι : Type} (s : Finset ι) (c : ι → ℝ) (h0 : ∀ i, 0 ≤ c i) (a : ι → Vec B) :
    nsq (∑ i ∈ s, (c i : ℂ) • a i) ≤ .ofReal (∑ i ∈ s, c i) * ∑ i ∈ s, .ofReal (c i) * nsq (a i) := by
  simp only [nsq, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (h0 _), ← Finset.mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (h0 i) (sq_nonneg _),
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun i _ => h0 i)]
  refine ENNReal.ofReal_le_ofReal (le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _ => h0 i) (fun i _ => mul_nonneg (h0 i) (sq_nonneg _)) fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; exact le_of_eq (by ring)
theorem nsq_sum_le {ι : Type} (s : Finset ι) (a : ι → Vec B) : nsq (∑ i ∈ s, a i) ≤ s.card * ∑ i ∈ s, nsq (a i) := by
  simpa using nsq_mean_le s (fun _ => 1) (fun _ => zero_le_one) a
attribute [local irreducible] nsq

variable [Fintype X] [∀ x, Fintype (V x)]
/-- A fixed combination of the vectors for all tables. -/
def mix (c : Table V → ℂ) : (Table V → Vec B) →ₗ[ℂ] Vec B := ∑ g, c g • LinearMap.proj g
theorem mix_apply (c : Table V → ℂ) (Ψ : Table V → Vec B) : mix c Ψ = ∑ g, c g • Ψ g := by simp [mix]
theorem map_mix {B' : Type} [Fintype B'] (L : Vec B →ₗ[ℂ] Vec B') (c : Table V → ℂ) (Ψ : Table V → Vec B) :
    L (mix c Ψ) = mix c fun g => L (Ψ g) := by simp [mix_apply]
/-- The work, with one call for the output. -/
def wk (q d h : ℕ) : ℝ≥0∞ := .ofReal (Core.work q d (h + 1))
theorem rt_wk (q d h : ℕ) : rt (wk q d h) = rt (h + 1) + 2 * rt (d * q) := by
  rw [wk, Core.work, rt_sq (by positivity), ← Nat.cast_mul d, ← Nat.cast_add_one (R := ℝ≥0∞) h, rt_nat, rt_nat,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp [mul_comm]

/-- Each member i of the family has a path, a point, a new answer, a combination of tables and a weight. If b holds, the
run on the old table is subtracted. -/
theorem split (T : Skel X α) (P : T.Ops V B) {q d h} (c : T.Caps q d h) (ok : T.Ok P) (χ : Table V → Vec B) (b : Bool)
    (π : I → T.Path) (x : I → X) (v : (i : I) → V (x i)) (e : I → Table V → ℂ) (w : I → ℝ≥0∞) {K : ℝ≥0∞}
    (first : ∑' i, w i * (ind (T.asks (π i) (x i) ↔ b) * nsq (mix (e i) fun g => T.fin P g (π i) (χ g))) ≤
      (if b then (h : ℝ≥0∞) else 1) * K)
    (terms : ∀ m : Mode, ∑' i, w i * ∑ s ∈ Finset.range (d + 1),
      nsq (mix (e i) fun g => T.term m g (x i) (v i) s P ∅ d (π i) (χ g)) ≤ m.budget q h * K) :
    ∑' i, w i * nsq (mix (e i) fun g => T.fin P (update g (x i) (v i)) (π i) (χ g) - if b then T.fin P g (π i) (χ g) else 0) ≤
      (if b then 4 else 1) * wk q d h * K := by
  let t (m : Mode) (s : ℕ) (i : I) := mix (e i) fun g => T.term m g (x i) (v i) s P ∅ d (π i) (χ g)
  let f (i : I) := mix (e i) fun g => T.fin P g (π i) (χ g)
  let f' (i : I) := (if T.asks (π i) (x i) then 0 else f i) - if b then f i else 0
  have eq : ∀ i, (mix (e i) fun g => T.fin P (update g (x i) (v i)) (π i) (χ g) - if b then T.fin P g (π i) (χ g) else 0) =
      f' i + t .ask 0 i + (∑ s ∈ Finset.range d, t .new (s + 1) i + -∑ s ∈ Finset.range d, t .old (s + 1) i) := fun i => by
    simp only [T.telescope P c ok (Finset.notMem_empty _), f', f, t, mix_apply, Finset.sum_sub_distrib, smul_sub, smul_add,
      Finset.smul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.range d), Finset.sum_comm (s := Finset.range d)]
    split_ifs <;> simp <;> abel
  have lay : ∀ m, m.budget q h = q → rt (∑' i, w i * nsq (∑ s ∈ Finset.range d, t m (s + 1) i)) ≤ rt (d * q) * rt K := fun m hm => by
    rw [← rt_mul, mul_assoc, ← hm]
    refine rt_mono (le_trans ?_ (mul_le_mul_right (terms m) _))
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [mul_left_comm, Finset.sum_range_succ']
    exact mul_le_mul_right ((nsq_sum_le _ _).trans (by rw [Finset.card_range]; exact mul_le_mul_right le_self_add _)) _
  have ask : ∑' i, w i * nsq (t .ask 0 i) ≤ h * K := le_trans (ENNReal.tsum_le_tsum fun i => mul_le_mul_right
    (Finset.single_le_sum (f := fun s => nsq (t .ask s i)) (fun _ _ => zero_le) (Finset.mem_range.2 d.succ_pos)) _) (terms .ask)
  have f1 : ∀ i, nsq (f' i) = ind (T.asks (π i) (x i) ↔ b) * nsq (f i) := fun i => by
    by_cases a : T.asks (π i) (x i) <;> cases b <;> simp [f', a, ind, nsq_neg]
  replace first : ∑' i, w i * nsq (f' i) ≤ (if b then (h : ℝ≥0∞) else 1) * K := by simp only [f1]; exact first
  have one : rt (∑' i, w i * nsq (f' i + t .ask 0 i)) ≤ (if b then 2 else 1) * rt (h + 1) * rt K := by
    cases b
    · rw [if_neg (by simp), one_mul, ← rt_mul, add_mul, add_comm]
      refine rt_mono (le_trans ?_ (add_le_add (first.trans_eq (by simp)) ask))
      rw [← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun i => ?_
      rw [← mul_add]
      by_cases a : T.asks (π i) (x i)
      · simp [f', a]
      · simp [t, T.term_unasked _ _ _ _ _ a, mix_apply]
    · have : rt (h * K) ≤ rt (h + 1) * rt K := by rw [← rt_mul]; exact rt_mono (mul_le_mul_left le_self_add _)
      rw [if_pos rfl, mul_assoc, two_mul]
      exact (rt_add_le w _ _).trans (add_le_add ((rt_mono (first.trans_eq (by simp))).trans this) ((rt_mono ask).trans this))
  simp only [eq]
  refine le_of_rt ((rt_add_le w _ _).trans ((add_le_add one ((rt_add_le w _ _).trans
    (add_le_add (lay .new rfl) (by simpa only [nsq_neg] using lay .old rfl)))).trans ?_))
  rw [rt_mul (_ * _) K, rt_mul _ (wk q d h), rt_wk, ← add_mul, ← add_mul, ← two_mul]
  refine mul_le_mul_left ?_ _
  cases b
  · simp [rt]
  · have : rt 4 = 2 := by simpa using (rt_sq (x := 2) (by norm_num)).symm.trans (by norm_num : rt (.ofReal (2 ^ 2)) = rt 4) |>.symm
    simp only [if_true, this, mul_add]
    exact add_le_add_right (le_mul_of_one_le_left' one_le_two) _

/-- The start of the process that names a point. -/
def lift (ψ : Vec B) : Vec (Option N × B) := fun p => if p.1 = none then ψ p.2 else 0
theorem comp_lift (n : Option N) (ψ : Vec B) : comp n (lift ψ) = if n = none then ψ else 0 := by
  funext b; simp only [comp, lift, LinearMap.funLeft_apply]; split_ifs <;> rfl
theorem nsq_lift [Fintype N] (ψ : Vec B) : nsq (lift (N := N) ψ) = nsq ψ := by
  rw [nsq_comp, Fintype.sum_option]; simp [comp_lift]
/-- The terms for all names are parts of one vector of the process that names. -/
theorem terms_le (T : Skel X α) (P : T.Ops V B) {q d h} (c : T.Caps q d h) (ok : T.Ok P) (χ : Table V → Vec B) (m : Mode)
    (a : (x : X) → V x → ℝ) (π) (e : Table V → ℂ) :
    ∑ x, ∑ v, .ofReal (a x v ^ 2) * ∑ s ∈ Finset.range (d + 1), nsq (mix e fun g => T.term m g x v s P ∅ d π (χ g)) ≤
      m.budget q h * nsq (mix e fun g => T.fin (T.name m a d P ∅ d (m.budget q h)) g π (lift (χ g))) := by
  have r : (m.budget q h : ℝ≥0∞) = ‖((√(m.budget q h) : ℝ) : ℂ)‖ₑ ^ 2 := by
    rw [enorm_real_sq, Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  conv_rhs => rw [r, ← nsq_smul, nsq_comp, Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_sigma]
  refine le_add_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => le_of_eq ?_)
  rw [Finset.mul_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← enorm_real_sq, ← nsq_smul, ← map_smul, ← map_smul, map_mix]
  congr 2; funext g
  rw [Pi.smul_apply, Pi.smul_apply, ← LinearMap.map_smul (T.fin _ g π), T.name_term P (s, ⟨x, v⟩) ∅ g π _ (χ g) c ok] <;> simp [comp_lift]
/-- One name costs the factor W, or 4 W when the old run is subtracted. -/
theorem step (T : Skel X α) (P : T.Ops V B) {q d h} (c : T.Caps q d h) (ok : T.Ok P) (χ : Table V → Vec B) (b : Bool)
    (a : (x : X) → V x → ℝ) (ha : ∀ x, ∑ v, ENNReal.ofReal (a x v ^ 2) ≤ 1) (e : I → Table V → ℂ)
    (u : T.Path → I → X → ℝ≥0∞) (u' : T.Path → I → ℝ≥0∞) (le : ∀ π j x, u π j x ≤ u' π j)
    (sum : ∀ π j, ∑ x, u π j x * ind (T.asks π x ↔ b) ≤ (if b then (h : ℝ≥0∞) else 1) * u' π j) {K : ℝ≥0∞}
    (old : ∑' π, ∑' j, u' π j * nsq (mix (e j) fun g => T.fin P g π (χ g)) ≤ K)
    (new : ∀ m : Mode, ∑' π, ∑' j, u' π j *
      nsq (mix (e j) fun g => T.fin (T.name m a d P ∅ d (m.budget q h)) g π (lift (χ g))) ≤ K) :
    ∑' π, ∑' j, ∑ x, ∑ v, u π j x * .ofReal (a x v ^ 2) *
      nsq (mix (e j) fun g => T.fin P (update g x v) π (χ g) - if b then T.fin P g π (χ g) else 0) ≤
      (if b then 4 else 1) * wk q d h * K := by
  have flat : ∀ F : T.Path → I → (x : X) → V x → ℝ≥0∞, ∑' i : T.Path × I × Σ x, V x, F i.1 i.2.1 i.2.2.1 i.2.2.2 =
      ∑' π, ∑' j, ∑ x, ∑ v, F π j x v := fun F => by simp only [ENNReal.tsum_prod', tsum_fintype, Fintype.sum_sigma]
  rw [← flat]
  refine split T P c ok χ b (fun i : T.Path × I × Σ x, V x => i.1) (·.2.2.1) (·.2.2.2) (fun i => e i.2.1)
    (fun i => u i.1 i.2.1 i.2.2.1 * .ofReal (a i.2.2.1 i.2.2.2 ^ 2)) ?_ fun m => ?_
  · refine (flat fun π j x v => u π j x * .ofReal (a x v ^ 2) *
      (ind (T.asks π x ↔ b) * nsq (mix (e j) fun g => T.fin P g π (χ g)))).trans_le (le_trans ?_ (mul_le_mul_right old _))
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun π => ENNReal.tsum_le_tsum fun j => ?_
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_left (sum π j) _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, mul_assoc]
    exact mul_le_mul_right (mul_le_of_le_one_left' (ha x)) _
  · refine (flat fun π j x v => u π j x * .ofReal (a x v ^ 2) * ∑ s ∈ Finset.range (d + 1),
      nsq (mix (e j) fun g => T.term m g x v s P ∅ d π (χ g))).trans_le (le_trans ?_ (mul_le_mul_right (new m) _))
    simp only [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun π => ENNReal.tsum_le_tsum fun j => ?_
    rw [mul_left_comm]
    refine le_trans ?_ (mul_le_mul_right (terms_le T P c ok χ m a π (e j)) _)
    simp only [Finset.mul_sum (f := fun x => ∑ v, _), Finset.mul_sum (s := Finset.univ), mul_assoc]
    exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun v _ => mul_le_mul_left (le π j x) _
end Vrf.Select
