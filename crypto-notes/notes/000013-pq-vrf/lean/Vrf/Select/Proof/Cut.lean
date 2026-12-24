import Vrf.Select.Proof.Split
/-! # Averages over one answer -/
noncomputable section
namespace Vrf.Select
open Classical Common Function Vrf.Qrom
open scoped ENNReal
variable {X B : Type} {V : X → Type} [Fintype X] [∀ x, Fintype (V x)] (ν : (x : X) → PMF (V x))
set_option linter.unusedSectionVars false

theorem tables_apply (g : Table V) : tables ν g = ∏ x, ν x (g x) := rfl
theorem tables_swap (g : Table V) (x v) : tables ν g * ν x v = tables ν (update g x v) * ν x (g x) := by
  simp only [tables_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), ← Finset.mul_prod_erase _ _ (Finset.mem_univ x), update_self,
    Finset.prod_congr rfl (g := fun y => ν y (g y)) (f := fun y => ν y (update g x v y))
      fun y hy => by rw [update_of_ne (Finset.ne_of_mem_erase hy)]]
  ring
theorem sum_pmf {β : Type} [Fintype β] (p : PMF β) : ∑ b, p b = 1 := by rw [← p.tsum_coe, tsum_fintype]
theorem redraw (x : X) (F : Table V → ℝ≥0∞) :
    ∑ g, tables ν g * F g = ∑ g, tables ν g * ∑ v, ν x v * F (update g x v) := by
  let s : Table V × V x → Table V × V x := fun p => (update p.1 x p.2, p.1 x)
  have inv : Involutive s := fun p => by simp [s]
  calc _ = ∑ p : Table V × V x, tables ν p.1 * ν x p.2 * F p.1 := by
        simp only [Fintype.sum_prod_type, mul_right_comm _ (ν x _), ← Finset.mul_sum, sum_pmf, mul_one]
    _ = ∑ p : Table V × V x, tables ν (s p).1 * ν x (s p).2 * F (s p).1 := (Equiv.sum_comp inv.toPerm _).symm
    _ = _ := by simp only [s, ← tables_swap, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
/-- The masses as real numbers. -/
def pr (x : X) (v : V x) : ℝ := (ν x v).toReal
theorem pr_nonneg (x v) : 0 ≤ pr ν x v := ENNReal.toReal_nonneg
theorem ofReal_pr (x v) : .ofReal (pr ν x v) = ν x v := ENNReal.ofReal_toReal ((ν x).apply_ne_top v)
theorem sum_pr (x) : ∑ v, pr ν x v = 1 := by
  rw [← ENNReal.toReal_one, ← sum_pmf (ν x), ENNReal.toReal_sum fun v _ => (ν x).apply_ne_top v]; rfl
theorem sum_pr' (x) : ∑ v, (pr ν x v : ℂ) = 1 := by rw [← Complex.ofReal_sum, sum_pr, Complex.ofReal_one]
/-- E_x, the mean over the answer at x. -/
def avg (x : X) : (Table V → Vec B) →ₗ[ℂ] Table V → Vec B :=
  LinearMap.pi fun g => ∑ v, (pr ν x v : ℂ) • LinearMap.proj (update g x v)
theorem avg_apply (x) (Ψ : Table V → Vec B) (g) : avg ν x Ψ g = ∑ v, (pr ν x v : ℂ) • Ψ (update g x v) := by simp [avg]
/-- 1 - E_x. -/
def cut (x : X) : (Table V → Vec B) →ₗ[ℂ] Table V → Vec B := .id - avg ν x
theorem cut_apply (x) (Ψ : Table V → Vec B) (g) : cut ν x Ψ g = Ψ g - avg ν x Ψ g := rfl
theorem avg_update (x) (Ψ : Table V → Vec B) (g v) : avg ν x Ψ (update g x v) = avg ν x Ψ g := by simp [avg_apply]
theorem avg_move {x y : X} (h : x ≠ y) (Ψ : Table V → Vec B) (g v) :
    avg ν y Ψ (update g x v) = avg ν y (fun g => Ψ (update g x v)) g := by simp only [avg_apply, update_comm h]
theorem nsq_avg [Fintype B] (x) (a : V x → Vec B) : nsq (∑ v, (pr ν x v : ℂ) • a v) ≤ ∑ v, ν x v * nsq (a v) := by
  simpa [sum_pr, ofReal_pr] using nsq_mean_le Finset.univ (pr ν x) (pr_nonneg ν x) a
/-- The product of 1 - E over the points of a tuple if b holds, and else nothing. -/
def cuts (b : Bool) : {t : ℕ} → (Fin t → X) → (Table V → Vec B) →ₗ[ℂ] Table V → Vec B
  | 0, _ => .id
  | _ + 1, z => (if b then cut ν (z 0) else .id).comp (cuts b (Fin.tail z))
theorem cuts_false {t} (z : Fin t → X) : cuts (B := B) ν false z = .id := by
  induction t with
  | zero => rfl
  | succ t ih => simp [cuts, ih]
theorem cuts_move (b) {t} {z : Fin t → X} {x} (h : ∀ i, x ≠ z i) (Ψ : Table V → Vec B) (g v) :
    cuts ν b z Ψ (update g x v) = cuts ν b z (fun g => Ψ (update g x v)) g := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih =>
    have := fun g => ih (z := Fin.tail z) (fun i => h i.succ) g
    cases b
    · simp [cuts_false]
    · simp only [cuts, if_true, LinearMap.comp_apply, cut_apply, avg_move ν (h 0), this]
theorem cuts_mix (b) {t} (z : Fin t → X) : ∃ e : Table V → Table V → ℂ,
    ∀ (B : Type) (Ψ : Table V → Vec B) g, cuts ν b z Ψ g = mix (e g) Ψ := by
  induction t with
  | zero => exact ⟨fun g => Pi.single g 1, fun B Ψ g => by simp [cuts, mix, Pi.single_apply]⟩
  | succ t ih =>
    obtain ⟨e, he⟩ := ih (Fin.tail z)
    cases b
    · exact ⟨e, fun B Ψ g => by simpa [cuts] using he B Ψ g⟩
    · refine ⟨fun g g' => e g g' - ∑ v, pr ν _ v * e (update g (z 0) v) g', fun B Ψ g => ?_⟩
      simp only [cuts, if_true, LinearMap.comp_apply, cut_apply, avg_apply, he]
      simp only [mix, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, sub_smul, Finset.sum_sub_distrib,
        Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
/-- The first point of a tuple gets a new answer. -/
theorem cuts_cons [Fintype B] (b) {t} {z : Fin t → X} {x} (h : ∀ i, x ≠ z i) (Ψ : Table V → Vec B) (F : V x → Table V → ℝ≥0∞)
    (hF : ∀ v g u, F v (update g x u) = F v g) :
    ∑ g, tables ν g * (F (g x) g * nsq (cuts ν b (Fin.cons x z : Fin (t + 1) → X) Ψ g)) ≤ ∑ g, tables ν g * ∑ v, ν x v *
      (F v g * nsq (cuts ν b z (fun g => Ψ (update g x v) - if b then Ψ g else 0) g)) := by
  rw [redraw ν x]
  cases b
  · simp [cuts_false, hF]
  · conv_rhs => rw [redraw ν x]
    refine Finset.sum_le_sum fun g _ => mul_le_mul_right ?_ _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ∀ u, cuts ν true z (fun g => Ψ (update g x v) - Ψ g) (update g x u) =
        cuts ν true z Ψ (update g x v) - cuts ν true z Ψ (update g x u) := fun u => by
      rw [show (fun g => Ψ (update g x v) - Ψ g) = (fun g => Ψ (update g x v)) - Ψ from rfl, map_sub, Pi.sub_apply,
        ← cuts_move ν _ h, update_idem]
    simp only [update_self, hF, if_true, e, mul_left_comm (ν x _) (ν x v), mul_left_comm (ν x _) (F v g), ← Finset.mul_sum]
    refine mul_le_mul_right (mul_le_mul_right (le_trans (le_of_eq ?_) (nsq_avg ν x _)) _) _
    simp only [cuts, if_true, LinearMap.comp_apply, cut_apply, avg_apply, Fin.cons_zero, Fin.tail_cons, update_idem, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, sum_pr', one_smul]
end Vrf.Select
