import Vrf.Qrom.Proof.Hide.Unread
import Vrf.Qrom.Proof.Plant.Finite
/-! # Secrets that are shown one by one -/
noncomputable section
namespace Vrf.Qrom
open Classical Common Function
open Quantum hiding mean mean_map mean_bind mean_const mean_mul mean_mono
open scoped ENNReal
variable {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem logged_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    logged (p.bind f) = (logged p).bind fun r => (fun r' => (r'.1, r.2 ++ r'.2)) <$> logged (f r.1) := by
  induction p with
  | ret a => exact (bind_ret _).symm
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih =>
    refine congrArg (Prog.ask z) (funext fun v => ?_)
    rw [ih, Law.map_bind, Law.map_eq, Law.bind_assoc]
    exact congrArg _ (funext fun r => Law.bind_assoc ..)
theorem leaves_support {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) (g : Table V) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret b => intro a ha; rw [fixed, PMF.mem_support_pure_iff] at ha; exact ha ▸ h
  | draw q k ih =>
    intro a ha
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 ha
    exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem shown_serve {host : (x : Q) → σ → Prog Z V (R x × σ)} {cell : Q → Z} {shown : σ → Z → Prop}
    (step : ∀ y s, Leaves (fun r => ∀ x, cell x ∈ r.2 ∨ shown s (cell x) → shown r.1.2 (cell x)) (logged (host y s)))
    (g : Table V) (p : Prog Q R α) (s : σ) :
    ∀ r ∈ (fixed g (logged (p.serve host s))).support, ∀ x, cell x ∈ r.2 ∨ shown s (cell x) → shown r.1.2 (cell x) := by
  induction p generalizing s with
  | ret b =>
    intro r hr x hx
    obtain rfl : r = ((b, s), []) := (PMF.mem_support_pure_iff ..).1 hr
    exact hx.resolve_left List.not_mem_nil
  | draw q k ih =>
    intro r hr
    obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b s r hb
  | ask y k ih =>
    intro r hr x hx
    rw [Prog.serve, logged_bind, fixed_bind'] at hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rw [fixed_map] at hr
    obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have a := leaves_support (step y s) g u hu x
    refine ih _ _ r' hr' x ?_
    rcases hx with hx | hx
    · exact (List.mem_append.1 hx).elim (fun m => .inr (a (.inl m))) .inl
    · exact .inr (a (.inr hx))

theorem cells : Cells := by
  intro Q Z R V ν G cell shown a o ε hε _ first step hides share P
  let U : Prog Z V (Q × G.σ) := G.start.bind (P.serve (G.host false))
  let φ (g : Table V) (r : Q × G.σ) := ind (a r.1 ∧ o r.1) * fixed g (G.hit r.2 r.1) True
  let P' : Prog Z V (Q × Prop) := G.start.bind fun s => (P.serve (G.watch a) (s, False)).bind fun r =>
    (G.hit r.2.1 r.1).bind fun e => .ret (r.1, a r.1 ∧ o r.1 ∧ ¬ r.2.2 ∧ e)
  refine Env.pr_le_ofReal _ hε ((mean_ind_true _).symm.trans_le ?_)
  have e : mean ((Env.random ν).law (Prod.snd <$> P')) ind = mean ((Env.random ν).law P') fun r => ind r.2 := by
    rw [Lifting.law_random, Lifting.law_random, lazy_map, mean_map]
  refine le_trans (le_of_eq ((congrArg (fun p => mean ((Env.random ν).law p) ind) ?_).trans e))
    (random_le ν P' _ (fun r => [cell r.1]) fun l => ?_)
  · simp only [P', Law.map_eq, Law.bind_assoc]; rfl
  let ψ (g : Table V) (z : Z) (r : (Q × G.σ) × List Z) := ind (cell r.1.1 = z ∧ z ∉ r.2) * φ g r.1
  have one (g) : mean (fixed g P') (fun y => ind y.2 * ind (∀ z ∈ [cell y.1], z ∈ l)) ≤
      ∑ z ∈ l.toFinset, mean (fixed g (logged U)) (ψ g z) := by
    refine le_trans (b := mean (fixed g U) fun r => ind (cell r.1 ∈ l) * φ g r) ?_ ?_
    · simp only [P', U, mean_fixed_bind]
      refine mean_mono _ fun s _ => le_trans (mean_mono _ fun r _ => ?_)
        (mean_watch G a g P (s, False) fun r => ind (cell r.1 ∈ l) * φ g r).le
      simp only [φ, mean_fixed_ret, ← mean_ind_true, ← mean_mul, ← ind_and, List.mem_singleton, forall_eq]
      exact mean_mono _ fun e _ => ind_mono fun u => ⟨u.2, ⟨u.1.1, u.1.2.1⟩, u.1.2.2.2⟩
    · conv_lhs => rw [← logged_fst U, fixed_map, mean_map]
      rw [← mean_sum]
      refine mean_mono _ fun r hr => ?_
      by_cases m : cell r.1.1 ∈ l
      · refine le_trans ?_ (Finset.single_le_sum (f := fun z => ψ g z r) (fun _ _ => zero_le) (List.mem_toFinset.2 m))
        by_cases c : cell r.1.1 ∈ r.2
        · have sh : shown r.1.2 (cell r.1.1) := by
            rw [logged_bind, fixed_bind'] at hr
            obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
            rw [fixed_map] at hr
            obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
            exact shown_serve step g P u.1 r' hr' _ ((List.mem_append.1 c).elim
              (fun m => .inr (leaves_support first g u hu _ m)) .inl)
          by_cases b : a r.1.1 ∧ o r.1.1
          · simp [φ, hides g _ _ b.1 b.2 sh, PMF.pure_apply]
          · simp only [φ, ind_neg b, zero_mul, mul_zero]; exact zero_le
        · simp only [ψ, ind_pos m, c, true_and, not_false_eq_true, ind_true, le_rfl]
      · rw [ind_neg m, zero_mul]; exact zero_le
  refine (mean_mono _ fun g _ => one g).trans ?_
  rw [mean_sum, Finset.sum_congr rfl fun z hz => redraw ν (List.mem_toFinset.1 hz) _, ← mean_sum]
  refine mean_le _ fun g _ => ?_
  have two (z) : mean (ν z) (fun v => mean (fixed (update g z v) (logged U)) (ψ (update g z v) z)) ≤
      mean (fixed g (logged U)) fun r => ind (cell r.1.1 = z) * .ofReal ε := by
    rw [mean_congr _ fun v _ => unseen g z v U _ fun r hr => by simp only [ψ, hr, not_true, and_false, ind_false, zero_mul],
      mean_comm]
    refine mean_mono _ fun r _ => ?_
    simp only [ψ, φ, mean_mul]
    by_cases c : cell r.1.1 = z
    · subst c
      refine mul_le_mul' (ind_mono And.left) ?_
      by_cases b : a r.1.1 ∧ o r.1.1
      · rw [ind_pos b, one_mul]; exact share g _ _ b.1 b.2
      · rw [ind_neg b, zero_mul]; exact zero_le
    · simp [c]
  refine (Finset.sum_le_sum fun z _ => two z).trans ?_
  rw [← mean_sum]
  refine mean_le _ fun r _ => ?_
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left' ?_
  refine (Finset.sum_le_sum_of_subset (Finset.subset_insert (cell r.1.1) _)).trans ?_
  rw [Finset.sum_eq_single (cell r.1.1) (fun y _ ne => ind_neg ne.symm) (by simp)]
  exact ind_le_one _
end Vrf.Qrom
