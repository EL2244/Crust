import Vrf.Qrom.Witness.Samples
import Quantum.Proof.Side
import Quantum.Lift.Proof.Mixture
/-! # Means over independent samples -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum Matrix Finset Function
open scoped ENNReal
variable {X Y α β : Type} {r : ℕ}

/-- The table of samples as answers to all calls. -/
def tab (O : X → Y) : (c : Empty ⊕ X) → Both (fun _ => Unit) X Y c | .inl _ => () | .inr x => O x
/-- The value of a routine on the table. -/
def ev [Zero β] (O : X → Y) : Prog (Empty ⊕ X) (Both (fun _ => Unit) X Y) β → β
  | .ret b => b
  | .draw .. => 0
  | .ask c k => ev O (k (tab O c))
theorem law_ev [Zero β] (O : X → Y) {o j} {f : Prog (Empty ⊕ X) (Both (fun _ => Unit) X Y) β} (u : Law.Plain o f j) :
    lawWith (fixedHost (tab O)) f () = .pure (ev O f, ()) := by
  induction f generalizing j with
  | ret a => rfl
  | draw p k ih => exact u.elim
  | ask x k ih => rw [lawWith, fixedHost, PMF.pure_bind]; exact ih _ (u.2.2 _)
theorem law_lead [Zero β] (O : X → Y) {a j} {f : Prog (Empty ⊕ X) (Both (fun _ => Unit) X Y) β} (u : Lead a j f) :
    lawWith (fixedHost (tab O)) f () = .pure (ev O f, ()) := by
  match f, u with
  | .ret _, _ => rfl
  | .ask (.inr x) k, u => rw [lawWith, fixedHost, PMF.pure_bind]; exact law_ev O (u _)
variable [Fintype X] [Fintype Y]
theorem iid_apply (ν : PMF Y) (O : X → Y) : iid X ν O = ∏ j, ν (O j) := rfl
theorem sum_pmf (p : PMF Y) : ∑ y, p y = 1 := (tsum_fintype _).symm.trans p.tsum_coe
theorem resample (ν : PMF Y) (x : X) (F : (X → Y) → ℝ≥0∞) :
    ∑ v, ν v * ∑ O, iid X ν O * F (update O x v) = ∑ O, iid X ν O * F O := by
  let e : Y × (X → Y) ≃ Y × (X → Y) := ⟨fun a => (a.2 x, update a.2 x a.1), fun a => (a.2 x, update a.2 x a.1),
    fun a => by simp, fun a => by simp⟩
  have w (v : Y) (O : X → Y) : ν v * iid X ν O = ν (O x) * iid X ν (update O x v) := by
    rw [iid_apply, iid_apply, ← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ _ (mem_univ x), update_self,
      prod_congr rfl (g := fun j => ν (O j)) (f := fun j => ν (update O x v j)) fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]]
    ring
  calc _ = ∑ a : Y × (X → Y), ν (e a).1 * (iid X ν (e a).2 * F (e a).2) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun O _ => by rw [← mul_assoc, w, mul_assoc]; rfl
    _ = _ := by
        rw [e.sum_comp fun a => ν a.1 * (iid X ν a.2 * F a.2), Fintype.sum_prod_type]
        simp only [← mul_sum, ← sum_mul, sum_pmf, one_mul]
theorem mean_low' (ν : PMF Y) (p : Prog (Empty ⊕ X) (Both (fun _ => Unit) X Y) α) (T : X → Option Y)
    (H : (x : Empty) → Unit → PMF (Unit × Unit)) (φ) : mean H (low (fun _ => ν) p T) () φ =
      ∑ O, iid X ν O * mean (fixedHost (tab fun x => (T x).getD (O x))) p () φ := by
  induction p generalizing T with
  | ret a => rw [low_ret]; simp only [mean_ret, ← sum_mul, sum_pmf, one_mul]
  | draw q k ih =>
    rw [low_draw]
    simp only [mean_draw, ih, mul_sum, ← ENNReal.tsum_mul_left]
    rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [mul_left_comm]
  | ask c k ih =>
    have fix (O : X → Y) : mean (fixedHost (tab O)) (.ask c k) () φ = mean (fixedHost (tab O)) (k (tab O c)) () φ := by
      rw [mean_ask, fixedHost, tsum_pure_mul' (tab O c, ()) fun r => mean (fixedHost (tab O)) (k r.1) r.2 φ]
    simp only [fix]
    rcases c with c | x
    · exact c.elim
    cases h : T x with
    | some v => rw [low_some _ k h, ih]; simp only [tab, h, Option.getD_some]
    | none =>
      rw [low_none _ k h, mean_draw, tsum_fintype, ← resample ν x]
      refine sum_congr rfl fun v _ => ?_
      rw [ih]
      refine congrArg _ (sum_congr rfl fun O _ => ?_)
      have : (fun y => (update T x (some v) y).getD (O y)) = fun y => (T y).getD (update O x v y) := funext fun y => by
        by_cases e : y = x
        · subst e; simp [h]
        · simp [update_of_ne e]
      rw [this]; simp only [tab, h, Option.getD_none, update_self]
/-- The mean over independent samples, in real numbers. -/
def ex (X : Type) [Fintype X] (ν : PMF Y) (F : (X → Y) → ℝ) : ℝ := ∑ O, (∏ j, (ν (O j)).toReal) * F O
theorem ex_def [Fintype (X → Y)] (ν : PMF Y) (F : (X → Y) → ℝ) : ex X ν F = ∑ O, (∏ j, (ν (O j)).toReal) * F O := by
  unfold ex; convert rfl
theorem mass_true (p : PMF Bool) : Core.mass p {true} = (p true).toReal := by
  rw [Core.mass, PMF.toOuterMeasure_apply_singleton]
theorem truth_mean (B : Bare X Y) (ν : PMF Y) : truth B ν =
    (∑ O, iid X ν O * mean (fixedHost (tab O)) (B.shadow ()) () fun r => if r.1 = true then 1 else 0).toReal := by
  have a : Env.closed.law (aside (fun _ => ν) (B.shadow ())) true = mean Env.closed.answer (aside (fun _ => ν) (B.shadow ())) ()
      fun r => if r.1 = true then 1 else 0 := by
    refine (congrArg (fun p : PMF Bool => p true) (PMF.pure_bind _ _)).trans ((map_fst_apply ..).trans ?_)
    congr; funext r; congr
  rw [truth, mass_true, a, aside_eq_low]
  exact congrArg _ (mean_low' ν _ _ Env.closed.answer fun r => if r.1 = true then 1 else 0)
theorem truth_eq {B : Bare X Y} {q d n} (u : Fits B q d n) (ν : PMF Y) :
    truth B ν = ex X ν fun O => (B.tree ()).real (tab O) (ev O) (· = true) B.start := by
  rw [truth_mean, ENNReal.toReal_sum, ex]
  · refine sum_congr rfl fun O _ => ?_
    have f := real_form (tab O) (ev O) (· = true) (u.1.2 ()) B.start
    rw [ENNReal.toReal_mul, iid_apply, ENNReal.toReal_prod, ← ENNReal.toReal_ofReal f.1, f.2]
    congr 2
    exact (mean_eq_form _ _ _ (u.1.2 ()) (fun f s h => law_lead O h) u.1.1 ()).trans (by congr; funext r; congr)
  · exact fun O _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top
      (mean_le _ _ _ fun y => by split <;> simp))
theorem guess_eq (sim : (Fin r → Y) → PMF Bool) (ν : PMF Y) : guess sim ν = ex (Fin r) ν fun s => (sim s true).toReal := by
  rw [guess, mass_true, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun _ _ =>
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ex_def]
  exact sum_congr rfl fun s _ => by rw [ENNReal.toReal_mul, iid_apply, ENNReal.toReal_prod]
theorem sum_real (ν : PMF Y) : ∑ y, (ν y).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun v _ => ν.apply_ne_top v, sum_pmf]; rfl
theorem ex_prod (ν : PMF Y) (h : X → Y → ℝ) : ex X ν (fun O => ∏ j, h j (O j)) = ∏ j, ∑ y, (ν y).toReal * h j y := by
  rw [prod_univ_sum, Fintype.piFinset_univ, ex]; simp only [prod_mul_distrib]
theorem ex_const (ν : PMF Y) (c : ℝ) : ex X ν (fun _ => c) = c := by
  have := ex_prod (X := X) ν fun _ _ => 1
  simp only [ex, prod_const_one, mul_one, sum_real] at this
  rw [ex, ← sum_mul, this, one_mul]
theorem ex_mono (ν : PMF Y) {F F' : (X → Y) → ℝ} (h : ∀ O, F O ≤ F' O) : ex X ν F ≤ ex X ν F' :=
  sum_le_sum fun O _ => mul_le_mul_of_nonneg_left (h O) (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
theorem ex_lin (ν : PMF Y) (a b c : ℝ) (F F' : (X → Y) → ℝ) :
    ex X ν (fun O => a + b * F O + c * F' O) = a + b * ex X ν F + c * ex X ν F' := by
  conv_rhs => rw [← ex_const (X := X) ν a]
  simp only [ex, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
theorem ex_pure (y : Y) (F : (X → Y) → ℝ) : ex X (.pure y) F = F fun _ => y := by
  rw [ex, sum_eq_single (fun _ => y) (fun O _ h => ?_) (by simp)]
  · simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ j) (by simp [hj]), zero_mul]
theorem ex_succ (ν : PMF Y) (n : ℕ) (F : (Fin (n + 1) → Y) → ℝ) :
    ex (Fin (n + 1)) ν F = ∑ y, (ν y).toReal * ex (Fin n) ν fun O => F (Fin.cons y O) := by
  rw [ex_def, ← (Fin.consEquiv fun _ => Y).sum_comp, Fintype.sum_prod_type]
  simp only [ex_def, mul_sum, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc]
  rfl
/-- The first two moments of a sum of centred terms. -/
theorem moments (ν : PMF Y) (h : Y → ℝ) (h0 : ∑ y, (ν y).toReal * h y = 0) (n : ℕ) :
    ex (Fin n) ν (fun O => ∑ j, h (O j)) = 0 ∧ ex (Fin n) ν (fun O => (∑ j, h (O j)) ^ 2) = n * ∑ y, (ν y).toReal * h y ^ 2 := by
  induction n with
  | zero => simp [ex]
  | succ n ih =>
    have a (y) : ex (Fin n) ν (fun O => h y + ∑ j, h (O j)) = h y := by
      simpa [ih.1] using ex_lin ν (h y) 1 0 (fun O : Fin n → Y => ∑ j, h (O j)) 0
    have b (y) : ex (Fin n) ν (fun O => (h y + ∑ j, h (O j)) ^ 2) = h y ^ 2 + n * ∑ y, (ν y).toReal * h y ^ 2 := by
      have := ex_lin ν (h y ^ 2) (2 * h y) 1 (fun O : Fin n → Y => ∑ j, h (O j)) fun O => (∑ j, h (O j)) ^ 2
      rw [ih.1, ih.2, mul_zero, add_zero, one_mul] at this
      exact (congrArg _ (funext fun O => by ring)).trans this
    simp only [ex_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, a, b, h0, mul_add, sum_add_distrib, ← sum_mul, sum_real]
    exact ⟨trivial, by push_cast; ring⟩
theorem coin_true {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p true).toReal = p := by
  simp [coin, min_eq_left (ENNReal.ofReal_le_one.2 h1), h0]
theorem coin_false {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (coin p false).toReal = 1 - p := by
  have := sum_real (coin p)
  rw [Fintype.sum_bool, coin_true h0 h1] at this; linarith
end Vrf.Qrom.Samples.Witness
