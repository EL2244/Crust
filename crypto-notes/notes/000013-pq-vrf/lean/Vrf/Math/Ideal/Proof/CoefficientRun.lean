import Vrf.Math.Ideal.Statement
import Common.Tools.Law
import Common.Tools.Calls
import Common.Hops.Proof.LawVia
/-! # Runs with their transcripts, and the H-coefficient method in `ℝ≥0∞` -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {Z α : Type} {R : Z → Type}

/-- The law of result and transcript on fixed tables, from the earlier calls `L`. -/
def run (g : (z : Z) → R z) (p : Prog Z R α) (L : Transcript R) : PMF (α × Transcript R) :=
  fixed g (p.serve (fun z L => (fun v => (v, ⟨z, v⟩ :: L)) <$> call z) L)
theorem run_nil (g : (z : Z) → R z) (p : Prog Z R α) : fixed g (transcript p) = run g p [] := rfl
theorem run_ret (g : (z : Z) → R z) (a : α) (L) : run g (.ret a) L = .pure (a, L) := rfl
theorem run_draw {β : Type} (g : (z : Z) → R z) (q : PMF β) (k : β → Prog Z R α) (L) :
    run g (.draw q k) L = q.bind fun b => run g (k b) L := rfl
theorem run_ask (g : (z : Z) → R z) (z : Z) (k : R z → Prog Z R α) (L) :
    run g (.ask z k) L = run g (k (g z)) (⟨z, g z⟩ :: L) := rfl
theorem run_fst (g : (z : Z) → R z) (p : Prog Z R α) (L) : (run g p L).map Prod.fst = fixed g p := by
  induction p generalizing L with
  | ret a => exact PMF.pure_map _ _
  | draw q k ih => rw [run_draw, PMF.map_bind]; simp only [ih]; rfl
  | ask z k ih => rw [run_ask, ih]; rfl
theorem mean_fixed (g : (z : Z) → R z) (p : Prog Z R α) (φ : α → ℝ≥0∞) :
    mean (fixed g p) φ = mean (run g p []) fun r => φ r.1 := by rw [← run_fst g p [], mean_map]

/-- A run makes no more marked calls than the program's count. -/
theorem run_count {o : Z → Bool} (g : (z : Z) → R z) {p : Prog Z R α} {m : ℕ} (hp : p.Calls o m) (L) :
    ∀ r ∈ (run g p L).support, r.2.countP (o ·.1) ≤ L.countP (o ·.1) + m := by
  induction p generalizing L m with
  | ret a => intro r hr; rw [run_ret, PMF.mem_support_pure_iff] at hr; subst hr; simp
  | draw q k ih =>
    intro r hr; rw [run_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, -, hb⟩ := hr; exact ih b (hp b) L r hb
  | ask z k ih =>
    intro r hr; have := ih _ (hp.2 _) _ r hr; have h1 := hp.1
    rw [List.countP_cons] at this
    cases h : o z <;> simp [h] at this h1 ⊢ <;> omega

/-- The share of the program's own draws in the chance of a result and a transcript. -/
def weight : Prog Z R α → Transcript R → α × Transcript R → ℝ≥0∞
  | .ret a, L, r => ind (r = (a, L))
  | .draw q k, L, r => mean q fun b => weight (k b) L r
  | .ask z k, L, r => ∑' v, weight (k v) (⟨z, v⟩ :: L) r
theorem weight_eq_zero (p : Prog Z R α) (L : Transcript R) (r : α × Transcript R) (h : ¬ L ⊆ r.2) : weight p L r = 0 := by
  induction p generalizing L with
  | ret a => exact ind_neg fun e => h (by subst e; exact fun _ h => h)
  | draw q k ih => simp only [weight, ih _ L h, mean_const]
  | ask z k ih =>
    simp only [weight, ENNReal.tsum_eq_zero]
    exact fun v => ih v _ fun s => h fun _ m => s (List.mem_cons_of_mem _ m)
theorem run_apply (g : (z : Z) → R z) (p : Prog Z R α) (L : Transcript R) (hL : Agrees g L) (r : α × Transcript R) :
    run g p L r = weight p L r * ind (Agrees g r.2) := by
  induction p generalizing L with
  | ret a =>
    rw [run_ret, weight, PMF.pure_apply]
    split_ifs with h
    · subst h; rw [ind_pos rfl, ind_pos hL, one_mul]
    · rw [ind_neg h, zero_mul]
  | draw q k ih =>
    rw [run_draw, weight, ← mean_mul_const, PMF.bind_apply]; simp only [ih _ L hL]; rfl
  | ask z k ih =>
    rw [run_ask, weight, ih _ _ (fun e he => by rcases List.mem_cons.1 he with rfl | he; exacts [rfl, hL e he]),
      ← ENNReal.tsum_mul_right, tsum_eq_single (g z)]
    intro v hv
    by_cases ha : Agrees g r.2
    · rw [weight_eq_zero _ _ _ fun s => hv (ha _ (s List.mem_cons_self)).symm, zero_mul]
    · rw [ind_neg ha, mul_zero]
theorem run_agrees (g : (z : Z) → R z) (p : Prog Z R α) : ∀ r ∈ (run g p []).support, Agrees g r.2 := fun r hr => by
  by_contra h
  exact hr (by rw [run_apply g p [] (fun _ h => nomatch h), ind_neg h, mul_zero])
theorem mean_run {Ω : Type} (μ : PMF Ω) (g : Ω → (z : Z) → R z) (p : Prog Z R α) (φ : Ω → α × Transcript R → ℝ≥0∞) :
    mean μ (fun ω => mean (run (g ω) p []) (φ ω)) =
      ∑' r, weight p [] r * mean μ fun ω => ind (Agrees (g ω) r.2) * φ ω r := by
  have e : ∀ ω r, run (g ω) p [] r = _ := fun ω => run_apply (g ω) p [] fun _ h => nomatch h
  simp only [mean, e, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun r => tsum_congr fun ω => by ring

/-- The method on one side: the good part of the second world lies under the first. -/
theorem good_le {Ω₀ Ω₁ : Type} (μ₀ : PMF Ω₀) (μ₁ : PMF Ω₁) (g₀ : Ω₀ → (z : Z) → R z) (g₁ : Ω₁ → (z : Z) → R z)
    (Bad : Transcript R → Ω₁ → Prop) (c : ℝ≥0∞)
    (h : ∀ τ, c * mean μ₁ (fun ω => ind (Agrees (g₁ ω) τ ∧ ¬ Bad τ ω)) ≤ mean μ₀ fun ω => ind (Agrees (g₀ ω) τ))
    (p : Prog Z R α) (φ : α → ℝ≥0∞) :
    c * mean μ₁ (fun ω => mean (run (g₁ ω) p []) fun r => ind (¬ Bad r.2 ω) * φ r.1) ≤
      mean μ₀ fun ω => mean (run (g₀ ω) p []) fun r => φ r.1 := by
  rw [mean_run, mean_run, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun r => ?_
  simp only [← mul_assoc, ← ind_and, mean_mul_const]
  simp only [mul_assoc]
  rw [mul_left_comm c, ← mul_assoc c]
  exact mul_le_mul_right (mul_le_mul_left (h r.2) _) _

end Vrf.Ideal
