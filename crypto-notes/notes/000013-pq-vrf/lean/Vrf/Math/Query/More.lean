import Vrf.Math.Query.Posterior
/-! # Marked hits, recorded programs and one coordinate of a product -/
noncomputable section
namespace Vrf.Bounds
open Classical Common Function
open scoped ENNReal
variable {Ω Q α : Type} {R : Q → Type}

/-- `hit_le` when the hidden points are marked and only the marked calls are counted. -/
theorem hit_le_marked {Ξ : Type} (μ : PMF Ω) (ν : PMF Ξ) (X : Ω → Q → Prop) {ε : ℝ≥0∞} (o : Q → Bool)
    (ho : ∀ ω x, X ω x → o x) (hX : ∀ x, mean μ (fun ω => ind (X ω x)) ≤ ε) (g : Ω → Ξ → (x : Q) → R x)
    (g₀ : Ξ → (x : Q) → R x) (hg : ∀ ω ∈ μ.support, ∀ ξ ∈ ν.support, ∀ x, ¬ X ω x → g ω ξ x = g₀ ξ x) (p : Ξ → Prog Q R α)
    {q : ℕ} (hp : ∀ ξ, (p ξ).Calls o q) :
    mean μ (fun ω => mean ν fun ξ => mean (logged (g ω ξ) (p ξ)) fun r => ind (∃ e ∈ r.2, X ω e.1)) ≤ q * ε := by
  rw [mean_congr μ fun ω s => mean_congr ν fun ξ t => mean_logged_hit (hg ω s ξ t) (p ξ), mean_comm]
  refine mean_le _ fun ξ _ => ?_
  rw [mean_comm]
  refine mean_le _ fun r m => le_trans ?_ (mul_le_mul_left (Nat.cast_le.2 (logged_count (hp ξ) m)) ε)
  induction r.2 with
  | nil => simp [ind]
  | cons e V ih =>
    simp only [List.exists_mem_cons_iff, List.countP_cons, Nat.cast_add, add_mul]
    rw [add_comm]
    refine (mean_ind_or_le _ _ _).trans (add_le_add ?_ ih)
    by_cases c : o e.1
    · simpa [c] using hX _
    · have : ∀ ω, ¬ X ω e.1 := fun ω h => c (ho _ _ h)
      simp [this, ind]
/-- The program that also returns its log. -/
def recorded : Prog Q R α → Prog Q R (α × List (Σ x, R x))
  | .ret a => .ret (a, [])
  | .draw p k => .draw p fun b => recorded (k b)
  | .ask x k => .ask x fun y => (recorded (k y)).bind fun r => .ret (r.1, ⟨x, y⟩ :: r.2)
theorem fixed_recorded (g : (x : Q) → R x) (p : Prog Q R α) : fixed g (recorded p) = logged g p := by
  induction p with
  | ret a => rfl
  | draw q k ih => simp only [recorded, fixed, logged, ih]
  | ask x k ih => simp only [recorded, fixed, logged, fixed_bind, ih]; rfl
theorem calls_recorded {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : (recorded p).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun y => Prog.Calls.map (f := fun r : α × List (Σ x, R x) => (r.1, (⟨x, y⟩ : Σ x, R x) :: r.2)) (ih y (h.2 y))⟩
/-- A program whose calls are answered by programs that are certain under `g`. -/
theorem fixed_via {Q' : Type} {R' : Q' → Type} {g : (x : Q') → R' x} {h : (x : Q) → Prog Q' R' (R x)} {f : (x : Q) → R x}
    (e : ∀ x, fixed g (h x) = .pure (f x)) (p : Prog Q R α) : fixed g (p.via h) = fixed f p := by
  induction p with
  | ret a => rfl
  | draw q k ih => simp only [Prog.via, fixed, ih]
  | ask x k ih => simp only [Prog.via, fixed, fixed_bind, e, PMF.pure_bind, ih]
/-- The program, stopped before its marked call number `n + 1`. -/
def cut (o : Q → Bool) : Prog Q R α → ℕ → Prog Q R (Option α)
  | .ret a, _ => .ret (some a)
  | .draw p k, n => .draw p fun b => cut o (k b) n
  | .ask x k, n => if (o x).toNat ≤ n then .ask x fun y => cut o (k y) (n - (o x).toNat) else .ret none
theorem calls_cut (o : Q → Bool) (p : Prog Q R α) (n : ℕ) : (cut o p n).Calls o n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b n
  | ask x k ih =>
    unfold cut; split
    · exact ⟨‹_›, fun y => ih y _⟩
    · trivial
theorem mean_short_le_cut (o : Q → Bool) (g : (x : Q) → R x) (p : Prog Q R α) (n : ℕ) (φ : α → ℝ≥0∞) :
    mean (logged g p) (fun r => ind (r.2.countP (fun e => o e.1) ≤ n) * φ r.1) ≤
      mean (fixed g (cut o p n)) fun a => a.elim 0 φ := by
  induction p generalizing n with
  | ret a => simp [logged, cut, fixed, ind]
  | draw q k ih => simp only [logged, cut, fixed, mean_bind]; exact mean_mono _ fun b _ => ih b n
  | ask x k ih =>
    simp only [logged, cut, mean_map, List.countP_cons]
    by_cases c : (o x).toNat ≤ n
    · rw [if_pos c]
      refine le_trans (mean_mono _ fun r _ => mul_le_mul_left (ind_mono fun h => ?_) _) (ih (g x) _)
      cases e : o x <;> simp [e] at * <;> omega
    · refine (mean_le _ fun r _ => ?_).trans zero_le
      have : ¬ r.2.countP (fun e => o e.1) + (if o x then 1 else 0) ≤ n := by cases e : o x <;> simp [e] at * <;> omega
      simp only [ind, this, if_false, zero_mul, le_refl]
/-- **From a mean number of calls to a bound on every path,** by Markov's inequality. -/
theorem mean_le_cut (o : Q → Bool) (g : (x : Q) → R x) (p : Prog Q R α) (n : ℕ) {φ : α → ℝ≥0∞} (h1 : ∀ a, φ a ≤ 1) :
    mean (fixed g p) φ ≤ mean (fixed g (cut o p n)) (fun a => a.elim 0 φ) +
      mean (logged g p) (fun r => r.2.countP fun e => o e.1) * (n + 1 : ℝ≥0∞)⁻¹ := by
  rw [mean_fixed, ← mean_mul_const]
  refine le_trans ?_ (add_le_add_left (mean_short_le_cut o g p n φ) _)
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases c : r.2.countP (fun e => o e.1) ≤ n
  · simp [ind, c]
  · refine (h1 _).trans (le_add_left ?_)
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), one_mul]
    exact_mod_cast not_le.1 c
/-- One coordinate of independent draws may be drawn again. -/
theorem mean_pi_update {ι : Type} [Fintype ι] [DecidableEq ι] (μ : ι → PMF Ω) (i : ι) (φ : (ι → Ω) → ℝ≥0∞) :
    mean (Subgaussian.pi μ) φ = mean (Subgaussian.pi μ) fun ω => mean (μ i) fun x => φ (update ω i x) := by
  let Ψ : (ι → Ω) × Ω → (ι → Ω) × Ω := fun z => (update z.1 i z.2, z.1 i)
  have inv : Involutive Ψ := fun z => by simp [Ψ]
  have wt (z : (ι → Ω) × Ω) : Subgaussian.pi μ (update z.1 i z.2) * μ i (z.1 i) = Subgaussian.pi μ z.1 * μ i z.2 := by
    simp only [Subgaussian.pi_apply]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun k => μ k (z.1 k)) (Finset.mem_univ i),
      update_self, Finset.prod_congr rfl fun k m => by rw [update_of_ne (Finset.ne_of_mem_erase m)]]
    ring
  have := inv.toPerm.tsum_eq fun z => Subgaussian.pi μ z.1 * μ i z.2 * φ z.1
  simp only [Involutive.coe_toPerm, Ψ, wt] at this
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod'] at this
  simp only [mean, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [this]
  refine tsum_congr fun ω => ?_
  simp only [mul_right_comm _ _ (φ ω)]
  rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
end Vrf.Bounds
