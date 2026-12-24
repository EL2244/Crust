import Vrf.Hash.SelfSalt.Statement.Witness
import Vrf.Hash.SelfSalt.Proof.Unique
import Common.Hops.Proof.Table
/-! The birthday bound from both sides, and fresh points of the random oracle. -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Hash.Bias Function
open scoped ENNReal
variable {X A α : Type} {q : ℕ}

theorem desc_bounds {M : ℕ} (hM : 0 < M) (q : ℕ) (h : q ≤ M) : 1 - q * (q - 1) / (2 * M) ≤ (M.descFactorial q / M ^ q : ℝ) ∧
    (M.descFactorial q / M ^ q : ℝ) ≤ Real.exp (-(q * (q - 1) / (2 * M))) := by
  have m : (0 : ℝ) < M := by exact_mod_cast hM
  induction q with
  | zero => simp
  | succ q ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have e : (M.descFactorial (q + 1) / M ^ (q + 1) : ℝ) = (1 - q / M) * (M.descFactorial q / M ^ q) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]; field_simp
    have s : ((q + 1 : ℕ) * ((q + 1 : ℕ) - 1) / (2 * M) : ℝ) = q / M + q * (q - 1) / (2 * M) := by push_cast; field_simp; ring
    have u : (0 : ℝ) ≤ q / M := by positivity
    have v : (q / M : ℝ) ≤ 1 := by rw [div_le_one m]; exact_mod_cast (by omega : q ≤ M)
    have z : (0 : ℝ) ≤ q * (q - 1) / (2 * M) := by
      rcases q with _ | q
      · simp
      · push_cast; rw [add_sub_cancel_right]; positivity
    rw [e, s]
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.2 v), mul_nonneg u z], ?_⟩
    rw [neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-(q / M : ℝ))]) b (by positivity) (Real.exp_pos _).le
theorem pr_inj [Fintype A] [Nonempty A] [k : Fintype (Fin q → A)] :
    pr (unif (Fin q → A)) Injective = (Fintype.card A).descFactorial q / Fintype.card A ^ q := by
  obtain rfl : k = Pi.instFintype := Subsingleton.elim ..
  have c : (Finset.univ.filter fun f : Fin q → A => Injective f).card = (Fintype.card A).descFactorial q := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq]; simp
  rw [pr_mean, mean_unif]
  have s : (∑ a : Fin q → A, Common.ind (Injective a)) = (Finset.univ.filter fun f : Fin q → A => Injective f).card := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun a _ => by by_cases h : Injective a <;> simp [h]
  rw [s, c]; simp
/-- With q² = M values drawn from M, all differ with a chance between 1/2 and 5/8. -/
theorem inj_between [Fintype A] [Nonempty A] [Fintype (Fin q → A)] (h : q ^ 2 = Fintype.card A) (l : 100 ≤ q) :
    1 / 2 ≤ pr (unif (Fin q → A)) Injective ∧ pr (unif (Fin q → A)) Injective ≤ 5 / 8 := by
  obtain ⟨a, b⟩ := desc_bounds (M := Fintype.card A) Fintype.card_pos q (by rw [← h]; nlinarith)
  rw [pr_inj]
  have l' : (100 : ℝ) ≤ q := by exact_mod_cast l
  have e : (q * (q - 1) / (2 * Fintype.card A) : ℝ) = 1 / 2 - 1 / (2 * q) := by rw [← h]; push_cast; field_simp
  have s : (1 / (2 * q) : ℝ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have t : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  rw [e] at a b
  refine ⟨by linarith, b.trans ((Real.exp_le_exp.2 (by linarith : _ ≤ -(0.49 : ℝ))).trans ?_)⟩
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact le_trans (by norm_num) (Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.49))

theorem fixed_each_pure {g : X → Node} {n} {f : Fin n → Code X α} {v} (h : ∀ i, fixed g (f i) = .pure (v i)) :
    fixed g (each n f) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ v)
  | succ n ih =>
    simp only [each, fixed_seq, h, ih fun i => h i.succ, PMF.pure_bind, fixed_pure]
    exact congrArg _ (Fin.cons_self_tail v)
/-- The table with the values y at the points. -/
def lay (pts : Fin q → X) (T : X → Option Node) (y : Fin q → Node) (z : X) : Option Node :=
  if h : ∃ i, pts i = z then some (y h.choose) else T z
theorem fresh {pts : Fin q → X} (hp : Injective pts) {T : X → Option Node} (h0 : ∀ i, T (pts i) = none)
    (K : (Fin q → Node) → Code X α) (φ) : mean (lazy (fun _ => unif Node) ((each q fun i => call (pts i)) >>= K) T) φ =
      mean (unif _) fun y => mean (lazy (fun _ => unif Node) (K y) (lay pts T y)) φ := by
  have yes (y i) : lay pts T y (pts i) = some (y i) := by
    have h : ∃ j, pts j = pts i := ⟨i, rfl⟩
    rw [lay, dif_pos h, hp h.choose_spec]
  rw [← Hop.Moment.fill_all (V := fun _ => Node) (e := pts) hp (fun _ => rfl) h0 (lay pts T) yes
    (fun _ z h => dif_neg (not_exists.2 h)), mean_bind]
  refine mean_congr _ fun y _ => congrArg (mean · φ) ?_
  refine Common.swap (V := fun _ : X => Node) (t := each q fun i => call (pts i)) (t' := pure y)
    (Hop.noDraw_each fun i => Hop.noDraw_call (V := fun _ : X => Node) (pts i)) trivial (fun g hg => ?_) K
  exact fixed_each_pure (v := y) fun i => show PMF.pure (g (pts i)) = _ from congrArg _ (hg _ _ (yes y i))
variable {w : ℕ} [Fact (w ≤ 32)]
theorem mean_cuts (φ : (Fin q → Str w) → ℝ≥0∞) : mean (unif (Fin q → Node)) (fun y => φ (cw ∘ y)) = mean (unif _) φ := by
  rw [← unif_map_hom ((cutHom w).compLeft (Fin q)) (cut_onto.comp_left), mean_map]; rfl
theorem twins_some {V : Type} {y : Fin q → V} (h : ¬ Injective y) : ∃ c, twins y = some c ∧ c.1 ≠ c.2 ∧ y c.1 = y c.2 := by
  obtain ⟨i, j, a, b⟩ := not_injective_iff.1 h
  have k : ∃ c : Fin q × Fin q, c.1 ≠ c.2 ∧ y c.1 = y c.2 := ⟨(i, j), b, a⟩
  exact ⟨_, dif_pos k, k.choose_spec⟩
theorem not_inj {A : Type} [Fintype A] [Nonempty A] :
    (mean (unif (Fin q → A)) fun y => ind (¬ Injective y)).toReal = 1 - pr (unif (Fin q → A)) Injective := by
  have := congrArg ENNReal.toReal (mean_ind_add_not (unif (Fin q → A)) Injective)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ← pr_mean] at this
  simp only [ENNReal.toReal_one] at this; linarith
end Vrf.Hash.SelfSalt
