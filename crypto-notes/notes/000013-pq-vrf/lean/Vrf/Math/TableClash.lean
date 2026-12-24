import Vrf.Math.Tape
/-! # The birthday bound with its factor 1/2, for a table drawn whole beside any environment -/
noncomputable section
namespace Vrf.TableClash
open Classical Common Function Common.Subgaussian
open scoped ENNReal
variable {T Y Z σ : Type} {V : Z → Type} [Fintype T] [Fintype Y] [Nonempty Y]

/-- A program once the table is fixed. -/
abbrev reading {α : Type} (G : T → Y) (A : Prog (T ⊕ Z) (Two (fun _ => Y) V) α) : Prog Z V α :=
  A.via fun | .inl t => pure (G t) | .inr z => call z

theorem unif_update (t : T) (F : (T → Y) → ℝ≥0∞) :
    mean (unif (T → Y)) F = mean (unif Y) fun v => mean (unif (T → Y)) fun G => F (update G t v) := by
  have : unif (T → Y) = pi fun _ => unif Y := by ext G; simp [pi_apply, ENNReal.inv_pow]
  rw [this]; exact Tape.pi_update _ t F
theorem unif_eq (w : Y) : mean (unif Y) (fun v => ind (v = w)) = (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  rw [mean_ind_eq, unif_apply]

/-- The points of `D` have been read, with the values `g`. -/
theorem clash_from (h : (z : Z) → σ → PMF (V z × σ)) (A : Prog (T ⊕ Z) (Two (fun _ => Y) V) (T × T)) (n : ℕ)
    (hA : A.Calls (· matches .inl _) n) (s : σ) (D : Finset T) (g : T → Y) :
    mean (unif (T → Y)) (fun G => mean (lawWith h (reading (D.piecewise g G) A) s) fun r =>
      ind (r.1.1 ≠ r.1.2 ∧ D.piecewise g G r.1.1 = D.piecewise g G r.1.2)) ≤
    ind (¬ Set.InjOn g D) + (n * D.card + n.choose 2 + 1 : ℕ) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
  induction A generalizing n s D g with
  | ret o =>
    obtain ⟨a, b⟩ := o
    simp only [reading, Prog.via, lawWith, mean_pure]
    have one : ∀ a b, a ∉ D → mean (unif (T → Y)) (fun G => ind (a ≠ b ∧ D.piecewise g G a = D.piecewise g G b)) ≤
        (Fintype.card Y : ℝ≥0∞)⁻¹ := fun a b ha => by
      rw [unif_update a, mean_comm]
      refine mean_le _ fun G _ => le_trans (mean_mono _ fun v _ => ind_mono fun e => ?_) (unif_eq (D.piecewise g G b)).le
      have := e.2
      by_cases hb : b ∈ D <;> simpa [ha, hb, update_of_ne e.1.symm] using this
    have up : (Fintype.card Y : ℝ≥0∞)⁻¹ ≤ ind (¬ Set.InjOn g D) + (n * D.card + n.choose 2 + 1 : ℕ) * (Fintype.card Y : ℝ≥0∞)⁻¹ :=
      le_add_left (le_mul_of_one_le_left' (by exact_mod_cast Nat.le_add_left _ _))
    by_cases ha : a ∈ D
    · by_cases hb : b ∈ D
      · exact le_add_right (mean_le _ fun G _ => ind_mono fun e i => e.1 (i ha hb (by simpa [ha, hb] using e.2)))
      · exact ((mean_mono _ fun G _ => ind_mono fun e => ⟨e.1.symm, e.2.symm⟩).trans (one b a hb)).trans up
    · exact (one a b ha).trans up
  | draw d k ih =>
    simp only [reading, Prog.via, lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b _ => ih b n (hA b) s D g
  | ask x k ih =>
    rcases x with t | z
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hA.1
      have hk : ∀ v, (k v).Calls (· matches .inl _) n := hA.2
      have run : ∀ G : T → Y, reading G (.ask (.inl t) k) = reading G (k (G t)) := fun _ => rfl
      simp only [run]
      by_cases ht : t ∈ D
      · simp only [Finset.piecewise_eq_of_mem _ _ _ ht]
        refine (ih _ n (hk _) s D g).trans ?_
        gcongr <;> simp
      · have e : ∀ v G, D.piecewise g (update G t v) = (insert t D).piecewise (update g t v) G := fun v G => by
          funext u
          by_cases hu : u = t
          · subst hu; simp [ht]
          · by_cases hD : u ∈ D <;> simp [hu, hD]
        rw [unif_update t]
        simp only [e, Finset.piecewise_insert_self, update_self]
        refine (mean_mono _ fun v _ => ih v n (hk v) s _ _).trans ?_
        have new : mean (unif Y) (fun v => ind (¬ Set.InjOn (update g t v) (insert t D : Finset T))) ≤
            ind (¬ Set.InjOn g D) + D.card * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
          refine (mean_mono _ fun v _ => (ind_mono (p' := ¬ Set.InjOn g D ∨ ∃ u ∈ D, v = g u) fun c => ?_).trans
            (ind_or_le _ _)).trans ?_
          · by_contra hc
            push Not at hc
            have same : Set.EqOn (update g t v) g D := fun u hu => update_of_ne (fun e : u = t => ht (e ▸ hu)) _ _
            rw [Finset.coe_insert, Set.injOn_insert (by simpa using ht), same.image_eq, update_self] at c
            exact c ⟨hc.1.congr same.symm, fun ⟨u, hu, e⟩ => hc.2 u hu e.symm⟩
          · rw [mean_add, mean_const]
            exact add_le_add_right ((mean_ind_exists_le _ _ _).trans (by simp [unif_eq])) _
        rw [mean_add_const, Finset.card_insert_of_notMem ht]
        refine (add_le_add_left new _).trans_eq ?_
        rw [Bool.toNat_true, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
        push_cast; ring
    · have run : ∀ G : T → Y, lawWith h (reading G (.ask (.inr z) k)) s =
          (h z s).bind fun r => lawWith h (reading G (k r.1)) r.2 := fun _ => rfl
      simp only [run, mean_bind]
      rw [mean_comm]
      exact mean_le _ fun r _ => ih r.1 n (hA.2 r.1) r.2 D g

/-- **Birthday bound.** After `n` calls to a uniform table, two different points with one value are named with chance at
most (C(n, 2) + 1)/|Y|. -/
theorem clash (E : Env Z V) (A : Prog (T ⊕ Z) (Two (fun _ => Y) V) (T × T)) (n : ℕ) (hA : A.Calls (· matches .inl _) n) :
    ∑ G : T → Y, E.Pr ((fun o => o.1 ≠ o.2 ∧ G o.1 = G o.2) <$> reading G A) / Fintype.card (T → Y) ≤
      (n.choose 2 + 1 : ℕ) / Fintype.card Y := by
  have b : mean (unif (T → Y)) (fun G => E.law ((fun o => o.1 ≠ o.2 ∧ G o.1 = G o.2) <$> reading G A) True) ≤
      (n.choose 2 + 1 : ℕ) * (Fintype.card Y : ℝ≥0∞)⁻¹ := by
    simp only [Env.law_true, mean_lawWith_map]
    rw [mean_comm]
    exact mean_le _ fun s _ => by simpa using clash_from E.answer A n hA s ∅ (Classical.arbitrary _)
  rw [mean_unif] at b
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) b
  rw [ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _] at this
  rw [← Finset.sum_div, div_eq_mul_inv (_ : ℝ) (Fintype.card Y)]
  simpa only [Env.Pr, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] using this
end Vrf.TableClash
