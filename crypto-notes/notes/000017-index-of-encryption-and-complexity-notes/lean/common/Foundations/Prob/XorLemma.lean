import Foundations.Circuit.Simulation
import Foundations.Prob.Indist
import Foundations.Prob.Majority
import Foundations.Prob.Moments

/-! Average-case hardness: random self-reductions, and Yao's XOR lemma for circuits via Levin's
isolation lemma. -/

noncomputable section

namespace Pke

variable {X Y : Type} [Bits X] [Finite X] [Nonempty X] [Bits Y] [Finite Y] [Nonempty Y] {s s' : ℕ} {η η' ρ ρ' : ℝ}

/-- Clamping `t` to an interval moves it no farther from any point of that interval. -/
theorem abs_sub_max_min_le {T ρ : ℝ} (h : |T| ≤ ρ) (t : ℝ) : |T - max (-ρ) (min ρ t)| ≤ |T - t| := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have := le_abs_self (T - t)
  have := neg_abs_le (T - t)
  have := abs_nonneg (T - t)
  rw [abs_le]
  constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith

/-- Each circuit of size `s` disagrees with `f` on at least a fraction `η` of the inputs. -/
def Inapproximable (s : ℕ) (η : ℝ) (f : X → F2) : Prop :=
  ∀ C : X → F2, HasCirc C s → η ≤ (unif X).pr fun x => C x ≠ f x

/-- The correlation of `f` with any circuit of size `s` is at most `ρ`. -/
def Uncorrelated (s : ℕ) (ρ : ℝ) (f : X → F2) : Prop :=
  ∀ C : X → F2, HasCirc C s → |(unif X).ex fun x => F2.sign (C x + f x)| ≤ ρ

variable {f : X → F2} {g : Y → F2}

theorem Inapproximable.mono (h : Inapproximable s η f) (hs : s' ≤ s) (hη : η' ≤ η) : Inapproximable s' η' f :=
  fun C hC => hη.trans (h C (hC.mono hs))

theorem Uncorrelated.mono (h : Uncorrelated s ρ f) (hs : s' ≤ s) (hρ : ρ ≤ ρ') : Uncorrelated s' ρ' f :=
  fun C hC => (h C (hC.mono hs)).trans hρ

theorem Inapproximable.comp_symm (h : Inapproximable s η f) {e : X ≃ Y} (he : IsProj e) :
    Inapproximable s η fun y => f (e.symm y) := fun C hC => by
  rw [← law_bijective e.bijective]
  simpa using h _ (hC.comp_proj he)

theorem Uncorrelated.comp_symm (h : Uncorrelated s ρ f) {e : X ≃ Y} (he : IsProj e) :
    Uncorrelated s ρ fun y => f (e.symm y) := fun C hC => by
  rw [← law_bijective e.bijective]
  simpa only [law, Law.ex_map, e.symm_apply_apply] using h _ (hC.comp_proj he)

/-- One of the two constant functions agrees with the function on at least half of the inputs. -/
theorem Inapproximable.le_half (h : Inapproximable s η f) : η ≤ 1 / 2 := by
  have h0 := h _ (IsProj.const 0).hasCirc
  have h1 := h _ (IsProj.const 1).hasCirc
  have e : (fun x => 1 ≠ f x) = fun x => ¬0 ≠ f x :=
    funext fun x => by rcases F2.eq_zero_or_one (f x) with hx | hx <;> simp [hx]
  rw [e, Law.pr_not] at h1
  linarith

/-- If a function is randomly self-reducible and contains a function that has no small circuits, then it is
inapproximable. -/
theorem inapproximable_of_self_reduction {X Y Θ : Type} [AddCommGroup X] [Bits X] [LinearBits X] [Finite X]
    [Bits Y] [Faithful Y] [Fintype Θ] {f : X → F2} {m : Θ → X → X} (bij : ∀ θ, Function.Bijective (m θ))
    (self : ∀ x x', f x = ∑ θ, f (x + m θ x')) {g : Y → F2} {π : Y → X} (hπ : IsProj π) (eq : ∀ y, f (π y) = g y)
    {s q : ℕ} (hq : Fintype.card Θ ≤ q) (hard : ¬HasCirc g (64 * (len Y + 1) * (q * (s + 2) + (len Y + 8) ^ 2))) :
    Inapproximable s (1 / (8 * q)) f := by
  intro C hC
  by_contra! close
  refine hard (hasCirc_of_random (A := fun x' y => ∑ θ, C (π y + m θ x')) (fun x' => ?_) fun y => ?_)
  · exact (HasCirc.sum Finset.univ fun θ _ => (hC.comp_add_const (m θ x')).comp_proj hπ).mono
      (Nat.mul_le_mul hq (by simp))
  · have uniform (θ : Θ) : (law fun x' => π y + m θ x') = unif X :=
      (law_comp (law_bijective (bij θ)) (π y + ·)).trans (law_add_left _)
    calc ((unif X).pr fun x' => ∑ θ, C (π y + m θ x') ≠ g y)
        ≤ (unif X).pr fun x' => ∃ θ, C (π y + m θ x') ≠ f (π y + m θ x') := by
          refine Law.pr_mono _ fun x' wrong => ?_
          by_contra! right
          exact wrong (by rw [← eq, self _ x', funext right])
      _ ≤ ∑ θ, (law fun x' => π y + m θ x').pr fun x => C x ≠ f x := Law.pr_exists_le _ _
      _ = Fintype.card Θ * (unif X).pr fun x => C x ≠ f x := by simp only [uniform]; simp
      _ ≤ q * (1 / (8 * q)) := mul_le_mul (by exact_mod_cast hq) close.le (Law.pr_nonneg _ _) q.cast_nonneg
      _ ≤ 1 / 4 := by
        rw [mul_one_div, mul_comm, ← div_div]
        linarith [div_self_le_one (q : ℝ)]

/-- An inapproximable function has small correlation with any bounded function of the number of ones output
by `m` small circuits. -/
theorem Inapproximable.abs_ex_count_le {m : ℕ} (hf : Inapproximable (m * s + 16 * (2 * m + 3) ^ 3) η f)
    {b : X → Fin m → F2} (hb : ∀ l, HasCirc (fun x => b x l) s) {h : ℕ → ℝ} (hρ : ∀ c, |h c| ≤ ρ) :
    |(unif X).ex fun x => h (Finset.univ.filter fun l => b x l = 1).card * F2.sign (f x)| ≤ (1 - 2 * η) * ρ := by
  obtain ⟨φ, hφ⟩ := (unif X).exists_abs_ex_comp_mul_le (S := Finset.range (m + 1))
    (c := fun x => (Finset.univ.filter fun l => b x l = 1).card)
    (fun x => Finset.mem_range_succ_iff.2 ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)))
    fun x => F2.sign (f x)
  have size : HasCirc (fun x => φ (Finset.univ.filter fun l => b x l = 1).card) (m * s + 16 * (2 * m + 3) ^ 3) := by
    refine (((HasThr.symm φ).hasCirc.comp (HasCirc.pi_const hb)).mono ?_)
    rw [Fintype.card_fin, add_comm]
    calc _ = m * s + 16 * ((2 * m + 2) * (2 * m + 3) ^ 2) := by ring
      _ ≤ m * s + 16 * ((2 * m + 3) * (2 * m + 3) ^ 2) := by gcongr; omega
      _ = _ := by ring
  refine (hφ h ρ hρ).trans ?_
  simp only [← F2.sign_add, Law.ex_sign_add]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [hf _ size]) ((abs_nonneg _).trans (hρ 0))

/-- The isolation lemma of Levin. -/
theorem Inapproximable.add {M : ℕ} (hM : 0 < M) (hf : Inapproximable (M ^ 2 * (s + 1) + 16 * (2 * M ^ 2 + 3) ^ 3) η f)
    (hg : Uncorrelated s ρ g) : Uncorrelated s ((1 - 2 * η) * ρ + 1 / M) fun p : X × Y => f p.1 + g p.2 := by
  intro C hC
  let T (x : X) : ℝ := (unif Y).ex fun y => F2.sign (C (x, y) + g y)
  have hT (x : X) : |T x| ≤ ρ := hg _ (hC.comp_proj (f := fun y => (x, y)) (by fun_prop))
  have goal : ((unif (X × Y)).ex fun p => F2.sign (C p + (f p.1 + g p.2))) =
      (unif X).ex fun x => T x * F2.sign (f x) := by
    simp only [unif_prod, Law.ex_bind, Law.ex_map, add_left_comm (C _), F2.sign_add (f _), Law.ex_const_mul,
      mul_comm (T _)]
    rfl
  -- sampling: choose a sample `y` whose means are, on average over `x`, near `T`
  obtain ⟨y, hy⟩ := (unif (Fin (M ^ 2) → Y)).exists_le_ex fun y =>
    (unif X).ex fun x => |(∑ l, F2.sign (C (x, y l) + g (y l))) / M ^ 2 - T x|
  replace hy := hy.trans <| (Law.ex_comm _ _ _).trans_le <| (unif X).ex_le_const fun x =>
    ex_abs_mean_sub_le (fun y => (F2.abs_sign (C (x, y) + g y)).le) hM (Fintype.card_fin _)
  -- the truncated means depend only on the number of ones output by small circuits
  let b (x : X) (l : Fin (M ^ 2)) : F2 := C (x, y l) + g (y l)
  have hb (l : Fin (M ^ 2)) : HasCirc (fun x => b x l) (s + 1) := by
    simpa using (hC.comp_proj (f := fun x => (x, y l)) (by fun_prop)).add ((IsProj.const (g (y l))).hasCirc (s := 0))
  let h (c : ℕ) : ℝ := max (-ρ) (min ρ (((M ^ 2 : ℕ) - 2 * c) / M ^ 2))
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hT (Classical.arbitrary X))
  have hh (c : ℕ) : |h c| ≤ ρ := abs_le.2 ⟨le_max_left .., max_le (by linarith) (min_le_left ..)⟩
  have small := hf.abs_ex_count_le hb hh
  have close : |((unif X).ex fun x => T x * F2.sign (f x)) -
      (unif X).ex fun x => h (Finset.univ.filter fun l => b x l = 1).card * F2.sign (f x)| ≤ 1 / M := by
    refine ((unif X).abs_ex_sub_le fun x => ?_).trans hy
    rw [← sub_mul, abs_mul, F2.abs_sign, mul_one, abs_sub_comm _ (T x), F2.sum_sign, Fintype.card_fin]
    exact abs_sub_max_min_le (hT x) _
  rw [goal]
  linarith [abs_sub_abs_le_abs_sub ((unif X).ex fun x => T x * F2.sign (f x))
    ((unif X).ex fun x => h (Finset.univ.filter fun l => b x l = 1).card * F2.sign (f x))]

/-- The XOR lemma, for the sum of the values of an inapproximable function at `N` inputs. -/
theorem Inapproximable.sum {M : ℕ} (hM : 0 < M) (h0 : 0 ≤ η)
    (hf : Inapproximable (M ^ 2 * (s + 1) + 16 * (2 * M ^ 2 + 3) ^ 3) η f) (N : ℕ) :
    Uncorrelated s ((1 - 2 * η) ^ N + N / M) fun x : Fin N → X => ∑ i, f (x i) := by
  induction N with
  | zero =>
    intro C _
    simpa using (unif _).abs_ex_sub_const_le (b := 0) fun x => by rw [sub_zero, F2.abs_sign (C x)]
  | succ N ih =>
    have step := (hf.add hM ih).comp_symm (e := Fin.consEquiv fun _ => X)
      (IsProj.cons IsProj.id.fst IsProj.id.snd)
    simp only [Fin.sum_univ_succ]
    refine step.mono le_rfl ?_
    have : 0 ≤ η * (N / M) := by positivity
    rw [pow_succ', Nat.cast_succ, add_div]
    linarith

/-- Given the input, the value of an uncorrelated function is indistinguishable from its complement. -/
theorem Uncorrelated.indist (h : Uncorrelated s ρ g) : (law fun y => (y, g y)) ≈[s, ρ] law fun y => (y, g y + 1) := by
  intro D hD
  have h0 := h _ (hD.comp_proj (f := fun y => (y, 0)) (by fun_prop))
  have h1 := h _ (hD.comp_proj (f := fun y => (y, 1)) (by fun_prop))
  have point (y : Y) : ((if D (y, g y) = 1 then 1 else 0) - if D (y, g y + 1) = 1 then 1 else 0) =
      1 / 2 * F2.sign (D (y, 1) + g y) - 1 / 2 * F2.sign (D (y, 0) + g y) := by
    rcases F2.eq_zero_or_one (g y) with e | e <;> rcases F2.eq_zero_or_one (D (y, 0)) with e0 | e0 <;>
      rcases F2.eq_zero_or_one (D (y, 1)) with e1 | e1 <;> norm_num [e, e0, e1, CharTwo.add_self_eq_zero]
  rw [pr_law, pr_law, Law.pr_eq, Law.pr_eq, ← Law.ex_sub]
  simp only [point, Law.ex_sub, Law.ex_const_mul]
  rw [abs_le] at h0 h1 ⊢
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

end Pke
