import Shared.Probability.Conditioning

/-!
# Conditional expectation and martingales

What is known at time `i` is the value of a random variable `F i`, such as the transcript so far.
`FactorsThrough X Y` says that `Y` determines `X`.
-/

noncomputable section

open Function

variable {Ω β γ : Type*} {B : ℕ → Type*}

/-- Nothing is forgotten: each `F (i + 1)` determines `F i`. -/
def IsHistory (F : ∀ i, Ω → B i) : Prop := ∀ i, FactorsThrough (F i) (F (i + 1))

theorem IsHistory.of_le {F : ∀ i, Ω → B i} (h : IsHistory F) {i j : ℕ} (le : i ≤ j) :
    FactorsThrough (F i) (F j) := by
  induction le with
  | refl => exact fun _ _ e => e
  | step _ ih => exact fun _ _ e => ih (h _ e)

/-- Whether `τ` has come is known at each time. -/
def IsStoppingTime (F : ∀ i, Ω → B i) (τ : Ω → ℕ) : Prop := ∀ i ω ω', F i ω = F i ω' → τ ω ≤ i → τ ω' ≤ i

theorem isStoppingTime_const (F : ∀ i, Ω → B i) (n : ℕ) : IsStoppingTime F fun _ => n := fun _ _ _ _ h => h

/-- Stop as soon as `E i` happens, and at time `n` at the latest. -/
theorem IsHistory.exists_hitting_time {F : ∀ i, Ω → B i} (hF : IsHistory F) (n : ℕ) (E : ℕ → Ω → Prop)
    (known : ∀ i ≤ n, ∀ ω ω', F i ω = F i ω' → E i ω → E i ω') :
    ∃ τ, IsStoppingTime F τ ∧ (∀ ω, τ ω ≤ n) ∧ (∀ ω, τ ω = n ∨ E (τ ω) ω) ∧ (∀ ω, ∀ i < τ ω, ¬E i ω) ∧
      ∀ ω, (∃ i ≤ n, E i ω) → E (τ ω) ω := by
  classical
  have ex (ω : Ω) : ∃ i, i = n ∨ E i ω := ⟨n, .inl rfl⟩
  have le (ω : Ω) : Nat.find (ex ω) ≤ n := Nat.find_min' _ (.inl rfl)
  refine ⟨fun ω => Nat.find (ex ω), fun i ω ω' e h => le_trans (Nat.find_min' _ ?_) h, le, fun ω => Nat.find_spec (ex ω),
    fun ω i lt h => Nat.find_min (ex ω) lt (.inr h), fun ω ⟨i, hi, h⟩ => (Nat.find_spec (ex ω)).elim (fun e => ?_) id⟩
  · exact (Nat.find_spec (ex ω)).imp id (known _ (le ω) ω ω' (hF.of_le h e))
  · have same : i = Nat.find (ex ω) := le_antisymm (hi.trans e.ge) (Nat.find_min' _ (.inr h))
    exact Eq.subst (motive := fun j => E j ω) same h

namespace Law

/-- The conditional expectation `E[X | Y]`, as a random variable. -/
def condEx (μ : Law Ω) (X : Ω → ℝ) (Y : Ω → β) (ω : Ω) : ℝ := (μ.cond (Y · = Y ω)).ex X

section CondEx
variable (μ : Law Ω) {X g : Ω → ℝ} {Y : Ω → β} {ω : Ω}

theorem condEx_factorsThrough (X : Ω → ℝ) (Y : Ω → β) : FactorsThrough (μ.condEx X Y) Y :=
  fun _ _ e => by simp only [condEx, e]
theorem ex_condEx (X : Ω → ℝ) (Y : Ω → β) : μ.ex (μ.condEx X Y) = μ.ex X := μ.ex_ex_cond Y fun _ => X
theorem condEx_congr {X' : Ω → ℝ} (hω : ω ∈ μ.support) (h : ∀ ω' ∈ μ.support, Y ω' = Y ω → X ω' = X' ω') :
    μ.condEx X Y ω = μ.condEx X' Y ω :=
  ex_congr_support _ fun ω' h' => ((mem_support_cond (pr_fiber_pos Y hω)).1 h').elim (h ω')
theorem condEx_of_known (hg : FactorsThrough g Y) (hω : ω ∈ μ.support) : μ.condEx g Y ω = g ω :=
  (μ.condEx_congr (X := g) (Y := Y) (X' := fun _ => g ω) hω fun _ _ e => hg e).trans (ex_const _ _)
/-- What is known can be taken out. -/
theorem condEx_mul_of_known (hg : FactorsThrough g Y) (hω : ω ∈ μ.support) :
    μ.condEx (fun ω => g ω * X ω) Y ω = g ω * μ.condEx X Y ω :=
  (μ.condEx_congr (X' := fun ω' => g ω * X ω') hω fun _ _ e => by rw [hg e]).trans (ex_const_mul _ _ _)
theorem ex_mul_condEx (hg : FactorsThrough g Y) (X : Ω → ℝ) :
    (μ.ex fun ω => g ω * μ.condEx X Y ω) = μ.ex fun ω => g ω * X ω :=
  (μ.ex_congr_support fun _ hω => (μ.condEx_mul_of_known hg hω).symm).trans (μ.ex_condEx _ Y)
/-- The tower rule. -/
theorem condEx_condEx {Z : Ω → γ} (h : FactorsThrough Y Z) (hω : ω ∈ μ.support) :
    μ.condEx (μ.condEx X Z) Y ω = μ.condEx X Y ω := by
  classical
  have := μ.ex_mul_condEx (g := fun ω' => if Y ω' = Y ω then 1 else 0) (Y := Z) (fun _ _ e => by simp only [h e]) X
  simp only [ite_mul, one_mul, zero_mul] at this
  rw [condEx, ex_cond (pr_fiber_pos Y hω), this, condEx, ex_cond (pr_fiber_pos Y hω)]

end CondEx

/-- `M 0, …, M n` is a supermartingale: `M i` is known at time `i`, and the next value is no larger on average. -/
structure Supermartingale (μ : Law Ω) (F : ∀ i, Ω → B i) (M : ℕ → Ω → ℝ) (n : ℕ) : Prop where
  filtration : IsHistory F
  known : ∀ i ≤ n, FactorsThrough (M i) (F i)
  step : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (M (i + 1)) (F i) ω ≤ M i ω

/-- `M 0, …, M n` is a submartingale. -/
structure Submartingale (μ : Law Ω) (F : ∀ i, Ω → B i) (M : ℕ → Ω → ℝ) (n : ℕ) : Prop where
  filtration : IsHistory F
  known : ∀ i ≤ n, FactorsThrough (M i) (F i)
  step : ∀ i < n, ∀ ω ∈ μ.support, M i ω ≤ μ.condEx (M (i + 1)) (F i) ω

/-- `M 0, …, M n` is a martingale. -/
structure Martingale (μ : Law Ω) (F : ∀ i, Ω → B i) (M : ℕ → Ω → ℝ) (n : ℕ) : Prop where
  filtration : IsHistory F
  known : ∀ i ≤ n, FactorsThrough (M i) (F i)
  step : ∀ i < n, ∀ ω ∈ μ.support, μ.condEx (M (i + 1)) (F i) ω = M i ω

variable {μ : Law Ω} {F : ∀ i, Ω → B i} {M : ℕ → Ω → ℝ} {n : ℕ} {σ τ : Ω → ℕ} {c : ℝ}

theorem Martingale.supermartingale (h : μ.Martingale F M n) : μ.Supermartingale F M n :=
  ⟨h.filtration, h.known, fun i hi ω hω => (h.step i hi ω hω).le⟩
theorem Martingale.submartingale (h : μ.Martingale F M n) : μ.Submartingale F M n :=
  ⟨h.filtration, h.known, fun i hi ω hω => (h.step i hi ω hω).ge⟩
protected theorem Submartingale.neg (h : μ.Submartingale F M n) : μ.Supermartingale F (fun i ω => -M i ω) n :=
  ⟨h.filtration, fun i hi _ _ e => congrArg Neg.neg (h.known i hi e),
    fun i hi ω hω => (ex_neg _ _).trans_le (neg_le_neg (h.step i hi ω hω))⟩
/-- The Doob martingale of a random variable. -/
theorem martingale_condEx (μ : Law Ω) (hF : IsHistory F) (X : Ω → ℝ) (n : ℕ) :
    μ.Martingale F (fun i => μ.condEx X (F i)) n :=
  ⟨hF, fun i _ => μ.condEx_factorsThrough X (F i), fun i _ _ hω => μ.condEx_condEx (hF i) hω⟩

/-- **Optional stopping**, for two stopping times. -/
theorem Supermartingale.ex_stopped_mono (h : μ.Supermartingale F M n) (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (le : ∀ ω, σ ω ≤ τ ω) (bound : ∀ ω, τ ω ≤ n) : (μ.ex fun ω => M (τ ω) ω) ≤ μ.ex fun ω => M (σ ω) ω := by
  suffices ∀ k ≤ n, (μ.ex fun ω => M (min (τ ω) k) ω - M (min (σ ω) k) ω) ≤ 0 by
    simpa only [min_eq_left (bound _), min_eq_left ((le _).trans (bound _)), ex_sub, sub_nonpos] using this n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    let g : Ω → ℝ := fun ω => if σ ω ≤ k ∧ ¬τ ω ≤ k then 1 else 0
    have hg : FactorsThrough g (F k) := fun a b e => if_congr (and_congr ⟨hσ k a b e, hσ k b a e.symm⟩
      (not_congr ⟨hτ k a b e, hτ k b a e.symm⟩)) rfl rfl
    have step : (μ.ex fun ω => g ω * M (k + 1) ω) ≤ μ.ex fun ω => g ω * M k ω :=
      (μ.ex_mul_condEx hg _).ge.trans (μ.ex_mono_support fun ω hω =>
        mul_le_mul_of_nonneg_left (h.step k hk ω hω) (by dsimp only [g]; split_ifs <;> norm_num))
    rw [μ.ex_congr (ψ := fun ω => (M (min (τ ω) k) ω - M (min (σ ω) k) ω) + (g ω * M (k + 1) ω - g ω * M k ω)), ex_add]
    · exact add_nonpos (ih (by omega)) ((ex_sub _ _ _).trans_le (sub_nonpos.2 step))
    intro ω
    have := le ω
    dsimp only [g]
    by_cases a : τ ω ≤ k
    · rw [ite_eq_right (by omega), show min (τ ω) (k + 1) = min (τ ω) k by omega, show min (σ ω) (k + 1) = min (σ ω) k by omega]
      ring
    rw [show min (τ ω) (k + 1) = k + 1 by omega, show min (τ ω) k = k by omega]
    by_cases b : σ ω ≤ k
    · rw [ite_eq_left ⟨b, a⟩, show min (σ ω) (k + 1) = min (σ ω) k by omega]
      ring
    · rw [ite_eq_right (by omega), show min (σ ω) (k + 1) = k + 1 by omega, show min (σ ω) k = k by omega]
      ring
/-- **Optional stopping** for a supermartingale. -/
theorem Supermartingale.ex_stopped_le (h : μ.Supermartingale F M n) (hτ : IsStoppingTime F τ) (bound : ∀ ω, τ ω ≤ n) :
    (μ.ex fun ω => M (τ ω) ω) ≤ μ.ex (M 0) :=
  h.ex_stopped_mono (isStoppingTime_const F 0) hτ (fun _ => Nat.zero_le _) bound
theorem Supermartingale.ex_le (h : μ.Supermartingale F M n) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : μ.ex (M j) ≤ μ.ex (M i) :=
  h.ex_stopped_mono (isStoppingTime_const F i) (isStoppingTime_const F j) (fun _ => ij) fun _ => jn
theorem Submartingale.ex_stopped_mono (h : μ.Submartingale F M n) (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ)
    (le : ∀ ω, σ ω ≤ τ ω) (bound : ∀ ω, τ ω ≤ n) : (μ.ex fun ω => M (σ ω) ω) ≤ μ.ex fun ω => M (τ ω) ω := by
  simpa only [ex_neg, neg_le_neg_iff] using h.neg.ex_stopped_mono hσ hτ le bound
/-- **Optional stopping** for a martingale. -/
theorem Martingale.ex_stopped (h : μ.Martingale F M n) (hτ : IsStoppingTime F τ) (bound : ∀ ω, τ ω ≤ n) :
    (μ.ex fun ω => M (τ ω) ω) = μ.ex (M 0) :=
  le_antisymm (h.supermartingale.ex_stopped_le hτ bound)
    (h.submartingale.ex_stopped_mono (isStoppingTime_const F 0) hτ (fun _ => Nat.zero_le _) bound)

/-- **Ville's inequality**: a nonnegative supermartingale is rarely ever large. -/
theorem Supermartingale.ville (h : μ.Supermartingale F M n) (nonneg : ∀ i ≤ n, ∀ ω, 0 ≤ M i ω) (hc : 0 < c) :
    (μ.pr fun ω => ∃ i ≤ n, c ≤ M i ω) ≤ μ.ex (M 0) / c := by
  obtain ⟨τ, hτ, bound, -, -, hit⟩ := h.filtration.exists_hitting_time n (fun i ω => c ≤ M i ω)
    fun i hi _ _ e le => le.trans_eq (h.known i hi e)
  exact ((μ.pr_mono hit).trans (μ.pr_ge_le (fun ω => nonneg _ (bound ω) ω) hc)).trans
    (div_le_div_of_nonneg_right (h.ex_stopped_le hτ bound) hc.le)
/-- **Doob's maximal inequality.** -/
theorem Submartingale.doob (h : μ.Submartingale F M n) (nonneg : ∀ i ≤ n, ∀ ω, 0 ≤ M i ω) (hc : 0 < c) :
    (μ.pr fun ω => ∃ i ≤ n, c ≤ M i ω) ≤ μ.ex (M n) / c := by
  obtain ⟨τ, hτ, bound, -, -, hit⟩ := h.filtration.exists_hitting_time n (fun i ω => c ≤ M i ω)
    fun i hi _ _ e le => le.trans_eq (h.known i hi e)
  exact ((μ.pr_mono hit).trans (μ.pr_ge_le (fun ω => nonneg _ (bound ω) ω) hc)).trans
    (div_le_div_of_nonneg_right (h.ex_stopped_mono hτ (isStoppingTime_const F n) bound fun _ => le_rfl) hc.le)
/-- The increments of a martingale are orthogonal. -/
theorem Martingale.sum_ex_increment_sq (h : μ.Martingale F M n) :
    ∑ i ∈ Finset.range n, (μ.ex fun ω => (M (i + 1) ω - M i ω) ^ 2) =
      (μ.ex fun ω => M n ω ^ 2) - μ.ex fun ω => M 0 ω ^ 2 := by
  rw [← Finset.sum_range_sub fun i => μ.ex fun ω => M i ω ^ 2]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have cross : (μ.ex fun ω => M i ω * M (i + 1) ω) = μ.ex fun ω => M i ω ^ 2 :=
    (μ.ex_mul_condEx (h.known i hi.le) _).symm.trans (μ.ex_congr_support fun ω hω => by rw [h.step i hi ω hω, sq])
  rw [μ.ex_congr (ψ := fun ω => M (i + 1) ω ^ 2 + M i ω ^ 2 - 2 * (M i ω * M (i + 1) ω)) fun ω => by ring, ex_sub, ex_add,
    ex_const_mul, cross]
  ring

end Law
