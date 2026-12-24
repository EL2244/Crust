import Shared.Probability.Entropy.Conditional

/-! # Min-entropy and the probability of guessing -/

noncomputable section

open Real

namespace Law

variable {Ω α β γ ι : Type*} {k l c : ℝ}

private theorem neg_logb_ex_le (μ : Law Ω) {f : Ω → ℝ} (pos : ∀ ω ∈ μ.support, 0 < f ω) (h : μ.ex f ≤ c) :
    -logb 2 c ≤ μ.ex fun ω => -logb 2 (f ω) := by
  obtain ⟨ω, hω, le⟩ := μ.exists_mem_le_ex f
  have hc : 0 < c := (pos ω hω).trans_le (le.trans h)
  have tangent := μ.ex_mono_support fun ω hω =>
    (log_div (pos ω hω).ne' hc.ne').ge.trans (log_le_sub_one_of_pos (div_pos (pos ω hω) hc))
  simp only [ex_sub, ex_const, ex_div_const] at tangent
  simp only [ex_neg, neg_le_neg_iff, logb, ex_div_const]
  exact div_le_div_of_nonneg_right (by linarith [(div_le_one hc).2 h]) log_two_pos.le

private theorem le_neg_logb_iff (pos : 0 < c) : k ≤ -logb 2 c ↔ c ≤ 2 ^ (-k) :=
  le_neg.trans (logb_le_iff_le_rpow one_lt_two pos)

/-! ## Min-entropy -/

section
variable {μ : Law α}

/-- Every law has a most likely outcome. -/
theorem exists_most_likely (μ : Law α) : ∃ a ∈ μ.support, ∀ b, μ.mass b ≤ μ.mass a := by
  obtain ⟨a, ha, top⟩ := μ.support.exists_max_image μ.mass μ.support_nonempty
  exact ⟨a, ha, fun b => (Classical.em (b ∈ μ.support)).elim (top b) fun h => (mass_eq_zero h).trans_le (μ.mass_nonneg a)⟩
theorem minEntropy_eq {a : α} (top : ∀ b, μ.mass b ≤ μ.mass a) : μ.minEntropy = -logb 2 (μ.mass a) :=
  have := μ.nonempty
  congrArg (-logb 2 ·) (le_antisymm (ciSup_le top) (le_ciSup (f := μ.mass) ⟨μ.mass a, by rintro _ ⟨b, rfl⟩; exact top b⟩ a))
theorem hasMinEntropy_iff : μ.HasMinEntropy k ↔ k ≤ μ.minEntropy := by
  obtain ⟨a, ha, top⟩ := μ.exists_most_likely
  rw [minEntropy_eq top, le_neg_logb_iff (mass_pos ha)]
  exact ⟨fun h => h a, fun h b => (top b).trans h⟩
theorem hasMinEntropy_minEntropy (μ : Law α) : μ.HasMinEntropy μ.minEntropy := hasMinEntropy_iff.2 le_rfl
theorem hasMinEntropy_natCast_iff {k : ℕ} : μ.HasMinEntropy k ↔ ∀ a, μ.mass a ≤ 1 / 2 ^ k := by
  rw [HasMinEntropy, rpow_neg zero_le_two, rpow_natCast, one_div]
theorem hasMinEntropy_logb_iff {K : ℝ} (pos : 0 < K) : μ.HasMinEntropy (logb 2 K) ↔ ∀ a, μ.mass a ≤ 1 / K := by
  rw [HasMinEntropy, rpow_neg zero_le_two, two_rpow_logb pos, one_div]
theorem hasMinEntropy_zero (μ : Law α) : μ.HasMinEntropy 0 := fun a => by simpa using μ.mass_le_one a
theorem minEntropy_nonneg (μ : Law α) : 0 ≤ μ.minEntropy := hasMinEntropy_iff.1 μ.hasMinEntropy_zero
theorem HasMinEntropy.mono (h : μ.HasMinEntropy k) (le : l ≤ k) : μ.HasMinEntropy l :=
  hasMinEntropy_iff.2 (le.trans (hasMinEntropy_iff.1 h))
theorem HasMinEntropy.pr_mem_le (h : μ.HasMinEntropy k) (s : Finset α) : μ.pr (· ∈ s) ≤ s.card * 2 ^ (-k) := by
  rw [pr_mem, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun a _ => h a
theorem HasMinEntropy.collision_le (h : μ.HasMinEntropy k) : μ.collision ≤ 2 ^ (-k) := μ.ex_le_const h
/-- Collision entropy is at most Shannon entropy. -/
theorem neg_logb_collision_le_entropy (μ : Law α) : -logb 2 μ.collision ≤ μ.entropy :=
  neg_logb_ex_le μ (fun _ => mass_pos) le_rfl
theorem HasMinEntropy.le_entropy (h : μ.HasMinEntropy k) : k ≤ μ.entropy := by
  simpa only [logb_two_two_rpow, neg_neg, entropy] using neg_logb_ex_le μ (fun _ => mass_pos) (μ.ex_le_const h)
theorem minEntropy_le_entropy (μ : Law α) : μ.minEntropy ≤ μ.entropy := μ.hasMinEntropy_minEntropy.le_entropy
theorem HasMinEntropy.le_card_support (h : μ.HasMinEntropy k) : 2 ^ k ≤ (μ.support.card : ℝ) :=
  (rpow_le_rpow_of_exponent_le one_le_two h.le_entropy).trans (μ.two_rpow_entropy_le_card fun _ h => h)
theorem minEntropy_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).minEntropy = logb 2 s.card := by
  classical
  refine le_antisymm ((minEntropy_le_entropy _).trans_eq (entropy_unifOn s h)) (hasMinEntropy_iff.1
    ((hasMinEntropy_logb_iff (Nat.cast_pos.2 (Finset.card_pos.2 h))).2 fun a => ?_))
  rw [mass_unifOn]
  split_ifs
  exacts [le_rfl, by positivity]
theorem minEntropy_unif (α : Type*) [Fintype α] [Nonempty α] : (unif α).minEntropy = logb 2 (Fintype.card α) := by
  rw [unif_eq_unifOn, minEntropy_unifOn, Finset.card_univ]
theorem hasMinEntropy_unifOn_iff {s : Finset α} (h : s.Nonempty) : (unifOn s h).HasMinEntropy k ↔ 2 ^ k ≤ (s.card : ℝ) := by
  rw [hasMinEntropy_iff, minEntropy_unifOn, le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 (Finset.card_pos.2 h))]
/-- Conditioning on an event of probability at least `2⁻ˡ` costs at most `l` bits. -/
protected theorem HasMinEntropy.cond (h : μ.HasMinEntropy k) {E : α → Prop} (hE : 2 ^ (-l) ≤ μ.pr E) :
    (μ.cond E).HasMinEntropy (k - l) := fun a => by
  have pos : (0 : ℝ) < 2 ^ (-l) := rpow_pos_of_pos two_pos _
  rw [show -(k - l) = -k - -l by ring, rpow_sub two_pos]
  exact (pr_cond_le (pos.trans_le hE) _).trans (div_le_div₀ (rpow_pos_of_pos two_pos _).le (h a) pos hE)
theorem hasMinEntropy_bind (ρ : Law Ω) {f : Ω → Law α} (h : ∀ ω ∈ ρ.support, (f ω).HasMinEntropy k) :
    (ρ.bind f).HasMinEntropy k := fun a => ρ.ex_le_const_support fun ω hω => h ω hω a
protected theorem HasMinEntropy.prod {ν : Law β} (h : μ.HasMinEntropy k) (h' : ν.HasMinEntropy l) :
    (μ.prod ν).HasMinEntropy (k + l) := fun w => by
  rw [mass_prod, neg_add, rpow_add two_pos]
  exact mul_le_mul (h _) (h' _) (ν.mass_nonneg _) (rpow_pos_of_pos two_pos _).le
protected theorem HasMinEntropy.iid (h : μ.HasMinEntropy k) (ι : Type*) [Fintype ι] :
    (μ.iid ι).HasMinEntropy (Fintype.card ι * k) := fun x => by
  rw [mass_pi, mul_comm, ← neg_mul, rpow_mul zero_le_two, rpow_natCast, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  exacts [h _]
/-- A map that is at most `2ˡ`-to-one costs at most `l` bits. -/
protected theorem HasMinEntropy.map [DecidableEq β] (h : μ.HasMinEntropy k) (f : α → β)
    (fiber : ∀ b, ((μ.support.filter (f · = b)).card : ℝ) ≤ 2 ^ l) : (μ.map f).HasMinEntropy (k - l) := fun b => by
  rw [mass_map, pr_eq_sum_support, ← pr_mem, show -(k - l) = l + -k by ring, rpow_add two_pos]
  exact (h.pr_mem_le _).trans (mul_le_mul_of_nonneg_right (fiber b) (rpow_pos_of_pos two_pos _).le)
theorem HasMinEntropy.map_of_injective (h : μ.HasMinEntropy k) {f : α → β} (inj : Function.Injective f) :
    (μ.map f).HasMinEntropy k := fun b => by
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    exact (μ.mass_map_of_injective inj a).trans_le (h a)
  · exact (μ.pr_eq_zero (not_exists.1 hb)).trans_le (rpow_pos_of_pos two_pos _).le
theorem HasMinEntropy.of_map {f : α → β} (h : (μ.map f).HasMinEntropy k) : μ.HasMinEntropy k :=
  fun a => (μ.mass_le_pr (E := (f · = f a)) rfl).trans (h (f a))

end

/-! ## Guessing -/

variable (μ : Law Ω) (X : Ω → α) (Y : Ω → β)

theorem pr_le_guessProb (g : β → α) : (μ.pr fun ω => g (Y ω) = X ω) ≤ μ.guessProb X Y :=
  le_ciSup (f := fun g : β → α => μ.pr fun ω => g (Y ω) = X ω) ⟨1, by rintro _ ⟨g, rfl⟩; exact μ.pr_le_one _⟩ g
theorem guessProb_le (h : ∀ g : β → α, (μ.pr fun ω => g (Y ω) = X ω) ≤ c) : μ.guessProb X Y ≤ c :=
  have := (μ.map X).nonempty
  ciSup_le h
theorem guessProb_le_one : μ.guessProb X Y ≤ 1 := μ.guessProb_le X Y fun _ => μ.pr_le_one _
theorem guessProb_pos : 0 < μ.guessProb X Y := by
  obtain ⟨ω, h⟩ := μ.support_nonempty
  exact lt_of_lt_of_le ((pr_pos_iff (E := (X ω = X ·))).2 ⟨ω, h, rfl⟩) (μ.pr_le_guessProb X Y fun _ => X ω)
theorem guessProb_given_comp_le (f : β → γ) : (μ.guessProb X fun ω => f (Y ω)) ≤ μ.guessProb X Y :=
  μ.guessProb_le _ _ fun g => μ.pr_le_guessProb X Y fun y => g (f y)
theorem guessProb_le_comp (f : α → γ) : μ.guessProb X Y ≤ μ.guessProb (fun ω => f (X ω)) Y :=
  μ.guessProb_le _ _ fun g => (μ.pr_mono fun _ => congrArg f).trans (μ.pr_le_guessProb (fun ω => f (X ω)) Y fun y => f (g y))
/-- A leak with `N` possible values multiplies the probability of guessing by at most `N`. -/
theorem guessProb_leak_le [Fintype γ] (L : Ω → γ) : (μ.guessProb X fun ω => (L ω, Y ω)) ≤ Fintype.card γ * μ.guessProb X Y :=
  μ.guessProb_le _ _ fun g => (μ.pr_mono (E' := fun ω => ∃ l, g (l, Y ω) = X ω) fun ω h => ⟨L ω, h⟩).trans
    (μ.pr_exists_le_card_mul_const fun l => μ.pr_le_guessProb X Y fun y => g (l, y))
theorem guessProb_le_card_mul [Fintype β] (h : ∀ a, μ.pr (X · = a) ≤ c) : μ.guessProb X Y ≤ Fintype.card β * c :=
  μ.guessProb_le _ _ fun g => (μ.pr_mono (E' := fun ω => ∃ y, X ω = g y) fun ω h => ⟨Y ω, h.symm⟩).trans
    (μ.pr_exists_le_card_mul_const fun y => h (g y))

/-- The best guess is the most likely value given `Y`. -/
theorem exists_best_guess : ∃ g : β → α, μ.guessProb X Y = (μ.pr fun ω => g (Y ω) = X ω) ∧
    μ.guessProb X Y = (μ.map Y).ex (fun y => ((μ.cond (Y · = y)).map X).mass (g y)) ∧
    ∀ y a, ((μ.cond (Y · = y)).map X).mass a ≤ ((μ.cond (Y · = y)).map X).mass (g y) := by
  choose g _ top using fun y => ((μ.cond (Y · = y)).map X).exists_most_likely
  have split (g : β → α) :
      (μ.pr fun ω => g (Y ω) = X ω) = (μ.map Y).ex fun y => ((μ.cond (Y · = y)).map X).mass (g y) := by
    classical
    simp only [mass_map, pr_eq, ex_ex_cond, @eq_comm _ (g _)]
  have best : μ.guessProb X Y = μ.pr fun ω => g (Y ω) = X ω :=
    le_antisymm (μ.guessProb_le X Y fun g' => by rw [split, split]; exact ex_mono _ fun y => top y _) (μ.pr_le_guessProb X Y g)
  exact ⟨g, best, best.trans (split g), top⟩
theorem guessProb_eq_ex : μ.guessProb X Y = (μ.map Y).ex fun y => 2 ^ (-((μ.cond (Y · = y)).map X).minEntropy) := by
  obtain ⟨g, -, mean, top⟩ := μ.exists_best_guess X Y
  refine mean.trans (ex_congr _ fun y => ?_)
  obtain ⟨a, ha⟩ := ((μ.cond (Y · = y)).map X).support_nonempty
  rw [minEntropy_eq (top y), neg_neg, two_rpow_logb ((mass_pos ha).trans_le (top y a))]

/-! ## Average min-entropy -/

theorem le_condMinEntropy_iff : k ≤ μ.condMinEntropy X Y ↔ μ.guessProb X Y ≤ 2 ^ (-k) := le_neg_logb_iff (μ.guessProb_pos X Y)
theorem two_rpow_neg_condMinEntropy : 2 ^ (-μ.condMinEntropy X Y) = μ.guessProb X Y := by
  rw [condMinEntropy, neg_neg, two_rpow_logb (μ.guessProb_pos X Y)]
theorem condMinEntropy_le_condEntropy : μ.condMinEntropy X Y ≤ μ.condEntropy X Y := by
  refine (neg_logb_ex_le (μ.map Y) (fun _ _ => rpow_pos_of_pos two_pos _) (μ.guessProb_eq_ex X Y).ge).trans ?_
  simp only [condEntropy_eq_ex, logb_two_two_rpow, neg_neg]
  exact ex_mono _ fun _ => minEntropy_le_entropy _
/-- Some guess is right with probability at least `2 ^ (-H(X | Y))`. -/
theorem exists_guess_ge : ∃ g : β → α, 2 ^ (-μ.condEntropy X Y) ≤ μ.pr fun ω => g (Y ω) = X ω := by
  obtain ⟨g, best, -⟩ := μ.exists_best_guess X Y
  refine ⟨g, ?_⟩
  rw [← best, ← two_rpow_neg_condMinEntropy]
  exact rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (μ.condMinEntropy_le_condEntropy X Y))
/-- The chain rule: a leak with `N` possible values costs at most `log N` bits. -/
theorem condMinEntropy_sub_logb_le [Fintype γ] (L : Ω → γ) :
    μ.condMinEntropy X Y - logb 2 (Fintype.card γ) ≤ μ.condMinEntropy X fun ω => (L ω, Y ω) := by
  have := (μ.map L).nonempty
  rw [le_condMinEntropy_iff, neg_sub, sub_eq_add_neg, rpow_add two_pos, two_rpow_neg_condMinEntropy,
    two_rpow_logb (Nat.cast_pos.2 Fintype.card_pos)]
  exact μ.guessProb_leak_le X Y L
theorem sub_logb_le_condMinEntropy [Fintype β] (h : (μ.map X).HasMinEntropy k) :
    k - logb 2 (Fintype.card β) ≤ μ.condMinEntropy X Y := by
  have := (μ.map Y).nonempty
  rw [le_condMinEntropy_iff, neg_sub, sub_eq_add_neg, rpow_add two_pos, two_rpow_logb (Nat.cast_pos.2 Fintype.card_pos)]
  exact μ.guessProb_le_card_mul X Y h
/-- From the average to the worst case: few values of `Y` leave `X` with much less than its average min-entropy. -/
theorem pr_not_hasMinEntropy_le (k : ℝ) :
    ((μ.map Y).pr fun y => ¬((μ.cond (Y · = y)).map X).HasMinEntropy k) ≤ 2 ^ k * μ.guessProb X Y := by
  rw [guessProb_eq_ex, ← ex_const_mul]
  simp only [← rpow_add two_pos, hasMinEntropy_iff, not_le]
  exact pr_le_ex _ (fun _ => (rpow_pos_of_pos two_pos _).le) fun y h => one_le_rpow one_le_two (by linarith)

end Law
