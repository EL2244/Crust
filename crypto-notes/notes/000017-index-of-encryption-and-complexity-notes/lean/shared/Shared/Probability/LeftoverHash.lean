import Shared.Probability.RandomLinear
import Shared.Probability.Entropy.Definitions

/-! # Collision probability and the leftover hash lemma -/

noncomputable section

variable {Ω K α β γ : Type*}

namespace Law

theorem collision_nonneg (μ : Law α) : 0 ≤ μ.collision := μ.ex_nonneg _ μ.mass_nonneg
theorem collision_eq_sum [Fintype α] (μ : Law α) : μ.collision = ∑ a, μ.mass a ^ 2 := by
  simp only [collision, ex_eq_sum_mass, sq]
theorem collision_eq_pr (μ : Law α) : μ.collision = (μ.prod μ).pr fun w => w.1 = w.2 := (μ.pr_prod' μ fun w => w.1 = w.2).symm
theorem collision_le (μ : Law α) {p : ℝ} (h : ∀ a, μ.mass a ≤ p) : μ.collision ≤ p := μ.ex_le_const h

end Law

variable [Fintype β] [Nonempty β]

/-- A law with almost the least possible collision probability is almost uniform. -/
theorem statDist_unif_sq_le_collision (ν : Law β) : (2 * statDist ν (unif β)) ^ 2 ≤ Fintype.card β * ν.collision - 1 := by
  have pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  have mean (φ : β → ℝ) : ((unif β).ex fun b => Fintype.card β * φ b) = ∑ b, φ b := by
    rw [Law.ex_const_mul, sum_eq_card_mul_ex_unif]
  have h := (unif β).ex_sq_le fun b => Fintype.card β * |ν.mass b - 1 / Fintype.card β|
  have square (b : β) : (Fintype.card β * |ν.mass b - 1 / Fintype.card β|) ^ 2 =
      Fintype.card β * (Fintype.card β * ν.mass b ^ 2 - 2 * ν.mass b) + 1 := by
    rw [mul_pow, sq_abs]
    field_simp
    ring
  simp only [square, Law.ex_add, mean, Law.ex_const, Finset.sum_sub_distrib, ← Finset.mul_sum, Law.sum_mass] at h
  simp only [statDist_eq_half_sum, mass_unif, Law.collision_eq_sum]
  linarith

/-- The heart of the leftover hash lemma. Distinct inputs collide with probability at most `(1 + δ) / |β|`. -/
theorem ex_statDist_hash_sq_le (κ : Law K) (h : K → α → β) (μ : Law α) {δ : ℝ} (hδ : 0 ≤ δ)
    (universal : ∀ x ∈ μ.support, ∀ y ∈ μ.support, x ≠ y → (κ.pr fun k => h k x = h k y) ≤ (1 + δ) / Fintype.card β) :
    (2 * κ.ex fun k => statDist (μ.map (h k)) (unif β)) ^ 2 ≤ Fintype.card β * μ.collision + δ := by
  have pos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.2 Fintype.card_pos
  have collide : (κ.ex fun k => (μ.map (h k)).collision) ≤ μ.collision + (1 + δ) / Fintype.card β :=
    calc _ = μ.ex fun y => μ.ex fun x => κ.pr fun k => h k x = h k y := by
          simp only [Law.collision, Law.ex_map, Law.mass_map, Law.pr]
          exact (κ.ex_comm μ _).trans (μ.ex_congr fun y => κ.ex_comm μ _)
      _ ≤ μ.ex fun y => μ.ex fun x => (open Classical in if x = y then 1 else 0) + (1 + δ) / Fintype.card β := by
          refine μ.ex_mono_support fun y hy => μ.ex_mono_support fun x hx => ?_
          split_ifs with e
          · exact (κ.pr_le_one _).trans (le_add_of_nonneg_right (by positivity))
          · exact (universal x hx y hy e).trans_eq (zero_add _).symm
      _ = _ := by simp only [Law.ex_add, Law.ex_const]; rfl
  rw [← Law.ex_const_mul]
  refine ((κ.ex_sq_le _).trans (κ.ex_mono fun k => statDist_unif_sq_le_collision _)).trans ?_
  rw [Law.ex_sub, Law.ex_const_mul, Law.ex_const]
  have := mul_le_mul_of_nonneg_left collide pos.le
  rw [mul_add, mul_div_cancel₀ _ pos.ne'] at this
  linarith

variable {κ : Law K} {h : K → α → β}

theorem Law.IsUniversalHash.ex_statDist_sq_le (H : (κ.map h).IsUniversalHash) (μ : Law α) :
    (2 * κ.ex fun k => statDist (μ.map (h k)) (unif β)) ^ 2 ≤ Fintype.card β * μ.collision :=
  (ex_statDist_hash_sq_le κ h μ le_rfl fun x _ y _ ne =>
    (H x y ne).trans_eq (by rw [add_zero, Nat.card_eq_fintype_card])).trans_eq (add_zero _)

/-- The leftover hash lemma, as a mean over the key. -/
theorem Law.IsUniversalHash.ex_statDist_le (H : (κ.map h).IsUniversalHash) (μ : Law α) :
    (κ.ex fun k => statDist (μ.map (h k)) (unif β)) ≤ √(Fintype.card β * μ.collision) / 2 :=
  (le_div_iff₀' two_pos).2 ((le_abs_self _).trans (Real.abs_le_sqrt (H.ex_statDist_sq_le μ)))

/-- **The leftover hash lemma.** Even given the key, a universal hash of a source with collision probability at most
`p` is close to uniform. -/
theorem leftover_hash (H : (κ.map h).IsUniversalHash) {μ : Law α} {p : ℝ} (hp : μ.collision ≤ p) :
    Close (√(Fintype.card β * p) / 2) (κ.bind fun k => μ.map fun x => (k, h k x)) (κ.prod (unif β)) :=
  (Close.bind_ex κ fun k => (close_statDist (μ.map (h k)) (unif β)).map (k, ·)).mono
    ((H.ex_statDist_le μ).trans (by gcongr))

theorem leftover_hash_minEntropy (H : (κ.map h).IsUniversalHash) {μ : Law α} {e : ℝ} (he : μ.HasMinEntropy e) :
    Close (√(Fintype.card β * 2 ^ (-e)) / 2) (κ.bind fun k => μ.map fun x => (k, h k x)) (κ.prod (unif β)) :=
  leftover_hash H (μ.collision_le he)

/-- **The leftover hash lemma with side information.** If `X` cannot be guessed from `Z` with probability above `p`,
then its hash is close to uniform given the key and `Z`. -/
theorem leftover_hash_given (H : (κ.map h).IsUniversalHash) (μ : Law Ω) (X : Ω → α) (Z : Ω → γ) {p : ℝ}
    (hp : ∀ g : γ → α, (μ.pr fun ω => g (Z ω) = X ω) ≤ p) :
    Close (√(Fintype.card β * p) / 2) (κ.bind fun k => μ.map fun ω => (k, Z ω, h k (X ω)))
      (κ.prod ((μ.map Z).prod (unif β))) := by
  classical
  let ν (z : γ) : Law α := (μ.cond (Z · = z)).map X
  choose g hg using fun z => (ν z).exists_ex_le (ν z).mass
  have collide : ((μ.map Z).ex fun z => (ν z).collision) ≤ p := by
    refine ((μ.map Z).ex_mono hg).trans (le_of_eq_of_le ?_ (hp g))
    simp only [ν, Law.mass_map, Law.pr_eq]
    rw [μ.ex_ex_cond Z fun z ω => if X ω = g z then 1 else 0]
    simp only [@eq_comm _ (X _)]
  have close := Close.bind_ex (μ.map Z) fun z => Close.bind_ex κ fun k =>
    (close_statDist ((ν z).map (h k)) (unif β)).map (k, z, ·)
  have real : ((μ.map Z).bind fun z => κ.bind fun k => ((ν z).map (h k)).map (k, z, ·)) =
      κ.bind fun k => μ.map fun ω => (k, Z ω, h k (X ω)) :=
    (Law.bind_comm ..).trans (κ.bind_congr fun k => Law.ext' fun φ => μ.ex_ex_cond Z fun z ω => φ (k, z, h k (X ω)))
  rw [real, Law.bind_comm (μ.map Z)] at close
  refine Close.mono close ((le_div_iff₀' two_pos).2 ((le_abs_self _).trans (Real.abs_le_sqrt ?_)))
  rw [← Law.ex_const_mul]
  refine ((Law.ex_sq_le _ _).trans (Law.ex_mono _ fun z => H.ex_statDist_sq_le (ν z))).trans ?_
  rw [Law.ex_const_mul]
  exact mul_le_mul_of_nonneg_left collide (Nat.cast_nonneg _)

theorem leftover_hash_guessProb (H : (κ.map h).IsUniversalHash) (μ : Law Ω) (X : Ω → α) (Z : Ω → γ) :
    Close (√(Fintype.card β * μ.guessProb X Z) / 2) (κ.bind fun k => μ.map fun ω => (k, Z ω, h k (X ω)))
      (κ.prod ((μ.map Z).prod (unif β))) :=
  leftover_hash_given H μ X Z
    (le_ciSup (f := fun g : γ → α => μ.pr fun ω => g (Z ω) = X ω) ⟨1, by rintro _ ⟨g, rfl⟩; exact μ.pr_le_one _⟩)

/-- Side information with few values costs no more than their number. -/
theorem leftover_hash_leak [Fintype γ] (H : (κ.map h).IsUniversalHash) (μ : Law Ω) (X : Ω → α) (Z : Ω → γ) {p : ℝ}
    (hp : ∀ x, μ.pr (X · = x) ≤ p) :
    Close (√(Fintype.card β * (Fintype.card γ * p)) / 2) (κ.bind fun k => μ.map fun ω => (k, Z ω, h k (X ω)))
      (κ.prod ((μ.map Z).prod (unif β))) :=
  leftover_hash_given H μ X Z fun g =>
    (μ.pr_mono fun ω e => ⟨Z ω, e.symm⟩).trans (μ.pr_exists_le_card_mul_const fun z => hp (g z))
