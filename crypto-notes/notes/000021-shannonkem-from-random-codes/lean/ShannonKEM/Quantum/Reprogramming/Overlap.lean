import Shared.Quantum.Vectors
import Shared.Probability.Basic
/-!
# What one query does to the overlap of two worlds

The vector `A` is the state in one world, and `φ ω` is the state in a random neighboring world `ω`.
We compare `A` with the *mean* of the vectors `φ ω`. A query on which only few neighbors disagree
with the first world hardly moves this mean.
-/
noncomputable section
namespace ShannonKEM.KEM.Reprogramming
open Classical Shared.Quantum
variable {Ω ι : Type} (ν : Law Ω)

def meanKet (φ : Ω → Ket ι) : Ket ι := ∑ ω ∈ ν.support, (ν.mass ω : ℂ) • φ ω

theorem map_meanKet {U : Ket ι → Ket ι} (add : ∀ φ ψ, U (φ + ψ) = U φ + U ψ)
    (smul : ∀ (c : ℂ) ψ, U (c • ψ) = c • U ψ) (φ : Ω → Ket ι) :
    meanKet ν (fun ω => U (φ ω)) = U (meanKet ν φ) := by
  unfold meanKet
  induction ν.support using Finset.induction_on with
  | empty => simpa using (smul 0 0).symm
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add, smul, ih]

theorem meanKet_sub (φ ψ : Ω → Ket ι) :
    meanKet ν φ - meanKet ν ψ = meanKet ν fun ω => φ ω - ψ ω := by
  simp only [meanKet, smul_sub, Finset.sum_sub_distrib]

theorem meanKet_smul_const (v : Ω → ℝ) (ψ : Ket ι) :
    meanKet ν (fun ω => (v ω : ℂ) • ψ) = ((ν.ex v : ℝ) : ℂ) • ψ := by
  simp only [meanKet, smul_smul, ← Finset.sum_smul, ν.ex_eq_sum_support]
  push_cast
  rfl

theorem norm_meanKet_apply_le (φ : Ω → Ket ι) (z : ι) : ‖meanKet ν φ z‖ ≤ ν.ex fun ω => ‖φ ω z‖ := by
  rw [meanKet, Finset.sum_apply, ν.ex_eq_sum_support]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  simp [abs_of_nonneg (ν.mass_nonneg ω)]

/-- A weight scheme in the sense of Ambainis: wherever the event `A` holds, the weight `w` times some
weight of mean at most `σ` is at least 1. For example, an event of probability `σ` is rare with its
own indicator as `w`. -/
def Rare (A : Ω → Prop) (σ : ℝ) (w : Ω → ℝ) : Prop :=
  ∃ a : Ω → ℝ, (∀ ω, 0 ≤ a ω) ∧ ν.ex a ≤ σ ∧ ∀ ω, A ω → 1 ≤ a ω * w ω

variable {ν}

theorem Rare.mono {A B : Ω → Prop} {σ σ' : ℝ} {w : Ω → ℝ} (h : Rare ν A σ w)
    (sub : ∀ ω, B ω → A ω) (le : σ ≤ σ') : Rare ν B σ' w :=
  h.imp fun _ ⟨h0, h1, h2⟩ => ⟨h0, h1.trans le, fun ω hω => h2 ω (sub ω hω)⟩

/-- The mean of a quantity that vanishes outside a rare event. -/
theorem Rare.bound {A : Ω → Prop} {σ y : ℝ} {w e x : Ω → ℝ} (h : Rare ν A σ w) (hw : ∀ ω, 0 ≤ w ω)
    (hy : 0 ≤ y) (inside : ∀ ω, e ω ≤ x ω) (outside : ∀ ω, ¬ A ω → e ω = 0) :
    2 * y * ν.ex e ≤ σ * y ^ 2 + ν.ex fun ω => w ω * x ω ^ 2 := by
  obtain ⟨a, ha, mean, large⟩ := h
  have : ν.ex (fun ω => 2 * y * e ω) ≤ ν.ex fun ω => a ω * y ^ 2 + w ω * x ω ^ 2 :=
    ν.ex_mono fun ω => by
      by_cases hA : A ω
      · have pos : 0 < a ω := (ha ω).lt_of_ne' fun h => by simpa [h] using (large ω hA).not_gt
        refine (mul_le_mul_of_nonneg_left (inside ω) (by positivity)).trans
          (le_of_mul_le_mul_left ?_ pos)
        nlinarith [sq_nonneg (a ω * y - x ω), mul_le_mul_of_nonneg_right (large ω hA) (sq_nonneg (x ω))]
      · rw [outside ω hA, mul_zero]
        exact add_nonneg (mul_nonneg (ha ω) (sq_nonneg _)) (mul_nonneg (hw ω) (sq_nonneg _))
  rw [ν.ex_const_mul, ν.ex_add, ν.ex_mul_const] at this
  linarith [mul_le_mul_of_nonneg_right mean (sq_nonneg y)]

variable [Fintype ι]

theorem norm₂_meanKet_le (φ : Ω → Ket ι) : ‖meanKet ν φ‖₂ ≤ ν.ex fun ω => ‖φ ω‖₂ := by
  rw [ν.ex_eq_sum_support]
  refine (norm₂_sum_le _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
  rw [norm₂_smul, Complex.norm_of_nonneg (ν.mass_nonneg ω)]

/-- Twice the inner product, less a reserve for the damage that the distance between the two vectors
can do in the rest of the phase. -/
def overlap (κ : ℝ) (A B : Ket ι) : ℝ := 2 * (braket A B).re - κ * normSq (A - B)

theorem overlap_le {κ : ℝ} (hκ : 0 ≤ κ) (A : Ket ι) (φ : Ω → Ket ι) :
    overlap κ A (meanKet ν φ) ≤ 2 * ‖A‖₂ * ν.ex fun ω => ‖φ ω‖₂ := by
  have := (re_braket_le A (meanKet ν φ)).trans
    (mul_le_mul_of_nonneg_left (norm₂_meanKet_le φ) (norm₂_nonneg A))
  rw [overlap]
  linarith [mul_nonneg hκ (normSq_nonneg (A - meanKet ν φ))]

/-- **A classical query** removes the neighbors that answer it differently. -/
theorem overlap_cut {κ ρ σ : ℝ} {w : Ω → ℝ} {cut : Ω → Prop} (A : Ket ι) (φ : Ω → Ket ι)
    (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 16) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 4) (hw : ∀ ω, 0 ≤ w ω) (hσ : 0 ≤ σ)
    (rare : Rare ν cut σ w) (small : ρ * ‖A‖₂ ≤ 4 * ν.ex fun ω => ‖φ ω‖₂) :
    ρ * overlap κ A (meanKet ν φ) ≤ ρ * overlap κ A (meanKet ν fun ω => if cut ω then 0 else φ ω) +
      ν.ex fun ω => 9 / 2 * ((σ + w ω) * normSq (φ ω)) := by
  set y := ν.ex fun ω => ‖φ ω‖₂
  set B := meanKet ν φ
  set B' := meanKet ν fun ω => if cut ω then 0 else φ ω
  have hy : 0 ≤ y := ν.ex_nonneg _ fun _ => norm₂_nonneg _
  have hB' : ‖B'‖₂ ≤ y := (norm₂_meanKet_le _).trans (ν.ex_mono fun ω => by
    split_ifs
    exacts [norm₂_zero.trans_le (norm₂_nonneg _), le_rfl])
  have moved : 2 * y * ‖B - B'‖₂ ≤ ν.ex fun ω => (σ + w ω) * normSq (φ ω) := by
    have h1 := rare.bound (e := fun ω => ‖φ ω - if cut ω then 0 else φ ω‖₂) (x := fun ω => ‖φ ω‖₂) hw hy
      (fun ω => by split_ifs <;> simp [norm₂_nonneg]) fun ω h => by simp [h]
    have h2 : ‖B - B'‖₂ ≤ _ := (congrArg _ (meanKet_sub ν _ _)).trans_le (norm₂_meanKet_le _)
    have h3 := mul_le_mul_of_nonneg_left (ν.ex_sq_le fun ω => ‖φ ω‖₂) hσ
    simp only [norm₂_sq] at h1 h3
    simp only [add_mul, ν.ex_add, ν.ex_const_mul]
    linarith [mul_le_mul_of_nonneg_left h2 hy]
  have he := norm₂_nonneg (B - B')
  have inner : ρ * ((braket A B).re - (braket A B').re) ≤ 4 * (y * ‖B - B'‖₂) := by
    rw [← Complex.sub_re, ← braket_sub_right]
    linarith [mul_le_mul_of_nonneg_left (re_braket_le A (B - B')) hρ,
      mul_le_mul_of_nonneg_right small he]
  have length : ρ * (normSq B' - normSq B) ≤ 4 * (2 * (y * ‖B - B'‖₂)) := by
    refine (mul_le_mul_of_nonneg_left ?_ hρ).trans (mul_le_mul_of_nonneg_right hρ' (by positivity))
    have := (abs_sub_le_iff.1 (abs_norm₂_sub_le B B')).2
    rw [← norm₂_sq, ← norm₂_sq]
    linarith [sq_nonneg (‖B'‖₂ - ‖B‖₂), mul_le_mul_of_nonneg_left this (norm₂_nonneg B'),
      mul_le_mul_of_nonneg_right hB' he]
  simp only [overlap, normSq_sub, ν.ex_const_mul]
  linarith [mul_le_mul_of_nonneg_left inner hκ, mul_le_mul_of_nonneg_left length hκ,
    mul_le_mul_of_nonneg_right hκ' (mul_nonneg hy he)]

/-- Moving the second vector by `Δ` uses up one of `q` parts of the reserve. -/
theorem overlap_add {κ q : ℝ} (A B Δ : Ket ι) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 16) (hq : 1 ≤ q) :
    overlap (κ + 1 / (16 * q)) A B ≤
      overlap κ A (B + Δ) - 2 * (braket B Δ).re + 19 * q * normSq Δ := by
  have cs := re_braket_le (-(A - B)) Δ
  rw [norm₂_neg, braket_neg_left, Complex.neg_re] at cs
  have amgm : 17 / 8 * (‖A - B‖₂ * ‖Δ‖₂) ≤ 1 / (16 * q) * normSq (A - B) + 289 / 16 * q * normSq Δ := by
    have : 0 ≤ (‖A - B‖₂ - 17 * q * ‖Δ‖₂) ^ 2 / (16 * q) := by positivity
    rw [← norm₂_sq, ← norm₂_sq, ← sub_nonneg]
    exact this.trans_eq (by field_simp; ring)
  have split : (braket A Δ).re = (braket (A - B) Δ).re + (braket B Δ).re := by
    rw [braket_sub_left, Complex.sub_re, sub_add_cancel]
  rw [overlap, overlap, ← sub_sub, normSq_sub (A - B), braket_add_right, Complex.add_re, split]
  linarith [mul_le_mul_of_nonneg_left cs hκ, mul_le_mul_of_nonneg_right hκ' (normSq_nonneg Δ),
    mul_le_mul_of_nonneg_right hκ' (mul_nonneg (norm₂_nonneg (A - B)) (norm₂_nonneg Δ)),
    mul_le_mul_of_nonneg_right hq (normSq_nonneg Δ), normSq_nonneg Δ]

/-- **A layer of queries in superposition** permutes the basis by `p` in the first world, and by
`p' ω` in the neighbor `ω`. The weights depend only on the inputs, which both leave unchanged. -/
theorem overlap_query {κ q σ₀ : ℝ} {p : ι → ι} {p' : Ω → ι → ι} {σ : ι → ℝ} {w : Ω → ι → ℝ}
    (A : Ket ι) (φ : Ω → Ket ι) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1 / 16) (hq : 1 ≤ q) (hσ₀ : 0 < σ₀)
    (hσ : ∀ z, 0 ≤ σ z) (hw : ∀ ω z, 0 ≤ w ω z) (hp : ∀ z, p (p z) = z)
    (hp' : ∀ ω z, p' ω (p' ω z) = z) (σp : ∀ z, σ (p z) = σ z) (wp : ∀ ω z, w ω (p z) = w ω z)
    (wp' : ∀ ω z, w ω (p' ω z) = w ω z)
    (rare : ∀ z, Rare ν (fun ω => p' ω z ≠ p z) (min σ₀ (σ z)) fun ω => w ω z) :
    overlap (κ + 1 / (16 * q)) A (meanKet ν fun ω z => φ ω (p z)) ≤
      overlap κ A (meanKet ν fun ω z => φ ω (p' ω z)) +
        (2 + 76 * q * σ₀) * ν.ex fun ω => ∑ z, (σ z + w ω z) * ‖φ ω z‖ ^ 2 := by
  set B := meanKet ν fun ω z => φ ω (p z)
  set Δ := (meanKet ν fun ω z => φ ω (p' ω z)) - B with hΔ
  let X z := ν.ex fun ω => w ω z * (‖φ ω (p' ω z)‖ + ‖φ ω (p z)‖) ^ 2
  have each (z) {y : ℝ} (hy : 0 ≤ y) : 2 * y * ‖Δ z‖ ≤ min σ₀ (σ z) * y ^ 2 + X z := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      ((rare z).bound (fun ω => hw ω z) hy (fun ω => norm_sub_le _ _) fun ω h => ?_)
    · rw [hΔ, meanKet_sub]
      exact norm_meanKet_apply_le ν _ z
    · rw [not_not.1 h, sub_self, norm_zero]
  have permute {f : ι → ι} (hf : ∀ z, f (f z) = z) {c : ι → ℝ} (hc : ∀ z, c (f z) = c z) (ψ : Ket ι) :
      ∑ z, c z * ‖ψ (f z)‖ ^ 2 = ∑ z, c z * ‖ψ z‖ ^ 2 :=
    (Finset.sum_congr rfl fun z _ => congrArg (· * _) (hc z).symm).trans
      (Equiv.sum_comp (⟨f, f, hf, hf⟩ : ι ≃ ι) fun z => c z * ‖ψ z‖ ^ 2)
  have sumX : ∑ z, X z ≤ 4 * ν.ex fun ω => ∑ z, w ω z * ‖φ ω z‖ ^ 2 := by
    rw [← ν.ex_sum, ← ν.ex_const_mul]
    refine ν.ex_mono fun ω => le_trans (Finset.sum_le_sum (g := fun z =>
      2 * (w ω z * ‖φ ω (p' ω z)‖ ^ 2) + 2 * (w ω z * ‖φ ω (p z)‖ ^ 2)) fun z _ => ?_) ?_
    · linarith [mul_nonneg (hw ω z) (sq_nonneg (‖φ ω (p' ω z)‖ - ‖φ ω (p z)‖))]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, permute (hp' ω) (wp' ω),
        permute hp (wp ω)]
      linarith
  have sumB : ∑ z, σ z * ‖B z‖ ^ 2 ≤ ν.ex fun ω => ∑ z, σ z * ‖φ ω z‖ ^ 2 := by
    rw [ν.ex_congr fun ω => (permute hp σp (φ ω)).symm, ν.ex_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [ν.ex_const_mul]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _)
      (norm_meanKet_apply_le ν _ z) 2).trans (ν.ex_sq_le _)) (hσ z)
  have length : normSq Δ ≤ σ₀ * ∑ z, X z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    obtain ⟨y, hy, eq⟩ : ∃ y, 0 ≤ y ∧ ‖Δ z‖ = σ₀ * y := ⟨‖Δ z‖ / σ₀, by positivity, by field_simp⟩
    have := (each z hy).trans
      (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg y)) le_rfl)
    rw [eq] at this ⊢
    linarith [mul_le_mul_of_nonneg_left this hσ₀.le]
  have inner : -(braket B Δ).re ≤ ∑ z, (σ z * ‖B z‖ ^ 2 + 1 / 4 * X z) := by
    refine ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_))
    rw [norm_mul, Pi.star_apply, norm_star]
    linarith [each z (y := 2 * ‖B z‖) (by positivity),
      mul_le_mul_of_nonneg_right (min_le_right σ₀ (σ z)) (sq_nonneg ‖B z‖)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at inner
  have step := overlap_add A B Δ hκ hκ' hq
  rw [show B + Δ = _ from add_sub_cancel ..] at step
  have hq0 : 0 ≤ q := by linarith
  have S0 : 0 ≤ ν.ex fun ω => ∑ z, σ z * ‖φ ω z‖ ^ 2 :=
    ν.ex_nonneg _ fun _ => Finset.sum_nonneg fun z _ => mul_nonneg (hσ z) (sq_nonneg _)
  simp only [add_mul (σ _), Finset.sum_add_distrib, ν.ex_add]
  linarith [mul_le_mul_of_nonneg_left (length.trans (mul_le_mul_of_nonneg_left sumX hσ₀.le)) hq0,
    mul_nonneg hq0 (mul_nonneg hσ₀.le S0)]

end ShannonKEM.KEM.Reprogramming
