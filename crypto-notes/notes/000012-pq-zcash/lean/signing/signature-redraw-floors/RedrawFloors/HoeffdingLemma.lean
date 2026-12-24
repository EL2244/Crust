import RedrawFloors.BlockSums
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {Ω : Type} [Fintype Ω] (L : Law Ω)

/-- Hoeffding's lemma. -/
lemma Law.hoeff (Z : Ω → ℝ) {a R : ℝ} (hR : 0 ≤ R) (h : ∀ ω, a ≤ Z ω ∧ Z ω ≤ a + R) (t : ℝ) :
    (L.E fun ω => Real.exp (t * (Z ω - L.E Z))) ≤ Real.exp (t ^ 2 * R ^ 2 / 8) := by
  letI : MeasurableSpace Ω := ⊤
  let p : PMF Ω := PMF.ofFintype (fun ω => ENNReal.ofReal (L.p ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => L.nonneg ω, L.sum_one]; simp)
  have hI : ∀ g : Ω → ℝ, ∫ ω, g ω ∂p.toMeasure = L.E g := fun g => by
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun ω _ => ?_
    simp [p, ENNReal.toReal_ofReal (L.nonneg ω)]
  have := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := p.toMeasure) (X := Z) (a := a)
    (b := a + R) (measurable_from_top.aemeasurable) (Filter.Eventually.of_forall h)).mgf_le t
  simp only [ProbabilityTheory.mgf, hI] at this
  refine this.trans (le_of_eq ?_)
  congr 1
  simp [abs_of_nonneg hR]; ring

lemma Law.iid_exp_bsum (g : Ω → List Ω → ℝ) (l0 : List Ω) : ∀ n : ℕ,
    (∀ l, l.length < l0.length + n → (L.E fun ω => Real.exp (g ω l)) ≤ 1) →
    (L.iid n l0 fun l => Real.exp (bsum g n l)) ≤ 1
  | 0, _ => by simp [Law.iid, bsum]
  | n + 1, h => by
      refine le_trans ?_ (Law.iid_exp_bsum g l0 n fun l hl => h l (by omega))
      rw [Law.iid_succ]
      refine Law.iid_mono' _ _ _ fun l hl => ?_
      simp only [bsum, Real.exp_add, Law.E_mul']
      exact mul_le_of_le_one_left (Real.exp_pos _).le (h _ (by simp; omega))

/-- The n oldest entries. -/
def suf {α : Type} (n : ℕ) (l : List α) : List α := l.drop (l.length - n)

lemma suf_append {α : Type} {n : ℕ} (l1 l0 : List α) (h : n ≤ l0.length) :
    suf n (l1 ++ l0) = suf n l0 := by
  unfold suf
  rw [List.length_append, show l1.length + l0.length - n = l1.length + (l0.length - n) by omega,
    List.drop_length_add_append]
lemma suf_self {α : Type} {n : ℕ} {l : List α} (h : l.length = n) : suf n l = l := by
  simp [suf, h]
lemma suf_suffix {α : Type} (n : ℕ) (l : List α) : suf n l <:+ l := List.drop_suffix _ _
lemma suf_length {α : Type} {n : ℕ} {l : List α} (h : n ≤ l.length) : (suf n l).length = n := by
  simp [suf]; omega

lemma blk_le (t0 : ℕ) {j J : ℕ} (h : j < J) : t0 * 2 ^ (j + 1) ≤ t0 * 2 ^ J :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h)

lemma sum_suf_succ {α : Type} (F : ℕ → List α → ℝ) (t0 J : ℕ) (l1 l0 : List α)
    (h1 : l1.length = t0 * 2 ^ J) (h0 : l0.length = t0 * 2 ^ J) :
    ∑ j ∈ range (J + 1), F j (suf (t0 * 2 ^ (j + 1)) (l1 ++ l0)) =
      ∑ j ∈ range J, F j (suf (t0 * 2 ^ (j + 1)) l0) + F J (l1 ++ l0) := by
  rw [sum_range_succ, suf_self (by simp [h1, h0]; ring)]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [suf_append _ _ (h0 ▸ blk_le t0 (mem_range.1 hj))]

lemma Law.iid_blocks (F : ℕ → List Ω → ℝ) (t0 : ℕ)
    (h : ∀ j l0, l0.length = t0 * 2 ^ j → (L.iid (t0 * 2 ^ j) l0 fun l => Real.exp (F j l)) ≤ 1) :
    ∀ J : ℕ, (L.iid (t0 * 2 ^ J) [] fun l =>
      Real.exp (∑ j ∈ range J, F j (suf (t0 * 2 ^ (j + 1)) l))) ≤ 1
  | 0 => by simp
  | J + 1 => by
      refine le_trans ?_ (Law.iid_blocks F t0 h J)
      rw [show t0 * 2 ^ (J + 1) = t0 * 2 ^ J + t0 * 2 ^ J by ring, Law.iid_add_len]
      refine Law.iid_mono' _ _ _ fun l0 hl => ?_
      rw [List.append_nil]
      refine le_trans (Law.iid_mono' _ _ _ (H := fun l =>
        Real.exp (∑ j ∈ range J, F j (suf (t0 * 2 ^ (j + 1)) l0)) * Real.exp (F J l))
        fun l1 h1 => ?_) ?_
      · rw [sum_suf_succ F t0 J l1 l0 h1 hl, Real.exp_add]
      · rw [Law.iid_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (h J l0 hl)

lemma bsum_le {α : Type} (g h : α → List α → ℝ) (c : ℝ) (b : ℝ) : ∀ (n : ℕ) (l : List α), n ≤ l.length →
    (∀ ρ l', l' <:+ l → l'.length < l.length → c * g ρ l' ≤ h ρ l' + b) →
    c * bsum g n l ≤ bsum h n l + n * b
  | 0, _, _, _ => by simp [bsum]
  | _ + 1, [], h, _ => by simp at h
  | n + 1, ρ :: l, hn, H => by
      have ih := bsum_le g h c b n l (by simpa using hn) fun ρ l' h1 h2 =>
        H ρ l' (h1.trans (List.suffix_cons _ _)) (by simp; omega)
      have := H ρ l (List.suffix_cons _ _) (by simp)
      simp only [bsum]; push_cast; linarith

lemma exp_mul_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (a : ℝ) :
    Real.exp (s * a) ≤ s * Real.exp a + (1 - s) := by
  have := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0) h0 (sub_nonneg.2 h1) (by ring)
  simpa using this
end PlainSigFloors
