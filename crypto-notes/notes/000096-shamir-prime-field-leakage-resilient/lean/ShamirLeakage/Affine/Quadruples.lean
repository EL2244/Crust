import Shared.Algebra.Additive.BalogSzemerediGowers
import ShamirLeakage.Affine.Statement
import ShamirLeakage.Background.Weyl

/-!
# A top coefficient is roughly additive (Lemma 15.1)

This is Gowers's argument. Two uses of the Cauchy–Schwarz inequality remove the functions, and leave an alternating sum
of four of the phases. Its mean is negligible unless the top coefficients cancel, and then the four points of the graph
form an additive quadruple. Each phase is weighted by its correlation, where the paper uses a number of modulus one, so
the bound has `η ^ 2` in the place of `η`.
-/

namespace ShamirLeakage.Affine

open Finset Polynomial ComplexConjugate

/-- Two uses of the Cauchy–Schwarz inequality remove two bounded functions. -/
theorem box_inequality {α : Type*} (μ : Law α) {u v : α → ℂ} (hu : ∀ y, ‖u y‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1)
    (Φ : α → α → ℂ) : ‖𝔼 y ∼ μ, u y * 𝔼 x ∼ μ, v x * Φ x y‖ ^ 4 ≤
      ‖𝔼 x ∼ μ, 𝔼 x' ∼ μ, 𝔼 y ∼ μ, 𝔼 y' ∼ μ, Φ x' y' * conj (Φ x y') * conj (Φ x' y * conj (Φ x y))‖ := by
  have expand : ((μ.ex fun y => ‖𝔼 x ∼ μ, v x * Φ x y‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x ∼ μ, conj (v x) * 𝔼 x' ∼ μ, v x' * 𝔼 y ∼ μ, Φ x' y * conj (Φ x y) := by
    simp only [← cex_ofReal, sq_norm_mean, ← cex_const_mul]
    refine (cex_comm ..).trans (mean_congr fun x _ => (cex_comm ..).trans ?_)
    exact mean_congr fun x' _ => mean_congr fun y _ => by rw [map_mul]; ring
  calc _ = (‖𝔼 y ∼ μ, u y * 𝔼 x ∼ μ, v x * Φ x y‖ ^ 2) ^ 2 := by rw [← pow_mul]
    _ ≤ (μ.ex fun y => ‖𝔼 x ∼ μ, v x * Φ x y‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (sq_norm_mean_mul_le μ hu _) 2
    _ = ‖𝔼 x ∼ μ, conj (v x) * 𝔼 x' ∼ μ, v x' * 𝔼 y ∼ μ, Φ x' y * conj (Φ x y)‖ ^ 2 := by rw [← expand]; simp
    _ ≤ μ.ex fun x => μ.ex fun x' => ‖𝔼 y ∼ μ, Φ x' y * conj (Φ x y)‖ ^ 2 :=
      (sq_norm_mean_mul_le μ (by simpa using hv) _).trans (μ.ex_mono fun x => sq_norm_mean_mul_le μ hv _)
    _ ≤ _ := by
      simp only [← sq_norm_mean μ fun y => Φ _ y * conj (Φ _ y), cex_ofReal]
      exact Complex.re_le_norm (Complex.ofReal _)

/-- Three uniform points are written by their offsets from a fourth. -/
theorem mean_offsets {G : Type} [AddCommGroup G] [Fintype G] (f : G → G → G → G → ℂ) :
    𝔼 x ∼ unif G, 𝔼 a ∼ unif G, 𝔼 b ∼ unif G, 𝔼 c ∼ unif G, f x a b c =
      𝔼 w ∼ unif (G × G × G), 𝔼 x ∼ unif G, f x (x + w.1) (x + w.2.1) (x + w.2.2) := by
  refine (mean_congr fun x _ => ?_).trans (cex_comm ..)
  refine Eq.trans ?_ (congrArg (Law.cex · fun w => f x w.1 w.2.1 w.2.2) (law_add_left (x, x, x))).symm
  apply Complex.ext <;> simp only [re_cex, im_cex, ex_unif_pair]

variable {p : ℕ} [Fact p.Prime] {d D : ℕ} {ε η : ℝ}

/-- An alternating sum of four phases has a small mean, unless their top coefficients cancel. -/
theorem norm_mean_alternating_le (equi : Equidistributed p d ε) (pos : 1 ≤ D) (le : D ≤ d) {P₁ P₂ P₃ P₄ : (ZMod p)[X]}
    (h₁ : P₁.natDegree ≤ D) (h₂ : P₂.natDegree ≤ D) (h₃ : P₃.natDegree ≤ D) (h₄ : P₄.natDegree ≤ D)
    (ne : P₄.coeff D + (P₁.coeff D - P₂.coeff D) ≠ P₃.coeff D) (t : ZMod p) :
    ‖𝔼 x ∼ unif (ZMod p), e (-P₁.eval (x + t)) * e (P₂.eval x) * e (P₃.eval (x + t)) * e (-P₄.eval x)‖ ≤ ε := by
  have shift {P : (ZMod p)[X]} {j : ℕ} (h : P.natDegree ≤ j) : (taylor t P).coeff j = P.coeff j := by
    simpa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h), sub_eq_zero]
      using coeff_taylor_sub (h.trans j.le_succ) t
  have top : (taylor t P₃ - P₄ - (taylor t P₁ - P₂)).coeff D ≠ 0 := by
    simp only [coeff_sub, shift h₁, shift h₃]
    exact fun zero => ne (by linear_combination -zero)
  have sub {P Q : (ZMod p)[X]} (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D) : (P - Q).natDegree ≤ D :=
    (natDegree_sub_le P Q).trans (max_le hP hQ)
  refine le_of_eq_of_le (congrArg _ (mean_congr fun x _ => ?_)) (equi _ (pos.trans (le_natDegree_of_ne_zero top))
    ((sub (sub (by rwa [natDegree_taylor]) h₄) (sub (by rwa [natDegree_taylor]) h₂)).trans le))
  simp only [← map_add_eq_mul, eval_sub, taylor_eval]
  congr 1
  ring

/-- **Lemma 15.1.** Every dense part of the graph of a top coefficient has many additive quadruples. -/
theorem many_quadruples {A : Set (ZMod p)} {top : ZMod p → ZMod p} (h : IsTopCoefficient d η A top) (hη : 0 ≤ η)
    (equi : Equidistributed p d ε) (hε : 0 ≤ ε) {Γ : Finset (ZMod p × ZMod p)} (sub : ↑Γ ⊆ A.graphOn top) :
    (#Γ / p * η ^ 2) ^ 4 ≤ ε + #(additiveQuadruples Γ) / p ^ 3 := by
  have graph (γ) (hγ : γ ∈ Γ) : γ.1 ∈ A ∧ top γ.1 = γ.2 := Set.mem_graphOn.1 (sub hγ)
  obtain ⟨D, u, v, pos, le, hu, hv, hW⟩ := h
  choose! W deg coeff correlates using fun y (hy : (y, top y) ∈ Γ) => hW y (graph _ hy).1
  set c := fun y => corr (fun x => u (x + y) * conj (v x)) (W y)
  obtain ⟨χ, hχ⟩ : ∃ χ : ZMod p → ℂ, ∀ y, χ y = if (y, top y) ∈ Γ then conj (c y) else 0 := ⟨_, fun _ => rfl⟩
  have bounded (y) : ‖χ y‖ ≤ 1 := by
    rw [hχ]
    split_ifs
    · rw [Complex.norm_conj]
      exact norm_corr_le (fun x => by simpa using mul_le_one₀ (hu _) (norm_nonneg _) (hv x)) _
    · simp
  have total : 𝔼 y ∼ unif (ZMod p), u y * 𝔼 x ∼ unif (ZMod p), conj (v x) * (χ (y - x) * e (-(W (y - x)).eval x)) =
      ((unif (ZMod p)).ex fun y => if (y, top y) ∈ Γ then ‖c y‖ ^ 2 else 0 : ℝ) :=
    calc _ = 𝔼 y ∼ unif (ZMod p), χ y * c y := by
          simp only [c, corr_eq_mean, ← cex_const_mul]
          refine (cex_comm ..).trans ((mean_congr fun x _ => ?_).trans (cex_comm ..))
          exact (mean_add_left x _).symm.trans (mean_congr fun y _ => by rw [add_sub_cancel_left]; ring)
      _ = _ := (mean_congr fun y _ => by rw [hχ]; split_ifs <;> simp [Complex.conj_mul']).trans (cex_ofReal _ _)
  have large : #Γ / p * η ^ 2 ≤ (unif (ZMod p)).ex fun y => if (y, top y) ∈ Γ then ‖c y‖ ^ 2 else 0 := by
    have size : #Γ ≤ #{y | (y, top y) ∈ Γ} := card_le_card_of_surjOn (fun y => (y, top y)) fun γ hγ =>
      ⟨γ.1, by simpa [(graph γ hγ).2] using hγ, by simp [(graph γ hγ).2]⟩
    calc _ ≤ (unif (ZMod p)).ex fun y => if (y, top y) ∈ Γ then η ^ 2 else 0 := by
          rw [Law.ex_ite, pr_unif, ZMod.card, mul_zero, add_zero]
          gcongr
      _ ≤ _ := Law.ex_mono _ fun y => by
        split_ifs with hy
        exacts [pow_le_pow_left₀ hη (correlates y hy) 2, le_rfl]
  have box := box_inequality (unif (ZMod p)) hu (v := fun x => conj (v x)) (by simpa using hv)
    fun x y => χ (y - x) * e (-(W (y - x)).eval x)
  rw [total, mean_offsets] at box
  set quadruple := fun w : ZMod p × ZMod p × ZMod p =>
    (((w.2.2 - w.1, top (w.2.2 - w.1)), (w.2.2, top w.2.2)), (w.2.1, top w.2.1))
  have rare : (unif _).pr (quadruple · ∈ additiveQuadruples Γ) ≤ #(additiveQuadruples Γ) / p ^ 3 := by
    have : #{w | quadruple w ∈ additiveQuadruples Γ} ≤ #(additiveQuadruples Γ) :=
      card_le_card_of_surjOn (fun t => (t.1.2.1 - t.1.1.1, t.2.1, t.1.2.1)) fun w hw =>
        ⟨quadruple w, (mem_filter.1 hw).2, by simp [quadruple]⟩
    rw [pr_unif, show (Fintype.card (ZMod p × ZMod p × ZMod p) : ℝ) = p ^ 3 by simp; ring]
    gcongr
  refine ((pow_le_pow_left₀ (by positivity) (large.trans (Complex.re_le_norm (Complex.ofReal _))) 4).trans box).trans <|
    (norm_cex_le _ _).trans <| le_trans (Law.ex_le_add_pr _ (bad := (quadruple · ∈ additiveQuadruples Γ)) hε ?_ ?_)
      (by linarith)
  · refine fun w => norm_mean_le_const fun x => ?_
    simp only [norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
    exact mul_le_one₀ (mul_le_one₀ (bounded _) (norm_nonneg _) (bounded _)) (by positivity)
      (mul_le_one₀ (bounded _) (norm_nonneg _) (bounded _))
  rintro ⟨t, y, y'⟩ other
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left]
  by_cases zero : χ (y' - t) = 0 ∨ χ y' = 0 ∨ χ (y - t) = 0 ∨ χ y = 0
  · rcases zero with zero | zero | zero | zero <;> simpa [zero] using hε
  have mem {y} (ne : χ y ≠ 0) : (y, top y) ∈ Γ := by_contra fun out => ne (by rw [hχ, ite_eq_right out])
  simp only [not_or] at zero
  obtain ⟨h₁, h₂, h₃, h₄⟩ := zero.imp mem (And.imp mem (And.imp mem mem))
  have small := norm_mean_alternating_le equi pos le (deg _ h₁) (deg _ h₂) (deg _ h₃) (deg _ h₄) (fun cancel => by
    rw [coeff _ h₁, coeff _ h₂, coeff _ h₃, coeff _ h₄] at cancel
    exact other (by simpa [quadruple, additiveQuadruples, h₁, h₂, h₄, cancel, ← sub_eq_add_neg] using h₃)) t
  have weights : ‖χ (y' - t) * conj (χ y') * conj (χ (y - t)) * χ y‖ ≤ 1 := by
    simp only [norm_mul, Complex.norm_conj]
    repeat first | exact bounded _ | refine mul_le_one₀ ?_ (norm_nonneg _) (bounded _)
  refine le_of_eq_of_le ?_ ((mul_le_of_le_one_left (norm_nonneg _) weights).trans small)
  rw [← norm_mul, ← cex_const_mul]
  refine congrArg _ (mean_congr fun x _ => ?_)
  simp only [map_mul, ← map_neg_eq_conj, neg_neg, Complex.conj_conj]
  ring

end ShamirLeakage.Affine
