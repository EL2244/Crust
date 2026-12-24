import FeistelBeyondBirthday.Definitions
import Shared.Quantum.Queries.PolynomialMethod
import Shared.Probability.Birthday
import Shared.LinearAlgebra.Subspaces

/-! # Polynomials in the codebook (Section 8.1)

After `Q` queries, the probability that an attacker accepts is a polynomial of degree `2 Q` in the codebook. This is the only fact
about quantum algorithms that the proofs use. -/

noncomputable section
namespace FeistelBeyondBirthday
open Equiv Finset Function Shared.Quantum

variable {V : Type} {d D : ℕ} {P : Perm V → ℝ}

/-- The functions of a permutation that have degree at most `d`: sums of terms that each depend on the ciphertexts of at most
`d` plaintexts. This is the paper's `𝒱_d`. -/
def polynomials (V : Type) (d : ℕ) : Submodule ℝ (Perm V → ℝ) where
  carrier := {P | DegreeIn (fun π : Perm V => ⇑π) d P}
  zero_mem' := DegreeIn.const 0
  add_mem' := DegreeIn.add
  smul_mem' c _ h := DegreeIn.map h (c * ·) (mul_add c)

theorem const_mem_polynomials (c : ℝ) : (fun _ => c) ∈ polynomials V d := DegreeIn.const c

theorem polynomials_mono (h : d ≤ D) : polynomials V d ≤ polynomials V D := fun _ hP => DegreeIn.mono hP h

/-- The indicator that `d` plaintexts have given ciphertexts has degree `d`. -/
theorem indicator_mem_polynomials {ι : Type} (s : Finset ι) (hs : #s ≤ d) (x y : ι → V)
    [DecidablePred fun π : Perm V => ∀ i ∈ s, π (x i) = y i] :
    (fun π : Perm V => if ∀ i ∈ s, π (x i) = y i then 1 else 0) ∈ polynomials V d := by
  classical
  exact DegreeIn.reads (s.image x) (card_image_le.trans hs) fun π σ same =>
    if_congr (forall₂_congr fun i hi => by rw [show π (x i) = σ (x i) from same _ (mem_image_of_mem x hi)]) rfl rfl

theorem mul_right_mem_polynomials (hP : P ∈ polynomials V d) (τ : Perm V) : (fun π => P (π * τ)) ∈ polynomials V d :=
  (DegreeIn.comp (m := 1) (g := (· * τ)) hP fun x =>
    ⟨{τ x}, le_rfl, fun _ _ same => same (τ x) (mem_singleton_self _)⟩).mono (mul_one d).le

theorem mul_left_mem_polynomials (hP : P ∈ polynomials V d) (τ : Perm V) : (fun π => P (τ * π)) ∈ polynomials V d :=
  (DegreeIn.comp (m := 1) (g := (τ * ·)) hP fun x =>
    ⟨{x}, le_rfl, fun _ _ same => congrArg τ (same x (mem_singleton_self _))⟩).mono (mul_one d).le

variable [Fintype V] [DecidableEq V]

/-- Decryption has the same degree as encryption: guess the plaintexts, and check the guess by encrypting them. -/
theorem inv_mem_polynomials (hP : P ∈ polynomials V d) : (fun π => P π⁻¹) ∈ polynomials V d := by
  induction hP with
  | add _ _ h h' => exact add_mem h h'
  | @reads P S hS reads =>
    have guess (y : S → V) : DegreeIn (fun π : Perm V => ⇑π) d fun π => if (fun x : S => π⁻¹ x) = y then P π⁻¹ else 0 := by
      refine .reads (univ.image y) (card_image_le.trans (by simpa using hS)) fun π σ same => ?_
      have check : (fun x : S => π⁻¹ x) = y ↔ (fun x : S => σ⁻¹ x) = y := by
        simp only [funext_iff, Perm.inv_eq_iff_eq]
        exact forall_congr' fun x => by rw [show π (y x) = σ (y x) from same _ (mem_image_of_mem y (mem_univ x))]
      exact if_ctx_congr check (fun h => reads _ _ fun x hx => congrFun ((check.2 h).trans h.symm) ⟨x, hx⟩) fun _ => rfl
    exact (DegreeIn.sum (s := univ) fun y _ => guess y).congr fun π => by simp

/-- Every function has an orthogonal projection on the polynomials of degree `d`. -/
theorem exists_sub_mem_perp (f : Perm V → ℝ) (d : ℕ) : ∃ P ∈ polynomials V d, f - P ∈ (polynomials V d).perp := by
  generalize polynomials V d = W
  have compl : IsCompl W W.perp :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := dotProductBilin ℝ ℝ) fun P Q => (dotProduct_comm Q P).trans).2
      (Submodule.disjoint_def.2 fun P hP perp => dotProduct_self_eq_zero.1 (perp P hP))
  obtain ⟨P, Q, hP, hQ, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 compl.codisjoint f
  exact ⟨P, hP, by simpa using hQ⟩

/-- A cipher is `D`-wise independent exactly if no polynomial of degree `D` tells it from a random permutation. -/
theorem wiseIndependent_iff {ν : Law (Perm V)} :
    WiseIndependent D ν ↔ ∀ P ∈ polynomials V D, ν.ex P = (unif (Perm V)).ex P := by
  refine ⟨fun h P hP => DegreeIn.ex_eq hP fun S hS => Law.ext_pr fun y => ?_, fun h j hj x y hx hy => ?_⟩
  · by_cases hy : Injective y
    · have hx := Subtype.val_injective.comp S.equivFin.symm.injective
      have hy := hy.comp S.equivFin.symm.injective
      simp only [Law.pr_map, funext_iff, S.equivFin.symm.surjective.forall]
      exact (h _ hS _ _ hx hy).trans (by simpa using (pr_perm_forall_eq hx hy).symm)
    · have never (π : Perm V) : ¬(fun x : S => π x) = y := fun e => hy (e ▸ π.injective.comp Subtype.val_injective)
      exact (Law.pr_eq_zero ν never).trans (Law.pr_eq_zero _ never).symm
  · have := h _ (indicator_mem_polynomials univ (by simpa using hj) x y)
    rw [← Law.pr_eq, ← Law.pr_eq] at this
    simpa [pr_perm_forall_eq hx hy] using this

/-- No polynomial of degree `D` and mean square 1 tells `μ` from a random permutation with squared advantage above `S`.
In the paper's notation, `Λ_D(μ)² ≤ S`. -/
def Fools (μ : Law (Perm V)) (D : ℕ) (S : ℝ) : Prop :=
  ∀ P ∈ polynomials V D, (μ.ex P - (unif (Perm V)).ex P) ^ 2 ≤ S * (unif (Perm V)).ex fun π => P π ^ 2

theorem Fools.nonneg {μ : Law (Perm V)} {S : ℝ} (h : Fools μ D S) : 0 ≤ S := by simpa using h _ (const_mem_polynomials 1)

theorem Fools.mono {μ : Law (Perm V)} {S S' : ℝ} (h : Fools μ D S) (hS : S ≤ S') : Fools μ D S' := fun P hP =>
  (h P hP).trans (mul_le_mul_of_nonneg_right hS (Law.ex_nonneg _ _ fun _ => sq_nonneg _))

/-- Such a cipher cannot make any `D` ciphertexts far more likely than a random permutation does. -/
theorem Fools.pr_agree_sq_le {μ : Law (Perm V)} {S : ℝ} (h : Fools μ D S) (σ : Perm V) {T : Finset V} (hT : #T ≤ D) :
    (μ.pr fun π => ∀ x ∈ T, π x = σ x) ^ 2 ≤ 2 * (1 + S) * (unif (Perm V)).pr fun π => ∀ x ∈ T, π x = σ x := by
  have := h _ (indicator_mem_polynomials T hT (fun x => x) σ)
  simp only [ite_pow, one_pow, zero_pow two_ne_zero, ← Law.pr_eq] at this
  set real := μ.pr fun π => ∀ x ∈ T, π x = σ x
  set ideal := (unif (Perm V)).pr fun π => ∀ x ∈ T, π x = σ x
  have square : ideal ^ 2 ≤ ideal := pow_le_of_le_one (Law.pr_nonneg ..) (Law.pr_le_one ..) two_ne_zero
  linarith [sq_nonneg (real - 2 * ideal)]

/-- **The polynomial method** (Lemma 8.2). -/
theorem Fools.resists [AddCommGroup V] {μ : Law (Perm V)} {a : ℝ} (h : Fools μ D (a ^ 2)) (ha : 0 ≤ a) :
    Resists μ (D / 2) a := fun A hA => by
  have degree : (fun π => A.acceptance (standardOracle (bothWays π))) ∈ polynomials V D :=
    (A.degreeIn_prob (degreeIn_bothWays fun π => π) _).mono (by exact_mod_cast (by linarith : (2 * A.queries : ℝ) ≤ D))
  have bounded : ((unif (Perm V)).ex fun π => A.acceptance (standardOracle (bothWays π)) ^ 2) ≤ 1 :=
    Law.ex_le_const _ fun π => pow_le_one₀ (A.prob_nonneg _ _) (A.prob_le_one (isUnitary_standardOracle _) _)
  exact abs_le_of_sq_le_sq ((h _ degree).trans (mul_le_of_le_one_right (sq_nonneg a) bounded)) ha

end FeistelBeyondBirthday
