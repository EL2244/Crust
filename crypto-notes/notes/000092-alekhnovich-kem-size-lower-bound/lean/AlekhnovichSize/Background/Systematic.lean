import AlekhnovichSize.Background.Circuits
import Shared.Cryptography.Indist
import Shared.Cryptography.Noise.UniformMatrices
import Shared.Algebra.Counting.RandomMatrix

/-!
# Passing to a uniform matrix

The parties compute syndromes with a matrix `(M | I)`, and the decoding problem has a uniform matrix `H = (H₁ | H₂)`. With
probability at least `1/4` the square block `H₂` is invertible, and multiplying by its inverse turns the second kind of
instance into the first. So a distinguisher for `(M | I)` gives one for `H`, with a quarter of the advantage.
-/

noncomputable section
namespace AlekhnovichSize
open Complexity Cryptography Cryptography.Noise Matrix
open Fintype (card)

variable {Ω X Z J : Type} [Bits X] [Bits Z] [Fintype J] {m n r S : ℕ} {ε : ℝ}

/-- One matrix applied to each vector of a list. -/
theorem Steps.mulVecEach {ι κ : Type} [Fintype ι] [Fintype κ] {k l : ℕ} {f : X → Matrix ι κ F2} {g : X → J → κ → F2}
    (hf : Steps n S k f) (hg : Steps n S l g) (hι : card ι ≤ n) (hκ : card κ ≤ n) (hJ : card J ≤ n) :
    Steps n S (l + k + 2) fun x j => f x *ᵥ g x j := by
  simp only [← vecMul_transpose]
  exact hg.of.mul hf.transpose hJ hκ hι

/-- The two blocks of a uniform matrix are independent and uniform. -/
private theorem ex_blocks (σ : Fin m ⊕ Fin r ≃ Fin n) (φ : Matrix (Fin r) (Fin r) F2 → Matrix (Fin r) (Fin m) F2 → ℝ) :
    ((unif (Matrix (Fin r) (Fin n) F2)).ex fun H => φ (H.submatrix id (σ ∘ .inr)) (H.submatrix id (σ ∘ .inl))) =
      (unif _).ex fun H₂ => (unif _).ex (φ H₂) := by
  refine (ex_unif_comp (e := fun H : Matrix (Fin r) (Fin n) F2 => (H.submatrix id (σ ∘ .inr), H.submatrix id (σ ∘ .inl)))
    (law_additive (fun _ _ => rfl) fun B => ⟨of fun i => Sum.elim (B.2 i) (B.1 i) ∘ σ.symm, ?_⟩) fun B => φ B.1 B.2).trans
    (ex_unif_pair _)
  ext <;> simp

/-- **Passing to a uniform matrix.** Let `σ` split each error vector `fⱼ` into `(wⱼ, xⱼ)`. If the syndromes `H fⱼ` look
uniform, then so do the syndromes `xⱼ + M wⱼ`. In both cases the distinguisher also gets `z`, which is replaced by a sample
from `ζ`. -/
theorem indist_systematic (σ : Fin m ⊕ Fin r ≃ Fin n) {ρ : Law Ω} {z : Ω → Z} {f : Ω → J → Str n} {ζ : Law Z}
    (h : (ρ.bind fun ω => law fun H : Matrix (Fin r) (Fin n) F2 => (z ω, H, fun j => H *ᵥ f ω j))
      ≈[100 * (n ^ 5 + S), ε] ζ.prod (unif _)) (pos : 0 < n) (few : card J ≤ n) :
    (ρ.bind fun ω => law fun M : Matrix (Fin r) (Fin m) F2 =>
      (z ω, M, fun j => f ω j ∘ σ ∘ .inr + M *ᵥ (f ω j ∘ σ ∘ .inl))) ≈[S, 4 * ε] ζ.prod (unif _) := by
  intro D hD
  have size : m + r = n := by simpa using Fintype.card_congr σ
  let Input := Z × Matrix (Fin r) (Fin n) F2 × (J → Str r)
  let reduce (p : Input) (j : J) := generalizedInverse (p.2.1.submatrix id (σ ∘ .inr)) *ᵥ p.2.2 j
  let test (p : Input) : F2 :=
    if generalizedInverse (p.2.1.submatrix id (σ ∘ .inr)) * p.2.1.submatrix id (σ ∘ .inr) = 1 then
      D (p.1, generalizedInverse (p.2.1.submatrix id (σ ∘ .inr)) * p.2.1.submatrix id (σ ∘ .inl), reduce p) else 0
  have small : HasCirc test (100 * (n ^ 5 + S)) := by
    have hr : card (Fin r) ≤ n := by simp; omega
    have hm : card (Fin m) ≤ n := by simp; omega
    have p : Steps n S 0 fun p : Input => p := .wiring .id
    have H₂ := p.snd.fst.submatrix (r := id) (c := σ ∘ .inr)
    have G := H₂.inverse hr hr
    exact ((G.mul H₂ hr hr hr).ite (.wiring (.const 1)) (.call hD le_rfl (p.fst.pair
      ((G.mul p.snd.fst.submatrix hr hr hm).pair (G.mulVecEach p.snd.snd hr hr few)))) (.wiring (.const 0))
      (Steps.len_matrix hr hr) (Steps.len_bit pos)).le (by decide)
  let q := (unif (Matrix (Fin r) (Fin r) F2)).pr fun B => generalizedInverse B * B = 1
  have likely : 1 / 4 < q := quarter_lt_pr_isUnit.trans_le <| Law.pr_mono _ fun B unit =>
    unit.mul_left_cancel (by rw [← Matrix.mul_assoc, mul_generalizedInverse_mul, Matrix.mul_one])
  let φ (p : Z × Matrix (Fin r) (Fin m) F2 × (J → Str r)) : ℝ := if D p = 1 then 1 else 0
  let ψ (x : Z) (B : Matrix (Fin r) (Fin r) F2) (C : Matrix (Fin r) (Fin m) F2) (s : J → Str r) : ℝ :=
    if generalizedInverse B * B = 1 then φ (x, generalizedInverse B * C, fun j => generalizedInverse B *ᵥ s j) else 0
  have accept (p : Input) : (if test p = 1 then 1 else 0) =
      ψ p.1 (p.2.1.submatrix id (σ ∘ .inr)) (p.2.1.submatrix id (σ ∘ .inl)) p.2.2 := by
    simp only [test, ψ]
    by_cases unit : generalizedInverse (p.2.1.submatrix id (σ ∘ .inr)) * p.2.1.submatrix id (σ ∘ .inr) = 1
    · simp only [ite_eq_left unit, φ, reduce]
    · simp only [ite_eq_right unit, zero_ne_one, ite_false]
  have scale {g : Matrix (Fin r) (Fin r) F2 → ℝ} {x : ℝ} (hg : ∀ B, g B = if generalizedInverse B * B = 1 then x else 0) :
      (unif _).ex g = q * x := by rw [Law.ex_congr _ hg, Law.ex_ite, mul_zero, add_zero]
  have uniform {G B : Matrix (Fin r) (Fin r) F2} (unit : G * B = 1) :
      (law fun C : Matrix (Fin r) (Fin m) F2 => G * C) = unif _ ∧ (law fun (s : J → Str r) j => G *ᵥ s j) = unif _ :=
    ⟨law_additive (Matrix.mul_add G) fun C => ⟨B * C, by simp [← Matrix.mul_assoc, unit]⟩,
      law_additive (fun _ _ => funext fun _ => mulVec_add ..) fun s => ⟨fun j => B *ᵥ s j, by simp [unit]⟩⟩
  -- On real and on uniform syndromes alike, the test accepts `q` times as often as `D` does.
  have real (x : Z) (f : J → Str n) : ((unif _).ex fun H => if test (x, H, fun j => H *ᵥ f j) = 1 then 1 else 0) =
      q * (unif _).ex fun M => φ (x, M, fun j => f j ∘ σ ∘ .inr + M *ᵥ (f j ∘ σ ∘ .inl)) := by
    have split (H : Matrix (Fin r) (Fin n) F2) (j) : H *ᵥ f j =
        H.submatrix id (σ ∘ .inr) *ᵥ (f j ∘ σ ∘ .inr) + H.submatrix id (σ ∘ .inl) *ᵥ (f j ∘ σ ∘ .inl) :=
      funext fun i => ((σ.sum_comp fun ν => H i ν * f j ν).symm.trans (Fintype.sum_sum_type _)).trans (add_comm ..)
    simp only [accept, split]
    refine (ex_blocks σ fun B C => ψ x B C fun j => B *ᵥ (f j ∘ σ ∘ .inr) + C *ᵥ (f j ∘ σ ∘ .inl)).trans (scale fun B => ?_)
    split_ifs with unit
    · refine Eq.trans ?_ (ex_unif_comp (uniform unit).1 _)
      simp only [ψ, unit, ite_true, mulVec_add, mulVec_mulVec, one_mulVec]
    · simp only [ψ, ite_eq_right unit, Law.ex_const]
  have ideal (x : Z) : ((unif _).ex fun p => if test (x, p) = 1 then 1 else 0) = q * (unif _).ex fun p => φ (x, p) := by
    simp only [accept, ex_unif_pair]
    refine (ex_blocks σ fun B C => (unif _).ex (ψ x B C)).trans (scale fun B => ?_)
    split_ifs with unit
    · refine Eq.trans ?_ (ex_unif_comp (uniform unit).1 _)
      refine Law.ex_congr _ fun C => Eq.trans ?_ (ex_unif_comp (uniform unit).2 _)
      simp only [ψ, unit, ite_true]
    · simp only [ψ, ite_eq_right unit, Law.ex_const]
  have key := h test small
  simp only [Law.pr_eq, Law.ex_bind, ex_law, Law.ex_prod] at key ⊢
  simp only [real, ideal, Law.ex_const_mul, ← mul_sub, abs_mul] at key
  linarith [mul_le_mul_of_nonneg_right (likely.le.trans (le_abs_self q)) (abs_nonneg _) |>.trans key]

end AlekhnovichSize
