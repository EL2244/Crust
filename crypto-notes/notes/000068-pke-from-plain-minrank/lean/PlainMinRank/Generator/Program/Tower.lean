import PlainMinRank.Rules.FirstPart

/-!
# The matrices that act on the first few index bits (Section 23.1)

The operators of each order have their matrices in one algebra, that of the matrices `G ⊗ 1`. Each order adds a few bits to the
index of `G`, so these algebras form a tower.
-/

noncomputable section
namespace PlainMinRank.Program
open Complexity Matrix
open scoped Kronecker

variable {P : Type} [Fintype P] [DecidableEq P] {n₁ n₂ n₁' n₂' : ℕ}

theorem finrank_range_onFirstPart (e : P ≃ Fin n₁ × Fin n₂) : Module.finrank F2 (onFirstPart e).range ≤ n₁ * n₁ :=
  (onFirstPart e).toLinearMap.finrank_range_le.trans (by simp [Module.finrank_matrix])

/-- A factor `h` moves from the second part of the index to the first. -/
theorem exists_refinement (e : P ≃ Fin n₁ × Fin n₂) {h n₃ n₄ : ℕ} (split : n₂ = h * n₃ * n₄) (first : h * n₁ = n₁')
    (second : n₃ * n₄ = n₂') : ∃ (e' : P ≃ Fin n₁' × Fin n₂') (w : P ≃ ((Fin h × Fin n₃) × Fin n₁) × Fin n₄),
      (onFirstPart e).range ≤ (onFirstPart e').range ∧
      (∀ A ∈ (onFirstPart e).range, ∃ G : Mat n₁ n₁, A = ((1 ⊗ₖ G) ⊗ₖ 1).submatrix w w) ∧
      ∀ (a : Mat h h) (G : Mat n₁ n₁), (((a ⊗ₖ 1) ⊗ₖ G) ⊗ₖ 1).submatrix w w ∈ (onFirstPart e').range := by
  obtain ⟨w, old⟩ : ∃ w : P ≃ ((Fin h × Fin n₃) × Fin n₁) × Fin n₄, ∀ G, onFirstPart e G = ((1 ⊗ₖ G) ⊗ₖ 1).submatrix w w := by
    have f : Fin n₂ ≃ (Fin h × Fin n₃) × Fin n₄ := Fintype.equivOfCardEq (by simpa using split)
    refine ⟨e.trans ⟨fun x => (((f x.2).1, x.1), (f x.2).2), fun x => (x.1.2, f.symm (x.1.1, x.2)), fun _ => by simp,
      fun _ => by simp⟩, fun G => Matrix.ext fun x y => ?_⟩
    change _ = (if (f (e x).2).1 = (f (e y).2).1 then 1 else 0) * G (e x).1 (e y).1 *
      if (f (e x).2).2 = (f (e y).2).2 then 1 else 0
    have : (e x).2 = (e y).2 ↔ _ := f.injective.eq_iff.symm.trans Prod.ext_iff
    rw [onFirstPart_apply]
    split_ifs <;> first | (simp only [mul_one, one_mul, mul_zero, zero_mul]; done) | tauto
  have g₁ : Fin h × Fin n₁ ≃ Fin n₁' := Fintype.equivOfCardEq (by simpa using first)
  have g₂ : Fin n₃ × Fin n₄ ≃ Fin n₂' := Fintype.equivOfCardEq (by simpa using second)
  let e' := w.trans <| Equiv.trans ⟨fun x => ((x.1.1.1, x.1.2), x.1.1.2, x.2), fun x => (((x.1.1, x.2.1), x.1.2), x.2.2),
    fun _ => rfl, fun _ => rfl⟩ (g₁.prodCongr g₂)
  have new (a : Mat h h) (G : Mat n₁ n₁) : (((a ⊗ₖ 1) ⊗ₖ G) ⊗ₖ 1).submatrix w w ∈ (onFirstPart e').range := by
    refine (AlgHom.mem_range _).2 ⟨(a ⊗ₖ G).submatrix g₁.symm g₁.symm, Matrix.ext fun x y => ?_⟩
    by_cases h₃ : (w x).1.1.2 = (w y).1.1.2 <;> by_cases h₄ : (w x).2 = (w y).2 <;>
      simp [onFirstPart_apply, e', Matrix.one_apply, h₃, h₄]
  refine ⟨e', w, fun A hA => ?_, fun A hA => ?_, new⟩ <;> obtain ⟨G, rfl⟩ := (AlgHom.mem_range _).1 hA
  · simpa only [old, one_kronecker_one] using new 1 G
  · exact ⟨G, old G⟩

/-- A chain of such algebras, with any property of consecutive ones. -/
theorem exists_tower (link : Subalgebra F2 (Matrix P P F2) → Subalgebra F2 (Matrix P P F2) → Prop) (a b : ℕ → ℕ)
    (card : Fintype.card P = a 0 * b 0) (k : ℕ) (step : ∀ i < k, ∀ e : P ≃ Fin (a i) × Fin (b i),
      ∃ e' : P ≃ Fin (a (i + 1)) × Fin (b (i + 1)),
        (onFirstPart e).range ≤ (onFirstPart e').range ∧ link (onFirstPart e).range (onFirstPart e').range) :
    ∃ (e : P ≃ Fin (a k) × Fin (b k)) (tower : ℕ → Subalgebra F2 (Matrix P P F2)), Monotone tower ∧
      tower k = (onFirstPart e).range ∧ (∀ i, tower i ≤ (onFirstPart e).range) ∧ ∀ i < k, link (tower i) (tower (i + 1)) := by
  induction k with
  | zero => exact ⟨Fintype.equivOfCardEq (by simpa using card), fun _ => _, fun _ _ _ => le_rfl, rfl, fun _ => le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨e, tower, mono, top, below, links⟩ := ih fun i hi => step i (by omega)
    obtain ⟨e', le, last⟩ := step k (by omega) e
    refine ⟨e', fun i => if i ≤ k then tower i else (onFirstPart e').range, fun i j hij => ?_, by simp, fun i => ?_,
      fun i hi => ?_⟩
    all_goals dsimp only
    · split_ifs
      exacts [mono hij, (below i).trans le, by omega, le_rfl]
    · split_ifs
      exacts [(below i).trans le, le_rfl]
    · rw [ite_eq_left (by omega)]
      split_ifs with h
      exacts [links i h, (show k = i by omega) ▸ top ▸ last]

end PlainMinRank.Program
