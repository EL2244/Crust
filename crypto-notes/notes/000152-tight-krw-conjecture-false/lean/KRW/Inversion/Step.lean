import KRW.Inversion.Systems

/-! # The cost of inversion grows in small steps (Lemma 8.3(a)) -/

noncomputable section

namespace KRW

open Complexity Matrix

variable {l n : ℕ}

/-- A diagonal block of an instance of inversion. -/
def diagonalBlock (e : Fin l → Fin n) (he : StrictMono e) (τ : Triple n) : Triple l :=
  (⟨τ.1.1.submatrix e e, fun _ => τ.1.2.1 _, fun _ _ h => τ.1.2.2 (he h)⟩, fun i => τ.2.1 (e i), fun i => τ.2.2 (e i))

theorem isProj_diagonalBlock (e : Fin l → Fin n) (he : StrictMono e) : IsProj (diagonalBlock e he) :=
  (isProj_subtypeMk ((isProj_val IsProj.id.fst).submatrix e e) _).prodMk
    ((IsProj.pi fun i => (IsProj.apply (e i)).comp IsProj.id.snd.fst).prodMk
      (.pi fun i => (IsProj.apply (e i)).comp IsProj.id.snd.snd))

/-- `(U₁, b₁, y₁)`. -/
def firstHalf : Triple (l + l) → Triple l := diagonalBlock (Fin.castAdd l) (Fin.strictMono_castAdd l)

/-- `(U₂, b₂, y₂)`. -/
def secondHalf : Triple (l + l) → Triple l := diagonalBlock (Fin.natAdd l) (Fin.strictMono_natAdd l)

/-- `U₁₂`. -/
def upperRight (τ : Triple (l + l)) : Matrix (Fin l) (Fin l) F2 := τ.1.1.submatrix (Fin.castAdd l) (Fin.natAdd l)

/-- `b U⁻¹ y = b₁ U₁⁻¹ y₁ + b₂ U₂⁻¹ y₂ + (b₁ U₁⁻¹) U₁₂ (U₂⁻¹ y₂)`. -/
theorem invert_eq_halves (τ : Triple (l + l)) : invert τ = invert (firstHalf τ) + invert (secondHalf τ) +
    ((firstHalf τ).2.1 ᵥ* (firstHalf τ).1.1⁻¹) ⬝ᵥ (upperRight τ *ᵥ ((secondHalf τ).1.1⁻¹ *ᵥ (secondHalf τ).2.2)) := by
  obtain ⟨w, hw⟩ : ∃ w, τ.1.1 *ᵥ w = τ.2.2 := ⟨τ.1.1⁻¹ *ᵥ τ.2.2, by rw [mulVec_mulVec, τ.1.mul_inv, one_mulVec]⟩
  let w₁ (i : Fin l) := w (Fin.castAdd l i)
  let w₂ (i : Fin l) := w (Fin.natAdd l i)
  have row (i : Fin (l + l)) :
      τ.2.2 i = (fun j => τ.1.1 i (Fin.castAdd l j)) ⬝ᵥ w₁ + (fun j => τ.1.1 i (Fin.natAdd l j)) ⬝ᵥ w₂ :=
    (congrFun hw i).symm.trans (Fin.sum_univ_add _)
  have second : (secondHalf τ).1.1⁻¹ *ᵥ (secondHalf τ).2.2 = w₂ := UT.inv_mulVec_eq _ <| funext fun i => by
    have zero : (fun j => τ.1.1 (Fin.natAdd l i) (Fin.castAdd l j)) = 0 :=
      funext fun j => τ.1.2.2 (Nat.lt_add_right i j.2)
    have := row (Fin.natAdd l i)
    rw [zero, zero_dotProduct, zero_add] at this
    exact this.symm
  have first : (firstHalf τ).1.1⁻¹ *ᵥ ((firstHalf τ).2.2 + upperRight τ *ᵥ w₂) = w₁ := UT.inv_mulVec_eq _ <| by
    rw [show (firstHalf τ).2.2 = (firstHalf τ).1.1 *ᵥ w₁ + upperRight τ *ᵥ w₂ from funext fun i => row (Fin.castAdd l i),
      Complexity.add_add_cancel_right]
  have split : invert τ = (firstHalf τ).2.1 ⬝ᵥ w₁ + (secondHalf τ).2.1 ⬝ᵥ w₂ := by
    rw [invert, τ.1.inv_mulVec_eq hw]
    exact Fin.sum_univ_add _
  rw [split, invert, invert, second, ← first, mulVec_add, dotProduct_add, ← dotProduct_mulVec, add_right_comm]

theorem Δ_zero_le (M : Measure) : Δ M 0 ≤ 1 := by
  have one (U : UT 1) : U.1 = 1 := by
    ext i j
    rw [Subsingleton.elim j i, U.2.1, one_apply_eq]
  have and : M.Computes (0 + 1) fun τ : Triple 1 => τ.2.1 0 * τ.2.2 0 :=
    .mul (.proj ((IsProj.apply 0).comp IsProj.id.snd.fst)) (.proj ((IsProj.apply 0).comp IsProj.id.snd.snd))
  have : M.Computes 1 (invert (l := 1)) := (and.mono (zero_add _).le).congr fun τ => by
    rw [invert, one τ.1, inv_one, one_mulVec, dotProduct, Fin.sum_univ_one]
  exact Δ_le_iff.2 this.eq_one

/-- Both halves are inverted side by side, and a sum of `λ² + 2` terms remains. -/
theorem Δ_succ_le (M : Measure) (u : ℕ) : Δ M (u + 1) ≤ Δ M u + 4 * u + 6 := by
  have hΔ := Δ_nonneg M u
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have dot {d : ℝ} {v w : Triple (2 ^ u + 2 ^ u) → Fin (2 ^ u) → F2} (hv : M.Computes d v) (hw : M.Computes d w) :
      M.Computes (d + 1 + 2 * u) fun τ => v τ ⬝ᵥ w τ :=
    .sum_of_card_le (s := .univ) (by linarith [hv.nonneg]) (by simp) fun i _ => (hv.apply i).mul (hw.apply i)
  have first : IsProj (firstHalf (l := 2 ^ u)) := isProj_diagonalBlock _ _
  have second : IsProj (secondHalf (l := 2 ^ u)) := isProj_diagonalBlock _ _
  have corner : M.Computes (Δ M u) (upperRight (l := 2 ^ u)) :=
    .mono (.proj ((isProj_val IsProj.id.fst).submatrix _ _)) hΔ
  have diagonal := ((computes_invert M u).comp_proj _ first).add ((computes_invert M u).comp_proj _ second)
  have right : M.Computes (Δ M u + 1 + 2 * u) fun τ : Triple (2 ^ u + 2 ^ u) =>
      upperRight τ *ᵥ ((secondHalf τ).1.1⁻¹ *ᵥ (secondHalf τ).2.2) :=
    .pi (by linarith) fun i => dot (.pi hΔ (corner.entry i)) ((computes_inv_mulVec M u).comp_proj _ second)
  have cross := dot (((computes_vecMul_inv M u).comp_proj _ first).mono (by linarith)) right
  rw [Δ_le_iff, show 2 ^ (u + 1) = 2 ^ u + 2 ^ u by omega]
  exact (((Measure.Computes.add (diagonal.mono (by linarith)) cross).mono (by linarith)).congr
    fun τ => (invert_eq_halves τ).symm).eq_one

/-- The best known formulas for inversion. -/
theorem inversion_is_at_most_quadratic : InversionIsAtMostQuadratic := by
  intro M u
  induction u with
  | zero => simpa using Δ_zero_le M
  | succ u ih => push_cast; linarith [Δ_succ_le M u]

/-- Because its steps are small, `Δ` comes close to any target that it passes. -/
theorem exists_Δ_near : ∃ C : ℕ, ∀ (M : Measure) (u₀ : ℕ) (d : ℝ), 1 ≤ u₀ → 0 ≤ d → d ≤ Δ M u₀ →
    ∃ u ≤ u₀, d ≤ Δ M u ∧ Δ M u ≤ d + C * u₀ := by
  classical
  refine ⟨10, fun M u₀ d pos hd passes => ?_⟩
  have some : ∃ u, d ≤ Δ M u := ⟨u₀, passes⟩
  have le : Nat.find some ≤ u₀ := Nat.find_min' some passes
  have pos : (1 : ℝ) ≤ u₀ := by exact_mod_cast pos
  refine ⟨Nat.find some, le, Nat.find_spec some, ?_⟩
  push_cast
  rcases e : Nat.find some with _ | u
  · linarith [Δ_zero_le M]
  · have before : Δ M u < d := not_le.1 (Nat.find_min some (by omega))
    have : (u : ℝ) ≤ u₀ := Nat.cast_le.2 (by omega)
    linarith [Δ_succ_le M u]

end KRW
