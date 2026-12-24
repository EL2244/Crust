import KRW.Inversion.Basic

/-! # One inversion solves a triangular system -/

noncomputable section

namespace KRW

open Complexity Matrix

variable {α N : Type} [Bits α] {l u : ℕ} {M : Measure}

theorem UT.inv_mulVec_eq (U : UT l) {w y : Fin l → F2} (h : U.1 *ᵥ w = y) : U.1⁻¹ *ᵥ y = w := by
  rw [← h, mulVec_mulVec, U.inv_mul, one_mulVec]

/-- Every entry of `U⁻¹ y` is one inversion. -/
theorem computes_inv_mulVec (M : Measure) (u : ℕ) : M.Computes (Δ M u) fun τ : Triple (2 ^ u) => τ.1.1⁻¹ *ᵥ τ.2.2 :=
  .pi (Δ_nonneg M u) fun i =>
    ((computes_invert M u).comp_proj (fun τ : Triple (2 ^ u) => (τ.1, Pi.single i 1, τ.2.2))
      (IsProj.id.fst.prodMk ((IsProj.const _).prodMk IsProj.id.snd.snd))).congr fun τ => by simp [invert]

/-- Every entry of `b U⁻¹` is one inversion. -/
theorem computes_vecMul_inv (M : Measure) (u : ℕ) : M.Computes (Δ M u) fun τ : Triple (2 ^ u) => τ.2.1 ᵥ* τ.1.1⁻¹ :=
  .pi (Δ_nonneg M u) fun i =>
    ((computes_invert M u).comp_proj (fun τ : Triple (2 ^ u) => (τ.1, τ.2.1, Pi.single i 1))
      (IsProj.id.fst.prodMk (IsProj.id.snd.fst.prodMk (.const _)))).congr fun τ => by
        rw [invert, dotProduct_mulVec, dotProduct_single, mul_one]

/-- A vector whose entries are moved to the places `pos`, with zeros in the other places. -/
private def pad (pos : N ↪ Fin l) (z : N → F2) : Fin l → F2 := Function.extend pos z fun _ => 0

private theorem pad_apply (pos : N ↪ Fin l) (z : N → F2) (v : N) : pad pos z (pos v) = z v := pos.injective.extend_apply ..

private theorem pad_cases (pos : N ↪ Fin l) (i : Fin l) : (∃ v, pos v = i) ∨ ∀ z, pad pos z i = 0 :=
  (em _).imp_right fun h _ => Function.extend_apply' _ _ _ h

variable [Fintype N]

private theorem pad_dotProduct_pad (pos : N ↪ Fin l) (z z' : N → F2) : pad pos z ⬝ᵥ pad pos z' = z ⬝ᵥ z' :=
  (Fintype.sum_of_injective pos pos.injective _ _ (fun i hi => by rw [(pad_cases pos i).resolve_left hi z, zero_mul])
    fun v => by rw [pad_apply, pad_apply]).symm

private theorem computes_pad (pos : N ↪ Fin l) {z : α → N → F2} (h : ∀ v, M.Computes 0 fun x => z x v) (i : Fin l) :
    M.Computes 0 fun x => pad pos (z x) i := by
  rcases pad_cases pos i with ⟨v, rfl⟩ | zero
  · simpa only [pad_apply] using h v
  · simpa only [zero] using Measure.Computes.const le_rfl (0 : F2)

/-- Let at most `2ᵘ` unknowns satisfy `w = y + A w`, where each depends only on later ones, and the coefficients are literals or
constants. Then every unknown costs at most `Δ(u)`. -/
theorem computes_of_triangular (pos : N ↪ Fin (2 ^ u)) {A : α → Matrix N N F2} {y w : α → N → F2} (hA : M.Computes 0 A)
    (hy : M.Computes 0 y) (later : ∀ x v v', pos v' ≤ pos v → A x v v' = 0) (system : ∀ x v, w x v = y x v + A x v ⬝ᵥ w x) :
    M.Computes (Δ M u) w := by
  let A' (x : α) : Matrix (Fin (2 ^ u)) (Fin (2 ^ u)) F2 := of fun i j => pad pos (fun v => pad pos (A x v) j) i
  have below (x : α) {i j : Fin (2 ^ u)} (h : j ≤ i) : A' x i j = 0 := by
    change pad pos (fun v => pad pos (A x v) j) i = 0
    rcases pad_cases pos i with ⟨v, rfl⟩ | zero
    · rw [pad_apply]
      rcases pad_cases pos j with ⟨v', rfl⟩ | zero
      · rw [pad_apply, later x v v' h]
      · exact zero _
    · exact zero _
  let U (x : α) : UT (2 ^ u) :=
    ⟨A' x + 1, fun i => by simp [below x le_rfl], fun i j (h : j < i) => by simp [below x h.le, h.ne']⟩
  have solves (x : α) : (U x).1 *ᵥ pad pos (w x) = pad pos (y x) := funext fun i => by
    change ((A' x + 1) *ᵥ _) i = _
    rw [add_mulVec, one_mulVec]
    change (fun j => pad pos (fun v => pad pos (A x v) j) i) ⬝ᵥ pad pos (w x) + pad pos (w x) i = _
    rcases pad_cases pos i with ⟨v, rfl⟩ | zero
    · simp only [pad_apply]
      rw [pad_dotProduct_pad, system x v, add_comm, Complexity.add_add_cancel_right]
    · simp [zero]
  have free : M.Computes 0 fun x => A' x + 1 :=
    (Measure.Computes.matrix (A := A') le_rfl fun i j =>
      computes_pad pos (fun v => computes_pad pos (hA.entry v) j) i).add_const 1
  have triple : M.Computes 0 fun x => ((U x, 0, pad pos (y x)) : Triple (2 ^ u)) :=
    .prod ⟨le_rfl, free.bit⟩ (.prod (.const le_rfl _) (.pi le_rfl (computes_pad pos hy.apply)))
  refine .pi (Δ_nonneg M u) fun v =>
    ((((computes_inv_mulVec M u).comp triple).apply (pos v)).mono (add_zero _).le).congr fun x => ?_
  exact (congrFun ((U x).inv_mulVec_eq (solves x)) (pos v)).trans (pad_apply ..)

end KRW
