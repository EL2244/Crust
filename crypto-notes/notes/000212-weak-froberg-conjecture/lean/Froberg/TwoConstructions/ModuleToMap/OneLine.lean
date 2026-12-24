import Froberg.TwoConstructions.ModuleToMap.MatricesOnLine
import Froberg.TwoConstructions.ModuleToMap.Block
import Froberg.GrowthOfQuotients.AdmissibleModules
import Froberg.GrowthOfQuotients.Powers
/-!
# One line of the chain

Step 4 of Proposition 9.2. Only Yᵢ depends on t. We take the other matrices from an admissible module Z, so that
dividing by their powers leaves a block of copies of Z^(i). The marriage theorem for this block supplies Yᵢ(t).
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {n : ℕ} {Λ : Type} [DecidableEq Λ]

section
variable {σ : Type} [Fintype σ]

/-- The powers of a matrix that has only one coefficient. -/
theorem shift_pow_apply {f : End F (ℕ → M)} {Z : End F M} {b : ℕ} (h : ∀ φ a, f φ a = Z (φ (a + b)))
    (j : ℕ) (φ : ℕ → M) (a : ℕ) : (f ^ j) φ a = (Z ^ j) (φ (a + b * j)) := by
  induction j generalizing φ with
  | zero => simp
  | succ j ih => rw [pow_succ, End.mul_apply, pow_succ, End.mul_apply, ih, h, Nat.mul_succ, Nat.add_assoc]

theorem onlyVaries_of_ne (g : ℕ) {i l : Λ} (h : l ≠ i) (π : Λ → Bool) :
    ∃ b₀ : Fin (g + 1), ∀ b, onlyVaries F g i π l b = if b = b₀ then 1 else 0 := by
  by_cases hπ : π l = true
  · exact ⟨Fin.last g, fun b => (ite_eq_right h).trans (ite_eq_left hπ)⟩
  · exact ⟨0, fun b => (ite_eq_right h).trans (ite_eq_right hπ)⟩

/-- A sequence of vectors is a vector of sequences. -/
def swapIndices (F : Type u) [Field F] (M : Type u) [AddCommGroup M] [Module F M] (W : Type) :
    (ℕ → W → M) →ₗ[F] (W → ℕ → M) := .pi fun w => diag ℕ (.proj w)

theorem swapIndices_apply {W : Type} (φ : ℕ → W → M) (w : W) (a : ℕ) : swapIndices F M W φ w a = φ a w := rfl

/-- The solutions on this line lie in the cokernel of the power of Yᵢ(t) on a block of copies of Z^(i). -/
theorem solutionDim_onlyVaries_le (T : Submodule F M) [FiniteDimensional F T] (v : σ → End F M) (y : Λ → End F M)
    {ρ g : ℕ} (e : Fin (g + 1) × σ → Matrix (Fin ρ) (Fin ρ) F) (Y : Λ → Fin (g + 1) → End F (Fin ρ → M))
    {S : Finset Λ} {i : Λ} (hi : i ∈ S) (hYi : ∀ b, Y i b = matrixOf (fun q => e (b, q)) v)
    (hY : ∀ l, l ≠ i → ∀ b, Y l b = diag (Fin ρ) (y l)) {d : Λ → ℕ} {o : ℕ} (c : ℕ) (ho : ∀ l ∈ S, g * d l ≤ o)
    (π : Λ → Bool) :
    solutionDim (vectors (Fin ρ) T) Y o c S d (onlyVaries F g i π) ≤
      dim (vectors (Fin ρ) (supportedOn (Finset.Ico o (o + c)) (moduloPowers T (S.erase i) y d)) ⊓
        LinearMap.ker ((matrixOf e (withPowers g v) : End F (Fin ρ → ℕ → M)) ^ d i)) := by
  unfold solutionDim
  refine dim_le_of_injective (swapIndices F M (Fin ρ)) (fun φ hφ => ?_)
    fun φ _ h0 => funext fun a => funext fun w => congrFun (congrFun h0 w) a
  obtain ⟨supported, solves⟩ := mem_moduloPowers.1 hφ
  refine ⟨fun w hw => ⟨fun a => mem_moduloPowers.2 ⟨supported.1 a w hw, fun l hl => ?_⟩,
    fun a ha => congrFun (supported.2 a ha) w⟩, ?_⟩
  -- Each of the other powers annihilates every coefficient of a solution.
  · rw [swapIndices_apply]
    by_cases ha : a ∈ Finset.Ico o (o + c)
    · have hne := Finset.ne_of_mem_erase hl
      have hlS := Finset.mem_of_mem_erase hl
      obtain ⟨b₀, hb⟩ := onlyVaries_of_ne (F := F) g hne π
      have room : b₀.1 * d l ≤ a := ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ b₀.2)).trans
        (ho l hlS)).trans (Finset.mem_Ico.1 ha).1
      have power := shift_pow_apply (f := polyMap fun b => onlyVaries F g i π l b • Y l b)
        (Z := diag (Fin ρ) (y l)) (b := b₀.1) (fun ψ a => by
          simp only [shiftSum_apply, LinearMap.smul_apply]
          simp [hb, hY l hne]) (d l) φ (a - b₀.1 * d l)
      rw [Nat.sub_add_cancel room, solves l hlS] at power
      rw [← diag_pow_apply, ← power]
      rfl
    · rw [supported.2 a ha]
      exact map_zero _
  · have hp : ∀ b, onlyVaries F g i π i b = 1 := fun b => ite_eq_left rfl
    have power := LinearMap.congr_fun (End.commute_pow_left_of_commute (f := swapIndices F M (Fin ρ))
      (g := polyMap fun b => onlyVaries F g i π i b • Y i b) (g₂ := matrixOf e (withPowers g v)) (by
        ext ψ w a
        simp [swapIndices_apply, shiftSum_apply, hp, hYi, matrixOf_apply, withPowers_apply, Fintype.sum_prod_type])
      (d i)) φ
    simpa [solves i hi] using power

end

/-- **Step 4.** If Z^(i) has the normalized defect `b` at the growth factor 1 + g dᵢ / c, then some tuple leaves at
most c b + ε on a block of length `c`. -/
theorem one_line [Infinite F] (Z : Admissible F n Λ) {σ : Type} [Fintype σ] (S : Finset Λ) (d : Λ → ℕ)
    (D g c o : ℕ) {i : Λ} (hi : i ∈ S) (hc : 1 ≤ c) (hd : ∀ l ∈ S, d l ≤ D) (ho : g * D ≤ o)
    {b ε : ℝ} (h : Z.DefectLE σ (S.erase i) d D (d i) (1 + g * d i / c) b) (hε : 0 < ε) :
    ∃ L : MatricesOnLine F n Λ g, ∀ π : Λ → Bool,
      solutionDim (L.G D) L.Y o c S d (onlyVaries F g i π) ≤ (c * b + ε) * dim (L.G 0) := by
  obtain ⟨v, hv, defect⟩ := h
  have ho' : ∀ l ∈ S, g * d l ≤ o := fun l hl => (Nat.mul_le_mul_left g (hd l hl)).trans ho
  obtain ⟨ρ, e, hρ, he⟩ := power_of_matrix (commute_withPowers g fun p q => Z.commuting.commute _ (hv p) _ (hv q))
    (defectLE_block hc (ho' i hi) defect) (mul_pos hε Z.pos)
  obtain ⟨Y, hYi, hY⟩ : ∃ Y : Λ → Fin (g + 1) → End F (Fin ρ → Z.M),
      (∀ b, Y i b = matrixOf (fun q => e (b, q)) v) ∧ ∀ l, l ≠ i → ∀ b, Y l b = diag (Fin ρ) (Z.y l) :=
    ⟨fun l b => if l = i then matrixOf (fun q => e (b, q)) v else diag (Fin ρ) (Z.y l),
      fun _ => ite_eq_left rfl, fun _ h _ => ite_eq_right h⟩
  have central : ∀ f ∈ Z.maps, ∀ l b, Commute (diag (Fin ρ) f) (Y l b) := by
    intro f hf l b
    by_cases hl : l = i
    · rw [hl, hYi]
      exact commute_diag_matrixOf _ fun q => Z.commuting.commute _ hf _ (hv q)
    · rw [hY l hl]
      exact commute_diag _ (Z.commuting.commute _ hf _ (Z.y_mem l))
  have lowers : ∀ l b, LowersDegree (fun s => vectors (Fin ρ) (Z.G s)) (Y l b) := by
    intro l b
    by_cases hl : l = i
    · rw [hl, hYi]
      exact lowersDegree_matrixOf _ fun q => Z.commuting.lowers _ (hv q)
    · rw [hY l hl]
      exact lowersDegree_diag _ (Z.commuting.lowers _ (Z.y_mem l))
  have commute : ∀ l l', l ≠ l' → ∀ b b', Commute (Y l b) (Y l' b') := by
    intro l l' hne b b'
    by_cases hl : l = i
    · rw [hY l' fun h => hne (hl.trans h.symm)]
      exact (central _ (Z.y_mem l') l b).symm
    · rw [hY l hl]
      exact central _ (Z.y_mem l) l' b'
  have pos : 0 < dim (vectors (Fin ρ) (Z.G 0)) := by
    rw [dim_vectors_fin]
    exact mul_pos (Nat.cast_pos.2 hρ) Z.pos
  have bound : ∀ π : Λ → Bool, solutionDim (vectors (Fin ρ) (Z.G D)) Y o c S d (onlyVaries F g i π) ≤
      (c * b + ε) * dim (vectors (Fin ρ) (Z.G 0)) := by
    intro π
    refine ((solutionDim_onlyVaries_le (Z.G D) v Z.y e Y hi hYi hY c ho' π).trans he).trans (le_of_eq ?_)
    rw [dim_vectors_fin, Admissible.rank]
    ring
  exact ⟨⟨Fin ρ → Z.M, fun s => vectors (Fin ρ) (Z.G s), fun j => diag (Fin ρ) (Z.x j), Y, Z.free.copies _,
    fun l b => ⟨lowers l b, fun j => central _ (Z.x_mem j) l b⟩, commute, pos⟩, bound⟩

end Froberg.Dual
