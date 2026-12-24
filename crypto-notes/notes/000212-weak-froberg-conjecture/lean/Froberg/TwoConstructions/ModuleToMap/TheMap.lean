import Froberg.TwoConstructions.AdmissibleMaps
import Froberg.TwoConstructions.ModuleToMap.Freeness
/-!
# The map, and the linear system for its defect

Step 2 of Proposition 9.2. In degree D, the image of the source fills the first gD powers of t. What is left of the
other c powers is the space Φ_c.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]
variable {n g : ℕ} {Λ : Type} {G : ℕ → Submodule F M}
open Segre

/-- **Equation (10.2)**, as an inequality. -/
theorem cokerDim_le_solutionDim (Y : Λ → Fin (g + 1) → End F M) (hY : ∀ l b, LowersDegree G (Y l b)) (D c : ℕ)
    [FiniteDimensional F (G D)] (hD : 1 ≤ D) (S : Finset Λ) (d : Λ → ℕ) :
    dim (moduloPowers (target g (c + g * D) G D) S (fun l => shiftSum up (Y l)) d ⊓
      LinearMap.ker (reduction (F := F) (M := M) g)) ≤ solutionDim (G D) Y (g * D) c S d (fun _ _ => 1) := by
  unfold solutionDim
  simp only [one_smul]
  obtain ⟨f, hf⟩ : ∃ f : (Index g → M) →ₗ[F] (ℕ → M), ∀ φ, f φ = fun a => φ (.inA D a) :=
    ⟨LinearMap.pi fun a => (LinearMap.proj (Index.inA D a) : (Index g → M) →ₗ[F] M), fun _ => rfl⟩
  refine dim_le_of_injective f (fun φ hφ => ?_)
    fun φ hφ h0 => target_ext (mem_moduloPowers.1 hφ.1).1 fun a => congrFun ((hf φ).symm.trans h0) a
  obtain ⟨inTarget, solves⟩ := mem_moduloPowers.1 hφ.1
  have reduced : reduction (F := F) g φ = 0 := hφ.2
  rw [hf]
  refine mem_moduloPowers.2 ⟨mem_supportedOn.2 ⟨fun a => inTarget.1 _, fun a ha => ?_⟩, fun l hl => ?_⟩
  · rw [Finset.mem_Ico] at ha
    by_cases hlt : a < g * D
    · obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
      exact congrFun reduced (.inX e a hlt)
    · exact inTarget.2 _ fun hq => by have := inA_mem.1 hq; omega
  · by_cases hd : d l ≤ D
    · funext a
      have power := pow_apply_inA (Y l) (d l) (D - d l) φ a
      rw [Nat.sub_add_cancel hd, solves l hl] at power
      exact power.symm
    · exact (lowersDegree_shiftSum _ (hY l)).pow_eq_zero (not_le.1 hd) (mem_vectors.2 fun a => inTarget.1 _)

/-- **Steps 1 and 2.** Matrices Yₗ(t) that make the source free give an admissible map of ratio gn / (c + gD), which
leaves at most Φ_c in degree `D`. -/
theorem MatricesOnLine.exists_map (L : MatricesOnLine F n Λ g) (hg : 1 ≤ g) (i : Λ) (p : Fin n → F) (hp : ∀ j, p j ≠ 0)
    (h : L.GeneratesSource i p) (D c : ℕ) (hD : 1 ≤ D) (S : Finset Λ) (d : Λ → ℕ) :
    ∃ P : AdmissibleMap F n Λ i, P.A.rank = (c + g * D) * dim (L.G 0) ∧ dim (P.X 0) = g * n * dim (L.G 0) ∧
      P.cokerDim S d D ≤ solutionDim (L.G D) L.Y (g * D) c S d (fun _ _ => 1) := by
  have isFree := isFree_target L.free hg hp (c + g * D)
  have hxy : ∀ j l, Commute (newVar g (p j) (L.x j)) (shiftSum up (L.Y l)) := fun j l =>
    commute_shiftSum fun _ b => ((L.isLinearMatrix l b).2 j).smul_left _
  -- The new variables act on both spaces, and commute with each other and with the map.
  obtain ⟨O, hx, hy, hO, hc⟩ : ∃ O : Set (End F (Index g → L.M)), (∀ j, newVar g (p j) (L.x j) ∈ O) ∧
      (∀ l, shiftSum up (L.Y l) ∈ O) ∧
      (∀ f ∈ O, LowersDegree (target g (c + g * D) L.G) f ∧ LowersDegree (source g L.G) f ∧
        Commute (reduction g) f) ∧
      ∀ f ∈ O, ∀ f' ∈ O, Commute f f' := by
    refine ⟨{f | (∃ j, f = newVar g (p j) (L.x j)) ∨ ∃ l, f = shiftSum up (L.Y l)},
      fun j => Or.inl ⟨j, rfl⟩, fun l => Or.inr ⟨l, rfl⟩, ?_, ?_⟩
    · rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨isFree.isGenerated.lowers j, lowersDegree_source fun _ => (L.free.isGenerated.lowers j).smul _,
          commute_reduction _⟩
      · exact ⟨lowersDegree_target _ fun b => (L.isLinearMatrix l b).1,
          lowersDegree_source fun b => (L.isLinearMatrix l b).1, commute_reduction _⟩
    · rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩) _ (⟨j', rfl⟩ | ⟨l', rfl⟩)
      · exact isFree.isGenerated.commute j j'
      · exact hxy j l'
      · exact (hxy j' l).symm
      · by_cases e : l = l'
        · subst e; exact Commute.refl _
        · exact commute_shiftSum (L.commute l l' e)
  -- The ranks of the two modules. The source has the dimensions of a free module in n + 1 variables.
  have pos : 0 < dim (target g (c + g * D) L.G 0) := by
    rw [dim_target]
    exact mul_pos (Nat.cast_pos.2 (Nat.add_pos_right c (Nat.mul_pos hg hD))) L.pos
  have rankA : dim (target g (c + g * D) L.G 0) = (c + g * D) * dim (L.G 0) := by
    rw [dim_target, Nat.cast_add, Nat.cast_mul]
  have rankX : dim (source g L.G 0) = g * n * dim (L.G 0) := by
    rw [dim_source, L.free.dim_eq (0 + 1), Nat.multichoose_one_right, Nat.cast_zero]
    ring
  have dimensions : ∀ s, dim (source g L.G s) + dim (source g L.G 0) * n.multichoose (s + 1) ≤
      dim (source g L.G (s + 1)) := fun s => by
    have count := congrArg (Nat.cast : ℕ → ℝ) (succ_mul_multichoose n (s + 1))
    rw [rankX, dim_source, dim_source, L.free.dim_eq (s + 1), L.free.dim_eq (s + 1 + 1)]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at count ⊢
    exact le_of_eq (by linear_combination (-((g : ℝ) * dim (L.G 0))) * count)
  exact ⟨{
    A := {
      M := Index g → L.M
      G := target g (c + g * D) L.G
      maps := O
      x := fun j => newVar g (p j) (L.x j)
      y := fun l => shiftSum up (L.Y l)
      free := isFree
      commuting := ⟨fun f hf => (hO f hf).1, hc⟩
      x_mem := hx
      y_mem := hy
      pos := pos }
    X := source g L.G
    ψ := reduction (F := F) (M := L.M) g
    finDim := inferInstance
    lowers := fun f hf => (hO f hf).2.1
    commute := fun f hf => (hO f hf).2.2
    zero := fun _ hm => reduction_zero (G := L.G) hm
    succ := fun _ _ hm => reduction_mem (G := L.G) hm
    generated := source_generated L hg h
    le_dim := dimensions },
    rankA, rankX, cokerDim_le_solutionDim L.Y (fun l b => (L.isLinearMatrix l b).1) D c hD S d⟩

end Froberg.Dual
