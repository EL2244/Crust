import Froberg.TwoConstructions.MapToModule.Deformation
import Froberg.TwoConstructions.MapToModule.Estimate
import Froberg.TwoConstructions.MapToModule.FiniteDifferences
import Froberg.GrowthOfQuotients.Minimizing
/-!
# From a map to a module (Proposition 9.3)

Glue copies of C = X / yᵢ X to the target of a map, so that every additional relation in degree D becomes a multiple of
yᵢ^k. The result is admissible, so its defect is at least βᵢ. Its worst quotient cuts down A and C in the same
proportion, and that bounds βᵢ by the defect of the map.

Here k = dᵢ, e = D - k and σ = ν₀ + ⋯ + ν_{k-1}. The paper works at a point μ where β is differentiable, and uses
θ = -β'(μ). We use the values of β at μ - h, μ and μ + h.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable [Infinite F] {n : ℕ} {Λ : Type} [DecidableEq Λ] {i : Λ}

/-- **Step 1.** If βᵢ vanishes at the νⱼ, then a map can be deformed, with the same ratio and the same bound on its
defect, until the quotients of its module C nearly obey these growth factors. This is (10.6). -/
theorem exists_map_with_growth (P : AdmissibleMap F n Λ i) (S : Finset Λ) (d : Λ → ℕ) (e : ℕ) (ν : ℕ → ℝ)
    (hν : ∀ j < d i, 0 ≤ ν j) (hβ : ∀ j < d i, beta F n (S.erase i) d (e + j) j (ν j) = 0) {ε α η : ℝ}
    (hε : dim (P.X 0) = ε * P.A.rank) (hα : P.cokerDim S d (e + d i) ≤ α * P.A.rank) (hη : 0 < η) :
    ∃ (P' : AdmissibleMap F n Λ i) (σ : Type) (_ : Fintype σ) (w : σ → End F P'.A.M),
      dim (P'.X 0) = ε * P'.A.rank ∧ P'.cokerDim S d (e + d i) ≤ α * P'.A.rank ∧ (∀ q, w q ∈ P'.A.maps) ∧
      ∀ j : Fin (d i), DefectLE w (P'.C (S.erase i) d (e + j.1)) j.1 (ν j.1) ((ε * η + η) * P'.A.rank) := by
  obtain ⟨Z, σ, _, v, hv, growth⟩ := minimizing_module F n (ι := Fin (d i)) (fun _ => S.erase i) (fun _ => d)
    (fun j => e + j.1) (fun j => j.1) (fun j => ν j.1) (fun j => hν j.1 j.2) hη
  -- The map has no bounds of its own yet that would have to be kept.
  obtain ⟨P', _, w, ratio, defect, -, hw, -, -, inherited⟩ := P.deform Z S d (e + d i) hη hε hα
    (σ := Empty) (ι := Empty) 0 nofun 0 0 0 0 nofun nofun v hv _ _ _ _ (fun j : Fin (d i) => hν j.1 j.2) growth
  exact ⟨P', σ, inferInstance, w, ratio, defect, hw, fun j => by simpa only [hβ j.1 j.2, zero_add] using inherited j⟩

/-- **Inequality (10.5)**, β(μ) ≤ κ(ψ) + (1 + εσ - μ) θ, with difference quotients in place of θ. The function `B`
is βᵢ, and `α` is an upper bound on κ(ψ). -/
theorem tangent_inequality (P : AdmissibleMap F n Λ i) (S : Finset Λ) (d : Λ → ℕ) (e : ℕ) (hd : 1 ≤ d i) (ν : ℕ → ℝ)
    (hν : ∀ j < d i, 0 ≤ ν j) (hβ : ∀ j < d i, beta F n (S.erase i) d (e + j) j (ν j) = 0) {ε α : ℝ}
    (hε : dim (P.X 0) = ε * P.A.rank) (hα : P.cokerDim S d (e + d i) ≤ α * P.A.rank) (B : ℝ → ℝ)
    (hB : B = beta F n (S.erase i) d (e + d i) (d i)) (μ h : ℝ) (hμ : 1 ≤ μ) (h0 : 0 < h) (h1 : h ≤ 1) :
    h * B μ ≤ h * α + (1 - μ) * (B μ - B (μ + h)) + ε * (∑ j ∈ Finset.range (d i), ν j) * (B (μ - h) - B μ) := by
  refine le_of_small (h * (d i * (ε + 1))) fun η hη => ?_
  -- Step 1 fixes the variables from which the words are formed, and with them the number N of copies of C.
  obtain ⟨P₀, σ₀, _, w₀, ratio₀, defect₀, hw₀, growth₀⟩ := exists_map_with_growth P S d e ν hν hβ hε hα hη
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (Words σ₀ (d i)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ j ∈ Finset.range (d i), ν j := ⟨_, rfl⟩
  rw [← hs]
  refine le_of_small ((3 + N * (ε + 1)) * (h + (μ - 1) + s * (N + 1)) + h * d i - 2 * h) fun δ hδ => ?_
  have hm : ∀ q : Option Bool, 0 ≤ q.elim μ fun b => cond b (μ + h) (μ - h) := by
    rintro (_ | _ | _)
    exacts [show 0 ≤ μ by linarith, show 0 ≤ μ - h by linarith, show 0 ≤ μ + h by linarith]
  -- Step 2: deform it further, so that A and C nearly attain β at μ - h, μ and μ + h.
  obtain ⟨Z, σ, _, v, hv, close⟩ := minimizing_module F n (ι := Option Bool) (fun _ => S.erase i) (fun _ => d)
    (fun _ => e + d i) (fun _ => d i) _ hm hδ
  obtain ⟨P₁, w₁, w, ratio, defect, hw₁, hw, growth, onA, onC⟩ := P₀.deform Z S d (e + d i) hδ ratio₀ defect₀ w₀ hw₀
    _ _ _ _ (fun j : Fin (d i) => hν j.1 j.2) growth₀ v hv _ _ _ _ hm close
  -- Include yᵢ among the variables.
  let w' : Option σ → End F P₁.A.M := fun q => q.elim (P₁.A.y i) w
  have hw' : ∀ q, w' q ∈ P₁.A.maps := Option.forall.2 ⟨P₁.A.y_mem i, hw⟩
  have onA' := fun q => (onA q).more_variables (v' := w') (hm q) fun a => ⟨some a, rfl⟩
  have onC' := fun q => (onC q).more_variables (v' := w') (hm q) fun a => ⟨some a, rfl⟩
  rw [← hB] at onA' onC'
  -- Steps 3 and 4.
  have bound := extension_inequality P₁ S d e hd w' hw' none rfl w₁ hw₁ ν hν (bA := (B μ + δ + δ) * P₁.A.rank)
    (bA' := (B (μ + h) + δ + δ) * P₁.A.rank) (bC := (ε * (B μ + δ) + δ) * P₁.A.rank)
    (bC' := (ε * (B (μ - h) + δ) + δ) * P₁.A.rank) (η := (ε * η + η + δ) * P₁.A.rank)
    (Δ := (3 + N * (ε + 1)) * δ * P₁.A.rank) hμ h0 h1 (onA' none) (onA' (some true)) (onC' none)
    (onC' (some false)) (fun j hj => growth ⟨j, hj⟩) hN (by
      rw [← hB, ratio]
      linarith [mul_pos hδ P₁.A.rank_pos])
  rw [← hs] at bound
  exact le_of_mul_le_mul_right (a := P₁.A.rank) (by linarith [mul_le_mul_of_nonneg_left defect h0.le]) P₁.A.rank_pos

/-- **Proposition 9.3.** If βᵢ vanishes at the νⱼ in the lower degrees, then every admissible map of ratio ε has
βᵢ(1 + εσ) ≤ κ(ψ). -/
theorem map_to_module (P : AdmissibleMap F n Λ i) (S : Finset Λ) (d : Λ → ℕ) (e : ℕ) (hd : 1 ≤ d i) (ν : ℕ → ℝ)
    (hν : ∀ j < d i, 0 ≤ ν j) (hβ : ∀ j < d i, beta F n (S.erase i) d (e + j) j (ν j) = 0) :
    beta F n (S.erase i) d (e + d i) (d i) (1 + P.ratio * ∑ j ∈ Finset.range (d i), ν j) ≤ P.kappa S d (e + d i) :=
  le_of_finite_differences _ (hInf_nonneg F n (S.erase i) d e)
    (mul_nonneg P.ratio_nonneg (Finset.sum_nonneg fun j hj => hν j (Finset.mem_range.1 hj)))
    (fun _ _ => beta_antitone _ _ _ _) (beta_lipschitz _ _ _ _)
    (tangent_inequality P S d e hd ν hν hβ (div_mul_cancel₀ _ P.A.rank_pos.ne').symm
      (div_mul_cancel₀ _ P.A.rank_pos.ne').ge _ rfl)

end Froberg.Dual
