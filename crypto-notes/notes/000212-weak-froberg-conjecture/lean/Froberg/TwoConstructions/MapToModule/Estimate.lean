import Froberg.TwoConstructions.MapToModule.Words
import Froberg.TwoConstructions.MapToModule.WorstQuotients
import Froberg.GrowthOfQuotients.Inequalities
/-!
# The dimension of the first layer

Step 4 of Proposition 9.3. Let k = dᵢ, e = D - k and σ = ν₀ + ⋯ + ν_{k-1}, and let Q' be the first layer of a nearly
worst quotient of the glued module. In degree D it is spanned by the multiples of yᵢ^k, by the additional relations, and
by what the map leaves. The relations come from the degrees e, …, D - 1 of a nearly worst quotient of C.
-/
namespace Froberg.Dual
open Module
universe u

variable {F : Type u} [Field F]
variable {M : Type u} [AddCommGroup M] [Module F M]

/-- Filter the additional relations by the power of `y` that divides them, and bound one step at a time. -/
theorem dim_le_of_filtration {y ψ : End F M} (E : Submodule F M) [FiniteDimensional F E] (d : ℕ)
    (h0 : ∀ m ∈ E, (y ^ d) (ψ m) = 0) (B : ℕ → ℝ)
    (h : ∀ j < d, dim ((E ⊓ LinearMap.ker (y ^ (d - j) * ψ)).map (y ^ (d - (j + 1)) * ψ)) ≤ B j) :
    dim E ≤ dim (E ⊓ LinearMap.ker ψ) + ∑ j ∈ Finset.range d, B j := by
  have H (j : ℕ) (hj : j ≤ d) : dim E ≤ dim (E ⊓ LinearMap.ker (y ^ (d - j) * ψ)) + ∑ a ∈ Finset.range j, B a := by
    induction j with
    | zero =>
      rw [Finset.sum_range_zero, add_zero]
      exact dim_mono fun m hm => ⟨hm, h0 m hm⟩
    | succ j ih =>
      have count := dim_split (E ⊓ LinearMap.ker (y ^ (d - j) * ψ)) (y ^ (d - (j + 1)) * ψ)
      have kernel : dim (E ⊓ LinearMap.ker (y ^ (d - j) * ψ) ⊓ LinearMap.ker (y ^ (d - (j + 1)) * ψ)) ≤
          dim (E ⊓ LinearMap.ker (y ^ (d - (j + 1)) * ψ)) := dim_mono (inf_le_inf_right _ inf_le_left)
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), h j hj]
  have := H d le_rfl
  rwa [Nat.sub_self, pow_zero, one_mul] at this

variable {n : ℕ} {Λ : Type} [DecidableEq Λ] {i : Λ}

/-- **Step 4.** Suppose that the layers of the words all factor through a quotient of C that keeps `U'` in degree `e`,
and that no quotient of C grows from there by much more than the factors νⱼ. Then
dim Q'_D ≤ r(A) κ(ψ) + dim Q'ₑ + σ dim U' + kη. -/
theorem dim_first_layer_le (P : AdmissibleMap F n Λ i) (S : Finset Λ) (d : Λ → ℕ) (e : ℕ) {σ σ₀ : Type} [Fintype σ]
    [Fintype σ₀] (v : σ → End F P.A.M) (q₀ : σ) (hq : v q₀ = P.A.y i) (v₀ : σ₀ → End F P.A.M)
    (hv₀ : ∀ q, v₀ q ∈ P.A.maps) (ν : ℕ → ℝ) (hν : ∀ j < d i, 0 ≤ ν j) {η : ℝ}
    (growth : ∀ j < d i, DefectLE v₀ (P.C (S.erase i) d (e + j)) j (ν j) η)
    {Q : Submodule F (Option (Words σ₀ (d i)) → P.A.M)} [FiniteDimensional F Q]
    (inA : Q.map (entry none) ≤ P.A.quotient (S.erase i) d (e + d i))
    (relations : ∀ ξ ∈ Q, ∀ w, P.A.y i (ξ (some w)) = Words.edge P.ψ v₀ w (ξ (Words.parent w)))
    {U' : Submodule F P.A.M} [FiniteDimensional F U']
    (covers : ∀ ξ ∈ lowerBy (fun q => diag (Option (Words σ₀ (d i))) (v q)) (d i) Q, ∀ w : Words σ₀ (d i),
      ξ none = 0 → (∀ w' : Words σ₀ (d i), w'.1.length < w.1.length → ξ (some w') = 0) → ξ (some w) ∈ U') :
    dim (Q.map (entry none)) ≤ P.cokerDim S d (e + d i) + dim (lowerBy v (d i) (Q.map (entry none))) +
      (∑ j ∈ Finset.range (d i), ν j) * dim U' + d i * η := by
  have hyv (a) : Commute (P.A.y i) (v₀ a) := P.A.commuting.commute _ (P.A.y_mem i) _ (hv₀ a)
  have hyy (l) : Commute (P.A.y i) (P.A.y l) := P.A.commuting.commute _ (P.A.y_mem i) _ (P.A.y_mem l)
  have hψy (l) : Commute P.ψ (P.A.y l) := P.commute _ (P.A.y_mem l)
  -- The multiples of yᵢ^k contribute at most dim Q'ₑ.
  have multiples := dim_le_add (Q.map (entry none)) (Q.map (entry none) ⊓ LinearMap.ker (P.A.y i ^ d i))
    (lowerBy v (d i) (Q.map (entry none))) (P.A.y i ^ d i) (fun m hm h => ⟨hm, h⟩)
    fun m hm => hq ▸ pow_mem_lowerBy v q₀ (d i) hm
  -- The relations yᵢ^(k-1-j) ψ(ξ) contribute at most νⱼ dim U' + η.
  have additional := dim_le_of_filtration (y := P.A.y i) (ψ := P.ψ)
    (Q.map (entry none) ⊓ LinearMap.ker (P.A.y i ^ d i)) (d i)
    (fun m hm => by rw [← ((hψy i).pow_right _).apply_comm, LinearMap.mem_ker.1 hm.2, map_zero])
    (fun j => ν j * dim U' + η) fun j hj => by
      refine (growth j hj).dim_le_of_le (hν j hj) ?_ (lowerBy_le_words v₀ _ j _ ?_)
      -- They form a quotient of C in degree e + j,
      · rintro _ ⟨m, ⟨⟨hm, _⟩, killed⟩, rfl⟩
        refine moduloPowers_map (fun l _ => ((hyy l).pow_left _).mul_left (hψy l)) (inA hm) ⟨?_, ?_⟩
        · have degree : m ∈ P.A.G (e + d i - 1 + 1) := by
            rw [show e + d i - 1 + 1 = e + d i by omega]
            exact (inA hm).1
          have := (P.lowers _ (P.A.y_mem i)).pow_mem (d i - (j + 1)) (P.succ _ m degree)
          rwa [show e + d i - 1 - (d i - (j + 1)) = e + j by omega] at this
        · have : (P.A.y i ^ (d i - j)) (P.ψ m) = 0 := killed
          rw [show d i - j = d i - (j + 1) + 1 by omega, pow_succ', End.mul_apply] at this
          exact this
      -- and by (10.7) for the words of length j, that quotient need keep no more than U' in degree e.
      · rintro w hw _ ⟨_, ⟨⟨⟨ξ, hξ, rfl⟩, h⟩, h'⟩, rfl⟩
        have power : (P.A.y i ^ d i) (ξ none) = 0 := h
        have killed : (P.A.y i ^ (d i - j)) (P.ψ (ξ none)) = 0 := h'
        have formula := pow_entry hyv ξ (relations ξ hξ)
        have mem := covers _ (pow_mem_lowerBy _ q₀ (d i) hξ) ⟨w, by omega⟩
          (by rw [diag_pow_apply, hq, power]) fun w' hw' => by
            have shorter : w'.1.length < w.length := hw'
            rw [diag_pow_apply, hq, formula w', End.pow_map_zero_of_le (by omega) killed, map_zero]
        rw [diag_pow_apply, hq, formula] at mem
        subst hw
        exact mem
  -- The rest is what the map leaves.
  have rest : dim (Q.map (entry none) ⊓ LinearMap.ker (P.A.y i ^ d i) ⊓ LinearMap.ker P.ψ) ≤
      P.cokerDim S d (e + d i) :=
    dim_mono fun m hm => ⟨P.A.mem_quotient (inA hm.1.1) hm.1.2, hm.2⟩
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at additional
  linarith

/-- **Steps 3 and 4**, with explicit errors. Let A and C have the defects `bA` and `bC` at μ, which together are
within Δ of β for the extension by `N` copies of C. The conclusion is `h` times the bound of Step 4. In it, the
dimensions in degree `e` are replaced by differences with the defects `bA'` at μ + h and `bC'` at μ - h. -/
theorem extension_inequality (P : AdmissibleMap F n Λ i) (S : Finset Λ) (d : Λ → ℕ) (e : ℕ) (hd : 1 ≤ d i) {σ σ₀ : Type}
    [Fintype σ] [Fintype σ₀] (v : σ → End F P.A.M) (hv : ∀ q, v q ∈ P.A.maps) (q₀ : σ) (hq : v q₀ = P.A.y i)
    (v₀ : σ₀ → End F P.A.M) (hv₀ : ∀ q, v₀ q ∈ P.A.maps) (ν : ℕ → ℝ) (hν : ∀ j < d i, 0 ≤ ν j)
    {μ h bA bA' bC bC' η Δ N : ℝ} (hμ : 1 ≤ μ) (h0 : 0 < h) (h1 : h ≤ 1)
    (cA : DefectLE v (P.A.quotient (S.erase i) d (e + d i)) (d i) μ bA)
    (cA' : DefectLE v (P.A.quotient (S.erase i) d (e + d i)) (d i) (μ + h) bA')
    (cC : DefectLE v (P.C (S.erase i) d (e + d i)) (d i) μ bC)
    (cC' : DefectLE v (P.C (S.erase i) d (e + d i)) (d i) (μ - h) bC')
    (growth : ∀ j < d i, DefectLE v₀ (P.C (S.erase i) d (e + j)) j (ν j) η) (hN : N = Fintype.card (Words σ₀ (d i)))
    (hΔ : bA + N * bC - Δ < beta F n (S.erase i) d (e + d i) (d i) μ * (P.A.rank + N * dim (P.X 0))) :
    h * (bA - Δ) ≤ h * P.cokerDim S d (e + d i) + (1 - μ) * (bA - Δ - bA') +
      (∑ j ∈ Finset.range (d i), ν j) * (bC' - bC + (N + 1) * Δ) + h * (d i * η) := by
  subst hN
  -- Take a nearly worst quotient of the glued module. It is nearly worst on A, and so is the quotient U of C.
  have gluing := isGluing_words P hv₀ (d i)
  obtain ⟨Q, _, mem, grows⟩ := extension_has_growing_quotient gluing v hv (S.erase i) d (e + d i) (d i) μ _ hΔ
  obtain ⟨first_worst, U, U', inC, isModule, _, U_worst, covers⟩ :=
    extremal_on_layers (fun w : Words σ₀ (d i) => w.1.length) ⟨[], hd⟩ (Q := Q) rfl (by linarith) cA cC
    (fun ξ h => (mem ξ h).1) (fun ξ h w root shorter => by
      obtain ⟨inX, relation⟩ := (mem ξ h).2 w
      have : ξ (Words.parent w) = 0 := by
        cases e : Words.parent w with
        | none => exact root
        | some w' => exact shorter w' (gluing.lt w w' e)
      rw [this, map_zero] at relation
      exact ⟨⟨inX.1, relation⟩, inX.2⟩) grows
  have hA : Q.map (entry none) ≤ P.A.quotient (S.erase i) d (e + d i) :=
    Submodule.map_le_iff_le_comap.2 fun ξ h => (mem ξ h).1
  rw [map_entry_lowerBy] at first_worst
  have count := dim_first_layer_le P S d e v q₀ hq v₀ hv₀ ν hν growth hA (fun ξ hξ w => ((mem ξ hξ).2 w).2) covers
  -- Lemma 10.1(a): the dimension of a nearly worst quotient in degree e is nearly the slope of the defect.
  have slopeA := cA' _ hA
  have slopeC := cC'.dim_le_of_le (by linarith) inC isModule
  have hs : 0 ≤ ∑ j ∈ Finset.range (d i), ν j := Finset.sum_nonneg fun j hj => hν j (Finset.mem_range.1 hj)
  generalize ∑ j ∈ Finset.range (d i), ν j = s at *
  generalize dim (lowerBy v (d i) (Q.map (entry none))) = a at *
  generalize dim U' = t at *
  generalize (Fintype.card (Words σ₀ (d i)) : ℝ) = N at *
  have bound : bA - Δ ≤ P.cokerDim S d (e + d i) + (1 - μ) * a + s * t + d i * η := by linarith
  have fromA : (μ - 1) * (bA - Δ - bA') ≤ (μ - 1) * (h * a) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have fromC : s * (h * t) ≤ s * (bC' - bC + (N + 1) * Δ) := mul_le_mul_of_nonneg_left (by linarith) hs
  linarith [mul_le_mul_of_nonneg_left bound h0.le]

end Froberg.Dual
