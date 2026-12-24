import DepthThree.Definitions
import DepthThree.Product.Golomb
import Shared.LinearAlgebra.Rank
import Shared.Probability.Fourier.Binary

/-!
# The matrix has large rank (Section 12.3)

The rows of a random Hankel matrix that are picked by a Golomb ruler give a matrix of nearly full rank, and a bilinear
form of large rank has a small bias.
-/

noncomputable section

namespace DepthThree

open Finset Matrix Module

/-- A space of dimension at least `θ` contains `θ` vectors with their leading entries in distinct places. -/
theorem exists_echelon {J : Type} [Fintype J] [LinearOrder J] {K : Submodule 𝔽₂ (J → 𝔽₂)} {θ : ℕ}
    (h : θ ≤ finrank 𝔽₂ K) :
    ∃ (w : Matrix (Fin θ) J 𝔽₂) (lead : Fin θ ↪ J), ∀ h, w h ∈ K ∧ w.IsLeadingEntry h (lead h) := by
  classical
  let L := {l // ∃ w ∈ K, (∀ l' < l, w l' = 0) ∧ w l ≠ 0}
  let π : K →ₗ[𝔽₂] L → 𝔽₂ := LinearMap.funLeft 𝔽₂ 𝔽₂ Subtype.val ∘ₗ K.subtype
  have inj : Function.Injective π := (injective_iff_map_eq_zero π).2 fun w zero => Subtype.ext <| funext fun l => by
    induction l using WellFoundedLT.induction with | _ l ih =>
    exact by_contra fun ne => ne (congrFun zero ⟨l, w.1, w.2, ih, ne⟩)
  obtain ⟨lead⟩ : Nonempty (Fin θ ↪ L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h.trans (LinearMap.finrank_le_finrank_of_injective inj))
  choose w hw using fun h => (lead h).2
  exact ⟨w, lead.trans (.subtype _), hw⟩

/-- A linear system whose solutions are determined by their coordinates outside `U` is rarely satisfied. -/
theorem pr_le_of_determined {τ : Type} [Fintype τ] {E : (τ → 𝔽₂) → Prop} (U : Finset τ)
    (h : ∀ G G', E G → E G' → (∀ t ∉ U, G t = G' t) → G = G') : (unif (τ → 𝔽₂)).pr E ≤ (2 : ℝ) ^ (-#U : ℝ) := by
  classical
  have count : #{G | E G} ≤ #(univ : Finset ({t // t ∉ U} → 𝔽₂)) :=
    card_le_card_of_injOn (fun G t => G t) (fun _ _ => mem_univ _) fun G hG G' hG' eq =>
      h G G' (mem_filter.1 hG).2 (mem_filter.1 hG').2 fun t ht => congrFun eq ⟨t, ht⟩
  rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_coe] at count
  rw [pr_unif, Fintype.card_fun, ZMod.card, Real.rpow_neg zero_le_two, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀' (pow_pos two_pos _), ← pow_sub₀ _ two_ne_zero (card_le_univ U)]
  exact_mod_cast count

variable {b : ℕ}

/-- The matrix `(G_{i+l})` with rows `i ∈ I` and columns `l ∈ J`. -/
def hankel (I J : Finset (Fin b)) (G : Fin (2 * b - 1) → 𝔽₂) : Matrix I J 𝔽₂ := .of fun i l => G (plus i.1 l.1)

/-- The equations `M w = 0`, for vectors `w` in echelon form, determine the bits `G_{i + lead}` one after another. -/
theorem pr_kernel_le {I J : Finset (Fin b)} {θ : ℕ} {w : Matrix (Fin θ) J 𝔽₂} {lead : Fin θ → J}
    (leads : ∀ h, w.IsLeadingEntry h (lead h)) :
    ((unif (Fin (2 * b - 1) → 𝔽₂)).pr fun G => ∀ h, hankel I J G *ᵥ w h = 0) ≤
      (2 : ℝ) ^ (-#((univ.image fun h => (lead h).1).biUnion fun l => I.image (plus · l)) : ℝ) := by
  refine pr_le_of_determined _ fun G G' hG hG' outside => funext fun t => ?_
  induction t using WellFoundedGT.induction with | _ t ih =>
  refine by_contra fun ne => ne (outside t fun mem => ne ?_)
  obtain ⟨_, hl, mem⟩ := mem_biUnion.1 mem
  obtain ⟨h, -, rfl⟩ := mem_image.1 hl
  obtain ⟨i, hi, rfl⟩ := mem_image.1 mem
  have row : ∑ l : J, (G (plus i l.1) - G' (plus i l.1)) * w h l = 0 := by
    simp only [sub_mul, sum_sub_distrib]
    exact sub_eq_zero.2 (congrFun ((hG h).trans (hG' h).symm) ⟨i, hi⟩)
  rw [sum_eq_single_of_mem (lead h) (mem_univ _) fun l _ other => ?_] at row
  · exact sub_eq_zero.1 ((mul_eq_zero.1 row).resolve_right (leads h).2)
  · rcases lt_or_gt_of_ne other with lt | gt
    · rw [(leads h).1 l lt, mul_zero]
    · rw [ih (plus i l.1) (Nat.add_lt_add_left gt i), sub_self, zero_mul]

/-- **Lemma 12.6.** If `I` is a Golomb ruler and much larger than `J`, the rank is very unlikely to fall short of `|J|`
by `θ`. -/
theorem pr_rank_small {β : ℕ} {I : Finset (Fin b)} (ruler : IsGolomb β I) (J : Finset (Fin b)) (θ : ℕ) :
    ((unif (Fin (2 * b - 1) → 𝔽₂)).pr fun G => (hankel I J G).rank + θ ≤ #J) ≤
      (2 : ℝ) ^ (θ * (#J - #I + θ * β) : ℝ) := by
  classical
  let echelon : Finset (Matrix (Fin θ) J 𝔽₂) := {w | ∃ lead : Fin θ ↪ J, ∀ h, w.IsLeadingEntry h (lead h)}
  calc _ ≤ (unif (Fin (2 * b - 1) → 𝔽₂)).pr fun G => ∃ w ∈ echelon, ∀ h, hankel I J G *ᵥ w h = 0 :=
        Law.pr_mono _ fun G small => by
          have := (hankel I J G).rank_add_finrank_ker.trans (Fintype.card_coe J)
          obtain ⟨w, lead, h⟩ := exists_echelon (K := LinearMap.ker (hankel I J G).mulVecLin) (θ := θ) (by omega)
          exact ⟨w, mem_filter.2 ⟨mem_univ w, lead, fun i => (h i).2⟩, fun i => (h i).1⟩
    _ ≤ #echelon * (2 : ℝ) ^ (θ ^ 2 * β - θ * #I : ℝ) := Law.pr_exists_mem_le_card_mul _ _ fun w hw => by
          obtain ⟨-, lead, leads⟩ := mem_filter.1 hw
          have := ruler.card_translates (univ.image fun h => (lead h).1)
          rw [card_image_of_injective _ fun _ _ eq => lead.injective (Subtype.ext eq), card_univ, Fintype.card_fin,
            ← Nat.cast_le (α := ℝ)] at this
          push_cast at this
          exact (pr_kernel_le leads).trans (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith))
    _ ≤ (2 : ℝ) ^ ((#J * θ : ℕ) : ℝ) * (2 : ℝ) ^ (θ ^ 2 * β - θ * #I : ℝ) := by
          have : #echelon ≤ 2 ^ (#J * θ) := (card_le_univ _).trans (by simp [← Fintype.card_congr Matrix.of, pow_mul])
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (Real.rpow_nonneg zero_le_two _)
    _ = _ := (Real.rpow_add two_pos _ _).symm.trans (congrArg _ (by push_cast; ring))

section Lindsey

variable {I J X Y : Type} [Fintype I] [Fintype J]

theorem pr_mulVec_eq_zero (M : Matrix I J 𝔽₂) : ((unif (J → 𝔽₂)).pr fun y => M *ᵥ y = 0) = (2 : ℝ) ^ (-M.rank : ℝ) := by
  classical
  rw [pr_unif', show Nat.card {y // M *ᵥ y = 0} = _ from
    Module.natCard_eq_pow_finrank (K := 𝔽₂) (V := LinearMap.ker M.mulVecLin)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← M.rank_add_finrank_ker, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub two_pos]
  exact congrArg _ (by push_cast; ring)

/-- **Inequality (12.3),** Lindsey's lemma. The independent vectors `u x` and `v y` are uniform. -/
theorem lindsey {μ : Law X} {ν : Law Y} {u : X → I → 𝔽₂} {v : Y → J → 𝔽₂} (hu : μ.map u = unif _)
    (hv : ν.map v = unif _) (M : Matrix I J 𝔽₂) (φ : X → 𝔽₂) (ψ : Y → 𝔽₂) :
    (μ.ex fun x => ν.ex fun y => bitSign (φ x + (ψ y + M *ᵥ v y ⬝ᵥ u x))) ^ 2 ≤ (2 : ℝ) ^ (-M.rank : ℝ) := by
  classical
  calc _ ≤ μ.ex fun x => (ν.ex fun y => bitSign (φ x + (ψ y + M *ᵥ v y ⬝ᵥ u x))) ^ 2 := μ.ex_sq_le _
    _ = μ.ex fun x => ν.ex fun y => ν.ex fun y' => bitSign (ψ y + ψ y') * bitSign (M *ᵥ (v y + v y') ⬝ᵥ u x) :=
        μ.ex_congr fun x => by
          rw [sq, ← Law.ex_mul_const]
          refine ν.ex_congr fun y => (Law.ex_const_mul _ _ _).symm.trans (ν.ex_congr fun y' => ?_)
          rw [← bitSign_add, ← bitSign_add, mulVec_add, add_dotProduct]
          exact congrArg _ (by linear_combination CharTwo.add_self_eq_zero (φ x))
    _ ≤ _ := by
        rw [μ.ex_comm]
        refine ν.ex_le_const fun y => ?_
        rw [μ.ex_comm, ← pr_mulVec_eq_zero, ← pr_unif_comp (law_add_left (v y)), ← hv, Law.pr_map, Law.pr_eq]
        refine ν.ex_mono fun y' => ?_
        have := Cube.ex_bitSign_dotProduct (M *ᵥ (v y + v y'))
        rw [← hu, Law.ex_map] at this
        rw [Law.ex_const_mul, this]
        split_ifs
        exacts [(mul_one _).trans_le ((le_abs_self _).trans (abs_bitSign _).le), (mul_zero _).le]

end Lindsey

end DepthThree
