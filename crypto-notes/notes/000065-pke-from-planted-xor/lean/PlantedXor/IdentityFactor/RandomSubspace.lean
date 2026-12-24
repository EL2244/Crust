import Shared.Complexity.Definitions.Bits
import Shared.LinearAlgebra.Rank
import Shared.Probability.RandomLinear

/-!
# Restriction to a random subspace (Lemma 14.1)

Let `E` be a linear map of low rank on `Ω` copies of a space, and let `V` be a small random subspace. Then the image of the
copies of `V` already contains the image of half of the copies of the whole space, in a suitable basis of the copies.

We argue with the rows of `E`, which are bilinear forms. A subspace `K` of the copies is chosen on which few of the forms
have low rank. A form of high rank is unlikely to vanish on `V ⊗ K`, so probably no form does, except those that vanish on
all of `K`.
-/

noncomputable section
namespace PlantedXor.IdentityFactor
open Complexity Matrix Module
open scoped Kronecker
open Fintype (card)

variable {Y T N O H : Type} [Fintype Y] [Fintype T] [Fintype N] [Fintype O] [Fintype H]

/-! ## Counting -/

theorem natCard_eq_two_pow (V : Type) [AddCommGroup V] [Module F2 V] [Finite V] : Nat.card V = 2 ^ finrank F2 V := by
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod]

theorem pr_mem_perp (S : Submodule F2 (N → F2)) : (unif (N → F2)).pr (· ∈ S.perp) = 1 / 2 ^ finrank F2 S := by
  have all : Nat.card (N → F2) = 2 ^ finrank F2 S * 2 ^ finrank F2 S.perp := by
    rw [← pow_add, Submodule.finrank_add_finrank_perp, natCard_eq_two_pow, finrank_fintype_fun_eq_card]
  have part : Nat.card {v // v ∈ S.perp} = 2 ^ finrank F2 S.perp := natCard_eq_two_pow S.perp
  rw [pr_unif', all, part]
  push_cast
  field_simp

/-- Every subspace is the range of a projection. -/
theorem card_submodule_le : Nat.card (Submodule F2 (O → F2)) ≤ 2 ^ (card O * card O) := by
  have : Finite (End F2 (O → F2)) := DFunLike.finite _
  calc _ ≤ Nat.card (End F2 (O → F2)) := Nat.card_le_card_of_surjective LinearMap.range fun S =>
        let ⟨_, complement⟩ := S.exists_isCompl
        ⟨_, Submodule.range_projection complement⟩
    _ = _ := by rw [natCard_eq_two_pow, finrank_linearMap, finrank_fintype_fun_eq_card]

/-! ## Choice of the subspace -/

/-- The bilinear forms that vanish when their second argument lies in `K`. -/
def vanishing (N : Type) (K : Submodule F2 (O → F2)) : Submodule F2 (Matrix N O F2) :=
  K.orthogonalBilin (mulVecBilin F2 F2).flip

/-- A small space of forms has a large subspace `K` of the copies with the following property: modulo the forms that vanish
on `K`, those that vanish on a subspace of codimension `i` in `K` have dimension at most `s * i`. -/
theorem exists_stable_subspace (forms : Submodule F2 (Matrix N O F2)) {s : ℕ} (pos : 0 < s)
    (small : 2 * finrank F2 forms ≤ s * card O) :
    ∃ (K : Submodule F2 (O → F2)) (rest : Submodule F2 (Matrix N O F2)),
      card O ≤ 2 * finrank F2 K ∧ forms ≤ vanishing N K ⊔ rest ∧
      ∀ K' : Submodule F2 (O → F2), K' ≤ K →
        finrank F2 ↥(rest ⊓ vanishing N K') + s * finrank F2 K' ≤ s * finrank F2 K := by
  obtain ⟨K, best⟩ := Finite.exists_max fun K : Submodule F2 (O → F2) =>
    finrank F2 ↥(forms ⊓ vanishing N K) + s * finrank F2 K
  obtain ⟨rest, inside, disjoint, spans⟩ := Submodule.exists_disjoint_sup_eq (inf_le_left : forms ⊓ vanishing N K ≤ forms)
  refine ⟨K, rest, ?_, spans.ge.trans (sup_le_sup_right inf_le_right _), fun K' le => ?_⟩
  · have top := best ⊤
    have fewer := Submodule.finrank_mono (inf_le_left : forms ⊓ vanishing N K ≤ forms)
    rw [finrank_top, finrank_fintype_fun_eq_card] at top
    refine Nat.le_of_mul_le_mul_left ?_ pos
    rw [Nat.mul_left_comm]
    omega
  · have both : forms ⊓ vanishing N K ⊔ rest ⊓ vanishing N K' ≤ forms ⊓ vanishing N K' :=
      sup_le (inf_le_inf_left _ (Submodule.orthogonalBilin_le le)) (inf_le_inf_right _ inside)
    have sum := Submodule.finrank_sup_of_disjoint (disjoint.mono_right (inf_le_left : rest ⊓ vanishing N K' ≤ rest))
    have := Submodule.finrank_mono both
    have := best K'
    omega

/-! ## The union bound -/

variable [DecidableEq T]

/-- The paper's matrix `V`. Its columns are the vectors `(eₜ, V t)`, which span the random subspace. -/
def frame (V : T → N → F2) : Matrix (T ⊕ N) T F2 := fromRows 1 (of V)ᵀ

theorem vecMul_frame (y : T ⊕ N → F2) (V : T → N → F2) (t : T) : (y ᵥ* frame V) t = y (.inl t) + y ∘ .inr ⬝ᵥ V t := by
  simp [frame, vecMul, dotProduct, Matrix.one_apply]

/-- The form `F` vanishes on `V ⊗ K`. -/
def VanishesOn (F : Matrix (T ⊕ N) O F2) (V : T → N → F2) (K : Submodule F2 (O → F2)) : Prop :=
  ∀ x ∈ K, (F *ᵥ x) ᵥ* frame V = 0

/-- A form of rank `i` on `K` vanishes on `V ⊗ K` with probability at most `2 ^ (-i * card T)`. -/
theorem pr_vanishesOn (F : Matrix (T ⊕ N) O F2) (K : Submodule F2 (O → F2)) :
    ∃ (K' : Submodule F2 (O → F2)) (i : ℕ), K' ≤ K ∧ i + finrank F2 K' = finrank F2 K ∧ F ∈ vanishing (T ⊕ N) K' ∧
      ((unif (T → N → F2)).pr fun V => VanishesOn F V K) ≤ 1 / 2 ^ (i * card T) := by
  by_cases possible : ∃ V, VanishesOn F V K
  · obtain ⟨V₀, h₀⟩ := possible
    let lower := F.toRows₂.mulVecLin
    have entry {V} (h : VanishesOn F V K) {x} (hx : x ∈ K) (t : T) : (F *ᵥ x) (.inl t) + lower x ⬝ᵥ V t = 0 :=
      (vecMul_frame _ V t).symm.trans (congrFun (h x hx) t)
    refine ⟨K ⊓ LinearMap.ker lower, _, inf_le_left, Submodule.finrank_map_add_finrank_inf_ker lower K, ?_, ?_⟩
    · rintro x ⟨hx, zero : lower x = 0⟩
      ext (t | i)
      · simpa [zero] using entry h₀ hx t
      · exact congrFun zero i
    · calc ((unif (T → N → F2)).pr fun V => VanishesOn F V K)
          = (unif (T → N → F2)).pr fun V => VanishesOn F (V₀ + V) K :=
            (pr_unif_comp (law_add_left V₀) fun V => VanishesOn F V K).symm
        _ ≤ (unif (T → N → F2)).pr fun V => ∀ t, V t ∈ (K.map lower).perp := by
            refine Law.pr_mono _ fun V h t => Submodule.mem_perp.2 ?_
            rintro _ ⟨x, hx, rfl⟩
            simpa [← add_assoc, entry h₀ hx t] using entry h hx t
        _ = _ := by rw [pr_unif_forall (· ∈ (K.map lower).perp), pr_mem_perp, div_pow, one_pow, ← pow_mul]
  · refine ⟨⊥, finrank F2 K, bot_le, by simp, by simp [vanishing], ?_⟩
    rw [Law.pr_eq_zero _ (not_exists.1 possible)]
    positivity

/-- If few forms have low rank on `K`, then probably none of them vanishes on `V ⊗ K`. -/
theorem pr_exists_vanishesOn {K : Submodule F2 (O → F2)} {rest : Submodule F2 (Matrix (T ⊕ N) O F2)} {s n : ℕ}
    (stable : ∀ K' : Submodule F2 (O → F2), K' ≤ K →
      finrank F2 ↥(rest ⊓ vanishing (T ⊕ N) K') + s * finrank F2 K' ≤ s * finrank F2 K)
    (wide : s + (card O * card O + n) ≤ card T) :
    ((unif (T → N → F2)).pr fun V => ∃ F ∈ rest, F ≠ 0 ∧ VanishesOn F V K) ≤ 1 / 2 ^ n := by
  choose kernel rank below dimension vanishes unlikely using fun F : Matrix (T ⊕ N) O F2 => pr_vanishesOn F K
  have union {ι : Type} [Finite ι] {j b : ℕ} (few : Nat.card ι ≤ 2 ^ j) {E : ι → (T → N → F2) → Prop}
      (h : ∀ i, (unif _).pr (E i) ≤ 1 / 2 ^ (j + b)) : ((unif _).pr fun V => ∃ i, E i V) ≤ 1 / 2 ^ b := by
    have := Fintype.ofFinite ι
    have few : (card ι : ℝ) ≤ 2 ^ j := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast few
    grw [Law.pr_exists_le_card_mul_const _ h, few, pow_add]
    exact le_of_eq (by field_simp)
  -- Sort the forms by their kernels in `K`.
  refine (Law.pr_mono _ (E' := fun V => ∃ K', ∃ F : ↥(rest ⊓ vanishing (T ⊕ N) K'),
    (F.1 ≠ 0 ∧ kernel F = K') ∧ VanishesOn F.1 V K)
    fun V ⟨F, mem, ne, h⟩ => ⟨kernel F, ⟨F, mem, vanishes F⟩, ⟨ne, rfl⟩, h⟩).trans ?_
  refine union card_submodule_le fun K' => union (natCard_eq_two_pow _).le fun ⟨F, mem⟩ => ?_
  by_cases h : F ≠ 0 ∧ kernel F = K'
  · obtain ⟨ne, rfl⟩ := h
    have few := stable _ (below F)
    have some : 0 < finrank F2 ↥(rest ⊓ vanishing (T ⊕ N) (kernel F)) :=
      finrank_pos_iff_exists_ne_zero.2 ⟨⟨F, mem⟩, by simpa using ne⟩
    rw [← dimension F, Nat.mul_add] at few
    have pos : 0 < rank F := Nat.pos_of_mul_pos_left (a := s) (by omega)
    refine (Law.pr_mono _ fun _ h => h.2).trans ((unlikely F).trans (one_div_pow_le_one_div_pow_of_le one_le_two ?_))
    calc _ ≤ s * rank F + rank F * (card O * card O + n) := add_le_add (by omega) (Nat.le_mul_of_pos_left _ pos)
      _ = rank F * (s + (card O * card O + n)) := by ring
      _ ≤ rank F * card T := by gcongr
  · exact (Law.pr_eq_zero _ fun _ both => h both.1).trans_le (by positivity)

/-! ## The lemma -/

section
variable [DecidableEq O]

/-- The restriction `E (V ⊗ I)` of `E` to the copies of the subspace. -/
def onSubspace (V : T → N → F2) (E : Matrix Y ((T ⊕ N) × O) F2) : Matrix Y (T × O) F2 :=
  E * frame V ⊗ₖ (1 : Matrix O O F2)

/-- `x` lies in the paper's space `𝒦*`: the image under `E` of the copy `x` is contained in that of the copies of `V`. -/
def Absorbed (E : Matrix Y ((T ⊕ N) × O) F2) (V : T → N → F2) (x : O → F2) : Prop :=
  ∀ i, ∃ c, onSubspace V E *ᵥ c = E.submatrix id (i, ·) *ᵥ x

/-- A row of `E`, read as a bilinear form. -/
def asForm : (N × O → F2) →ₗ[F2] Matrix N O F2 := (LinearEquiv.curry F2 F2 N O ≪≫ₗ ofLinearEquiv F2).toLinearMap

theorem vanishesOn_of_vecMul {E : Matrix Y ((T ⊕ N) × O) F2} {V : T → N → F2} {c : Y → F2}
    (h : c ᵥ* onSubspace V E = 0) (K : Submodule F2 (O → F2)) : VanishesOn (asForm (c ᵥ* E)) V K := by
  have zero : vec (asForm (c ᵥ* E))ᵀ ᵥ* frame V ⊗ₖ (1 : Matrix O O F2) = 0 := (vecMul_vecMul c E _).trans h
  rw [vec_vecMul_kronecker, vec_eq_zero_iff, transpose_one, Matrix.one_mul] at zero
  intro x _
  rw [vecMul_mulVec, zero, vecMul_zero]

/-- **Lemma 14.1.** Let `E` have rank at most `s / 2` per copy, and let `V` have a somewhat larger dimension than `s`.
Then half of the copies are absorbed, except with probability `2 ^ (-n)`. -/
theorem random_subspace (E : Matrix Y ((T ⊕ N) × O) F2) {s n : ℕ} (pos : 0 < s) (low : 2 * E.rank ≤ s * card O)
    (wide : s + (card O * card O + n) ≤ card T) :
    ∃ K : Submodule F2 (O → F2), card O ≤ 2 * finrank F2 K ∧
      ((unif (T → N → F2)).pr fun V => ¬∀ x ∈ K, Absorbed E V x) ≤ 1 / 2 ^ n := by
  have small : finrank F2 ((LinearMap.range Eᵀ.mulVecLin).map asForm) ≤ E.rank :=
    (Submodule.finrank_map_le _ _).trans (rank_transpose E).le
  obtain ⟨K, rest, half, spans, stable⟩ := exists_stable_subspace _ pos ((Nat.mul_le_mul_left 2 small).trans low)
  refine ⟨K, half, (Law.pr_mono _ fun V bad => ?_).trans (pr_exists_vanishesOn stable wide)⟩
  by_contra good
  refine bad fun x hx i => (exists_mulVec_eq_iff _ _).2 fun c zero => ?_
  obtain ⟨F₀, trivial : ∀ x ∈ K, F₀ *ᵥ x = 0, F, mem, sum⟩ := Submodule.mem_sup.1
    (spans (Submodule.mem_map_of_mem (f := asForm) (r := c ᵥ* E) (LinearMap.mem_range.2 ⟨c, mulVec_transpose E c⟩)))
  have same {x} (hx : x ∈ K) : asForm (c ᵥ* E) *ᵥ x = F *ᵥ x := by rw [← sum, add_mulVec, trivial x hx, zero_add]
  obtain rfl : F = 0 := not_not.1 fun ne => good ⟨F, mem, ne, fun x hx => same hx ▸ vanishesOn_of_vecMul zero K x hx⟩
  rw [dotProduct_mulVec]
  exact congrFun ((same hx).trans (zero_mulVec x)) i

end

/-- A random matrix with few rows maps a large subspace onto everything. -/
theorem pr_not_onto (K : Submodule F2 (O → F2)) {n : ℕ} (large : card H + n ≤ finrank F2 K) :
    ((unif (Matrix H O F2)).pr fun Ψ => ¬∀ b, ∃ x ∈ K, Ψ *ᵥ x = b) ≤ 1 / 2 ^ n := by
  classical
  have each (c : H → F2) : ((unif (Matrix H O F2)).pr fun Ψ => c ≠ 0 ∧ c ᵥ* Ψ ∈ K.perp) ≤ 1 / 2 ^ (card H + n) := by
    by_cases zero : c = 0
    · exact (Law.pr_eq_zero _ fun _ h => h.1 zero).trans_le (by positivity)
    · refine (Law.pr_mono _ fun _ h => h.2).trans ((pr_unif_comp (law_vecMul zero) (· ∈ K.perp)).trans_le ?_)
      rw [pr_mem_perp]
      exact one_div_pow_le_one_div_pow_of_le one_le_two large
  refine (Law.pr_mono _ fun Ψ bad => ?_).trans ((Law.pr_exists_le_card_mul_const _ each).trans_eq ?_)
  · obtain ⟨b, missed⟩ := not_forall.1 bad
    obtain ⟨c, perp, one⟩ := Submodule.exists_mem_perp_dotProduct_eq_one (S := K.map Ψ.mulVecLin) (v := b) missed
    refine ⟨c, by rintro rfl; simp at one, Submodule.mem_perp'.2 fun x hx => ?_⟩
    rw [← dotProduct_mulVec]
    exact Submodule.mem_perp'.1 perp _ ⟨x, hx, rfl⟩
  · rw [Fintype.card_fun, ZMod.card, pow_add]
    push_cast
    field_simp

end PlantedXor.IdentityFactor
