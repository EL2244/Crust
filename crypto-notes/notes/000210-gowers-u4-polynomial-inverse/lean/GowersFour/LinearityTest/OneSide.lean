import GowersFour.Background.Averages
import GowersFour.LinearityTest.RankModulo
/-!
# One side of the matrices (Section 7.2)

Think of `X a b` as the column space of the discrepancy `φ a - φ b - φ (a - b)`. We blame the point `a` for the columns
that recur as `b` varies, and set aside the directions that are popular among all points. After that, the spaces at
independent points are nearly disjoint, and this lets us prescribe a linear map on three column spaces at once.
-/

noncomputable section

open BigOperators Finset Matrix

namespace GowersFour

variable {F G E : Type} [Field F] [AddCommGroup G] [Fintype G] [AddCommGroup E] [Module F E] [Finite E]

/-- **The recurring parts** (Lemma 7.3(b)). They minimize what stays unabsorbed, plus a charge of `ε` per dimension.
So the spaces through a third point `c` have little left to absorb. -/
theorem exists_recurring (X : G → G → Submodule F E) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ own : G → Submodule F E, own.Even ∧ ε * (𝔼 a, dim (own a)) ≤ 𝔼 a, 𝔼 b, dim (X a b) ∧
      𝔼 a, 𝔼 b, 𝔼 c, overlap (X a b) (X a c ⊔ X b c) (own a ⊔ own b) ≤ 2 * ε * 𝔼 a, 𝔼 b, dim (X a b) := by
  obtain ⟨own, even, best⟩ := Set.exists_min_image {own : G → Submodule F E | own.Even}
    (fun own => (𝔼 a, 𝔼 b, condDim (X a b) (own a ⊔ own b)) + ε * 𝔼 a, dim (own a)) (Set.toFinite _)
    ⟨fun _ => ⊥, fun _ => rfl⟩
  refine ⟨own, even, ?_, ?_⟩
  · have zero := best (fun _ => ⊥) fun _ => rfl
    have : 0 ≤ 𝔼 a, 𝔼 b, condDim (X a b) (own a ⊔ own b) :=
      expect_nonneg fun a _ => expect_nonneg fun b _ => condDim_nonneg _ _
    simp only [sup_bot_eq, condDim_bot, dim_bot, Fintype.expect_const] at zero
    linarith
  have each (c : G) : 𝔼 a, 𝔼 b, overlap (X a b) (X a c ⊔ X b c) (own a ⊔ own b) ≤ 2 * ε * 𝔼 a, dim (X a c) := by
    let more (a : G) := own a ⊔ (X a c ⊔ X (-a) c)
    have better := best more fun a => by simp only [more, even a, neg_neg, sup_comm (X a c)]
    have gain : 𝔼 a, 𝔼 b, condDim (X a b) (more a ⊔ more b) ≤
        𝔼 a, 𝔼 b, condDim (X a b) (X a c ⊔ X b c ⊔ (own a ⊔ own b)) :=
      expect_le_expect fun a _ => expect_le_expect fun b _ => by dsimp only [more]; exact condDim_mono _ _ _ _
    have charge : 𝔼 a, dim (more a) ≤ 𝔼 a, (dim (own a) + (dim (X a c) + dim (X (-a) c))) :=
      expect_le_expect fun a _ => (dim_sup_le _ _).trans (add_le_add le_rfl (dim_sup_le _ _))
    rw [expect_add_distrib, expect_add_distrib, mean_neg fun a => dim (X a c)] at charge
    simp only [overlap, expect_sub_distrib]
    linarith [mul_le_mul_of_nonneg_left charge hε]
  calc _ = 𝔼 c, 𝔼 a, 𝔼 b, overlap (X a b) (X a c ⊔ X b c) (own a ⊔ own b) :=
        (expect_congr rfl fun a _ => expect_comm _ _ _).trans (expect_comm _ _ _)
    _ ≤ 𝔼 c, 2 * ε * 𝔼 a, dim (X a c) := expect_le_expect fun c _ => each c
    _ = _ := by rw [← mul_expect, expect_comm]

/-- **The popular directions** (Lemma 7.3(c)). Modulo one subspace, independent random subspaces nearly miss each
other. -/
theorem exists_popular (A : G → Submodule F E) (W : G → G → Submodule F E) {η : ℝ} (hη : 0 ≤ η) :
    ∃ P : Submodule F E, η * dim P ≤ 𝔼 b, 𝔼 c, dim (W b c) ∧
      𝔼 a, 𝔼 b, 𝔼 c, overlap (A a) (W b c) P ≤ η * 𝔼 a, dim (A a) := by
  obtain ⟨P, best⟩ := Finite.exists_min fun P : Submodule F E => (𝔼 b, 𝔼 c, condDim (W b c) P) + η * dim P
  refine ⟨P, ?_, ?_⟩
  · have zero := best ⊥
    have : 0 ≤ 𝔼 b, 𝔼 c, condDim (W b c) P := expect_nonneg fun b _ => expect_nonneg fun c _ => condDim_nonneg _ _
    simp only [condDim_bot, dim_bot] at zero
    linarith
  · rw [mul_expect]
    refine expect_le_expect fun a _ => ?_
    simp only [overlap_comm (A a)]
    simp only [overlap, expect_sub_distrib]
    linarith [best (A a ⊔ P), mul_le_mul_of_nonneg_left (dim_sup_le (A a) P) hη]

omit [Finite E] in
/-- The map `σ` of (7.4), which cuts `A + C` down to `A`. -/
theorem exists_cut (A C : Submodule F E) : ∃ σ : E →ₗ[F] E, (∀ v, σ v ∈ A) ∧ ∀ v ∈ A ⊔ C, v - σ v ∈ C := by
  obtain ⟨σ, h⟩ := exists_linear_selection (C.comap (LinearMap.fst F E A - A.subtype ∘ₗ LinearMap.snd F E A))
  refine ⟨A.subtype ∘ₗ σ, fun v => (σ v).2, fun v hv => ?_⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
  exact h (a + c) ⟨a, ha⟩ (by simpa using hc)

/-- **Gluing** (Lemma 7.4). One map is the identity on `U`, is `σ` on `V` and vanishes on `W`, modulo a subspace `K`.
Beyond `B + P`, this subspace is as small as the overlaps that `A`, `B` and `C` do not explain. -/
theorem exists_glue (U V W A B C P : Submodule F E) (σ : E →ₗ[F] E) (mem : ∀ v, σ v ∈ A)
    (cut : ∀ v ∈ A ⊔ C, v - σ v ∈ C) :
    ∃ (K : Submodule F E) (π : E →ₗ[F] E), (∀ u ∈ U, ∀ v ∈ V, ∀ w ∈ W, π (u + v + w) - (u + σ v) ∈ K) ∧
      condDim K (B ⊔ P) ≤ overlap U (V ⊔ W) (A ⊔ B) + overlap V (U ⊔ W) (A ⊔ C) + overlap A (B ⊔ C ⊔ W) P := by
  let first := LinearMap.fst F E (E × E)
  let second := LinearMap.fst F E E ∘ₗ LinearMap.snd F E (E × E)
  let total := first + second + LinearMap.snd F E E ∘ₗ LinearMap.snd F E (E × E)
  let wanted := first + σ ∘ₗ second
  -- `R` is the space of relations `u + v + w = 0`, and `K` holds the values that they would force on `π 0`.
  let R := U.prod (V.prod W) ⊓ LinearMap.ker total
  obtain ⟨π, hπ⟩ := exists_linear_selection ((U.prod (V.prod W)).map (total.prod wanted))
  refine ⟨R.map wanted, π, fun u hu v hv w hw => ?_, ?_⟩
  · have ht : (u, v, w) ∈ U.prod (V.prod W) := ⟨hu, hv, hw⟩
    obtain ⟨t, ht', e⟩ := hπ (total (u, v, w)) (wanted (u, v, w)) ⟨_, ht, rfl⟩
    exact ⟨t - (u, v, w), ⟨Submodule.sub_mem _ ht' ht, (map_sub total _ _).trans (sub_eq_zero.2 (congrArg Prod.fst e))⟩,
      (map_sub wanted _ _).trans (congrArg (·.2 - _) e)⟩
  -- Nearly every relation has `u ∈ A + B` and `v ∈ A + C`.
  have mostU : condDim (R.map first) (A ⊔ B) ≤ condDim (U ⊓ (V ⊔ W)) (A ⊔ B) := by
    refine condDim_mono _ _ _ _ (le_sup_of_le_left ?_)
    rintro _ ⟨⟨u, v, w⟩, ⟨⟨hu, hv, hw⟩, (sum : u + v + w = 0)⟩, rfl⟩
    exact ⟨hu, Submodule.mem_sup.2 ⟨-v, V.neg_mem hv, -w, W.neg_mem hw, show -v + -w = u by grind⟩⟩
  have mostV : condDim (R.map second) (A ⊔ C) ≤ condDim (V ⊓ (U ⊔ W)) (A ⊔ C) := by
    refine condDim_mono _ _ _ _ (le_sup_of_le_left ?_)
    rintro _ ⟨⟨u, v, w⟩, ⟨⟨hu, hv, hw⟩, (sum : u + v + w = 0)⟩, rfl⟩
    exact ⟨hv, Submodule.mem_sup.2 ⟨-u, U.neg_mem hu, -w, W.neg_mem hw, show -u + -w = v by grind⟩⟩
  -- For such a relation, `u + σ v` lies in `B` plus the part of `A` that meets `B + C + W`.
  have typical : R ⊓ (A ⊔ B).comap first ⊓ (R ⊓ (A ⊔ C).comap second) ≤ R ⊓ (A ⊓ (B ⊔ C ⊔ W) ⊔ B).comap wanted := by
    rintro ⟨u, v, w⟩ ⟨⟨hR, (hu : u ∈ A ⊔ B)⟩, -, (hv : v ∈ A ⊔ C)⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
    have sum : a + b + v + w = 0 := hR.2
    have other : a + σ v ∈ B ⊔ C ⊔ W := by
      rw [show a + σ v = -(b + (v - σ v) + w) by grind]
      exact Submodule.neg_mem _ (Submodule.add_mem_sup (Submodule.add_mem_sup hb (cut v hv)) hR.1.2.2)
    exact ⟨hR, Submodule.mem_sup.2 ⟨a + σ v, ⟨A.add_mem ha (mem v), other⟩, b, hb, add_right_comm _ _ _⟩⟩
  have split := condDim_triangle (R.map wanted) (A ⊓ (B ⊔ C ⊔ W) ⊔ B) (B ⊔ P)
  rw [condDim_map wanted R (_ ⊔ B), condDim_eq_sub R] at split
  rw [condDim_map, condDim_eq_sub R] at mostU mostV
  linarith [dim_mono _ _ typical, dim_sup_add_dim_inf (R ⊓ (A ⊔ B).comap first) (R ⊓ (A ⊔ C).comap second),
    dim_mono (R ⊓ (A ⊔ B).comap first ⊔ R ⊓ (A ⊔ C).comap second) R,
    condDim_mono (A ⊓ (B ⊔ C ⊔ W) ⊔ B) (B ⊔ P) (A ⊓ (B ⊔ C ⊔ W)) P, condDim_inf_le_overlap U (V ⊔ W) (A ⊔ B),
    condDim_inf_le_overlap V (U ⊔ W) (A ⊔ C), condDim_inf_le_overlap A (B ⊔ C ⊔ W) P]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- What Lemmas 7.3 and 7.4 provide, with `ε = 1/60`, on the column side of matrices `D a b` of average rank `ρ`. -/
structure Side (D : G → G → Matrix ι κ F) (ρ : ℝ) where
  /-- `X_a`, the columns for which the point `a` is blamed. -/
  own : G → Submodule F (ι → F)
  /-- `X_*`, the popular directions. -/
  popular : Submodule F (ι → F)
  /-- `σ_{a,c}`, which keeps the columns of `a` and erases those of `c`. -/
  cut : G → G → Matrix ι ι F
  /-- `K(a, b, c)`, the columns that are lost in gluing. -/
  lost : G → G → G → Submodule F (ι → F)
  own_neg : own.Even
  cols_cut : ∀ a c, cols (cut a c) ≤ own a
  dim_own : 𝔼 a, dim (own a) ≤ 60 * ρ
  dim_popular : dim popular ≤ 121 * 60 ^ 2 * ρ
  dim_lost : 𝔼 a, 𝔼 b, 𝔼 c, condDim (lost a b c) (own b ⊔ popular) ≤ 5 / 60 * ρ
  nearly_disjoint : 𝔼 a, 𝔼 b, overlap (own a) (own b) popular ≤ 1 / 60 * ρ
  glue : ∀ a b c, ∃ π : Matrix ι ι F,
    π * D a b = eraser (lost a b c) * D a b ∧ π * D a c = eraser (lost a b c) * cut a c * D a c ∧ π * D b c = 0

theorem exists_side [Finite F] (D : G → G → Matrix ι κ F) (antisymm : ∀ a b, D b a = -D a b) :
    Nonempty (Side D (𝔼 a, 𝔼 b, ((D a b).rank : ℝ))) := by
  classical
  let X (a b : G) := cols (D a b)
  have symm (a b : G) : X a b = X b a := by simp only [X, antisymm a b, cols_neg]
  obtain ⟨own, even, small, recurring⟩ := exists_recurring X (ε := 1 / 60) (by norm_num)
  obtain ⟨P, smallP, apart⟩ := exists_popular own (fun b c => own b ⊔ own c ⊔ X b c) (η := 1 / 60 ^ 2) (by norm_num)
  choose σ mem cut using fun a c => exists_cut (own a) (own c)
  choose K π glue smallK using fun a b c =>
    exists_glue (X a b) (X a c) (X b c) (own a) (own b) (own c) P (σ a c) (mem a c) (cut a c)
  show Nonempty (Side D (𝔼 a, 𝔼 b, dim (X a b)))
  refine ⟨⟨own, P, fun a c => LinearMap.toMatrix' (σ a c), K, even, fun a c => cols_le_iff.2 fun v => ?_, by linarith,
    ?_, ?_, ?_, fun a b c => ?_⟩⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact mem a c v
  · have : 𝔼 b, 𝔼 c, dim (own b ⊔ own c ⊔ X b c) ≤ 𝔼 b, 𝔼 c, (dim (own b) + dim (own c) + dim (X b c)) :=
      expect_le_expect fun b _ => expect_le_expect fun c _ => (dim_sup_le _ _).trans (add_le_add (dim_sup_le _ _) le_rfl)
    simp only [expect_add_distrib, Fintype.expect_const] at this
    linarith
  · have total := univ.expect_le_expect fun a _ => univ.expect_le_expect fun b _ =>
      univ.expect_le_expect fun c _ => smallK a b c
    have swap : 𝔼 a, 𝔼 b, 𝔼 c, overlap (X a c) (X a b ⊔ X b c) (own a ⊔ own c) =
        𝔼 a, 𝔼 b, 𝔼 c, overlap (X a b) (X a c ⊔ X b c) (own a ⊔ own b) :=
      expect_congr rfl fun a _ => (expect_comm _ _ _).trans
        (expect_congr rfl fun b _ => expect_congr rfl fun c _ => by rw [symm c b])
    simp only [expect_add_distrib] at total
    linarith
  · have : 𝔼 a, 𝔼 b, overlap (own a) (own b) P ≤ 𝔼 a, 𝔼 b, 𝔼 c, overlap (own a) (own b ⊔ own c ⊔ X b c) P :=
      expect_le_expect fun a _ => expect_le_expect fun b _ => le_expect univ_nonempty fun c _ => overlap_mono _ _ _ _
    linarith
  · have agree (x y z : κ → F) := eraser_mulVec_eq_zero.2
      (glue a b c _ (mulVec_mem_cols _ x) _ (mulVec_mem_cols _ y) _ (mulVec_mem_cols _ z))
    simp only [mulVec_sub, sub_eq_zero] at agree
    refine ⟨eraser (K a b c) * LinearMap.toMatrix' (π a b c), ?_, ?_, ?_⟩ <;> refine ext_iff_mulVec.2 fun v => ?_ <;>
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    · simpa using agree v 0 0
    · simpa using agree 0 v 0
    · simpa using agree 0 0 v

end GowersFour
