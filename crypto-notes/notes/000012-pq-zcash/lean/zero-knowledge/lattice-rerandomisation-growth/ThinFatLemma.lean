import Mathlib
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
/-! The thin-or-fat lemma (Lemma 14), a fact of linear algebra. Matrices are families of columns ι → E (E = K^m, |ι| = t). -/
open Module
namespace ThinFatColumns
variable {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- a ↦ ep ⊗ a, the matrix whose column j is a j • ep. -/
def tens (ep : E) : (ι → K) →ₗ[K] (ι → E) where
  toFun a := fun j => a j • ep
  map_add' a b := by funext j; simp [add_smul]
  map_smul' c a := by funext j; simp [mul_smul]

/-- M ↦ M e_j. -/
def pr (j : ι) : (ι → E) →ₗ[K] E where
  toFun M := M j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Z = {a : ep ⊗ a ∈ V}. -/
def Z (V : Submodule K (ι → E)) (ep : E) : Submodule K (ι → K) := V.comap (tens ep)
/-- The column space V e_j. -/
def col (V : Submodule K (ι → E)) (j : ι) : Submodule K E := V.map (pr j : (ι → E) →ₗ[K] E)
/-- {M ∈ V : M e_j = 0}. -/
def cut (V : Submodule K (ι → E)) (j : ι) : Submodule K (ι → E) :=
  V ⊓ LinearMap.ker (pr j : (ι → E) →ₗ[K] E)

/-- k steps of the loop "while some column space has dim ≥ n0, pass to {M : M e_j = 0}",
with any choice of j at each step. It reads V and n0 only, not ep. -/
inductive Run (n0 : ℕ) : Submodule K (ι → E) → Submodule K (ι → E) → ℕ → Prop
  | stop (V : Submodule K (ι → E)) : Run n0 V V 0
  | step {V V' : Submodule K (ι → E)} {k : ℕ} (j : ι) :
      n0 ≤ finrank K (col V j) → Run n0 (cut V j) V' k → Run n0 V V' (k + 1)

lemma rank_split {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [FiniteDimensional K A] (V : Submodule K A) (f : A →ₗ[K] B) :
    finrank K (V.map f) + finrank K (V ⊓ LinearMap.ker f : Submodule K A) = finrank K V := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

variable [Fintype ι] [FiniteDimensional K E]

lemma cut_rank (V : Submodule K (ι → E)) (j : ι) :
    finrank K (col V j) + finrank K (cut V j) = finrank K V := rank_split V (pr j)

omit [FiniteDimensional K E] in
lemma Z_cut (V : Submodule K (ι → E)) (ep : E) (j : ι) :
    finrank K (Z V ep) ≤ finrank K (Z (cut V j) ep) + 1 := by
  have h := rank_split (Z V ep) (pr j : (ι → K) →ₗ[K] K)
  have h1 : finrank K ((Z V ep).map (pr j : (ι → K) →ₗ[K] K)) ≤ 1 := by
    have := Submodule.finrank_le ((Z V ep).map (pr j : (ι → K) →ₗ[K] K))
    rwa [Module.finrank_self] at this
  have h2 : (Z V ep ⊓ LinearMap.ker (pr j : (ι → K) →ₗ[K] K)) ≤ Z (cut V j) ep := by
    intro a ha
    obtain ⟨ha, hj⟩ := Submodule.mem_inf.mp ha
    have hj' : a j = 0 := LinearMap.mem_ker.mp hj
    refine Submodule.mem_comap.mpr (Submodule.mem_inf.mpr ⟨ha, LinearMap.mem_ker.mpr ?_⟩)
    show a j • ep = 0
    rw [hj', zero_smul]
  have h3 := Submodule.finrank_mono h2
  omega

lemma run_inv {n0 k : ℕ} {V V' : Submodule K (ι → E)} (h : Run n0 V V' k) (ep : E) :
    finrank K V' + k * n0 ≤ finrank K V ∧ finrank K (Z V ep) ≤ finrank K (Z V' ep) + k := by
  induction h with
  | stop V => simp
  | @step V V' k j hj _ ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := cut_rank V j
    have h4 := Z_cut V ep j
    refine ⟨?_, by omega⟩
    rw [add_mul, one_mul]
    omega

/-- The loop stops, with every column space of dimension < n0. -/
theorem run_exists {n0 : ℕ} (hn : 0 < n0) (V : Submodule K (ι → E)) :
    ∃ V' k, Run n0 V V' k ∧ ∀ j, finrank K (col V' j) < n0 := by
  have aux : ∀ d : ℕ, ∀ V : Submodule K (ι → E), finrank K V = d →
      ∃ V' k, Run n0 V V' k ∧ ∀ j, finrank K (col V' j) < n0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro V hd
      by_cases h : ∀ j, finrank K (col V j) < n0
      · exact ⟨V, 0, Run.stop V, h⟩
      · obtain ⟨j, hj⟩ := not_forall.mp h
        have hj' : n0 ≤ finrank K (col V j) := not_lt.mp hj
        have h3 := cut_rank V j
        obtain ⟨V', k, hr, hc⟩ := ih (finrank K (cut V j)) (by omega) (cut V j) rfl
        exact ⟨V', k + 1, Run.step j hj' hr, hc⟩
  exact aux _ V rfl

/-- If dim V ≤ L < b n0, b = dim Z(V, ep), every run has at most b-1 steps, and ep lies in a column space of its last space. -/
theorem thin_fat_run {n0 L k : ℕ} {V V' : Submodule K (ι → E)} (h : Run n0 V V' k) (ep : E)
    (hL : finrank K V ≤ L) (hb : L < finrank K (Z V ep) * n0) :
    k + 1 ≤ finrank K (Z V ep) ∧ ∃ j, ep ∈ col V' j := by
  obtain ⟨h1, h2⟩ := run_inv h ep
  have hk : k < finrank K (Z V ep) := by
    have h5 : k * n0 < finrank K (Z V ep) * n0 :=
      lt_of_le_of_lt (((Nat.le_add_left _ _).trans h1).trans hL) hb
    exact lt_of_mul_lt_mul_right h5 (Nat.zero_le _)
  refine ⟨hk, ?_⟩
  have hpos : 0 < finrank K (Z V' ep) := by omega
  have hne : Z V' ep ≠ ⊥ := by
    intro h0
    rw [h0] at hpos
    simp at hpos
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha0
  have hj' : a j ≠ 0 := hj
  refine ⟨j, ?_⟩
  have hm : a j • ep ∈ col V' j := Submodule.mem_map.mpr ⟨tens ep a, ha, rfl⟩
  have h6 := (col V' j).smul_mem (a j)⁻¹ hm
  rwa [smul_smul, inv_mul_cancel₀ hj', one_smul] at h6

/-- Lemma 14. The t column spaces at the end of the loop have dimension < n0 and depend only on
(V, n0). Every ep with dim V ≤ L < b n0, b = dim Z(V, ep), lies in one of them. -/
theorem thin_fat {n0 : ℕ} (hn : 0 < n0) (V : Submodule K (ι → E)) :
    ∃ V' k, Run n0 V V' k ∧ (∀ j, finrank K (col V' j) < n0) ∧
      ∀ (ep : E) (L : ℕ), finrank K V ≤ L → L < finrank K (Z V ep) * n0 → ∃ j, ep ∈ col V' j := by
  obtain ⟨V', k, hr, hc⟩ := run_exists hn V
  exact ⟨V', k, hr, hc, fun ep L hL hb => (thin_fat_run hr ep hL hb).2⟩

/-- The lemma fails at L = b n0: with V everything and t = m = b = n0 = L = 1, no thin subspaces hold every such ep. -/
theorem tight : ¬ ∃ U : Fin 1 → Submodule ℚ ℚ, (∀ j, finrank ℚ (U j) < 1) ∧ ∀ ep : ℚ,
    finrank ℚ (⊤ : Submodule ℚ (Fin 1 → ℚ)) ≤ finrank ℚ (Z (⊤ : Submodule ℚ (Fin 1 → ℚ)) ep) * 1 →
      ∃ j, ep ∈ U j := by
  rintro ⟨U, hU, h⟩
  have hZ : Z (⊤ : Submodule ℚ (Fin 1 → ℚ)) (1 : ℚ) = ⊤ := Submodule.comap_top _
  obtain ⟨j, hj⟩ := h 1 (by rw [hZ, mul_one])
  have h0 : U j = ⊥ := Submodule.finrank_eq_zero.mp (by have := hU j; omega)
  rw [h0] at hj
  simp at hj

/-- V = {M : second entry of column 1 is 0} in (ℚ²)², dim 3; column 0 is fat. -/
def Vx : Submodule ℚ (Fin 2 → ℚ × ℚ) :=
  LinearMap.ker ((LinearMap.snd ℚ ℚ ℚ).comp (pr (1 : Fin 2) : (Fin 2 → ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ))

/-- thin_fat applied with m = t = b = n0 = 2, L = 3: ep = (1,0) lands in a proper subspace. -/
theorem instance_proper : finrank ℚ Vx ≤ 3 ∧ 3 < finrank ℚ (Z Vx ((1, 0) : ℚ × ℚ)) * 2 ∧ ∃ V' k, Run 2 Vx V' k ∧
    (∀ j, finrank ℚ (col V' j) < finrank ℚ (ℚ × ℚ)) ∧ ∃ j, ((1, 0) : ℚ × ℚ) ∈ col V' j := by
  obtain ⟨V', k, hr, hc, h⟩ := thin_fat (by norm_num : 0 < 2) Vx
  have hne : Vx ≠ ⊤ := by
    intro h0
    have h1 : (fun _ => ((0, 1) : ℚ × ℚ)) ∈ Vx := by rw [h0]; exact Submodule.mem_top
    have h2 : (1 : ℚ) = 0 := LinearMap.mem_ker.mp h1
    exact one_ne_zero h2
  have h4 : finrank ℚ (Fin 2 → ℚ × ℚ) = 4 := by
    rw [Module.finrank_pi_fintype]; simp
  have hL : finrank ℚ Vx < finrank ℚ (Fin 2 → ℚ × ℚ) := by
    exact Submodule.finrank_lt hne
  have hZ : Z Vx ((1, 0) : ℚ × ℚ) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine Submodule.mem_comap.mpr (LinearMap.mem_ker.mpr ?_)
    show (a 1 • ((1, 0) : ℚ × ℚ)).2 = 0
    simp
  have hb : 3 < finrank ℚ (Z Vx ((1, 0) : ℚ × ℚ)) * 2 := by rw [hZ, finrank_top]; simp
  refine ⟨by omega, hb, V', k, hr, fun j => ?_, h (1, 0) 3 (by omega) hb⟩
  have h5 : finrank ℚ (ℚ × ℚ) = 2 := by simp
  rw [h5]
  exact hc j

end ThinFatColumns
#print axioms ThinFatColumns.instance_proper
#print axioms ThinFatColumns.run_exists
#print axioms ThinFatColumns.thin_fat_run
#print axioms ThinFatColumns.thin_fat
#print axioms ThinFatColumns.tight
