import RankBarrier.Restricted.Models
import Shared.LinearAlgebra.Growth

/-!
# Non-commutative and multilinear circuits (Section 7)

1. One product of two tuples of non-commutative forms has rank ratio `2e(n + 2) + 2m` (`rankRatioLE_wordProducts`).
2. So the recursion (7.1), which computes a single tuple of each degree, attains half of the rank
   (`Slots.rankRatioLE_outputs`).
3. The recursion has a small circuit in each of the three models (`Slots.derives_output`).

Here we choose the sizes, and amplify from half of the rank to nearly all of it.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial

/-- Sizes for the recursion that are large enough for its rank, and small enough for a circuit of size `(nd)^C`. -/
structure RecursionDesign (C n d : ℕ) where
  (m L : ℕ)
  [m_pos : NeZero m]
  slots : Slots m d L
  enough : Slots.Enough m n d L
  small : 2 * (recursionSize n d (monomialsOfDegree (Fin m) 4).card + 2) ≤ (n * d) ^ C

attribute [instance] RecursionDesign.m_pos

/-- The number `L` of products has to grow linearly with `m`, and the room for their factors grows quadratically. -/
theorem exists_recursionDesign : ∃ C₀, ∀ C ≥ C₀, ∀ n d, 1 ≤ n → 2 ≤ d → Nonempty (RecursionDesign C n d) := by
  have poly : Shared.PolyBounded fun N => 2 * (recursionSize N N ((2 ^ 18 * N ^ 9 + 3) ^ 4) + 2) := by
    unfold recursionSize
    fun_prop
  obtain ⟨C₀, bound⟩ := Shared.polyBounded_iff_le_pow.1 poly
  refine ⟨2 * C₀, fun C hC n d hn hd => ?_⟩
  have n_le : n ≤ n * d := Nat.le_mul_of_pos_right n (by omega)
  have d_le : d ≤ n * d := Nat.le_mul_of_pos_left d hn
  have le_pow : n * d ≤ (n * d) ^ 9 := Nat.le_self_pow (by omega) _
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 18 * (n * d) ^ 9 := ⟨_, rfl⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨slots⟩ : Nonempty (Slots m d (1024 * (n * d) ^ 8 * (3 * m))) := Packing.nonempty <|
    calc _ = 12 * ((d + 1) * (1024 * (n * d) ^ 8 * (3 * m) * 2)) := by simp
      _ ≤ 12 * (2 * (n * d) * (1024 * (n * d) ^ 8 * (3 * m) * 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 147456 * (n * d) ^ 9 * m := by ring
      _ ≤ (m + 2) * (m + 3) := Nat.mul_le_mul (by omega) (by omega)
  have entries : (monomialsOfDegree (Fin m) 4).card ≤ (2 ^ 18 * (n * d) ^ 9 + 3) ^ 4 := by
    rw [card_monomialsOfDegree, Fintype.card_fin, ← hm]
    exact Nat.choose_le_pow _ _
  have power : (n * d + 2) ^ C₀ ≤ (n * d) ^ C :=
    calc _ ≤ ((n * d) ^ 2) ^ C₀ := Nat.pow_le_pow_left (by linarith [Nat.mul_le_mul_left (n * d) (hd.trans d_le)]) _
      _ ≤ _ := pow_mul (n * d) 2 C₀ ▸ Nat.pow_le_pow_right (by omega) hC
  refine ⟨m, _, slots, Nat.mul_le_mul (by gcongr) (by linarith), le_trans ?_ ((bound (n * d)).trans power)⟩
  unfold recursionSize
  gcongr

namespace RecursionDesign

variable {F ι T : Type} [Field F] [AddMonoid ι] [Grades T] {C n d a : ℕ} {δ : ℝ} (D : RecursionDesign C n d)
  {x : ℕ → Fin n → AddMonoidAlgebra F ι} {grade : ℕ → ℕ → T} {S : Set (T × AddMonoidAlgebra F ι)}

variable (x) in
/-- The outputs of the recursion, placed on the values `x`. -/
def cone : Set (AddMonoidAlgebra F ι) := place x 0 '' D.slots.outputs F n

theorem cone_subset (hd : 2 ≤ d) : D.cone x ⊆ (wordSpace F n d).map (place x 0) :=
  Set.image_mono (D.slots.outputs_subset (by omega))

/-- A sum of `2κ` outputs takes at most `κ (nd)^C` gates. -/
theorem derives_sums (placement : IsPlacement x d grade S) (hd : 2 ≤ d) {κ : ℝ} (hκ : 1 ≤ κ) {f : AddMonoidAlgebra F ι}
    (hf : f ∈ sums (κ * 2) (D.cone x)) : ∃ s : ℕ, s ≤ κ * (n * d) ^ C ∧ Derives F s S {(grade 0 d, f)} := by
  obtain ⟨s, le, derives⟩ := Derives.sums (by linarith)
    (Set.forall_mem_image.2 fun _ => D.slots.derives_output placement (by omega)) hf
  refine ⟨s, le.trans ?_, derives⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast D.small) (by linarith)

variable [Infinite F]

/-- **Proposition 7.3,** in any model whose polynomials are the placed forms of degree `d`. -/
theorem isEasyCone (placement : IsPlacement x d grade S) (st : Statements.Standing n d a δ)
    {W : Set (AddMonoidAlgebra F ι)} (hW : W = (wordSpace F n d).map (place x 0)) {Easy : AddMonoidAlgebra F ι → Prop}
    (easy : ∀ {s : ℕ} {f}, Derives F s S {(grade 0 d, f)} → s ≤ kappa F a δ * (n * d) ^ C → Easy f) :
    IsEasyCone a δ W Easy (D.cone x) 2 := by
  subst hW
  exact {
    subspace := ⟨_, inferInstance, rfl⟩
    isCone := D.slots.isCone_outputs.image _
    subset := D.cone_subset st.two_le_d
    one_le := one_le_two
    ratio := (D.slots.rankRatioLE_outputs D.enough (Nat.zero_lt_of_lt st.two_le_d)).image _
    easy := fun _ hf =>
      let ⟨_, le, derives⟩ := D.derives_sums placement st.two_le_d
        (by linarith [four_le_kappa (F := F) st.a_pos st.δ_pos st.δ_lt_one]) hf
      easy derives le }

theorem isEasyCone_nc (st : Statements.Standing n d a δ) :
    IsEasyCone a δ (ncForms n d F) (HasNCCircuit (kappa F a δ * (n * d) ^ C)) (D.cone fun _ => ncX) 2 :=
  D.isEasyCone isPlacement_ncX st ncForms_eq_map Derives.hasNCCircuit

theorem isEasyCone_setMultilinear (st : Statements.Standing n d a δ) :
    IsEasyCone a δ (setMultilinearForms n d F) (HasSetMultilinearCircuit (kappa F a δ * (n * d) ^ C))
      (D.cone (byPosition (setVariable F))) 2 :=
  D.isEasyCone (isPlacement_byPosition _) st setMultilinearForms_eq_map Derives.hasSetMultilinearCircuit

theorem isEasyCone_multilinear (D : RecursionDesign C 2 d) (st : Statements.Standing n d a δ) :
    IsEasyCone a δ (multilinearPolynomials d F) (HasMultilinearCircuit (kappa F a δ * (2 * d) ^ C))
      (D.cone (byPosition (oneOrVariable F))) 2 :=
  D.isEasyCone (isPlacement_byPosition _) { st with n_pos := one_le_two } multilinearPolynomials_eq_map
    Derives.hasMultilinearCircuit

end RecursionDesign

/-- **Theorem 7.1.** -/
theorem restricted_circuits : Statements.RestrictedCircuits := by
  obtain ⟨C, design⟩ := exists_recursionDesign
  refine ⟨C, fun F _ _ n d a δ st => ?_⟩
  obtain ⟨D⟩ := design C le_rfl n d st.n_pos st.two_le_d
  obtain ⟨D₂⟩ := design C le_rfl 2 d one_le_two st.two_le_d
  exact ⟨(D.isEasyCone_nc st).barrier st.a_pos st.δ_pos st.δ_lt_one,
    (D.isEasyCone_setMultilinear st).barrier st.a_pos st.δ_pos st.δ_lt_one,
    (D₂.isEasyCone_multilinear st).barrier st.a_pos st.δ_pos st.δ_lt_one⟩

end RankBarrier
