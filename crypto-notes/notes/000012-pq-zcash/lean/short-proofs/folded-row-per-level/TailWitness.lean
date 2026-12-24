import TailTheorem
import FoldTower.SamplesStrataCells
import LayoutProtocol.HonestLayout
/-! The hypotheses of HL hold together at the five pairs of levels, with uniform points, a bijective
layout of G, and the point rounds (merging term included) at 132 bits after grinding. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace JoinedRowChecks
open PolyMultLevels FoldTowerTests FoldedRowStep
set_option maxRecDepth 100000

/-- (level with step H, last level, log2 of w μ₁). -/
def pairsHL : List (HRow × LRow × ℕ) := [(rowsH[0], rowsL[0], 9), (rowsH[1], rowsL[1], 9),
  (rowsH[19], rowsL[2], 9), (rowsH[20], rowsL[3], 9), (rowsH[21], rowsL[4], 9)]

theorem pairs_fit : ∀ a ∈ pairsHL, a.1 ∈ rowsH ∧ a.2.1 ∈ rowsL ∧ a.2.1.w * a.2.1.μ = 2 ^ a.2.2 ∧
    a.1.N = 2 ^ a.2.2 * a.2.1.k₀ ∧ 1 ≤ a.2.1.μ ∧ 1 ≤ a.2.1.k₀ ∧ a.2.1.n ≤ 2 ^ 64 := by
  simp [pairsHL, rowsH, rowsL]

/-- The label of the test of H3, with its merging term, reaches 132 bits at all 22 levels. -/
theorem points_with_merge : ∀ x ∈ rowsH, ((1 + x.n / 2 ^ 64 : ℚ) ^ x.t * ((x.As - 1 : ℕ) / x.n : ℚ) ^ x.t +
    (x.t + 7 : ℕ) / 2 ^ 192) / 2 ^ x.g ≤ 1 / 2 ^ 132 := by decide +kernel

lemma cov_uniform {B : Type} {Dom : Finset B} {t A : ℕ} (S : Finset Dom) (h : #S < A) :
    Pr (fun q : Fin t → Dom => ∀ s, q s ∈ S) ≤ ((((A - 1 : ℕ) : ℝ≥0) / #Dom) ^ t : ℝ≥0) := by
  refine (spread_uniform t S).trans ?_
  have : #S ≤ A - 1 := by omega
  rw [Fintype.card_coe, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]; gcongr

lemma cov_uniform₁ {B : Type} {Dom : Finset B} {t A : ℕ} (S : Finset B) (h : #S < A) :
    ClaimLayer.Pr (fun q : Fin t → Dom => ∀ s, (q s : B) ∈ S) ≤ (((A - 1 : ℕ) : ℝ) / #Dom) ^ t := by
  have h' : #{x : Dom | (x : B) ∈ S} < A := lt_of_le_of_lt
    (card_le_card_of_injOn (fun x => (x : B)) (fun x hx => by simpa using hx) Subtype.val_injective.injOn) h
  have := cov_uniform (t := t) _ h'
  rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast] at this
  refine le_trans (le_of_eq ?_) this
  simp only [ClaimLayer.Pr, Pr, mem_filter, mem_univ, true_and]

/-- Entry b holds the coefficients of G at the positions e b + 2^n p. -/
noncomputable def cellX (B : Type) [Field B] (n : ℕ) (b : Fin n → Bool) : B[X] →ₗ[B] B[X] :=
  LinearMap.mulLeft B (X ^ (Fintype.equivFinOfCardEq (α := Fin n → Bool) (n := 2 ^ n) (by simp) b : ℕ)) ∘ₗ
    (expand B (2 ^ n)).toLinearMap

lemma cellX_deg {B : Type} [Field B] {n k : ℕ} (hk : 1 ≤ k) (T : (Fin n → Bool) → B[X]) (h : ∀ b, (T b).degree < k) :
    (∑ b, cellX B n b (T b)).degree < (2 ^ n * k : ℕ) := by
  refine deg_sum_lt _ fun b _ => ?_
  have h1 := (Fintype.equivFinOfCardEq (α := Fin n → Bool) (n := 2 ^ n) (by simp) b).2
  have h2 : (T b).natDegree ≤ k - 1 := by
    by_cases e : T b = 0
    · simp [e]
    · have := (natDegree_lt_iff_degree_lt e).2 (h b); omega
  have h3 : (cellX B n b (T b)).natDegree < 2 ^ n * k := by
    simp only [cellX, LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    refine natDegree_mul_le.trans_lt ?_
    rw [natDegree_X_pow, natDegree_expand]
    have := Nat.mul_le_mul_right (2 ^ n) h2
    rw [Nat.sub_mul, one_mul, mul_comm k] at this
    have := Nat.le_mul_of_pos_right (2 ^ n) hk
    omega
  exact degree_le_natDegree.trans_lt (by exact_mod_cast h3)

/-- The objects in the hypotheses of HL exist at each of the five pairs. -/
theorem HL_witness : ∀ a ∈ pairsHL, ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B)
    (_ : Fintype F), Fintype.card B = 2 ^ 64 ∧ Fintype.card F = 2 ^ 192 ∧
    ∃ (ν : ℕ) (Dom Dom₁ : Finset B) (σ : Split B B (Fin ν → Bool) a.1.μ) (θ : Basis (Fin 3) B F) (Z : Finset F)
      (J Θ : Type) (_ : Fintype J) (_ : Fintype Θ) (y : ClaimLayer.Layout B B J a.2.1.μ a.2.1.k₀)
      (idx : Fin a.2.1.w × J ≃ (Fin a.2.2 → Bool)) (Z₁ : Θ ↪ ClaimLayer.Theta B F),
      a.1.Holds ∧ a.2.1.Holds ∧ 1 ≤ a.2.1.μ ∧ θ 0 = 1 ∧ #Z = 2 ^ 191 ∧ (∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) ∧
      #Dom = a.1.n ∧ #Dom₁ = a.2.1.n ∧ Fintype.card Θ = 2 ^ 192 - 2 ^ 128 ∧
      (∀ f : B[X], y.cmp f = 0 → f = 0) ∧
      (∀ (p : (Fin ν → Bool) → F) (o : End F F ν), o.ζ ∈ Z → ∃ x : Next σ p F o a.2.2,
        (∀ b g, x.cell b g = cellX B a.2.2 b g) ∧
        ∀ T : (Fin a.2.2 → Bool) → B[X], (∀ b, (T b).degree < a.2.1.k₀) → (∑ b, x.cell b (T b)).degree < a.1.N) ∧
      ∀ e : Fin a.2.2 → F, ∃ (Φ : Θ → B[X] →+ F) (R' : Θ → Fin a.2.1.w → B[X]),
        (∀ ζ i, (R' ζ i).natDegree ≤ 3 * a.2.1.μ) ∧ (∀ ζ g f, Φ ζ (y.lift g * f) = aeval (Z₁ ζ).1 g * Φ ζ f) ∧
        ∀ ζ i f, Φ ζ (R' ζ i * f) = ∑ j, eqw e (idx (i, j)) * aeval (Z₁ ζ).1 (y.cmp f j) := by
  intro a ha
  obtain ⟨m1, m2, e1, e2, e3, e4, e5⟩ := pairs_fit a ha
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := GaloisField 2 64)
    (L := GaloisField 2 192) (by rw [GaloisField.finrank 2 (by norm_num), GaloisField.finrank 2 (by norm_num)]; norm_num)
  let B := GaloisField 2 64
  let F := GaloisField 2 192
  let _ : Algebra B F := φ.toAlgebra
  let _ : Fintype B := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  have hB : Fintype.card B = 2 ^ 64 := Fintype.card_eq_nat_card.trans (GaloisField.card 2 64 (by norm_num))
  have hF : Fintype.card F = 2 ^ 192 := Fintype.card_eq_nat_card.trans (GaloisField.card 2 192 (by norm_num))
  have h3 : finrank B F = 3 := Nat.pow_right_injective Fintype.one_lt_card
    ((Module.card_eq_pow_finrank (K := B) (V := F)).symm.trans (by simp only [hB, hF, ← pow_mul]))
  have : Module.Finite B F := Module.Finite.of_finite
  obtain ⟨Z, Dom, ν, z1, z2, d, ⟨σ⟩, -⟩ := (H_row (rowsH_hold _ m1) hB hF).1
  obtain ⟨Dom₁, -, d₁⟩ := exists_subset_card_eq (s := (univ : Finset B)) (n := a.2.1.n) (by rw [card_univ, hB]; exact e5)
  have th : ∀ ζ ∈ (univ.image (algebraMap B F))ᶜ, (minpoly B ζ).natDegree = finrank B F := fun ζ h =>
    (Field.primitive_element_iff_minpoly_natDegree_eq B ζ).1 (generator_of_cubic h3 (by simpa using h))
  obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := (univ.image (algebraMap B F))ᶜ) (n := 2 ^ 192 - 2 ^ 128) (by
    have := card_image_le (s := univ) (f := algebraMap B F)
    rw [card_compl, hF]; rw [card_univ, hB] at this; omega)
  obtain ⟨ζ₀, h0⟩ : Z.Nonempty := card_pos.1 (by rw [z1]; positivity)
  let pb : PowerBasis B F := (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite B ζ₀)).map
    ((IntermediateField.equivOfEq (generator_of_cubic h3 (z2 ζ₀ h0))).trans IntermediateField.topEquiv)
  have hd : pb.dim = 3 := pb.finrank.symm.trans h3
  obtain ⟨y, -, -, hy⟩ := ClaimLayer.LayerProofs.layout_exists (k₀ := a.2.1.k₀) (Basis.singleton Unit B)
    (X ^ a.2.1.μ) (monic_X_pow _) (natDegree_X_pow _) e3
  refine ⟨B, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hB, hF, ν, Dom, Dom₁, σ, pb.basis.reindex (finCongr hd), Z, Unit × Fin a.2.1.μ, S,
    inferInstance, inferInstance, y,
    Fintype.equivOfCardEq (by simp [e1]), ⟨fun ζ => ⟨ζ.1, th _ (s1 ζ.2)⟩, fun _ _ h => Subtype.ext (by simpa using h)⟩,
    rowsH_hold _ m1, rowsL_hold _ m2, e3, by simp, z1, z2, d, d₁, by simpa using s2, fun f hf => ?_, fun p o ho => ?_,
    fun e => ?_⟩
  · rw [hy f, hf]; simp [ClaimLayer.Layout.lift]
  · obtain ⟨x, hx, -⟩ := next_exists (σ := σ) (p := p) (o := o) (generator_of_cubic h3 (z2 _ ho)) (cellX B a.2.2) 0 0
      (fun b => (if b = default then o.out.2.1 (o.h, ∑ u, eqw o.out.1 u • p u) else 0) • LinearMap.id) (fun _ => (1 : F))
      (by simp only [LinearMap.smul_apply, LinearMap.id_apply]; simp)
    exact ⟨x, hx, fun T hT => by simpa only [hx, e2] using cellX_deg e4 T hT⟩
  · obtain ⟨Φ, R', a1, a2, a3, -⟩ := ClaimLayer.LayerProofs.last_layer_complete (K := F) (ℓ := 0) (w := a.2.1.w) y
      (Nat.mul_pos e3 e4) 0 fun i j => eqw e (Fintype.equivOfCardEq (by simp [e1]) (i, j))
    exact ⟨fun ζ => Φ _, fun ζ => R' _, fun ζ i => h3 ▸ a1 _ i, fun ζ => a2 _, fun ζ => a3 _⟩

/-- The data of the test of H3 at the first pair of levels. Every table with rows of degree below 35 is laid out below
degree N. For some oracle and some state, with ζ outside B and a nonzero claim, its G is valid at all points and is
named by its value at a given point. -/
theorem next_witness : ∃ (B F : Type) (_ : Field B) (_ : Field F) (_ : Algebra B F) (_ : Fintype B) (_ : Fintype F)
    (ν : ℕ) (Dom : Finset B) (σ : Split B B (Fin ν → Bool) 512) (θ : Basis (Fin 3) B F),
    Fintype.card B = 2 ^ 64 ∧ Fintype.card F = 2 ^ 192 ∧ #Dom = 458752 ∧
    ∀ (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (p : (Fin ν → Bool) → F) (ξ : F) (T : (Fin 9 → Bool) → B[X]),
      (∀ b, (T b).degree < 35) → ∃ (V : Dom → F) (o : End F F ν) (x : Next σ p F o 9),
        o.ζ ∉ Set.range (algebraMap B F) ∧ o.out.2.1 ≠ 0 ∧
        (∀ b g, x.cell b g = cellX B 9 b g) ∧ x.val = leval ξ ∧ (∑ b, x.cell b (T b)).degree < 17920 ∧
        o.Valid σ θ τ Xs V p 17920 #Dom (∑ b, x.cell b (T b)) ∧
        x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v := by
  obtain ⟨B, F, _, _, _, _, _, hB, hF, ν, Dom, -, σ, θ, Z, -, -, -, -, -, -, -, -, -, -, h1, z1, z2, d, -, -, -, hx, -⟩ :=
    HL_witness (rowsH[0], rowsL[0], 9) (by simp [pairsHL])
  refine ⟨B, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ν, Dom, σ, θ, hB, hF, d,
    fun τ Xs p ξ T hT => ?_⟩
  have : Module.Finite B F := Module.Finite.of_finite
  have h3 : finrank B F = 3 := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
  obtain ⟨ζ, hζ⟩ : Z.Nonempty := card_pos.1 (by rw [z1]; positivity)
  let G := ∑ b, cellX B 9 b (T b)
  let h : F[X] := C (∑ u, eqw (fun _ => ξ) u * aeval ζ (σ.cmp G u))
  let ω : Dual F (F[X] × F) := (leval ξ).coprod LinearMap.id
  let o : End F F ν := ⟨fun _ => ξ, Pi.single 0 fun _ => aeval ξ G,
    (fun _ => ξ, ω, ω (h, ∑ u, eqw (fun _ => ξ) u • p u)), h, ζ, 0⟩
  obtain ⟨x, c1, c2⟩ := hx p o hζ
  have e : ∑ b, x.cell b (T b) = G := sum_congr rfl fun b _ => c1 b _
  have ψ : psi (μ := 512) σ θ τ Xs ζ 0 0 = 1 := by
    have := rep_unique (generator_of_cubic h3 (z2 ζ hζ)) (q := 1) (by rw [h3, degree_one]; norm_num)
    rw [map_one] at this
    simp [psi, h1, this]
  have r : ∀ c : B, θ.repr (algebraMap B F c) = Finsupp.single 0 c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, ← h1, map_smul, θ.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨fun y => algebraMap B F (ev G y), o, { x with val := leval ξ, v := leval ξ (G.map (algebraMap B F)) },
    z2 ζ hζ, fun n => by simpa [o, ω] using LinearMap.congr_fun n (0, 1), c1, rfl, c2 T hT, ⟨⟨c2 T hT, fun j => ?_, ?_⟩, ?_, rfl⟩, by rw [← e]⟩
  · simp [e, o, Fin.sum_univ_three, ψ]
  · rw [passing, filter_true_of_mem, card_univ, Fintype.card_coe]
    intro y _
    simp [e, o, Fin.sum_univ_three, ψ, r, ev]
  · exact (congrArg (fun G => ∑ u, eqw (fun _ => ξ) u * aeval ζ (σ.cmp G u)) e).trans eval_C.symm

/-- (first level, second level, κ, bits of the first h beyond κ, bits of the second h, further bits of the second G). -/
def pairsHH : List (HRow × HRow × ℕ × ℕ × ℕ × ℕ) := [(rowsH[3], rowsH[4], 5, 1, 6, 4), (rowsH[5], rowsH[6], 5, 1, 6, 4),
  (rowsH[7], rowsH[8], 5, 2, 6, 4), (rowsH[9], rowsH[10], 5, 1, 6, 4), (rowsH[11], rowsH[12], 6, 2, 7, 5),
  (rowsH[13], rowsH[14], 5, 2, 6, 4), (rowsH[15], rowsH[16], 6, 2, 6, 6), (rowsH[17], rowsH[18], 5, 1, 5, 5)]

theorem pairsHH_fit : ∀ a ∈ pairsHH, let (x, y, κ, s, m, u) := a
    x ∈ rowsH ∧ y ∈ rowsH ∧ x.N = 2 ^ κ * (y.μ * y.H) ∧ 1 ≤ y.μ * y.H ∧ x.H ≤ 2 ^ s * 2 ^ κ ∧ 2 ^ κ < x.H ∧ 2 ^ s ≤ y.μ ∧
      y.H ≤ 2 ^ 0 * 2 ^ m ∧ y.N ≤ 2 ^ 0 * 2 ^ (m + u) := by
  simp [pairsHH, rowsH]

/-- The position with low bits b and high bits j. -/
noncomputable def pos {m s : ℕ} (b : Fin m → Bool) (j : Fin s → Bool) : ℕ :=
  Fintype.equivFinOfCardEq (α := Fin m → Bool) (n := 2 ^ m) (by simp) b +
    2 ^ m * Fintype.equivFinOfCardEq (α := Fin s → Bool) (n := 2 ^ s) (by simp) j

lemma coords {K : Type} [Field K] {m s k : ℕ} (hk : k ≤ 2 ^ s * 2 ^ m) (h : K[X]) (hd : h.degree < k) :
    h = ∑ b : Fin m → Bool, ∑ j : Fin s → Bool, h.coeff (pos b j) • X ^ pos b j := by
  have e := (sum_fin (fun i a => a • (X : K[X]) ^ i) (by simp) (hd.trans_le (Nat.cast_le.2 hk))).trans
    (by simpa only [C_mul'] using sum_C_mul_X_pow_eq h)
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right] at e
  rw [← (Fintype.equivFinOfCardEq (α := Fin m → Bool) (n := 2 ^ m) (by simp)).sum_comp] at e
  refine e.symm.trans (sum_congr rfl fun b _ => ?_)
  rw [← (Fintype.equivFinOfCardEq (α := Fin s → Bool) (n := 2 ^ s) (by simp)).sum_comp]
  rfl

section
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd] [Module F Rd]
  {ν μ : ℕ} {σ : Split B B (Fin ν → Bool) μ} {p : (Fin ν → Bool) → Rd} {o : End F Rd ν}

/-- The test ends with the riders of the prover: the weights and the coefficients of h, folded over the first m bits and
paired over the s bits that are left, and the constant share of the older riders. -/
def Rides {m u s : ℕ} (x : Next σ p (Option (Fin s → Bool) → F) o (m + u)) : Prop :=
  ∀ (θ : Basis (Fin 3) B F) (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (Dom : Finset B) (V : Dom → F) (t : ℕ) (Q : Type)
    [Fintype Q] (pts : Q → Fin t → Dom) (ε : ℝ≥0), (x.test θ τ Xs V pts ε).All fun e =>
    let r := fun i => e.1 (Fin.castAdd u i)
    e.2.1 (0, ∑ b, eqw e.1 b • x.rp b) =
      (∑ j : Fin s → Bool, (∑ b, eqw r b * o.out.2.1 (X ^ pos b j, 0)) * ∑ b, eqw r b * o.h.coeff (pos b j)) *
        ∏ i, e.1 (Fin.natAdd m i) + o.out.2.1 (0, ∑ u, eqw o.out.1 u • p u) * ∏ i, e.1 i

lemma rides {m u s k : ℕ} (hk : k ≤ 2 ^ s * 2 ^ m) (hζ : IsGenerator B o.ζ) (hd : o.h.degree < k) (val : Dual F F[X])
    (v : F) : ∃ x : Next σ p (Option (Fin s → Bool) → F) o (m + u),
      (∀ b g, x.cell b g = cellX B (m + u) b g) ∧ x.val = val ∧ x.v = v ∧ Rides x :=
  (next_riders hζ (cellX B (m + u)) val v _ _ (coords hk o.h hd)).imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, fun θ τ Xs _ V _ _ _ pts ε => h.2.2.2 θ τ Xs V pts ε⟩
end

/-- The data of both tests of H3 exist at the eight pairs of levels of HH, with the riders of the prover, after any run
of step H. The first lays out every table of rows below degree N; in the second, every G is a table of constants. -/
theorem HH_witness : ∀ a ∈ pairsHH, let (x, y, κ, s, m, u) := a
    x.Holds ∧ y.Holds ∧ ∀ (B F Rd : Type) [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
      [Module F Rd] (ν : ℕ) (p : (Fin ν → Bool) → Rd) (o : End F Rd ν), IsGenerator B o.ζ →
      (∀ (σ : Split B B (Fin ν → Bool) x.μ) (ξ v : F), o.h.degree < x.H →
        ∃ z : Next σ p (Option (Fin s → Bool) → F) o (κ + 0), (∀ b g, z.cell b g = cellX B (κ + 0) b g) ∧
          z.val = leval ξ ∧ z.v = v ∧ Rides z ∧
          ∀ T : _ → B[X], (∀ b, (T b).degree < (y.μ * y.H : ℕ)) → (∑ b, z.cell b (T b)).degree < x.N) ∧
      ∀ σ : Split B B (Fin ν → Bool) y.μ, o.h.degree < y.H →
        ∃ z : Next σ p (Option (Fin 0 → Bool) → F) o (m + u), (∀ b g, z.cell b g = cellX B (m + u) b g) ∧
          z.val = 0 ∧ z.v = 0 ∧ Rides z ∧
          ∀ G : B[X], G.degree < y.N → ∃ T : _ → B, ∑ b, z.cell b (C (T b)) = G := by
  rintro ⟨x, y, κ, s, m, u⟩ ha
  obtain ⟨m1, m2, e1, e2, e3, -, -, e4, e5⟩ := pairsHH_fit _ ha
  refine ⟨rowsH_hold _ m1, rowsH_hold _ m2, fun B F Rd _ _ _ _ _ _ _ ν p o hζ => ⟨fun σ ξ v hd => ?_, fun σ hd => ?_⟩⟩
  · obtain ⟨z, h1, h2, h3, h4⟩ := rides (σ := σ) (p := p) (u := 0) e3 hζ hd (leval ξ) v
    exact ⟨z, h1, h2, h3, h4, fun T hT => by simpa only [h1, e1, add_zero] using cellX_deg (n := κ + 0) e2 T hT⟩
  · obtain ⟨z, h1, h2, h3, h4⟩ := rides (σ := σ) (p := p) (u := u) e4 hζ hd 0 0
    refine ⟨z, h1, h2, h3, h4, fun G hG => ⟨fun b => G.coeff (pos (s := 0) b default), ?_⟩⟩
    refine Eq.trans (sum_congr rfl fun b _ => ?_) (coords e5 G hG).symm
    simp [h1, cellX, pos, C_mul', mul_comm]

/-- At the five pairs of HL, the ⌈log₂ H⌉ bits of h are used up on the cube of the test. -/
theorem HL_riders : ∀ a ∈ pairsHL, ∃ m u, m = Nat.clog 2 a.1.H ∧ m + u = a.2.2 ∧
    ∀ (B F Rd : Type) [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd] [Module F Rd] (ν : ℕ) (p : (Fin ν → Bool) → Rd) (o : End F Rd ν)
    (σ : Split B B (Fin ν → Bool) a.1.μ), IsGenerator B o.ζ → o.h.degree < a.1.H →
    ∃ z : Next σ p (Option (Fin 0 → Bool) → F) o (m + u), (∀ b g, z.cell b g = cellX B (m + u) b g) ∧
      z.val = 0 ∧ z.v = 0 ∧ Rides z ∧
      ∀ T : _ → B[X], (∀ b, (T b).degree < a.2.1.k₀) → (∑ b, z.cell b (T b)).degree < a.1.N := by
  intro a ha
  obtain ⟨-, -, -, e2, -, e4, -⟩ := pairs_fit a ha
  have k : ∀ a ∈ pairsHL, Nat.clog 2 a.1.H ≤ a.2.2 := by decide +kernel
  have e := Nat.add_sub_cancel' (k a ha)
  refine ⟨_, _, rfl, e, fun B F Rd _ _ _ _ _ _ _ ν p o σ hζ hd => ?_⟩
  obtain ⟨z, h1, h2, h3, h4⟩ := rides (σ := σ) (p := p) (s := 0) (u := a.2.2 - Nat.clog 2 a.1.H)
    ((Nat.le_pow_clog one_lt_two _).trans_eq (one_mul _).symm) hζ hd 0 0
  exact ⟨z, h1, h2, h3, h4, fun T hT => by simpa only [h1, e2, e] using cellX_deg e4 T hT⟩

/-- With independent uniform points, both rounds of query points of HL reach 132 bits after grinding. -/
theorem query_rounds {B : Type} : (∀ x ∈ rowsH, ∀ Dom : Finset B, #Dom = x.n → ∃ εq : ℝ≥0,
      (∀ S : Finset Dom, #S < x.As → Pr (fun q : Fin x.t → Dom => ∀ s, q s ∈ S) ≤ εq) ∧
      ((εq : ℝ) + (x.t + 7 : ℕ) / 2 ^ 192) / 2 ^ x.g ≤ 1 / 2 ^ 132) ∧
    ∀ l ∈ rowsL, ∀ Dom : Finset B, #Dom = l.n → ∃ ε₇ : ℝ, 0 ≤ ε₇ ∧
      (∀ S : Finset B, #S < l.As → ClaimLayer.Pr (fun q : Fin l.t → Dom => ∀ s, (q s : B) ∈ S) ≤ ε₇) ∧
      ε₇ / 2 ^ l.g ≤ 1 / 2 ^ 132 := by
  refine ⟨fun x hx Dom hD => ⟨_, cov_uniform, ?_⟩, fun l hl Dom hD =>
    ⟨(((l.As - 1 : ℕ) : ℝ) / #Dom) ^ l.t, by positivity, cov_uniform₁, ?_⟩⟩
  · have drop : ∀ u a b d e : ℝ, 0 ≤ u → 0 ≤ a → 0 < d → ((1 + u) ^ x.t * a + b) / d ≤ e → (a + b) / d ≤ e :=
      fun u a b d e hu ha hd h => le_trans (div_le_div_of_nonneg_right (add_le_add_left
        (le_mul_of_one_le_left ha (one_le_pow₀ (le_add_of_nonneg_right hu))) b) hd.le) h
    have := (Rat.cast_le (K := ℝ)).2 (points_with_merge x hx)
    rw [hD, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]; push_cast at this ⊢
    refine drop _ _ _ _ _ ?_ ?_ ?_ this <;> positivity
  · have h : ∀ l ∈ rowsL, (((l.As - 1 : ℕ) / l.n : ℚ) ^ l.t) / 2 ^ l.g ≤ 1 / 2 ^ 132 := by decide +kernel
    have := (Rat.cast_le (K := ℝ)).2 (h l hl)
    rw [hD]; push_cast at this ⊢
    exact this

/-- HL applies with independent uniform points, at the errors ((A-1)/n)^t. -/
example {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd] [Module F Rd]
    {x : HRow} (hx : x.Holds) {l : LRow} (hl : l.Holds) (hμ : 1 ≤ l.μ) (hB : Fintype.card B = 2 ^ 64)
    (hF : Fintype.card F = 2 ^ 192) {ν n : ℕ} {Dom : Finset B} (σ : Split B B (Fin ν → Bool) x.μ)
    (θ : Basis (Fin 3) B F) (h1 : θ 0 = 1) (Z : Finset F) (hZ : #Z = 2 ^ 191)
    (hg : ∀ ζ ∈ Z, ζ ∉ Set.range (algebraMap B F)) (hD : #Dom = x.n) {J Θ : Type} [Fintype J] [Fintype Θ]
    (y : ClaimLayer.Layout B B J l.μ l.k₀) (idx : Fin l.w × J ≃ (Fin n → Bool)) (Z₁ : Θ ↪ ClaimLayer.Theta B F)
    (hΘ : Fintype.card Θ = 2 ^ 192 - 2 ^ 128) (Dom₁ : Finset B) (hD₁ : #Dom₁ = l.n) :=
  HL (Rd := Rd) (Rn := F) hx hl hμ hB hF σ θ h1 Z hZ hg hD (fun q : Fin x.t → Dom => q) cov_uniform y idx Z₁ hΘ Dom₁ hD₁
    (fun (q : Fin l.t → Dom₁) i => (q i : B)) (fun q i => (q i).2) (by positivity) cov_uniform₁

#print axioms HL_witness
#print axioms next_witness
#print axioms HH_witness
#print axioms HL_riders
#print axioms query_rounds
end JoinedRowChecks
