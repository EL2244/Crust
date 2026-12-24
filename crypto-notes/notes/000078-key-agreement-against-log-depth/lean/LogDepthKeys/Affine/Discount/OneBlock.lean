import LogDepthKeys.Affine.Discount.Blocks
import LogDepthKeys.Affine.Discount.Digits
import Shared.Algebra.MvPolynomial.Homogeneous
import Shared.Algebra.MvPolynomial.Nullstellensatz
import Shared.LinearAlgebra.Subspaces

/-!
# One block of variables (the first step of Lemma 11.2)

Section 10 replaces labels of the sum over the cube by labels of values, but these might all be at a few points. The
cube is a subgroup, so its sum does not change when the polynomial is translated by a point of the cube. We do the
replacement once for each translate, which spreads the labels evenly.
-/

noncomputable section

namespace LogDepthKeys.Discount

open Complexity Finset MvPolynomial

variable {K Γ : Type} [Field K] {χ : K →+ F2} {m b D ρ P n : ℕ}

/-- If the cube is a subgroup and translations preserve the code, any replacement can be spread evenly. -/
theorem Spreads.of_translations [Fintype K] [AddCommGroup Γ] [Fintype Γ] {𝒞 : Code K Γ} (A : AddSubgroup Γ)
    (cube : ∀ x, x ∈ 𝒞.cube ↔ x ∈ A) (translate : ∀ a, 𝒞.IsSymmetry (· + a)) (index : Nat.card Γ ≤ ρ * #𝒞.cube)
    (hn : 1 ≤ n) (few : ρ * P * Fintype.card (K × Γ) ≤ 2 ^ n)
    (rate : ∀ (Y : Type) (G : Y → Γ → K) (γ : K), (∀ y, G y ∈ 𝒞.degree D) →
      HasRate (fun y => χ (γ * ∑ c ∈ 𝒞.cube, G y c)) ρ P (valueBits χ G)) : Spreads 𝒞 χ D ρ P ((300 * n) ^ 2) where
  cover := by
    have := Fintype.ofFinite (Γ ⧸ A)
    choose a ha using QuotientAddGroup.mk_surjective (s := A)
    refine .of_family (fun i x => x + a i) (fun _ => translate _)
      (fun x => ⟨x, -a x + x, (cube _).2 (QuotientAddGroup.eq.1 (ha x)), by abel⟩) ?_
    have size : Nat.card A = #𝒞.cube := (Nat.card_congr (Equiv.subtypeEquivRight cube)).symm.trans (by simp)
    rw [A.card_eq_card_quotient_mul_card_addSubgroup, size, Nat.card_eq_fintype_card] at index
    exact Nat.le_of_mul_le_mul_right index (card_pos.2 ⟨0, (cube 0).2 A.zero_mem⟩)
  labels Y G γ hG := by
    -- There are few enough labels to solve for the weights.
    have old : P * #𝒞.cube ≤ 2 ^ n := few.trans' <| Nat.mul_le_mul
      (Nat.le_mul_of_pos_left P (Nat.pos_of_mul_pos_right (Nat.card_pos.trans_le index)))
      ((card_le_univ _).trans (Fintype.card_le_of_surjective _ Prod.snd_surjective))
    refine Replaceable.weighted ?_ hn (by simpa using old) (by simpa using few) (fun i => ?sum) fun _ => .input ⟨_, rfl⟩
    case sum =>
      have terms := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right i.pos)).trans old
      exact ((HasDepth.sum (d := 0) terms fun c _ => .input (Set.mem_range_self (γ, c))).mono (by omega)).congr
        fun y => by simp only [valueBits, mul_sum, map_sum]
    -- One list of points serves for all translates.
    obtain ⟨v, replace⟩ := rate (Y × Γ) (fun p x => G p.1 (x + p.2)) γ (fun p => translate p.2 D _ (hG p.1)) P le_rfl
    have translates := Replaceable.pi fun a : 𝒞.cube => replace.comap fun y => (y, a.val)
    have invariant (a : 𝒞.cube) (y) : ∑ c ∈ 𝒞.cube, G y (c + a) = ∑ c ∈ 𝒞.cube, G y c :=
      sum_equiv (Equiv.addRight a.val) (fun c => by simp [cube, A.add_mem_cancel_right ((cube _).1 a.2)]) fun _ _ => rfl
    have e : Fin (P * #𝒞.cube) ≃ 𝒞.cube × Fin P := Fintype.equivOfCardEq (by simp [mul_comm])
    refine .trans (.pad e.toEmbedding (by simp only [invariant, implies_true]))
      (translates.trans (.pad ⟨fun (a, j) => (j, (v j).1, (v j).2 + a), ?_⟩ fun _ => rfl))
    rintro ⟨a, j⟩ ⟨a', j'⟩ h
    obtain rfl : j = j' := congrArg (·.1) h
    simpa using h

/-- The Reed–Muller codes on `K ^ m`, with the cube `U ^ m`. -/
def reedMuller (m : ℕ) (U : Finset K) : Code K (Fin m → K) where
  cube := Fintype.piFinset fun _ => U
  degree D := (restrictDegree (Fin m) K (D * #U)).map (evalₗ K (Fin m))
  one_mem _ := ⟨1, by simp, funext fun x => map_one (eval x)⟩
  mul_mem := by
    rintro D D' _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
    refine ⟨g * g', ?_, funext fun x => map_mul (eval x) g g'⟩
    simp only [SetLike.mem_coe, mem_restrictDegree_iff_degreeOf, add_mul] at hg hg' ⊢
    exact fun i => (degreeOf_mul_le i g g').trans (Nat.add_le_add (hg i) (hg' i))
  exists_extension v := by
    classical
    exact ⟨_, ⟨lowDegreeExtension (fun _ => U) v,
      mem_restrictDegree_iff_degreeOf.2 fun i => (degreeOf_lowDegreeExtension_le _ v i).trans (by omega), rfl⟩,
      fun c hc => eval_lowDegreeExtension_of_mem _ v (Fintype.mem_piFinset.1 hc)⟩

theorem card_reedMuller_cube (U : Finset K) : #(reedMuller m U).cube = #U ^ m := Fintype.card_piFinset_const _ _

/-- A translation does not raise the degree in any variable. -/
theorem reedMuller_translate (U : Finset K) (a : Fin m → K) : (reedMuller m U).IsSymmetry (· + a) := by
  rintro D _ ⟨g, hg, rfl⟩
  refine ⟨∑ e ∈ g.support, C (g.coeff e) * ∏ j, (X j + C (a j)) ^ e j, mem_restrictDegree_iff_degreeOf.2 fun i => ?_,
    funext fun x => ?_⟩
  · refine degreeOf_finsetSum_le fun e he => (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    have linear (j) : degreeOf i (X j + C (a j)) ≤ if i = j then 1 else 0 :=
      (degreeOf_add_le _ _ _).trans (by simp [degreeOf_X, degreeOf_C])
    calc _ ≤ ∑ j, e j * if i = j then 1 else 0 :=
          sum_le_sum fun j _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (linear j))
      _ ≤ _ := by simpa using (mem_restrictDegree ..).1 hg e he i
  · simp [eval_eq' _ g]

/-- The sum over the cube is a linear functional, so a rate for functionals spreads over the Reed–Muller code. -/
theorem FunctionalRate.spreads [Fintype K] (h : FunctionalRate χ m b ρ P) {U : Finset K} (A : AddSubgroup K)
    (hU : ∀ x, x ∈ U ↔ x ∈ A) (degree : D * #U < b) (index : Fintype.card K ^ m ≤ ρ * #U ^ m) (hn : 1 ≤ n)
    (few : ρ * P * Fintype.card (K × (Fin m → K)) ≤ 2 ^ n) : Spreads (reedMuller m U) χ D ρ P ((300 * n) ^ 2) := by
  refine .of_translations (.pi Set.univ fun _ => A) (by simp [reedMuller, AddSubgroup.mem_pi, hU])
    (reedMuller_translate U) (by simpa [card_reedMuller_cube] using index) hn few fun Y G γ hG => ?_
  choose g low same using hG
  obtain rfl : (fun y x => eval x (g y)) = G := funext same
  simpa using h Y g (fun y i => (mem_restrictDegree_iff_degreeOf.1 (low y) i).trans_lt degree)
    (γ • ∑ c ∈ (reedMuller m U).cube, (aeval c).toLinearMap)

/-- The field of `2 ^ s` elements has an additive subgroup of each order `2 ^ d`, and a nonzero additive map to `F₂`,
which takes the place of the trace. -/
theorem exists_field {s d : ℕ} (hs : s ≠ 0) (hd : d ≤ s) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F2 K) (_ : CharP K 2) (A : AddSubgroup K) (χ : K →+ F2),
      Fintype.card K = 2 ^ s ∧ Nat.card A = 2 ^ d ∧ χ 1 = 1 := by
  obtain ⟨A, -, -, hA⟩ := Submodule.exists_between_finrank_eq (bot_le : (⊥ : Submodule F2 (GaloisField 2 s)) ≤ ⊤)
    (d := d) (by simp) (by simpa [GaloisField.finrank 2 hs] using hd)
  obtain ⟨χ, one⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero (α := GaloisField 2 s))
  exact ⟨GaloisField 2 s, _, _, inferInstance, inferInstance, A.toAddSubgroup, χ.toAddMonoidHom,
    GaloisField.fintype_card 2 s hs, (Module.natCard_eq_pow_finrank (K := F2) (V := A)).trans (by simp [hA]), one⟩

/-- **One block of `m = 2 ^ k` variables.** The cube has `2 ^ (m (m - k))` points and the rate is `2 ^ O(m k)`, but a
batch has `2 ^ O((m k)⁷)` labels. -/
theorem exists_one_block : ∃ C ≥ 1, ∀ k ≥ 1, ∀ D < 2 ^ k,
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F2 K) (𝒞 : Code K (Fin (2 ^ k) → K)) (χ : K →+ F2)
      (r p : ℕ), χ 1 = 1 ∧ #𝒞.cube = 2 ^ (2 ^ k * (2 ^ k - k)) ∧ Fintype.card K * 2 ^ r ≤ 2 ^ (C * (2 ^ k * k)) ∧
      2 ^ r * 2 ^ p * Fintype.card (K × (Fin (2 ^ k) → K)) ≤ 2 ^ (C * (2 ^ k * k) ^ 7) ∧
      Spreads 𝒞 χ D (2 ^ r) (2 ^ p) ((300 * (C * (2 ^ k * k) ^ 7)) ^ 2) := by
  classical
  obtain ⟨C, all_digits⟩ := functionalRate_all_digits
  refine ⟨2 * C + 12, by omega, fun k hk D hD => ?_⟩
  have : k < 2 ^ k := Nat.lt_two_pow_self
  have hx : 2 ^ k ≤ 2 ^ k * k := Nat.le_mul_of_pos_right _ hk
  have slack : C * k + 4 * k = (C + 4) * k := (add_mul ..).symm
  -- The field is a little larger than the degree `2 ^ m`, and the side of the cube is a little smaller.
  obtain ⟨s, subfield, large, small⟩ : ∃ s, k + 1 ∣ s ∧ 2 ^ k + k + 1 ≤ s ∧ s ≤ 2 ^ k + 2 * k + 1 :=
    have := Nat.mod_lt (2 ^ k + 2 * k + 1) (by omega : 0 < k + 1)
    ⟨_, Nat.dvd_sub_mod (2 ^ k + 2 * k + 1), by omega, by omega⟩
  have hs : s ≤ 4 * (2 ^ k * k) := by omega
  obtain ⟨K, _, _, _, _, A, χ, hK, hA, one⟩ := exists_field (s := s) (d := 2 ^ k - k) (by omega) (by omega)
  have side : #{x | x ∈ A} = 2 ^ (2 ^ k - k) := by rw [← hA, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨K, _, inferInstance, inferInstance, reedMuller (2 ^ k) {x | x ∈ A}, χ, 2 ^ k * ((C + 4) * k),
    C * (2 ^ k * k) ^ 7, one, by rw [card_reedMuller_cube, side, pow_mul'], Size.mul hK.le le_rfl ?field, ?few,
    ((all_digits k hk K s χ hK subfield large (by omega)).mono ?rate le_rfl).spreads A (by simp) ?degree ?subcubes
      (Nat.succ_le_of_lt (by positivity)) ?few⟩
  case field => linarith [Nat.zero_le (C * (2 ^ k * k))]
  case few =>
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hK, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    have le {i : ℕ} (h : i ≤ 7) : (2 ^ k * k) ^ i ≤ (2 ^ k * k) ^ 7 := Nat.pow_le_pow_right (by omega) h
    exact Nat.pow_le_pow_right two_pos (by
      linarith [Nat.mul_le_mul hs hx, Nat.mul_le_mul_left (C + 8) (le (i := 1) (by omega)), le (i := 2) (by omega)])
  case rate => exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
  case degree =>
    calc _ < 2 ^ k * 2 ^ (2 ^ k - k) := side ▸ Nat.mul_lt_mul_of_pos_right hD (side ▸ Nat.two_pow_pos _)
      _ = _ := pow_mul_pow_sub 2 this.le
  case subcubes =>
    rw [hK, side, ← pow_mul', ← pow_mul', ← pow_add, ← mul_add]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))

end LogDepthKeys.Discount
