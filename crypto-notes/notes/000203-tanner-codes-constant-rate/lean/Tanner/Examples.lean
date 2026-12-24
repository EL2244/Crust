import Tanner.Products
import Tanner.Girth

/-!
# Tests of the definitions

These theorems show that the definitions say what their names suggest, that the hypotheses of the statements can be
met, and that unsuitable codes and graphs fail the conclusions.
-/

namespace Tanner
open Fintype Hypergraph LinearCode

variable {F Ω : Type} [Field F] {s : ℕ}

/-- A codeword is a polynomial of low degree around every vertex. -/
theorem mem_code_iff_polynomial (H : Hypergraph F s Ω) (d : Fin s → ℕ) (f : Ω → F) :
    f ∈ H.code d ↔ ∀ i ω, ∃ p : Polynomial F, p.natDegree ≤ d i ∧ ∀ t, f (H.line i ω t) = p.eval t := by
  simp only [mem_code, mem_reedSolomon_succ, funext_iff, id]

/-- `IsSquareZero` covers any matrices of square zero, in any group that contains the `1 + t Nᵢ`, such as the group that
these generate. -/
theorem isSquareZero_of_matrices {n : ℕ} (N : Fin s → Matrix (Fin n) (Fin n) F) (hN : ∀ i, N i * N i = 0)
    (G : Subgroup (GL (Fin n) F)) (U : Fin s → F → G) (hU : ∀ i t, (U i t).1.1 = 1 + t • N i) :
    IsSquareZero U :=
  ⟨n, (Units.coeHom _).comp G.subtype, N, fun _ _ same => Subtype.ext (Units.ext same), hN, hU⟩

/-- The hypergraph is the same with and without the twist, which only renumbers the edges around each vertex. -/
theorem vertex_twisted [Fintype F] {G : Type} [Group G] [MulAction Gᵐᵒᵖ Ω] (U : Fin s → F → G) {h : Fin s → ℕ}
    (hq : ∏ i, h i = card F) (i : Fin s) (ω : Ω) :
    (ofAction (twisted h U) Ω).vertex i ω = (ofAction U Ω).vertex i ω := by
  obtain ⟨k, hk⟩ := twist_dvd hq i
  have onto : Function.Surjective fun t : F => t ^ twist h i := fun t =>
    ⟨t ^ k, show (t ^ k) ^ twist h i = t by rw [← pow_mul, mul_comm, ← hk, FiniteField.pow_card]⟩
  exact congrArg (Prod.mk i) (onto.range_comp ((ofAction U Ω).line i ω))

/-- **The twist shares the price** (Section 2). For `q = 64`, the untwisted offsets are `2` and `128`, and the second is
useless. With the twist `8`, both are `16`. -/
theorem twist_shares_the_price : twist ![64, 1] = ![1, 1] ∧ offset ![64, 1] = ![2, 128] ∧
    twist ![8, 8] = ![8, 1] ∧ offset ![8, 8] = ![16, 16] := by
  simp only [funext_iff]
  decide

/-- The two forms of Definition 5.2 are equivalent. -/
theorem hasHereditaryRate_iff (C : LinearCode F Ω) (γ : ℝ) :
    HasHereditaryRate C γ ↔ ∀ S : Finset Ω, ∃ I ⊆ S, γ * S.card ≤ I.card ∧ TakesAllValues C I := by
  refine forall_congr' fun S => ⟨fun large => ?_, fun ⟨I, sub, large, all⟩ =>
    large.trans (Nat.cast_le.2 (all.card_le_dim_restrict sub))⟩
  obtain ⟨I, all, dimension⟩ := exists_information_set (C.restrict (Subtype.val : S → Ω))
  refine ⟨I.map (.subtype _), Finset.forall_mem_map.2 fun ω _ => ω.2, large.trans (by simpa using dimension),
    fun φ => ?_⟩
  obtain ⟨_, restricted, agree⟩ := all (φ ∘ Subtype.val)
  obtain ⟨f, hf, rfl⟩ := mem_restrict.1 restricted
  exact ⟨f, hf, Finset.forall_mem_map.2 agree⟩

/-- In characteristic two, the span in the definition of a Frobenius twist adds no words. -/
theorem mem_frobeniusTwist_iff [Fintype F] {e : ℕ} (hq : card F = 2 ^ e) (C : LinearCode F Ω) (n : ℕ) (g : Ω → F) :
    g ∈ frobeniusTwist C n ↔ ∃ f ∈ C, g = fun ω => f ω ^ 2 ^ n := by
  have two : 2 ∣ card F := hq ▸ dvd_pow_self 2 fun zero => (one_lt_card (α := F)).ne' (by rw [hq, zero, pow_zero])
  have additive (x y : F) : (x + y) ^ 2 ^ n = x ^ 2 ^ n + y ^ 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Nat.pow_succ, pow_mul, ih, add_pow_of_dvd_card two]
  refine ⟨fun hg => ?_, fun hg => Submodule.subset_span hg⟩
  induction hg using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, C.zero_mem, funext fun _ => (zero_pow (Nat.two_pow_pos n).ne').symm⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨f, hf, rfl⟩, f', hf', rfl⟩ := h, h'
    exact ⟨f + f', C.add_mem hf hf', funext fun ω => (additive ..).symm⟩
  | smul c _ _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    obtain ⟨k, half⟩ := two
    refine ⟨c ^ k ^ n • f, C.smul_mem _ hf, funext fun ω => ?_⟩
    show c * f ω ^ 2 ^ n = (c ^ k ^ n * f ω) ^ 2 ^ n
    rw [mul_pow, ← pow_mul, ← mul_pow k, mul_comm k, ← half, FiniteField.pow_card_pow]

/-- The case of the paper's first figure, `q = 64` and `ρ = 3 / 8`, where counting constraints gives nothing. There are
arbitrarily long codes of rate at least `1 / 64` and relative distance at least `15 / 64`. -/
theorem example_of_figure : ∃ (F : Type) (_ : Field F) (_ : Fintype F), card F = 64 ∧
    ∀ n, ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (z : K), n ≤ card K ∧
      1 / 64 ≤ (projectiveLineCode F z 8 24).rate ∧ RelDistanceAtLeast (projectiveLineCode F z 8 24) (15 / 64) := by
  let F := GaloisField 2 6
  let _ := Fintype.ofFinite F
  have hq : card F = 64 := card_eq_nat_card.trans (GaloisField.card 2 6 (by omega))
  refine ⟨F, inferInstance, inferInstance, hq, fun n => ?_⟩
  obtain ⟨K, _, _, _, z, hz, generates, large, -⟩ := arbitrarily_large F n
  obtain ⟨rate, distance⟩ :=
    code_on_projective_line F K 8 z hq hz generates (3 / 8) 24 (by norm_num) (by norm_num) (by rw [hq]; norm_num)
  exact ⟨K, inferInstance, inferInstance, inferInstance, z, large, le_trans (by norm_num) rate,
    distance.of_le le_rfl (by norm_num)⟩

/-- In every characteristic there are arbitrarily long good low-density codes with good products. -/
theorem exists_good_products (p : ℕ) [Fact p.Prime] (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (R : ℝ) (w : ℕ), CharP F p ∧ 0 < R ∧
      ∀ n : ℕ, ∃ (Ω : Type) (_ : Fintype Ω) (C : LinearCode F Ω), n ≤ card Ω ∧ R ≤ C.rate ∧ IsLowDensity C w ∧
        ∀ j ≤ r, RelDistanceAtLeast (C ^ j) (1 - ε) := by
  obtain ⟨e, good⟩ := good_products r ε hε
  let F := GaloisField p ((e + 1) * 2)
  let _ := Fintype.ofFinite F
  obtain ⟨k, R, w, pos, codes⟩ :=
    good (p ^ (e + 1)) (e.lt_succ_self.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)).le F
      (by rw [card_eq_nat_card, GaloisField.card _ _ (by omega), pow_mul])
  refine ⟨F, inferInstance, inferInstance, R, w, inferInstance, pos, fun n => ?_⟩
  obtain ⟨K, _, _, _, z, hz, generates, large, -⟩ := arbitrarily_large F n
  exact ⟨_, _, _, large.trans (card_le_of_injective _ OnePoint.coe_injective), codes K z hz generates⟩

/-- Three parts, `q = 512` and local rate `1 / 2`, where counting constraints gives nothing. At every girth, the code
has hereditary rate `1 / 100`. -/
theorem example_with_three_parts : ∃ (F : Type) (_ : Field F) (_ : Fintype F) (θ : Fin 3 → F), card F = 512 ∧ ∀ m,
    (2 * m : ℕ) < (LargeGirth.hypergraph m θ).incidenceGraph.egirth ∧
      HasHereditaryRate (LargeGirth.code m θ (fun _ => 8) fun _ => 255) (1 / 100) := by
  let F := GaloisField 2 9
  let _ := Fintype.ofFinite F
  have hq : card F = 512 := card_eq_nat_card.trans (GaloisField.card 2 9 (by omega))
  obtain ⟨θ⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := F) (by simp [hq])
  refine ⟨F, inferInstance, inferInstance, θ, hq, fun m =>
    ⟨(logarithmic_girth F 3 m θ (by omega) θ.injective).2.1, fun S => le_trans ?_
      (hereditary_rate F 3 m θ (fun _ => 8) (by simp [hq]) (fun _ => 144) (fun _ => 112) (by decide)
        (fun _ => by omega) S)⟩⟩
  rw [hq]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

/-- The complexes of Dinur, Liu and Zhang have `c = (t, t, t)`, where `t` generates the multiplicative group of `K` and
`3` does not divide its order. They meet the hypotheses of `RateOnCosetComplex`. -/
theorem adjoin_cube_eq_top {K : Type} [Field K] [Fintype K] [Algebra F K] {t : K}
    (primitive : IsPrimitiveRoot t (card K - 1)) (coprime : Nat.Coprime 3 (card K - 1)) :
    t * t * t ≠ 0 ∧ Algebra.adjoin F {t * t * t} = ⊤ := by
  have : NeZero (card K - 1) := ⟨Nat.sub_ne_zero_of_lt one_lt_card⟩
  have cube := primitive.pow_of_coprime 3 coprime
  rw [show t * t * t = t ^ 3 by ring]
  refine ⟨cube.ne_zero (NeZero.ne _), top_unique fun x _ => ?_⟩
  by_cases zero : x = 0
  · exact zero ▸ zero_mem _
  · obtain ⟨k, -, rfl⟩ := cube.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x zero)
    exact pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) k

/-! ## Objects that fail -/

open Polynomial in
/-- Without the twist, the code on the projective line over `F` has only the constants, up to local rate `1 / 2`. -/
theorem untwisted_le_one [Fintype F] {z : F} (hz : z ≠ 0) {d : ℕ} (hd : 2 * (d + 1) ≤ card F) :
    projectiveLineCode F z 1 (d + 1) ≤ Submodule.span F {1} := fun f hf => by
  classical
  obtain ⟨p, hp, left⟩ := mem_reedSolomon_succ.1 (hf.1 0)
  obtain ⟨r, hr, right⟩ := mem_reedSolomon_succ.1 (hf.2 0)
  replace left (t : F) : f t = p.eval t := by simpa using congrFun left t
  replace right (t : F) : f (divide z t) = r.eval t := by simpa using congrFun right t
  have agree {a b : F[X]} (ha : a.natDegree ≤ 2 * d) (hb : b.natDegree ≤ 2 * d)
      (same : ∀ t ≠ 0, a.eval t = b.eval t) : a = b :=
    eq_of_natDegree_lt_card_of_eval_eq' a b (Finset.univ.erase 0) (fun t ht => same t (Finset.ne_of_mem_erase ht))
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
  have scaled : (r.comp (C z * X)).natDegree = r.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X z hz, mul_one]
  have reflected : (reflect d p).natDegree ≤ d := natDegree_reflect_le.trans (max_le le_rfl hp)
  -- Both sides are t ^ d f (1 / t). The left side has degree at most d, so r is constant.
  have key : reflect d p = X ^ d * r.comp (C z * X) := by
    refine agree (by omega) (natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)) fun t ht => ?_
    have := invertibleOfNonzero (inv_ne_zero ht)
    have flip := eval₂_reflect_mul_pow (RingHom.id F) t⁻¹ d p hp
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id, ← left] at flip
    have value := right (z * t)
    rw [divide, ite_eq_right (mul_ne_zero hz ht), div_mul_cancel_left₀ hz, ← flip] at value
    simp [← value, mul_comm (t ^ d), ht]
  obtain ⟨c, rfl⟩ : ∃ c, r = C c := by
    refine ⟨_, eq_C_of_natDegree_eq_zero ?_⟩
    by_cases zero : r.comp (C z * X) = 0
    · rw [← scaled, zero, natDegree_zero]
    · rw [key, natDegree_mul (pow_ne_zero _ X_ne_zero) zero, natDegree_X_pow] at reflected
      omega
  obtain rfl : p = C c := agree (by omega) (by simp) fun t ht => by
    have value := right (z / t)
    rw [divide, ite_eq_right (div_ne_zero hz ht), div_div_cancel₀ hz, left] at value
    simpa using value
  refine Submodule.mem_span_singleton.2 ⟨c, funext fun ω => ?_⟩
  cases ω with
  | infty => simpa [divide] using (right 0).symm
  | coe t => simpa using (left t).symm

/-- **The twist carries the rate.** For `q = 64` and local rate `1 / 2` on this graph, the rate is at most `1 / 65`
without the twist and at least `1 / 16` with it. -/
theorem twist_carries_the_rate [Fintype F] (hq : card F = 64) {z : F} (hz : z ≠ 0) :
    (projectiveLineCode F z 1 32).rate ≤ 1 / 65 ∧ 1 / 16 ≤ (projectiveLineCode F z 8 32).rate := by
  refine ⟨?_, le_trans (by norm_num) (code_on_projective_line F F 8 z hq hz (Subsingleton.elim ..) (1 / 2) 32
    (by norm_num) (by norm_num) (by rw [hq]; norm_num)).1⟩
  have dimension := (Submodule.finrank_mono (untwisted_le_one (d := 31) hz (by omega))).trans_eq
    (finrank_span_singleton one_ne_zero)
  have length : card (OnePoint F) = 65 := (card_option (α := F)).trans (by rw [hq])
  rw [rate, length]
  exact div_le_div_of_nonneg_right (Nat.cast_le_one.2 dimension) (by norm_num)

/-- The code with one parity check on all the positions is not a low-density code. -/
theorem card_le_of_isLowDensity [Fintype Ω] [Nonempty Ω] {w : ℕ}
    (low : IsLowDensity (ofParityCheck (.of fun (_ : Unit) (_ : Ω) => (1 : F))) w) : card Ω ≤ w := by
  classical
  obtain ⟨m, A, same, rows, -⟩ := low
  have mem (x : Ω → F) : ∑ ω, x ω = 0 ↔ A.mulVec x = 0 := by
    rw [← mem_ofParityCheck, ← same, mem_ofParityCheck]
    simp [funext_iff, Matrix.mulVec, dotProduct]
  have constant (j) (a b : Ω) : A j a = A j b := by
    have := congrFun ((mem (Pi.single a 1 - Pi.single b 1)).1 (by simp [Finset.sum_sub_distrib])) j
    simpa [Matrix.mulVec_sub, sub_eq_zero] using this
  obtain ⟨a⟩ := ‹Nonempty Ω›
  obtain ⟨j, hj⟩ : ∃ j, A j a ≠ 0 := by
    by_contra! zero
    simpa using (mem (Pi.single a 1)).2 (funext fun j => by simpa using zero j)
  have full : {ω | A j ω ≠ 0} = Set.univ := Set.eq_univ_of_forall fun b => (constant j b a).trans_ne hj
  simpa [full] using rows j

/-- Reed–Solomon codes fail under products of twists (Appendix A). For `q = h²` and `h = 2 ^ a`, the products
`f · f' ^ h` of polynomials of degree less than `h` span all functions. -/
theorem reedSolomon_mul_twist [Fintype F] {a : ℕ} (hq : card F = (2 ^ a) ^ 2) :
    reedSolomon (id : F → F) (2 ^ a) * frobeniusTwist (reedSolomon id (2 ^ a)) a = ⊤ := by
  refine top_unique ((reedSolomon_eq_top Function.injective_id le_rfl).ge.trans (reedSolomon_le.2 fun j hj => ?_))
  have low : j % 2 ^ a < 2 ^ a := Nat.mod_lt _ (Nat.two_pow_pos a)
  have high : j / 2 ^ a < 2 ^ a := Nat.div_lt_of_lt_mul (by rwa [hq, sq] at hj)
  have twisted : (fun t : F => (t ^ (j / 2 ^ a)) ^ 2 ^ a) ∈ frobeniusTwist (reedSolomon (id : F → F) (2 ^ a)) a :=
    Submodule.subset_span ⟨_, pow_mem_reedSolomon high, rfl⟩
  have split : (fun t : F => id t ^ j) = (fun t => id t ^ (j % 2 ^ a)) * fun t => (t ^ (j / 2 ^ a)) ^ 2 ^ a :=
    funext fun t => by rw [Pi.mul_apply, id, ← pow_mul, ← pow_add, Nat.mod_add_div']
  exact split ▸ Submodule.mul_mem_mul (pow_mem_reedSolomon low) twisted

variable (F) in
/-- A regular graph in which both parts have the rows of the plane as their vertices. -/
def rows : Hypergraph F 2 (F × F) where
  line _ ω t := (ω.1 + t, ω.2)

theorem vertex_rows (i : Fin 2) (ω : F × F) : (rows F).vertex i ω = (i, {x | x.2 = ω.2}) := by
  refine congrArg (Prod.mk i) (Set.ext fun x => ⟨?_, fun h => ⟨x.1 - ω.1, Prod.ext (by simp [rows]) h.symm⟩⟩)
  rintro ⟨t, rfl⟩
  rfl

theorem rows_isRegular : (rows F).IsRegular := fun _ _ _ _ same => add_left_cancel (congrArg Prod.fst same)

theorem not_connected_rows : ¬(rows F).Connected := fun connected => by
  have row {ω ω' : F × F} (walk : (rows F).Reachable ω ω') : ω.2 = ω'.2 := by
    induction walk with
    | refl => rfl
    | tail _ step ih => obtain ⟨_, _, rfl⟩ := step; exact ih
  exact zero_ne_one (row (connected (0, 0) (0, 1)))

/-- It has parallel edges, so it has a cycle through two edges. -/
theorem egirth_rows_le : (rows F).incidenceGraph.egirth ≤ 4 := by
  let v (i : Fin 2) : (F × F) ⊕ (rows F).vertices := .inr ⟨_, i, (0, 0), rfl⟩
  have adj (i : Fin 2) (t : F) : (rows F).incidenceGraph.Adj (.inl (t, 0)) (v i) :=
    ⟨nofun, .inl ⟨_, _, rfl, rfl, t, by simp [rows]⟩⟩
  have ne : v 0 ≠ v 1 := fun same => by simpa [vertex] using congrArg (·.1.1) (Sum.inr.inj same)
  refine SimpleGraph.egirth_le_length
    (w := .cons (adj 0 0) (.cons (adj 0 1).symm (.cons (adj 1 1) (.cons (adj 1 0).symm .nil)))) ?_
  simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def, ne, ne.symm, v]

variable [Fintype F]

/-- It does not expand: the two copies of one row span `q` edges. -/
theorem le_of_expands_rows {μ : ℝ} (expands : (rows F).Expands μ) : card F - 1 ≤ μ := by
  let vertexOf (p : Fin 2 × F) : Fin 2 × Set (F × F) := (p.1, {x | x.2 = p.2})
  have injective : vertexOf.Injective := fun p p' same =>
    Prod.ext (congrArg (·.1) same) ((Set.ext_iff.1 (congrArg (·.2) same) (0, p.2)).1 rfl)
  have all : (rows F).vertices = Set.range vertexOf := Set.ext fun v =>
    ⟨fun ⟨i, ω, h⟩ => ⟨(i, ω.2), (vertex_rows i ω).symm.trans h⟩,
      fun ⟨p, h⟩ => ⟨p.1, (0, p.2), (vertex_rows ..).trans h⟩⟩
  have inside : (rows F).edgesWithin (vertexOf '' {(0, 0), (1, 0)}) = Set.range fun t : F => (t, (0 : F)) := by
    ext ω
    have (i : Fin 2) : (rows F).vertex i ω = vertexOf (i, ω.2) := vertex_rows i ω
    simp [edgesWithin, this, injective.eq_iff, Prod.ext_iff (x := (_, (0 : F))), eq_comm (b := ω.2)]
  have bound := expands (vertexOf '' {(0, 0), (1, 0)}) (all ▸ Set.image_subset_range ..) (by simp)
  rw [inside, all, Set.ncard_image_of_injective _ injective, Set.ncard_pair (by simp),
    Set.ncard_range_of_injective injective, Set.ncard_range_of_injective (Prod.mk_left_injective _)] at bound
  have pos : (card F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  simp only [Nat.card_eq_fintype_card, card_prod, card_fin, Nat.cast_mul, Nat.cast_ofNat] at bound
  field_simp at bound
  linarith

/-- Its code has no distance, even at degree `0`: the indicator of one row is a codeword. -/
theorem le_of_relDistance_rows {δ : ℝ} (far : RelDistanceAtLeast ((rows F).code fun _ => 0) δ) : δ * card F ≤ 1 := by
  classical
  have weight := far (fun ω => if ω.2 = 0 then 1 else 0)
    ((mem_code_iff_polynomial ..).2 fun _ ω =>
      ⟨.C (if ω.2 = 0 then 1 else 0), (Polynomial.natDegree_C _).le, fun _ => Polynomial.eval_C.symm⟩)
    fun zero => by simpa using congrFun zero (0, 0)
  have count := hammingNorm_le_card (x := fun ω : F × F => if ω.2 = 0 then (1 : F) else 0)
    (s := Finset.univ ×ˢ {0}) fun ω hω => ite_eq_right fun zero => hω (by simp [← zero])
  have pos : (0 : ℝ) < card F := Nat.cast_pos.2 card_pos
  refine le_of_mul_le_mul_right ?_ pos
  rw [card_prod, Nat.cast_mul, ← mul_assoc] at weight
  rw [one_mul]
  exact weight.trans (Nat.cast_le.2 (by simpa using count))

end Tanner
