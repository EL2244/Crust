import ZetaRoundLemmas
/-! The lift [y], and the column rounds of the dual form with deletions. -/
open Polynomial Finset
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {F : Type*} [Field F]

/-- [y] = sum of conjugates times Lagrange polynomials -/
theorem lift_eq {B : Type*} [Field B] [Algebra B F] {n : ℕ} {ι : Type*} (φ : Fin (n + 1) → F →ₐ[B] F)
    (ζ : ι → F) (z : ι) (h : Function.Injective fun j => φ j (ζ z)) (p : B[X]) (hp : p.natDegree ≤ n)
    (t : F) : aeval t p = ∑ j, φ j (aeval (ζ z) p) * (Lg (fun z j => φ j (ζ z)) z j).eval t := by
  have := congrArg (eval t) (Lagrange.eq_interpolate (s := univ) h.injOn (f := p.map (algebraMap B F))
    (degree_le_natDegree.trans_lt (by
      have h1 : (p.map (algebraMap B F)).natDegree ≤ n := natDegree_map_le.trans hp
      rw [card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le h1)))
  simpa [Lagrange.interpolate_apply, eval_finsetSum, Lg, eval_map_algebraMap, aeval_algHom_apply] using this

variable (y : F → F) (W : F → F[X]) (k d0 : ℕ)
/-- an l-fit on T at the value θ: Δ(y x) W_θ(x) = P(x) -/
def Fit (T : Finset F) (θ : F) (Δ P : F[X]) : Prop :=
  Δ ≠ 0 ∧ Δ.natDegree ≤ d0 ∧ P.degree < k ∧ ∀ x ∈ T, Δ.eval (y x) * (W x).eval θ = P.eval x

variable {y W k d0} {d : ℕ} (hW : ∀ x, (W x).natDegree ≤ d)
include hW

lemma few (T : Finset F) (θ₀ : F) (h0 : ¬ ∃ Δ P, Fit y W k d0 T θ₀ Δ P) (Z : Finset F)
    (hZ : ∀ θ ∈ Z, ∃ Δ P, Fit y W k d0 T θ Δ P) : #Z ≤ (d0 + 1) * d := by
  let ev : F[X] →ₗ[F] (T → F) := LinearMap.pi fun x => leval (x : F)
  let N := (degreeLT F k).map ev
  let w : F → Fin (d0 + 1) → T → F := fun θ s x => y x ^ (s : ℕ) * (W x).eval θ
  let L : F → (Fin (d0 + 1) → F) →ₗ[F] (T → F) ⧸ N := fun θ =>
    N.mkQ ∘ₗ Fintype.linearCombination F (w θ)
  have hL : ∀ θ, (∃ Δ P, Fit y W k d0 T θ Δ P) ↔ ∃ c ≠ 0, L θ c = 0 := fun θ => by
    simp only [L, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Fintype.linearCombination_apply]
    constructor
    · rintro ⟨Δ, P, h1, h2, h3, h4⟩
      refine ⟨fun s => Δ.coeff s, fun e => h1 (leadingCoeff_eq_zero.1
        (congrFun e ⟨_, Nat.lt_succ_of_le h2⟩)), P, mem_degreeLT.2 h3, funext fun x => ?_⟩
      simp only [ev, LinearMap.pi_apply, leval_apply, ← h4 x x.2, Finset.sum_apply, Pi.smul_apply, w,
        smul_eq_mul, ← mul_assoc, ← sum_mul]
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le h2), ← Fin.sum_univ_eq_sum_range
        fun s => Δ.coeff s * y x ^ s]
    · rintro ⟨c, hc, P, h3, h4⟩
      refine ⟨∑ s, C (c s) * X ^ (s : ℕ), P, fun e => hc (funext fun s => by
        simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · s) e),
        natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_X_pow_le _ _).trans l.is_le,
        mem_degreeLT.1 h3, fun x hx => ?_⟩
      have := congrFun h4 ⟨x, hx⟩
      simp only [ev, LinearMap.pi_apply, leval_apply, Finset.sum_apply, Pi.smul_apply, w,
        smul_eq_mul] at this
      simp [this, eval_finsetSum, sum_mul, mul_assoc]
  obtain ⟨π, hπ⟩ := (L θ₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun c hc =>
    by_contra fun h => h0 ((hL θ₀).2 ⟨c, h, hc⟩))
  let A : Matrix (Fin (d0 + 1)) (Fin (d0 + 1)) F[X] := Matrix.of fun t s =>
    ∑ x : T, C (π (N.mkQ (Pi.single x 1)) t * y x ^ (s : ℕ)) * W x
  have hA : ∀ θ c, (A.map (eval θ)).mulVec c = π (L θ c) := fun θ c => by
    ext t
    have : ∀ s, w θ s = ∑ x, w θ s x • (Pi.single x 1 : T → F) := fun s => by
      ext x; simp [Finset.sum_apply, Pi.single_apply]
    simp only [L, LinearMap.comp_apply, Fintype.linearCombination_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine sum_congr rfl fun s _ => ?_
    rw [this s]
    simp only [A, Matrix.map_apply, Matrix.of_apply, eval_finsetSum, eval_mul, eval_C, map_sum,
      map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => by ring
  have hdet : ∀ θ, A.det.eval θ = 0 ↔ ∃ c ≠ 0, π (L θ c) = 0 := fun θ => by
    rw [← coe_evalRingHom, RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    simp only [← hA]; rfl
  have h1 : A.det ≠ 0 := fun e => by
    obtain ⟨c, hc, h⟩ := (hdet θ₀).1 (by rw [e, eval_zero])
    exact hc ((LinearMap.congr_fun hπ c).symm.trans h)
  refine (card_le_card (t := A.det.roots.toFinset) fun θ hθ => ?_).trans
    ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans ((deg_det A (fun _ => d) fun t s =>
      natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_C_mul_le _ _).trans (hW x)).trans
        (by simp))))
  obtain ⟨c, hc, h⟩ := (hL θ).1 (hZ θ hθ)
  exact Multiset.mem_toFinset.2 ((mem_roots h1).2 ((hdet θ).2 ⟨c, hc, by rw [h, map_zero]⟩))

/-- the pattern count for fits: a family of fits, at most s with one largest set, these at distinct θ -/
lemma fits_count [Infinite F] {ι : Type*} [Fintype ι] (S : Finset F) {r s : ℕ} (hk : 1 ≤ k)
    (hS : k + 2 * r ≤ #S) (hs1 : 1 ≤ s) (θ : ι → F) (Δ P : ι → F[X]) (T : ι → Finset F)
    (hT : ∀ a, T a = S.filter fun x => (Δ a).eval (y x) * (W x).eval (θ a) = (P a).eval x)
    (hF : ∀ a, Fit y W k d0 (T a) (θ a) (Δ a) (P a)) (hc : ∀ a, #S ≤ #(T a) + r)
    (hs : ∀ a, #{b | T b = T a} ≤ s) (h0 : ∀ a b, T a = T b → θ a = θ b → a = b) :
    Fintype.card ι ≤ ((#S - r) * r * d + s) * ((#S - r) * r + d0).choose d0 := by
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset (∏ a, Δ a).roots.toFinset
  have hu' : ∀ a, (Δ a).eval u ≠ 0 := fun a h => hu (Multiset.mem_toFinset.2 ((mem_roots
    (prod_ne_zero_iff.2 fun a _ => (hF a).1)).2 (by
      rw [IsRoot, eval_prod]; exact prod_eq_zero (mem_univ a) h)))
  have := patterns_bi (σ := Fin d0) (d := d) S hk hS hs1
    (fun a o => o.elim (θ a) fun i => (taylor u (Δ a)).coeff (i + 1) / (Δ a).eval u)
    (fun x => ∑ o : Option (Fin d0), ∑ l : Fin (d + 1), MvPolynomial.monomial
      (Finsupp.single none (l : ℕ) + o.elim 0 fun i => Finsupp.single (some i) 1)
      ((o.elim 1 fun i => (y x - u) ^ ((i : ℕ) + 1)) * (W x).coeff l)) (fun x m hm => ?_)
    (fun a => C ((Δ a).eval u)⁻¹ * P a) (fun a => ?_) T (fun a => ?_) hc hs h0
  · simpa using this
  · obtain ⟨o, -, hm⟩ := mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨l, -, hm⟩ := mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [mem_singleton.1 (MvPolynomial.support_monomial_subset hm)]
    cases o <;> simp [l.is_le]
  · rw [C_mul']; exact (degree_smul_le _ _).trans_lt (hF a).2.2.1
  · rw [hT]
    refine filter_congr fun x _ => ?_
    have h1 : (W x).eval (θ a) = ∑ l : Fin (d + 1), (W x).coeff l * θ a ^ (l : ℕ) := by
      rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hW x)), ← Fin.sum_univ_eq_sum_range
        fun s => (W x).coeff s * θ a ^ s]
    have h2 : (Δ a).eval (y x) = (Δ a).eval u +
        ∑ i : Fin d0, (taylor u (Δ a)).coeff (i + 1) * (y x - u) ^ ((i : ℕ) + 1) := by
      rw [← taylor_eval_sub u, eval_eq_sum_range' (n := d0 + 1) (by
        rw [natDegree_taylor]; exact Nat.lt_succ_of_le (hF a).2.1), sum_range_succ', taylor_coeff_zero,
        pow_zero, mul_one, add_comm, ← Fin.sum_univ_eq_sum_range
          fun s => (taylor u (Δ a)).coeff (s + 1) * (y x - u) ^ (s + 1)]
    rw [eval_mul, eval_C, eq_inv_mul_iff_mul_eq₀ (hu' a)]
    refine Eq.congr_left ?_
    rw [h2, h1, Fintype.sum_option, map_add, add_mul, mul_add]
    simp only [map_sum, MvPolynomial.eval_monomial, Option.elim, add_zero, one_mul, sum_mul, mul_sum]
    congr 1
    · simp
    · rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add])]
      have := hu' a
      simp only [pow_zero, Finsupp.prod_single_index, pow_one]
      field_simp

/-- **Column round of the dual form**, with ι deleted points: values θ with a fit on a set of
#S - r points on which θ₀ (the indeterminate) has none. -/
theorem dual_round [Infinite F] (S : Finset F) {r j : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hj : j ≤ r)
    (hS : k + 2 * r ≤ #S + j) (θ₀ : F) (Z : Finset F) (hZ : ∀ θ ∈ Z, ∃ T ⊆ S, #T + r = #S ∧
      (∃ Δ P, Fit y W k d0 T θ Δ P) ∧ ¬ ∃ Δ P, Fit y W k d0 T θ₀ Δ P) :
    #Z * r.choose j ≤ (#S).choose j *
      (((#S - r) * (r - j) + d0 + 1) * d * ((#S - r) * (r - j) + d0).choose d0) := by
  choose! U hU hr hf hn using hZ
  choose! Δ P hf using hf
  rw [← card_powersetCard j S]
  refine card_mul_le_card_mul (fun θ J => J ⊆ S \ U θ) (fun θ hθ => ?_) fun J hJ => ?_
  · have : #(S \ U θ) = r := by have := card_sdiff_add_card_eq_card (hU θ hθ); have := hr θ hθ; omega
    rw [← this, ← card_powersetCard]
    exact card_le_card fun J hJ => (mem_bipartiteAbove _).2 ⟨mem_powersetCard.2
      ⟨(mem_powersetCard.1 hJ).1.trans sdiff_subset, (mem_powersetCard.1 hJ).2⟩,
      (mem_powersetCard.1 hJ).1⟩
  obtain ⟨hJ1, hJ2⟩ := mem_powersetCard.1 hJ
  have hc := card_sdiff_add_card_eq_card hJ1
  generalize hY : Z.bipartiteBelow (fun θ J => J ⊆ S \ U θ) J = Y
  have hY' : ∀ θ ∈ Y, θ ∈ Z ∧ J ⊆ S \ U θ := fun θ h => by
    rw [← hY] at h; exact (mem_bipartiteBelow _).1 h
  obtain ⟨T, hT⟩ : ∃ T : Y → Finset F, ∀ a, T a = (S \ J).filter fun x =>
    (Δ a).eval (y x) * (W x).eval (a : F) = (P a).eval x := ⟨_, fun _ => rfl⟩
  have hUT : ∀ a : Y, U a ⊆ T a := fun a x hx => hT a ▸ mem_filter.2 ⟨mem_sdiff.2
    ⟨hU a (hY' a a.2).1 hx, fun h => (mem_sdiff.1 ((hY' a a.2).2 h)).2 hx⟩,
    (hf a (hY' a a.2).1).2.2.2 x hx⟩
  have hF : ∀ a : Y, Fit y W k d0 (T a) a (Δ a) (P a) := fun a =>
    have h := hf a (hY' a a.2).1
    ⟨h.1, h.2.1, h.2.2.1, fun x hx => by rw [hT] at hx; exact (mem_filter.1 hx).2⟩
  have := fits_count hW (ι := Y) (S \ J) (r := r - j) (s := (d0 + 1) * d) hk (by omega)
    (Nat.mul_pos (by omega) hd) (fun a => a) (fun a => Δ a) (fun a => P a) T hT hF
    (fun a => by have := card_le_card (hUT a); have := hr a (hY' a a.2).1; omega)
    (fun a => ?_) fun a b _ h => Subtype.ext h
  · rw [show #(S \ J) - (r - j) = #S - r by omega, Fintype.card_coe, ← add_mul] at this
    exact this
  · rw [← card_image_of_injective _ Subtype.val_injective]
    refine few hW (T a) θ₀ (fun ⟨D, Q, h⟩ => hn a (hY' a a.2).1
      ⟨D, Q, h.1, h.2.1, h.2.2.1, fun x hx => h.2.2.2 x (hUT a hx)⟩) _ fun θ hθ => ?_
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hθ
    exact ⟨_, _, (mem_filter.1 hb).2 ▸ hF b⟩
#print axioms lift_eq
#print axioms dual_round
end ShortAgreementSets
