import RowLevels.FoldClaimSoundness
/-! Honest tables pass; levels exist. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma Lam_deg (l : Lvl B F) (he : 0 < l.e) (ζ : F) (Z : Fin l.e → F) :
    (l.Lam ζ Z).natDegree ≤ finrank B F * l.μ + (l.e - 1) := by
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_mul_le.trans (add_le_add ?_
    (natDegree_le_pred (poly_degree Z)))))
  · rw [natDegree_comp, natDegree_map, l.σ.deg]
    have := natDegree_le_of_degree_le (Lz_deg (B := B) 1 ζ).le
    rw [C_1, one_mul] at this
    exact (Nat.mul_le_mul_right _ this).trans (Nat.le_add_right _ _)
  · rw [natDegree_comp, natDegree_map, l.σ.deg, mz, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp

theorem tail_complete (l : Lvl B F) (he : 0 < l.e) {τ : ℕ} (ε₈ : ℝ≥0) (z : Fin τ → Fin l.c.ν → F)
    (g : l.c.Row) (ω : Dual F l.c.Row) (χ : Fin l.τ' → l.Z) :
    (l.tail ε₈ z (fun t => l.c.ext (z t) g) (ω, ω g) χ).Complete fun o =>
      o.Test ∧ o.Eqs (trX B (l.Lam o.ζ o.Z * l.c.poly g)) ∧
      o.pass (fun x => ev (l.c.poly g) x) (trX B (l.Lam o.ζ o.Z * l.c.poly g)) = univ := by
  have : Module.Finite B F := Module.Finite.of_finite
  let θ := finBasis B F
  let f : Table B (Fin (finrank B F) × (Fin l.ν → Bool)) l.H := fun j =>
    ⟨l.σ.cmp (lx (θ.coord j.1) (l.c.poly g)) j.2,
      mem_degreeLT.2 (l.σ.cmp_deg (lx_deg _ (l.hk ▸ l.c.poly_deg g)) _)⟩
  have hw : l.σ.word θ f = l.c.poly g := by
    rw [← lx_basis θ (l.c.poly g)]
    exact sum_congr rfl fun a _ => (mul_comm _ _).trans (congrArg (fun p : B[X] => p.map (algebraMap B F) * C (θ a))
      (l.σ.asm_cmp (lx (θ.coord a) (l.c.poly g))))
  refine ⟨fun j i => (l.c.poly g).eval (conj B i (χ j).1), fun γ => (Proto.complete_bind _ _).2 ?_⟩
  have hc := cube_complete _ (l.part (ω + ∑ t, γ t • l.extD (z t))) fun u => PolyMultLevels.fold θ fun a => (f (a, u) : B[X])
  rw [part_sum, hw, l.hco] at hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, extD_eq] at hc
  refine hc.mono fun o ho => ⟨⟨_, Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (eqw o.1 u)
    (mem_degreeLT.2 (deg_sum_lt univ fun a _ => deg_mul_lt (D := C (θ a)) (d := 0) (natDegree_C _).le
      (P := (f (a, u) : B[X]).map (algebraMap B F))
      (by rw [degree_map]; exact mem_degreeLT.1 (f (a, u)).2) le_rfl))⟩, fun a => ⟨ho, ⟨lx_deg _
      (deg_mul_lt (Lam_deg l he _ _) (l.c.poly_deg g) (by rw [Lvl.N₁]; omega)), ?_, fun j => ?_⟩,
    filter_true_of_mem fun x _ => (lx_eval _ _ _).trans (by rw [eval_mul]; rfl)⟩⟩
  · have hs : ∀ u (p : Fin (finrank B F) → B[X]), l.σ.cmp (∑ i, p i) u = ∑ i, l.σ.cmp (p i) u := fun u p =>
      map_sum (AddMonoidHom.mk' (l.σ.cmp · u) fun p q => cmp_add l p q u) p univ
    have := fun i => congrFun (psi_eq l θ (l.hZ _ a.1.2) a.2) i
    dsimp only
    rw [trX_split θ]
    simp only [← this, lateMult, add_mul, mul_assoc, hs, cmp_add, cmp_semi, map_sum, map_add,
      map_mul, minpoly.aeval, zero_mul, add_zero, Lz_at (l.hZ _ a.1.2), eval_finsetSum, eval_smul, eval_mul,
      eval_C, eval_map_algebraMap, smul_eq_mul]
    rfl
  · simp only [trX_at, eval_mul]

lemma moved (c : Code B F) {τ h : ℕ} (z : c.Pts τ (h + 1)) (φ : Tab (h + 1) c.Row) (y : F) :
    c.move z (fun t => c.val (z t) φ) (fun t => c.val (c.rest z t) (slope c.lag φ)) y =
      fun t => c.val (c.rest z t) (FoldTowerTests.fold c.lag y φ) := funext fun t => by
  rw [Code.move, c.val_succ, c.val_fold, c.val_fold]; ring

lemma tail_claim (l : Lvl B F) {τ : ℕ} (ε₈ : ℝ≥0) (z : Fin τ → Fin l.c.ν → F) (v cl χ) {good : l.End → Prop}
    (h : (l.tail ε₈ z v cl χ).Complete good) : (l.tail ε₈ z v cl χ).Complete fun o => o.claim = cl ∧ good o :=
  h.imp fun _ h γ => (Proto.complete_bind _ _).2 (((Proto.complete_bind _ _).1 (h γ)).mono
    fun _ h => h.imp fun _ h a => ⟨rfl, h a⟩)

theorem folds_complete (l : Lvl B F) (he : 0 < l.e) {τ r : ℕ} (εf εχ ε₈ : ℝ≥0) (z : l.c.Pts τ (r + 1))
    (φ : Tab (r + 1) l.c.Row) (ω : (Fin (r + 1) → F) → Dual F l.c.Row) :
    (l.folds εf εχ ε₈ z (fun t => l.c.val (z t) φ) fun t => l.c.val (l.c.rest z t) (slope l.c.lag φ)).Complete
      fun o => o.2.claim.1 = ω o.1 ∧ o.2.Test ∧
        ∃ G, o.2.Eqs G ∧ o.2.pass (fun x => foldAll l.c.lag o.1 (l.c.col φ x)) G = univ := by
  induction r with
  | zero =>
    refine ⟨fun y => (ω ![y], ω ![y] (foldAll l.c.lag ![y] φ)), fun a => (Proto.complete_bind _ _).2 ?_⟩
    rw [moved]
    refine (tail_claim l _ _ _ _ _ (tail_complete l he ε₈ (fun t => (z t).2) (foldAll l.c.lag ![a.1] φ)
      (ω ![a.1]) a.2)).mono fun o ho => ⟨congrArg Prod.fst ho.1, ho.2.1, _, ho.2.2.1, ?_⟩
    simpa only [l.c.ev_foldAll] using ho.2.2.2
  | succ r ih =>
    intro y
    dsimp only
    rw [moved]
    refine ⟨_, (Proto.complete_bind _ _).2 ((ih (l.c.rest z) (FoldTowerTests.fold l.c.lag y φ)
      fun ys => ω (Fin.cons y ys)).mono fun o ho => ?_)⟩
    simpa only [Proto.Complete, foldAll_cons, l.c.col_fold] using ho

lemma gen_card (h4 : finrank B F = 4) :
    Fintype.card F - Fintype.card B ^ 2 ≤ #{ζ : F | IsGenerator B ζ} := by
  have : Module.Finite B F := Module.Finite.of_finite
  have h1 := card_filter_add_card_filter_not (s := univ) fun ζ : F => IsGenerator B ζ
  have hq : 1 < Fintype.card B ^ 2 := Nat.one_lt_pow (by omega) Fintype.one_lt_card
  have h2 : #{ζ : F | ¬ IsGenerator B ζ} ≤ Fintype.card B ^ 2 := by
    refine (card_le_degree_of_subset_roots (p := X ^ Fintype.card B ^ 2 - X) fun ζ hζ => ?_).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq F hq).le
    have hζ : ¬ IsGenerator B ζ := by simpa using hζ
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F hq)]
    set K := IntermediateField.adjoin B {ζ}
    have := Fintype.ofFinite K
    have d : finrank B K ∣ 2 ^ 2 := ⟨finrank K F, h4.symm.trans (finrank_mul_finrank B K F).symm⟩
    have n4 : finrank B K ≠ 4 := fun e => hζ (IntermediateField.eq_of_le_of_finrank_eq le_top
      (by rw [e, IntermediateField.finrank_top', h4]))
    have e := congrArg Subtype.val (fix (E := B) (⟨ζ, IntermediateField.mem_adjoin_simple_self B ζ⟩ : K))
    obtain ⟨i, hi, e2⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
    simp only [e2, SubmonoidClass.mk_pow] at e n4
    simp only [IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    interval_cases i
    · rw [pow_zero, pow_one] at e
      rw [sq, pow_mul, e, e]
    · exact e
    · exact absurd rfl n4
  rw [card_univ] at h1
  omega

theorem level_exists (Dom : Finset B) {ν H lc : ℕ} (e τ' : ℕ) (h2 : 2 ≤ 2 ^ ν * H) (hn : 2 ^ ν * H < #Dom)
    (hc : 2 ^ ν * H ≤ 2 ^ lc) (h4 : finrank B F = 4) : ∃ l : Lvl B F, l.c.Dom = Dom ∧ l.ν = ν ∧ l.μ = 2 ^ ν ∧
      l.H = H ∧ l.e = e ∧ l.τ' = τ' ∧ l.c.ν = lc ∧ Fintype.card F - Fintype.card B ^ 2 ≤ #l.Z := by
  obtain ⟨idx, hi⟩ := idx_exists hc
  let c : Code B F := ⟨Dom, 2 ^ ν * H, lc, fun I => X ^ (I : ℕ), fun I => by
    rw [degree_X_pow]; exact_mod_cast I.2, by
      simpa [Function.comp_def, X_pow_eq_monomial] using
        (basisMonomials B).linearIndependent.comp _ Fin.val_injective,
    cellsOf idx, cellsOf_inj hi, true, h2, hn⟩
  obtain ⟨co, hco⟩ := c.polyL.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.poly_inj)
  exact ⟨⟨c, ν, 2 ^ ν, H, e, τ', ⟨X ^ 2 ^ ν, monic_X_pow _, natDegree_X_pow _, by positivity,
    (degreeLT.basis B _).reindex (Fintype.equivFinOfCardEq (by simp)).symm⟩, rfl, co,
    fun g => LinearMap.congr_fun hco g, {ζ | IsGenerator B ζ}, fun ζ h => (mem_filter.1 h).2⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, gen_card h4⟩
end BlockRowFolds.BlockRowProofs
