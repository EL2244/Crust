import ParamCounts.JoinHelpers
/-! The table that is read off halves is made of halves; conjugations exist. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B I W A : Type} [Field B] [Fintype I] {μ H : ℕ} {τ : B →+* B}

lemma asmRat_lin (σ : Split B B I μ) (a b : B) (φ ψ : I → RatFunc B) :
    σ.asmRat (fun u => a • φ u + b • ψ u) = rat (C a) * σ.asmRat φ + rat (C b) * σ.asmRat ψ := by
  have e : ∀ (c : B) (x : RatFunc B), c • x = rat (C c) * x := fun c x => by
    rw [← mul_one (C c), rat_C_mul, rat, map_one, smul_one_mul]
  simp only [Split.asmRat, e, subst_eq σ.sg_pos, map_add, map_mul (substHom _), substHom_rat, aeval_C,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by rw [← C_eq_algebraMap, ← C_eq_algebraMap]; ring

lemma rd_halves (σ : Split B B I μ) (hσ : σ.sg.map τ = σ.sg) (hb : ∀ u, (σ.b u : B[X]).map τ = σ.b u)
    (pr : Projection B H) (hpr : ∀ φ, (pr.pr φ : B[X]) = (φ.num /ₘ φ.denom) %ₘ X ^ H)
    (lam lam' : A → B) (E : B[X]) (P : W → B[X]) :
    ∃ g : W × I → B[X], ∀ (j : W × A) u, (pr.pr (σ.cmpRat (halves τ lam lam' E P j) u) : B[X]) =
      C (lam j.2) * g (j.1, u) + C (lam' j.2) * (g (j.1, u)).map τ := by
  have inv : ∀ φ, σ.cmpRat (σ.asmRat φ) = φ := Function.leftInverse_invFun σ.asmRat_inj
  have ae : ∀ p : B[X], aeval σ.sg (p.map τ) = (aeval σ.sg p).map τ := fun p => by
    simp only [← comp_eq_aeval, map_comp, hσ]
  wlog hE : E ≠ 0 generalizing E P
  · obtain ⟨g, hg⟩ := this 1 0 one_ne_zero
    exact ⟨g, fun j u => by rw [← hg, not_not.1 hE]; simp [halves]⟩
  obtain ⟨N, D', hN, -, e, h, -⟩ := σ.components (B₀ := B) hE le_rfl
  have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
  have h' : ∀ p : B[X], rat (p.map τ) / rat (E.map τ) =
      σ.asmRat fun u => rat ((σ.cmp (D' * p) u).map τ) / rat (N.map τ) := fun p => by
    have : σ.asm (fun u => (σ.cmp (D' * p) u).map τ) = (D' * p).map τ := by
      conv_rhs => rw [← σ.asm_cmp (D' * p)]
      simp only [Split.asm, Polynomial.map_sum, Polynomial.map_mul, hb, ae]
    rw [σ.asmRat_div, this, ae, ← e, rat_cross (map_ne_zero hE) (map_ne_zero (mul_ne_zero hE hD'))]
    simp only [Polynomial.map_mul]
    ring
  refine ⟨fun j => (σ.cmp (D' * P j.1) j.2 /ₘ N) %ₘ X ^ H, fun j u => ?_⟩
  rw [halves, h, h', ← asmRat_lin, inv]
  simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, hpr, polyPart_div _ hN,
    polyPart_div _ (hN.map τ), smul_eq_C_mul, map_modByMonic τ (monic_X_pow H), map_divByMonic τ hN,
    Polynomial.map_pow, map_X]

lemma conj_aux [Fintype B] {m : ℕ} (hm : 0 < m) (hB : Fintype.card B = 2 ^ (m + m)) :
    ∃ τ : B →+* B, (∀ x, τ (τ x) = x) ∧ #{x | τ x = x} = 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP B 2 := charP_of_card_eq_prime_pow hB
  have inv : ∀ x : B, iterateFrobenius B 2 m (iterateFrobenius B 2 m x) = x := fun x => by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, ← hB, FiniteField.pow_card]
  refine ⟨iterateFrobenius B 2 m, inv, ?_⟩
  have h1 : 1 < 2 ^ m := Nat.one_lt_two_pow hm.ne'
  generalize hK : ({x | iterateFrobenius B 2 m x = x} : Finset B) = K
  have mem : ∀ x, x ∈ K ↔ iterateFrobenius B 2 m x = x := fun x => by simp [← hK]
  refine le_antisymm ?_ (Nat.mul_self_le_mul_self_iff.1 ?_)
  · have h0 := FiniteField.X_pow_card_sub_X_ne_zero B h1
    refine (card_le_card (t := (X ^ 2 ^ m - X : B[X]).roots.toFinset) fun x hx => ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (FiniteField.X_pow_card_sub_X_natDegree_eq B h1).le))
    have := (mem x).1 hx
    rw [iterateFrobenius_def] at this
    simp [h0, this]
  · rw [← pow_add, ← hB, ← card_univ]
    refine card_le_mul_card_image_of_maps_to (f := fun x => iterateFrobenius B 2 m x + x)
      (fun x _ => (mem _).2 (by rw [map_add, inv, add_comm])) _ fun b _ => ?_
    obtain h | ⟨x, hx⟩ := ({x | iterateFrobenius B 2 m x + x = b} : Finset B).eq_empty_or_nonempty
    · simp [h]
    refine card_le_card_of_injOn (fun y => y + x) (fun y hy => (mem _).2 ?_) fun _ _ _ _ => add_right_cancel
    have a := (mem_filter.1 hx).2
    have c := (mem_filter.1 hy).2
    have two : (2 : B) = 0 := CharTwo.two_eq_zero
    rw [map_add]
    linear_combination a + c + (b - x - y) * two

lemma conj_exists [Fintype B] (hB : Fintype.card B = 2 ^ 64) :
    ∃ τ : B →+* B, (∀ x, τ (τ x) = x) ∧ #{x | τ x = x} = 2 ^ 32 ∧ ∃ b, τ b ≠ b := by
  obtain ⟨τ, h1, h2⟩ := conj_aux (m := 32) (by norm_num) hB
  refine ⟨τ, h1, h2, by_contra fun h => ?_⟩
  push Not at h
  rw [filter_true_of_mem fun x _ => h x, card_univ, hB] at h2
  norm_num at h2

lemma split_fixed (B I : Type) [Field B] [Fintype I] {μ : ℕ} (h : Fintype.card I = μ) (hμ : 0 < μ) :
    ∃ σ : Split B B I μ, ∀ τ : B →+* B, σ.sg.map τ = σ.sg ∧ ∀ u, (σ.b u : B[X]).map τ = σ.b u := by
  obtain ⟨σ, h1, h2⟩ := split_monomial B hμ
  exact ⟨{ σ with b := σ.b.reindex (Fintype.equivFinOfCardEq h).symm }, fun τ =>
    ⟨by simp [h1], fun u => by simp [h2]⟩⟩

end SeedParamCount
