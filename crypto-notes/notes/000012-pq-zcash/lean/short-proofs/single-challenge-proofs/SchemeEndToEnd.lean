import Mathlib
import UnconditionalGridPart
import WeakMajorisation
open Finset Polynomial Polynomial.Bivariate

namespace GridDivision
variable {K : Type*} [Field K]
open Classical in
/-- **Lemma E3 on polynomials.**  cl = the claimed positions; H lanes, w = dW-1, d = dQ, dP = m + d, kV = k0+tc-1; σ = Frobenius maps;
the check read in the s components; V, Psi rows have the stated low coefficients and ARBITRARY tails; bit = coordinates of the
U-rows interpolated on the k least failing columns L; Ws = W*.  Then W* satisfies the relation on every lane. -/
theorem scheme_end_to_end {k0F U Rr H A R Cl : Type*} [Field k0F] [Algebra k0F K] [Fintype U] [Fintype Rr] [Fintype H] [Fintype A]
    [Fintype R] [Fintype Cl] (be : Module.Basis U k0F K) (σ : U → K →ₐ[k0F] K) (hσ : Function.Injective σ)
    (k k0 kV d w eX eY : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (hw : w ≤ d - 1) (hkV : kV ≤ k - 1)
    (x : Cl → K) (y : R → K) (h : H → K) (hx : Function.Injective x) (hy : Function.Injective y) (hh : Function.Injective h)
    (yh : ∀ r l, y r ≠ h l) (lam : Rr → K[X]) (dl : ∀ ρ, (lam ρ).natDegree ≤ w)
    (cl : ℕ → Prop) (out : ℕ → Fin k × U → K) (Φ : ℕ → K → (Fin k × U → K) → K)
    (hΦ : ∀ p, cl p → ∀ (Ws : Fin k × U → K[X]), (∀ v, (Ws v).natDegree ≤ w) →
      ∃ f : K[X], f.degree < (Fintype.card H + d : ℕ) ∧ ∀ z, f.eval z = Φ p z fun v => (Ws v).eval z)
    (o : A → ℕ) (ho : ∀ i, o i + kV ≤ k - 1) (M : A → H → H → K) (cc : H → K[X]) (dcc : ∀ l, (cc l).natDegree ≤ k - 1)
    (W : R → Fin k × U → K) (rV rΨ : R → K[X]) (Uc : Rr → Cl → K) (cV cΨ : Cl → K[X])
    (hrV : ∀ r, (rV r).natDegree ≤ kV ∧ ∀ p < k0, (rV r).coeff p = ∑ v, out p v * W r v)
    (hrΨ : ∀ r, (rΨ r).natDegree ≤ k - 1 ∧ ∀ p, cl p → (rΨ r).coeff p = Φ p (y r) (W r))
    (hcV : ∀ c, (cV c).natDegree ≤ w)
    (hcΨ : ∀ c, (cΨ c).natDegree ≤ Fintype.card H + d - 1 ∧
      ∀ l, (cΨ c).eval (h l) = ∑ i, x c ^ o i * ∑ l', M i l l' * (cV c).eval (h l') + (cc l).eval (x c))
    (fail : R → Cl → Prop) (pass : ∀ r c, ¬ fail r c →
      (∀ j, ∑ p : Fin k, ∑ u, σ j (x c ^ p.val * be u) * W r (p, u) = ∑ ρ, σ j (Uc ρ c) * (lam ρ).eval (y r)) ∧
      (rV r).eval (x c) = (cV c).eval (y r) ∧ (rΨ r).eval (x c) = (cΨ c).eval (y r))
    (F : ℕ) (hF : F = ∑ c, (univ.filter fun r => fail r c).card)
    (i : F < (eX+1)*(eY+1)) (ii : (k-1+eX) * Fintype.card R + (d-1+eY) * Fintype.card Cl < Fintype.card R * Fintype.card Cl)
    (iii : Fintype.card H + d + F / (Fintype.card Cl + 1 - min eX (F / (Fintype.card R + 1 - eY - d)) - k) ≤ Fintype.card R)
    (L : Finset Cl) (hL : L.card = k)
    (least : ∀ c ∈ L, ∀ c' ∉ L, (univ.filter fun r => fail r c).card ≤ (univ.filter fun r => fail r c').card)
    (bit : Rr → Fin k → U → k0F) (hU : ∀ ρ, ∀ c ∈ L, Uc ρ c = ∑ p, (∑ u, bit ρ p u • be u) * x c ^ p.val)
    (Ws : H → Fin k × U → K) (hWs : ∀ l v, Ws l v = ∑ ρ, bit ρ v.1 v.2 • (lam ρ).eval (h l)) (l : H) (p : ℕ) (hp : p < k0) (hc : cl p) :
    Φ p (h l) (Ws l) = ∑ i, (if o i ≤ p then ∑ l', M i l l' * ∑ v, out (p - o i) v * Ws l' v else 0) + (cc l).coeff p := by
  set Z := Lagrange.nodal univ h with hZ
  have Zm : Z.Monic := Lagrange.nodal_monic
  have Zd : Z.natDegree = Fintype.card H := by rw [hZ, Lagrange.natDegree_nodal, card_univ]
  have Zh : ∀ l, Z.eval (h l) = 0 := fun l => Lagrange.eval_nodal_at_node (mem_univ l)
  have Zy : ∀ r, Z.eval (y r) ≠ 0 := fun r => Lagrange.eval_nodal_not_at_node fun l _ => yh r l
  set Il := fun (P : K[X][X]) l => ∑ i, X ^ o i * ∑ l', C (M i l l') * ev (h l') (swap P) + cc l with hI
  set row : U → R → K[X] := fun j r => ∑ p : Fin k, C (∑ u, σ j (be u) * W r (p, u)) * X ^ p.val with hrow
  set col : U → Cl → K[X] := fun j c => ∑ ρ, C (σ j (Uc ρ c)) * lam ρ with hcol
  have er : ∀ j r c, (row j r).eval (σ j (x c)) = ∑ p : Fin k, ∑ u, σ j (x c ^ p.val * be u) * W r (p, u) := fun j r c => by
    simp only [hrow, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [map_mul, map_pow]; ring
  have ec : ∀ j r c, (col j c).eval (y r) = ∑ ρ, σ j (Uc ρ c) * (lam ρ).eval (y r) := fun j r c => by
    simp only [hcol, eval_finset_sum, eval_mul, eval_C]
  obtain ⟨P, PQ, p1, q1, q2, g1, g2⟩ := grid_unconditional (S := Option U) k d (Fintype.card H + d) eX eY hk hd
    (fun j => j.elim x fun j c => σ j (x c)) y (fun j => by cases j; exacts [hx, (σ _).injective.comp hx]) hy
    (fun j => j.elim kV fun _ => k - 1) (fun _ => w) (fun j => by cases j; exacts [hkV, le_rfl]) (fun _ => hw)
    (fun j => j.elim rV row) (fun j => j.elim cV col)
    (fun j r => by
      cases j
      · exact (hrV r).1
      · exact natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt p.isLt))
    (fun j c => by
      cases j
      · exact hcV c
      · exact natDegree_sum_le_of_forall_le _ _ fun ρ _ => (natDegree_C_mul_le _ _).trans (dl ρ))
    fail (fun j r c f => by
      cases j with
      | none => exact (pass r c f).2.1
      | some j => exact (er j r c).trans (((pass r c f).1 j).trans (ec j r c).symm))
    none (fun P r => C (Z.eval (y r))⁻¹ * (rΨ r - ∑ l, C ((Lagrange.basis univ h l).eval (y r)) * Il P l)) (fun c => cΨ c /ₘ Z)
    (fun P r hP => (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hrΨ r).1
      (natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le
        (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans (le_trans (add_le_add (natDegree_X_pow_le _)
          (natDegree_sum_le_of_forall_le _ _ fun l' _ => (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hP))) (ho i)))
        (dcc l)))))))
    (fun c => by rw [natDegree_divByMonic _ Zm, Zd]; have := (hcΨ c).1; omega)
    (fun P r c f e => by
      change cV c = ev (x c) P at e
      change Polynomial.eval (x c) _ = _
      have m := modByMonic_add_div (cΨ c) Z
      have e1 : ∀ l, (Il P l).eval (x c) = (cΨ c %ₘ Z).eval (h l) := fun l => by
        have := congrArg (eval (h l)) m
        rw [eval_add, eval_mul, Zh, zero_mul, add_zero] at this
        rw [this, (hcΨ c).2, e]
        simp only [hI, eval_add, eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C, ev_swap]
      have e2 := congrArg (eval (y r)) (Lagrange.eq_interpolate (s := univ) (v := h) (f := cΨ c %ₘ Z) hh.injOn
        (by have := degree_modByMonic_lt (cΨ c) Zm; rwa [hZ, Lagrange.degree_nodal] at this))
      have e3 := congrArg (eval (y r)) m
      rw [Lagrange.interpolate_apply] at e2
      simp only [eval_mul, eval_C, eval_sub, eval_add, eval_finset_sum, e1, (pass r c f).2.2] at e2 e3 ⊢
      simp only [mul_comm (eval (y r) (Lagrange.basis univ h _))]
      rw [← e2, ← e3]; have := Zy r; field_simp; ring)
    F hF i ii iii L hL least
  set G := univ.filter fun r => (∀ j : Option U, j.elim rV row r = ev (y r) (swap (P j))) ∧
    C (Z.eval (y r))⁻¹ * (rΨ r - ∑ l, C ((Lagrange.basis univ h l).eval (y r)) * Il (P none) l) = ev (y r) (swap PQ) with hG
  replace g2 : Fintype.card H + d ≤ G.card := by convert g2
  set Wp : Fin k × U → K[X] := fun v => ∑ ρ, C (algebraMap k0F K (bit ρ v.1 v.2)) * lam ρ with hWp
  have dW : ∀ v, (Wp v).natDegree ≤ w := fun v =>
    natDegree_sum_le_of_forall_le _ _ fun ρ _ => (natDegree_C_mul_le _ _).trans (dl ρ)
  have eW : ∀ v z, (Wp v).eval z = ∑ ρ, bit ρ v.1 v.2 • (lam ρ).eval z := fun v z => by
    simp only [hWp, eval_finset_sum, eval_mul, eval_C, Algebra.smul_def]
  have gW : ∀ r ∈ G, ∀ v, W r v = (Wp v).eval (y r) := fun r hr v => by
    rw [eW]
    refine GridLocatorCount.bits be σ hσ k x hx L hL.ge (fun p u => W r (p, u)) _ Uc bit hU (fun j c hc => ?_) v.1 v.2
    have a1 : row j r = _ := (mem_filter.1 hr).2.1 (some j)
    have a2 : col j c = _ := g1 c hc (some j)
    rw [← er, ← ec, a1, a2, ev_swap]; rfl
  have dg : ∀ (f : K[X]) (n : ℕ), f.natDegree < n → f.degree < n := fun f n h2 =>
    degree_le_natDegree.trans_lt (by exact_mod_cast h2)
  have cd : ∀ (Q : K[X][X]) t, ((swap Q).coeff t).natDegree ≤ Q.natDegree := fun Q t => by
    simpa only [swap_swap_apply] using cdeg (swap Q) t
  have cV' : ∀ t < k0, (swap (P none)).coeff t = ∑ v, C (out t v) * Wp v := fun t ht => by
    by_contra ne
    have := GridLocatorCount.agree y hy _ _ (w+1) (dg _ _ (Nat.lt_succ_of_le ((cd _ _).trans (p1 none).2)))
      (dg _ _ (Nat.lt_succ_of_le (natDegree_sum_le_of_forall_le _ _ fun v _ => (natDegree_C_mul_le _ _).trans (dW v)))) ne G
      fun r hr => by
        have a1 : rV r = _ := (mem_filter.1 hr).2.1 none
        have a2 := (hrV r).2 t ht
        rw [a1, coeff_map, coe_evalRingHom] at a2
        simp only [a2, eval_finset_sum, eval_mul, eval_C, gW r hr]
    omega
  obtain ⟨f, f1, f2⟩ := hΦ p hc Wp dW
  have fin := GridLocatorCount.locator_final y hy (Fintype.card H + d) (Lagrange.interpolate univ h fun l => (Il (P none) l).coeff p) Z
    ((swap PQ).coeff p) f ((degree_add_le _ _).trans_lt (max_lt
      ((Lagrange.degree_interpolate_lt _ hh.injOn).trans_le (by rw [card_univ]; exact_mod_cast Nat.le_add_right _ _))
      (dg _ _ (natDegree_mul_le.trans_lt (by have := cd PQ p; omega))))) f1 G g2 (fun r hr => by
      have a := congrArg (coeff · p) (mem_filter.1 hr).2.2
      simp only [coeff_C_mul, coeff_sub, finset_sum_coeff, coeff_map, coe_evalRingHom, (hrΨ r).2 p hc] at a
      rw [f2, ← funext (gW r hr), eval_add, eval_mul, ← a, Lagrange.interpolate_apply]
      simp only [eval_finset_sum, eval_mul, eval_C, mul_comm (eval (y r) (Lagrange.basis univ h _))]
      have := Zy r; field_simp; ring) (h l) (Zh l)
  have eWs : ∀ l, Ws l = fun v => (Wp v).eval (h l) := fun l => funext fun v => by rw [hWs, eW]
  rw [Lagrange.eval_interpolate_at_node _ hh.injOn (mem_univ l), f2, ← eWs] at fin
  rw [fin]
  simp only [hI, coeff_add, finset_sum_coeff, coeff_X_pow_mul', coeff_C_mul, coeff_map, coe_evalRingHom,
    fun i => cV' (p - o i) (by omega), eval_finset_sum, eval_mul, eval_C, eWs]
end GridDivision
#print axioms GridDivision.scheme_end_to_end
