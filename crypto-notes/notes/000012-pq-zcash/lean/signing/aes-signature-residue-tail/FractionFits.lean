import Mathlib
open Polynomial Finset
open Classical

set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace TailVanishing
variable {P : Type*}

/-- D c_i = F_i on A. -/
def Fits {F ι : Type*} [Field F] (ξ : P → F) (c : P → ι → F) (d r : ℕ) (A : Finset P) (D : F[X]) (G : ι → F[X]) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ r ∧ (∀ i, (G i).natDegree ≤ d + r) ∧ ∀ p ∈ A, ∀ i, D.eval (ξ p) * c p i = (G i).eval (ξ p)

section
variable {K L ι κ α : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype κ] [Fintype α]

/-- ev(G) = sum ka_a G(zeta_a). -/
noncomputable def ev (z ka : α → L) (G : K[X]) : L := ∑ b, ka b * aeval (z b) G

/-- A denominator of degree at most r does not vanish at a place of degree above r. -/
theorem denom_ne (z : L) (r : ℕ) (D : K[X]) (hD : D ≠ 0) (hd : D.natDegree ≤ r) (hz : r < (minpoly K z).natDegree) :
    aeval z D ≠ 0 := fun h => by
  have := natDegree_le_of_dvd (minpoly.dvd K z h) hD
  omega

theorem tail_poly (ξ : P → K) (c : P → ι ⊕ κ → K) (d r e : ℕ) (A T : Finset P) (D : K[X]) (G : ι ⊕ κ → K[X])
    (hf : Fits ξ c d r A D G) (hT : T ⊆ A) (hi : Set.InjOn ξ T) (hc : d + e + r < T.card)
    (a : ι → K[X]) (ha : ∀ s, (a s).natDegree ≤ e) (W : K[X]) (hW : W.natDegree ≤ d + e) (i : κ)
    (hp : ∀ p ∈ T, W.eval (ξ p) = c p (.inr i) + ∑ s, (a s).eval (ξ p) * c p (.inl s)) :
    D * W = G (.inr i) + ∑ s, a s * G (.inl s) := by
  have b1 : (D * W).natDegree ≤ d + e + r := natDegree_mul_le.trans (by have := hf.2.1; omega)
  have b2 : (G (.inr i) + ∑ s, a s * G (.inl s)).natDegree ≤ d + e + r :=
    (natDegree_add_le _ _).trans (max_le (by have := hf.2.2.1 (.inr i); omega)
      (natDegree_sum_le_of_forall_le _ _ (fun s _ => natDegree_mul_le.trans (by have := hf.2.2.1 (.inl s); have := ha s; omega))))
  refine eq_of_degrees_lt_of_eval_index_eq T hi (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega)))
    (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) (fun p hpT => ?_)
  rw [eval_mul, hp p hpT, eval_add, eval_finsetSum, mul_add, mul_sum, hf.2.2.2 p (hT hpT)]
  congr 1
  refine sum_congr rfl (fun s _ => ?_)
  rw [eval_mul, ← hf.2.2.2 p (hT hpT)]; ring

/-- The recombination: values w = u + sum a t give ev = claim on t plus the part of u. -/
theorem recombine (z ka : α → L) (x W : κ → K[X]) (a : κ → ι → K[X]) (t : ι → α → L) (u : κ → α → L)
    (h : ∀ b i, aeval (z b) (W i) = u i b + ∑ s, aeval (z b) (a i s) * t s b) :
    ev z ka (∑ i, x i * W i) = ∑ s, ∑ b, (ka b * aeval (z b) (∑ i, x i * a i s)) * t s b
      + ∑ b, ka b * ∑ i, aeval (z b) (x i) * u i b := by
  unfold ev
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl (fun b _ => ?_)
  simp only [map_sum, map_mul, h, mul_add, sum_add_distrib, mul_sum, sum_mul]
  rw [add_comm, sum_comm]
  congr 1
  exact sum_congr rfl (fun s _ => sum_congr rfl (fun i _ => by ring))

/-- Soundness of the tail: if every W_i fits more than d + e + r places of an r-flat set, the check
reads the true claim on the elements (F/D)(zeta); ups(s,b) = ka_b a_s(zeta_b), a_s = sum x_i a_s^i. -/
theorem tail_sound (ξ : P → K) (c : P → ι ⊕ κ → K) (d r e : ℕ) (A T : Finset P) (D : K[X]) (G : ι ⊕ κ → K[X])
    (hf : Fits ξ c d r A D G) (hT : T ⊆ A) (hi : Set.InjOn ξ T) (hc : d + e + r < T.card)
    (a : κ → ι → K[X]) (ha : ∀ i s, (a i s).natDegree ≤ e) (W : κ → K[X]) (hW : ∀ i, (W i).natDegree ≤ d + e)
    (hp : ∀ i, ∀ p ∈ T, (W i).eval (ξ p) = c p (.inr i) + ∑ s, (a i s).eval (ξ p) * c p (.inl s))
    (z ka : α → L) (hz : ∀ b, r < (minpoly K (z b)).natDegree) (x : κ → K[X]) :
    ev z ka (∑ i, x i * W i)
      = ∑ s, ∑ b, (ka b * aeval (z b) (∑ i, x i * a i s)) * (aeval (z b) (G (.inl s)) / aeval (z b) D)
        + ∑ b, ka b * ∑ i, aeval (z b) (x i) * (aeval (z b) (G (.inr i)) / aeval (z b) D) := by
  refine recombine z ka x W a (fun s b => aeval (z b) (G (.inl s)) / aeval (z b) D)
    (fun i b => aeval (z b) (G (.inr i)) / aeval (z b) D) (fun b i => ?_)
  have h := congrArg (aeval (z b)) (tail_poly ξ c d r e A T D G hf hT hi hc (a i) (ha i) (W i) (hW i) i (hp i))
  have hD := denom_ne (z b) r D hf.1 hf.2.1 (hz b)
  simp only [map_mul, map_add, map_sum] at h
  apply mul_left_cancel₀ hD
  rw [h, mul_add, mul_sum]
  congr 1
  · field_simp
  · exact sum_congr rfl (fun s _ => by field_simp)

/-- Completeness, and c' is fixed by the check: ev(sum x W) = claim on the data + ev(sum x S). -/
theorem check_eq (z ka : α → L) (f : K[X]) (hf : ∀ b, aeval (z b) f = 0) (x S : κ → K[X]) (a : κ → ι → K[X])
    (Dt U : ι → K[X]) :
    ev z ka (∑ i, x i * (S i + ∑ s, a i s * (Dt s + f * U s)))
      = ∑ s, ∑ b, (ka b * aeval (z b) (∑ i, x i * a i s)) * aeval (z b) (Dt s) + ev z ka (∑ i, x i * S i) := by
  rw [recombine z ka x _ a (fun s b => aeval (z b) (Dt s)) (fun i b => aeval (z b) (S i))
    (fun b i => by simp [map_sum, hf])]
  simp [ev, map_sum]

/-- CRT: for places of full degree [L:K] with distinct minimal polynomials, degree below k = q [L:K] is in bijection with L^q. -/
theorem crt [FiniteDimensional K L] (z : α → L) (hd : ∀ b, (minpoly K (z b)).natDegree = Module.finrank K L)
    (hne : ∀ b b', b ≠ b' → minpoly K (z b) ≠ minpoly K (z b')) :
    Function.Bijective (fun (G : degreeLT K (Fintype.card α * Module.finrank K L)) (b : α) => aeval (z b) (G : K[X])) := by
  let φ : degreeLT K (Fintype.card α * Module.finrank K L) →ₗ[K] (α → L) :=
    LinearMap.pi (fun b => (aeval (z b)).toLinearMap ∘ₗ Submodule.subtype _)
  have hint : ∀ b, IsIntegral K (z b) := fun b => IsIntegral.of_finite K _
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro G hG
    have hco : Pairwise (Function.onFun IsCoprime (fun b => minpoly K (z b))) := fun b b' hb =>
      ((minpoly.irreducible (hint b)).coprime_iff_not_dvd).mpr (fun hh => hne b b' hb
        (eq_of_monic_of_associated (minpoly.monic (hint b)) (minpoly.monic (hint b'))
          ((minpoly.irreducible (hint b)).associated_of_dvd (minpoly.irreducible (hint b')) hh)))
    have hdv : ∏ b, minpoly K (z b) ∣ (G : K[X]) := Fintype.prod_dvd_of_coprime hco (fun b => minpoly.dvd K _ (congrFun hG b))
    have hm : (∏ b, minpoly K (z b)).Monic := monic_prod_of_monic _ _ (fun b _ => minpoly.monic (hint b))
    have hn : (∏ b, minpoly K (z b)).natDegree = Fintype.card α * Module.finrank K L := by
      rw [natDegree_prod_of_monic _ _ (fun b _ => minpoly.monic (hint b))]; simp [hd]
    refine Subtype.ext (eq_zero_of_dvd_of_degree_lt hdv ?_)
    rw [degree_eq_natDegree hm.ne_zero, hn]
    exact mem_degreeLT.mp G.2
  have hr : Module.finrank K (degreeLT K (Fintype.card α * Module.finrank K L)) = Module.finrank K (α → L) := by
    rw [(degreeLTEquiv K _).finrank_eq, Module.finrank_fin_fun, Module.finrank_pi_fintype]; simp
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp hinj⟩
end

section
variable {K L ι κ α : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype κ] [Fintype α]

theorem lead_mul (f U : K[X]) (l : ℕ) (hm : f.Monic) (hU : U.natDegree ≤ l) : (f * U).coeff (f.natDegree + l) = U.coeff l := by
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl hU, hm.coeff_natDegree, one_mul]

theorem ev_add (z ka : α → L) (G H : K[X]) : ev z ka (G + H) = ev z ka G + ev z ka H := by
  simp [ev, mul_add, sum_add_distrib]

end

section
variable {K L ι κ α : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [Fintype κ] [Fintype α]

/-- J count: the elements are read from a reference fit (D0, G0); A is any fit with the same fractions (unique_frac
or list_unique). If the check holds with a false Y, all W_i fit at most d + e + r places of A. -/
theorem j_count (ξ : P → K) (c : P → ι ⊕ κ → K) (d r e : ℕ) (A T : Finset P) (D D0 : K[X]) (G G0 : ι ⊕ κ → K[X])
    (hf : Fits ξ c d r A D G) (h0 : D0 ≠ 0) (h0' : D0.natDegree ≤ r) (hs : ∀ i, D0 * G i = D * G0 i)
    (hT : T ⊆ A) (hi : Set.InjOn ξ T)
    (a : κ → ι → K[X]) (ha : ∀ i s, (a i s).natDegree ≤ e) (W : κ → K[X]) (hW : ∀ i, (W i).natDegree ≤ d + e)
    (hp : ∀ i, ∀ p ∈ T, (W i).eval (ξ p) = c p (.inr i) + ∑ s, (a i s).eval (ξ p) * c p (.inl s))
    (z ka : α → L) (hz : ∀ b, r < (minpoly K (z b)).natDegree) (x : κ → K[X]) (Y : L) (hY : ev z ka (∑ i, x i * W i) = Y)
    (hne : Y ≠ ∑ s, ∑ b, (ka b * aeval (z b) (∑ i, x i * a i s)) * (aeval (z b) (G0 (.inl s)) / aeval (z b) D0)
        + ∑ b, ka b * ∑ i, aeval (z b) (x i) * (aeval (z b) (G0 (.inr i)) / aeval (z b) D0)) : T.card ≤ d + e + r := by
  by_contra hc
  have he : ∀ b i, aeval (z b) (G i) / aeval (z b) D = aeval (z b) (G0 i) / aeval (z b) D0 := fun b i => by
    rw [div_eq_div_iff (denom_ne _ r D hf.1 hf.2.1 (hz b)) (denom_ne _ r D0 h0 h0' (hz b))]
    have := congrArg (aeval (z b)) (hs i)
    simp only [map_mul] at this
    linear_combination this
  apply hne
  rw [← hY, tail_sound ξ c d r e A T D G hf hT hi (not_le.mp hc) a ha W hW hp z ka hz x]
  simp only [he]

/-- f = the product of the minimal polynomials: monic, zero at the places, no root in K. -/
theorem f_facts [FiniteDimensional K L] (z : α → L) (hd : ∀ b, 1 < (minpoly K (z b)).natDegree) :
    (∏ b, minpoly K (z b)).Monic ∧ (∀ b, aeval (z b) (∏ b, minpoly K (z b)) = 0) ∧ ∀ x : K, (∏ b, minpoly K (z b)).eval x ≠ 0 := by
  have hint : ∀ b, IsIntegral K (z b) := fun b => IsIntegral.of_finite K _
  refine ⟨monic_prod_of_monic _ _ (fun b _ => minpoly.monic (hint b)), fun b => ?_, fun x => ?_⟩
  · rw [map_prod]; exact prod_eq_zero (mem_univ b) (minpoly.aeval K _)
  · rw [eval_prod]
    refine prod_ne_zero_iff.mpr (fun b _ h => ?_)
    have : (minpoly K (z b)).natDegree = 1 :=
      natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root (minpoly.irreducible (hint b)) h)
    have := hd b
    omega

end

end TailVanishing
#print axioms TailVanishing.tail_sound
#print axioms TailVanishing.check_eq
#print axioms TailVanishing.crt
#print axioms TailVanishing.j_count
#print axioms TailVanishing.f_facts
