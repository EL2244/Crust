import MaskedHiding.TraceForms
import MaskedHiding.NonceRuleDefs
open Finset Classical Module
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Finite F] [Finite K]

theorem Pr_root (p : Polynomial K) (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    ((unif K).Pr fun x => p.eval x = 0) ≤ d * (Nat.card K : ℝ)⁻¹ := by
  have := Fintype.ofFinite K
  rw [Pr_card, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : (univ.filter fun x => p.eval x = 0).card ≤ p.natDegree :=
    Polynomial.card_le_degree_of_subset_roots fun x hx => by
      simp at hx; exact (Polynomial.mem_roots hp).mpr hx
  exact_mod_cast this.trans hd

theorem Pr_fix {n : ℕ} (hn : 1 < n) : ((unif K).Pr fun x => x ^ n = x) ≤ n * (Nat.card K : ℝ)⁻¹ :=
  (Pr_le _ fun x hx => by simp [hx]).trans (Pr_root _ (FiniteField.X_pow_card_sub_X_ne_zero K hn)
    (FiniteField.X_pow_card_sub_X_natDegree_eq K hn).le)

theorem Pr_out (hK : Nat.card K = 2 ^ 128) :
    ((unif (Ans K)).Pr fun c => ∃ l, InL (c l)) ≤ 1 / 2 ^ 61 :=
  (Pr_ex _ _ fun l => (Pr_coord l InL).le.trans (Pr_fix (by norm_num))).trans
    (by rw [hK, Nat.card_fin]; norm_num)

theorem pow_pow_fix {M : Type} [Monoid M] {x : M} {n : ℕ} (h : x ^ n = x) : ∀ j, x ^ n ^ j = x
  | 0 => by simp
  | j + 1 => by rw [pow_succ, pow_mul, pow_pow_fix h j, h]

omit [Finite K] in
theorem inL_of_sub {S : Type} [Field S] [Finite S] (f : S →+* K) {a j : ℕ} (h : Nat.card S = 2 ^ a)
    (hj : a * j = 64) (x : S) : InL (f x) := by
  have := Fintype.ofFinite S
  have e : x ^ 2 ^ a = x := by rw [← h, Nat.card_eq_fintype_card]; exact FiniteField.pow_card x
  have := pow_pow_fix e j
  rw [← pow_mul, hj] at this
  unfold InL; rw [← map_pow, this]

theorem deg_ge (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {x : K} (hx : ¬ InL x) :
    (minpoly F x).natDegree = 8 := by
  have hn : finrank F K = 8 := rank_of_card (by norm_num) hF hK
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have d := minpoly.degree_dvd hi
  have c := Module.natCard_eq_pow_finrank (K := F) (V := IntermediateField.adjoin F {x})
  rw [IntermediateField.adjoin.finrank hi, hF, ← pow_mul] at c
  rw [hn] at d
  have l := Nat.le_of_dvd (by norm_num) d
  have g := fun j hj => hx (inL_of_sub (IntermediateField.adjoin F {x}).subtype c (j := j) hj
    ⟨x, IntermediateField.mem_adjoin_simple_self F x⟩)
  generalize (minpoly F x).natDegree = n at *
  interval_cases n <;> first | rfl | (exfalso; omega) | exact (g 4 rfl).elim | exact (g 2 rfl).elim | exact (g 1 rfl).elim

theorem lin_zero {n : ℕ} (w : Fin n → K) (i : Fin n) (hw : w i ≠ 0) :
    ((unif (Fin n → K)).Pr fun x => ∑ j, x j * w j = 0) = (Nat.card K : ℝ)⁻¹ :=
  (unif_map_surj (Fintype.linearCombination K w).toAddMonoidHom (fun y =>
    ⟨Pi.single i (y / w i), by simp [hw]⟩) fun y => y = 0).trans (Pr_eq _)

theorem sigma_zero (w : Fin 4 → Fin 4 → K) (hw : w 0 0 ≠ 0) :
    ((unif (Ans K)).Pr fun c => ∑ i₀ : Fin 4, ∑ i₁ : Fin 4,
      c (Fin.castAdd 4 i₀) * c (Fin.natAdd 4 i₁) * w i₀ i₁ = 0) ≤ 2 * (Nat.card K : ℝ)⁻¹ := by
  rw [← Pr_equiv (Fin.appendEquiv 4 4), Pr_prod', two_mul]
  refine (E_le_bad _ (by positivity) (fun _ => Pr_le_one _ _) fun y hy => ?_).trans
    (add_le_add (lin_zero (w 0) 0 hw).le le_rfl)
  refine (Pr_le _ fun x hx => ?_).trans (lin_zero (fun i => ∑ j, y j * w i j) 0 hy).le
  simpa only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, mul_sum, mul_assoc] using hx

theorem Pr_two (i j : Fin 8) (hij : i ≠ j) (p : K × K → Prop) :
    ((unif (Ans K)).Pr fun c => p (c i, c j)) = (unif (K × K)).Pr p :=
  unif_map_surj ((Pi.evalAddMonoidHom (fun _ : Fin 8 => K) i).prod (Pi.evalAddMonoidHom (fun _ => K) j))
    (fun y => ⟨fun l => if l = i then y.1 else y.2, by simp [hij.symm]⟩) p

namespace Leaf
variable (P : Leaf F K)

omit [Finite F] [Finite K] in
theorem injOn {m : ℕ} (hm : m ≤ 5) :
    Set.InjOn (fun i : Fin m => algebraMap F K (P.ω i)) (univ : Finset (Fin m)) := fun i _ j _ e =>
  Fin.ext (P.inj i (by omega) j (by omega) ((algebraMap F K).injective e))

omit [Finite F] in
theorem lag_zero {m : ℕ} (hm : m ≤ 5) (u : Fin m → K) (d : Fin m) (hu : u d ≠ 0) :
    ((unif K).Pr fun x => ∑ d, u d * P.Λ m d x = 0) ≤ (m - 1 : ℕ) * (Nat.card K : ℝ)⁻¹ := by
  have h0 : Lagrange.interpolate univ (fun i : Fin m => algebraMap F K (P.ω i)) u ≠ 0 := fun e => hu (by
    rw [← Lagrange.eval_interpolate_at_node u (P.injOn hm) (mem_univ d), e]; simp)
  have hd := Lagrange.degree_interpolate_lt u (P.injOn hm)
  rw [card_univ, Fintype.card_fin, ← Polynomial.natDegree_lt_iff_degree_lt h0] at hd
  refine (Pr_le _ fun x hx => ?_).trans (Pr_root _ h0 (by omega))
  simpa [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Λ] using hx

omit [Finite F] in
theorem fold_zero {m : ℕ} (hm : m ≤ 5) (j : ℕ) (w : Fin m → K) (d₀ : Fin m) (hw : w d₀ ≠ 0) (g : K → K)
    (hg : ∀ x, g x = ∑ d, P.Λ m d x / P.a j d * w d) :
    ((unif (Ans K)).Pr fun c => g (c 0) = 0) ≤ 4 * (Nat.card K : ℝ)⁻¹ := by
  rw [Pr_coord 0 fun x => g x = 0]
  refine (Pr_le _ fun x hx => ?_).trans ((P.lag_zero hm (fun d => w d / P.a j d) d₀
    (div_ne_zero hw (P.a0 _ _))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
  · rw [← hx, hg]; exact sum_congr rfl fun d _ => by ring
  · exact_mod_cast (by omega : m - 1 ≤ 4)

omit [Finite K] in
theorem lag_ne (hF : Nat.card F = 2 ^ 16) {m : ℕ} (hm : m ≤ 5) (d : Fin m) {x : K} (hx : ¬ InL x) :
    P.Λ m d x ≠ 0 := by
  simp only [Λ, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  have a : algebraMap F K (P.ω d) - algebraMap F K (P.ω j) ≠ 0 := fun e =>
    (mem_erase.mp hj).1 (P.injOn hm (mem_univ _) (mem_univ _) (sub_eq_zero.mp e)).symm
  have b : x - algebraMap F K (P.ω j) ≠ 0 := fun e =>
    hx (sub_eq_zero.mp e ▸ inL_of_sub (algebraMap F K) hF (j := 4) rfl _)
  simp [a, b]

omit [Finite F] [Finite K] in
theorem pow_mem (x : K) (i : Fin 4) : x ^ (i : ℕ) ∈ Submodule.span F (Set.range fun d => P.Λ 4 d x) := by
  have := Lagrange.eq_interpolate (f := (Polynomial.X : Polynomial K) ^ (i : ℕ)) (P.injOn (m := 4) (by norm_num))
    (by rw [Polynomial.degree_X_pow, card_univ, Fintype.card_fin]; exact_mod_cast i.2)
  have e := congrArg (Polynomial.eval x) this
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C] at e
  rw [e]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

omit [Finite F] [Finite K] in
theorem mul_mem_span {k ι κ : Type} [Field k] [Algebra k K] (f : ι → K) (g : κ → K) {x y : K}
    (hx : x ∈ Submodule.span k (Set.range f)) (hy : y ∈ Submodule.span k (Set.range g)) :
    x * y ∈ Submodule.span k (Set.range fun p : ι × κ => f p.1 * g p.2) := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  exact ⟨(i, j), rfl⟩

theorem check_fail_bound (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128) {x' : K} (hx : ¬ InL x') :
    ((unif K).Pr fun x => ¬ P.N3 x' x) ≤ 1.0001 / 2 ^ 16 := by
  have hn : finrank F K = 8 := rank_of_card (by norm_num) hF hK
  let U := Submodule.span F (Set.range fun d => P.Λ 4 d x')
  have hU : 4 ≤ finrank F U := by
    have li := (linearIndependent_pow (K := F) x').comp
      (Fin.castLE (n := 4) (by rw [deg_ge hF hK hx]; norm_num)) (Fin.castLE_injective _)
    have := finrank_span_eq_card li
    rw [Fintype.card_fin] at this
    rw [← this]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩; exact P.pow_mem x' i
  refine (Pr_le _ fun x h => ?_).trans ((stepA U hn hU).trans (by rw [hF]; norm_num))
  by_contra hc
  refine h (top_le_iff.mp ((top_of_rank (U := U ⊔ scale x U) (by rwa [hn])).ge.trans (sup_le ?_ ?_)))
  · intro u hu
    simpa using mul_mem_span _ _ hu (P.pow_mem x 0)
  · rintro _ ⟨u, hu, rfl⟩
    simpa [mul_comm] using mul_mem_span _ _ hu (P.pow_mem x 1)

variable [Algebra (ZMod 2) K]

def Vx (r : Fin 5 → K) (x : K) : Submodule (ZMod 2) K :=
  LinearMap.range (∑ d : Fin 4, LinearMap.mulRight (ZMod 2) (P.Λ 4 d x) ∘ₗ (eqSpan (ZMod 2) r).subtype ∘ₗ
    LinearMap.proj (φ := fun _ : Fin 4 => eqSpan (ZMod 2) r) d)

omit [Finite F] in
theorem Vx_low (hK : Nat.card K = 2 ^ 128) (r : Fin 5 → K) (hr : sdim r = 32) :
    ((unif K).Pr fun x => finrank (ZMod 2) (P.Vx r x) < 96) ≤ 3 / (2 ^ 33 - 1) := by
  have hd : finrank (ZMod 2) (Fin 4 → eqSpan (ZMod 2) r) = 128 := by
    rw [finrank_pi_fintype]; unfold sdim at hr; simp [hr]
  have := Pr_dim (unif K) ⊤ (fun x => LinearMap.ker (∑ d : Fin 4,
    LinearMap.mulRight (ZMod 2) (P.Λ 4 d x) ∘ₗ (eqSpan (ZMod 2) r).subtype ∘ₗ
    LinearMap.proj (φ := fun _ : Fin 4 => eqSpan (ZMod 2) r) d)) (fun _ => le_top) (j := 33)
    (x := (4 - 1 : ℕ) * (Nat.card K : ℝ)⁻¹) (fun u _ hu => by
      obtain ⟨d, hd⟩ := Function.ne_iff.mp hu
      refine (Pr_le _ fun x hx => ?_).trans (P.lag_zero (by norm_num) (fun d => (u d : K)) d
        fun e => hd (Subtype.ext e))
      simpa [LinearMap.sum_apply] using hx) (by norm_num)
  refine (Pr_le _ fun x hx => ?_).trans (this.trans ?_)
  · have := LinearMap.finrank_range_add_finrank_ker (∑ d : Fin 4,
      LinearMap.mulRight (ZMod 2) (P.Λ 4 d x) ∘ₗ (eqSpan (ZMod 2) r).subtype ∘ₗ
      LinearMap.proj (φ := fun _ : Fin 4 => eqSpan (ZMod 2) r) d)
    unfold Vx at hx; omega
  · rw [finrank_top, hd, hK, Nat.card_zmod]; norm_num

omit [Finite F] in
theorem rank_check_given (hK : Nat.card K = 2 ^ 128) (r : Fin 5 → K) (x : K)
    (hx : 96 ≤ finrank (ZMod 2) (P.Vx r x)) :
    ((unif K).Pr fun y => ¬ P.N2 (Fin.cons y r) x) ≤ 1 / 2 ^ 64 := by
  refine (Pr_le _ fun y h => ?_).trans ((sB hK 96 128 le_rfl _ hx).trans (by norm_num))
  by_contra hc
  have m : ∀ d, ∀ u ∈ eqSpan (ZMod 2) (Fin.cons y r : Fin 6 → K), P.Λ 4 d x * u ∈ Submodule.span (ZMod 2)
      (Set.range fun p : Fin 4 × (Fin 6 → Bool) => P.Λ 4 p.1 x * eqv (Fin.cons y r) p.2) := fun d u hu =>
    mul_mem_span (fun d => P.Λ 4 d x) _ (Submodule.subset_span ⟨d, rfl⟩) hu
  rw [eqSpan_cons] at m
  refine h (top_le_iff.mp ((top_of_rank (U := P.Vx r x ⊔ scale y (P.Vx r x))
    (by rwa [rank2 hK])).ge.trans (sup_le ?_ ?_)))
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun d _ => by
      simpa [mul_comm] using m d _ (Submodule.mem_sup_left (u d).2)
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    rw [LinearMap.sum_apply, map_sum]
    exact Submodule.sum_mem _ fun d _ => by
      have := m d _ (Submodule.mem_sup_right (mem_scale.mpr ⟨_, (u d).2, rfl⟩))
      rw [mul_left_comm, mul_comm (P.Λ 4 d x)] at this
      exact this

omit [Finite F] in
theorem sample_fail (hK : Nat.card K = 2 ^ 128) (r : Fin 5 → K) (hr : sdim r = 32) :
    ((unif (K × K)).Pr fun p => ¬ P.N2 (Fin.cons p.1 r) p.2) ≤ 3 / (2 ^ 33 - 1) + 1 / 2 ^ 64 := by
  rw [Pr_prod']
  exact (E_le_bad _ (by positivity) (fun _ => Pr_le_one _ _) fun x hx =>
    P.rank_check_given hK r x (not_lt.mp hx)).trans (add_le_add (P.Vx_low hK r hr) le_rfl)

/-- θ > 1 - 2^-17 -/
def Thin (r : Fin 6 → K) : Prop := (unif K).Pr (P.N2 r) < 1 / 2 ^ 17

omit [Finite F] in
theorem thin_le (hK : Nat.card K = 2 ^ 128) (r : Fin 5 → K) (hr : sdim r = 32) :
    ((unif K).Pr fun y => P.Thin (Fin.cons y r)) ≤ 1.0001 / 2 ^ 64 := by
  refine (Pr_markov _ (c := 1 - 1 / 2 ^ 16) (by norm_num) (f := fun y => (unif K).Pr fun x =>
    96 ≤ finrank (ZMod 2) (P.Vx r x) ∧ ¬ P.N2 (Fin.cons y r) x) (fun _ => Pr_nonneg _ _) fun y hy => ?_).trans ?_
  · have a := Pr_le_or (unif K) (p := fun x => ¬ P.N2 (Fin.cons y r) x)
      (r := fun x => 96 ≤ finrank (ZMod 2) (P.Vx r x) ∧ ¬ P.N2 (Fin.cons y r) x)
      (fun x hx => (lt_or_ge _ _).imp id fun h => ⟨h, hx⟩) (P.Vx_low hK r hr) le_rfl
    rw [Pr_not] at a
    unfold Thin at hy
    norm_num at a hy ⊢; linarith
  · have : ((unif K).E fun y => (unif K).Pr fun x =>
        96 ≤ finrank (ZMod 2) (P.Vx r x) ∧ ¬ P.N2 (Fin.cons y r) x) ≤ 1 / 2 ^ 64 := by
      unfold Pr; rw [E_comm]
      refine E_le _ fun x => ?_
      by_cases hx : 96 ≤ finrank (ZMod 2) (P.Vx r x)
      · exact (Pr_le _ fun y h => h.2).trans (P.rank_check_given hK r x hx)
      · exact (Pr_false _ fun y h => hx h.1).le.trans (by positivity)
    exact (div_le_div_of_nonneg_right this (by norm_num)).trans (by norm_num)

omit [Finite F] in
theorem thin_pass (hK : Nat.card K = 2 ^ 128) (r : Fin 5 → K) (hr : sdim r = 32) :
    ((unif (Ans K)).Pr fun c => P.Thin (Fin.cons (c 0) r) ∧
      ∀ l : Fin 6, P.N2 (Fin.cons (c 0) r) (c l.succ.succ)) ≤ (1 / 2 ^ 17) ^ 6 * (1.0001 / 2 ^ 64) := by
  let f : Ans K →+ K × (Fin 6 → K) := ⟨⟨fun c => (c 0, fun l => c l.succ.succ), rfl⟩, fun _ _ => rfl⟩
  refine (unif_map_surj f (fun y => ⟨Fin.cons y.1 (Fin.cons 0 y.2), rfl⟩) fun y =>
    P.Thin (Fin.cons y.1 r) ∧ ∀ l, P.N2 (Fin.cons y.1 r) (y.2 l)).le.trans ?_
  rw [Pr_prod]
  refine (E_le_bad2 _ (b1 := fun _ => False) (b2 := fun y => P.Thin (Fin.cons y r)) (x := (1 / 2 ^ 17) ^ 6) (by positivity) le_rfl
    (fun _ => Pr_le_one _ _) (fun y _ => ?_) fun y hy => (Pr_false _ fun z h => hy h.1).le).trans ?_
  · by_cases hy : P.Thin (Fin.cons y r)
    · refine (Pr_le _ fun z h => h.2).trans ?_
      rw [Pr_all fun (_ : Fin 6) (x : K) => P.N2 (Fin.cons y r) x, prod_const, card_univ, Fintype.card_fin]
      exact pow_le_pow_left₀ (Pr_nonneg _ _) (le_of_lt hy) _
    · exact (Pr_false _ fun z h => hy h.1).le.trans (by positivity)
  · rw [Pr_false _ fun _ => not_false, zero_add, add_zero]
    exact mul_le_mul_of_nonneg_left (P.thin_le hK r hr) (by positivity)
end Leaf
end MaskedHiding
