import PolyMultipliers.MainStatementBridges
/-! Examples that show the limits of the test. Here `B = K`. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels

lemma Pr_ge_inj {α β : Type} [Fintype α] [Fintype β] {E : α → Prop} {f : β → α} (hf : f.Injective)
    (h : ∀ b, E (f b)) : (Fintype.card β : ℝ) / Fintype.card α ≤ Pr E := by
  unfold Pr
  gcongr
  exact card_le_card_of_injOn f (fun b _ => by simpa using h b) hf.injOn

lemma Pr_ker {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] (f : G →+ H) :
    Pr (fun g => f g = 0) = 1 / Nat.card f.range := by
  have h := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, Nat.card_eq_fintype_card (α := G), Nat.card_eq_fintype_card,
    Fintype.card_subtype] at h
  have h0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  rw [Pr, div_eq_div_iff (by exact_mod_cast h0)
    (by exact_mod_cast right_ne_zero_of_mul (h ▸ h0)), one_mul, ← h, Nat.cast_mul]
  congr!

section
variable {K W : Type} [Field K] [Fintype W] {Dom : Finset K} {S : Finset Dom} {k r N : ℕ}
lemma ev_X' (x : Dom) : ev (X : K[X]) x = x := eval_X

lemma pole_dvd {p₀ D₀ D P : K[X]} (hc : IsCoprime D₀ p₀) (h0 : ∀ x ∈ S, ev D₀ x ≠ 0)
    (h1 : (D * p₀).degree < (#S : ℕ)) (hP : P.degree < N) (hS : N + D₀.natDegree ≤ #S)
    (h : ∀ x ∈ S, ev D x * (ev p₀ x / ev D₀ x) = ev P x) : D₀ ∣ D :=
  hc.dvd_of_dvd_mul_right ⟨P, sub_eq_zero.1 (eq_zero_of_ev (deg_sub_lt h1 (deg_mul_lt le_rfl hP hS))
    fun x hx => by have := h0 x hx; rw [ev_sub, ev_mul, ev_mul, ← h x hx]; field_simp; ring)⟩

lemma poly_deg {p D P : K[X]} (hD : D ≠ 0) (hp : p ≠ 0) (h1 : D.natDegree + p.natDegree < #S)
    (hP : P.degree < N) (h : ∀ x ∈ S, ev D x * ev p x = ev P x) : D.natDegree + p.natDegree < N := by
  by_contra hc
  rw [← natDegree_mul hD hp] at h1 hc
  rw [← sub_eq_zero.1 (eq_zero_of_ev (deg_sub_lt ((deg_lt_iff _ _).2 (Or.inr h1))
    (deg_lt_mono hP (by omega))) fun x hx => by rw [ev_sub, ev_mul, h x hx, sub_self])] at hP
  exact hc (((deg_lt_iff _ _).1 hP).resolve_left (mul_ne_zero hD hp))

/-- poles with pairwise coprime denominators of total degree above `r` have no common denominator -/
lemma no_common {J : Type} [Fintype J] {U : W → Dom → K} {Dn : J → K[X]} (i : J → W)
    (hU : ∀ j, ∀ x ∈ S, U (i j) x = 1 / ev (Dn j) x) (h0 : ∀ j, ∀ x ∈ S, ev (Dn j) x ≠ 0)
    (hc : Pairwise (Function.onFun IsCoprime Dn)) (hr : r < ∑ j, (Dn j).natDegree) (hk : 1 ≤ k)
    (hS : ∀ j, k + r + (Dn j).natDegree ≤ #S) : ¬ ∃ D P, Frac k r S U D P := fun ⟨D, P, h⟩ => by
  have hd : ∀ j, Dn j ∣ D := fun j => pole_dvd isCoprime_one_right (h0 j)
    (deg_mul_lt (n := 1) h.degD (by simp) (by have := hS j; omega)) (h.degP (i j)) (hS j)
    fun x hx => by rw [ev_one, ← hU j x hx, h.eq _ x hx]
  have := natDegree_le_of_dvd (Fintype.prod_dvd_of_coprime hc hd) h.ne
  rw [natDegree_prod _ _ fun j _ => ne_zero_of_dvd_ne_zero h.ne (hd j)] at this
  have := h.degD
  omega

/-- rows that are poles or zero pass when each denominator divides its multiplier -/
lemma consistent_of_dvd {U : W → Dom → K} {z : W → K[X]} (hz : ∀ i, (z i).degree < N)
    (h : ∀ i, (∀ x ∈ S, U i x = 0) ∨ ∃ D, D ∣ z i ∧ ∀ x ∈ S, ev D x ≠ 0 ∧ U i x = 1 / ev D x) :
    Consistent N 0 U z S := by
  have : ∀ i, ∃ q : K[X], q.degree < N ∧ ∀ x ∈ S, ev q x = ev (z i) x * U i x := fun i => by
    rcases h i with h | ⟨D, ⟨q, e⟩, h⟩
    · exact ⟨0, by simp, fun x hx => by simp [h x hx]⟩
    · by_cases h0 : z i = 0
      · exact ⟨0, by simp, fun x hx => by simp [h0]⟩
      · exact ⟨q, (degree_le_of_dvd ⟨D, by rw [e, mul_comm]⟩ h0).trans_lt (hz i), fun x hx => by
          have := (h x hx).1; rw [(h x hx).2, e, ev_mul]; field_simp⟩
  choose q h1 h2 using this
  exact ⟨∑ i, q i, deg_sum_lt _ fun i _ => h1 i, fun x hx => by simp [ev_sum, h2 _ x hx]⟩

variable [Fintype K]
lemma Pr_dvd {e : ℕ} {Xb : Fin e → K[X]} (hX : IsBasis Xb) {D₀ : K[X]} (h0 : D₀ ≠ 0)
    (hd : D₀.natDegree ≤ e) : Pr (fun c : Fin e → K => D₀ ∣ ∑ j, C (c j) * Xb j) =
      (1 / Fintype.card K) ^ D₀.natDegree := by
  let f := (AdjoinRoot.mkₐ D₀).toLinearMap ∘ₗ Fintype.linearCombination K Xb
  have hs : f.toAddMonoidHom.range = ⊤ := AddMonoidHom.range_eq_top.2 fun y => by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun K).1 (span_mono (t := Set.range Xb)
      (by rintro _ ⟨j, rfl⟩; exact ⟨j, by simp⟩) (basis_span (E := K) hX (p := p % D₀)
        ((degree_mod_lt p h0).trans_le (degree_le_of_natDegree_le hd))))
    refine ⟨c, (congrArg (AdjoinRoot.mk D₀) hc).trans (AdjoinRoot.mk_eq_mk.2 ?_)⟩
    rw [EuclideanDomain.mod_eq_sub_mul_div]; simp
  have := (AdjoinRoot.powerBasis h0).finite
  rw [one_div_pow, ← Nat.cast_pow, ← Nat.card_eq_fintype_card, ← AdjoinRoot.powerBasis_dim h0,
    ← PowerBasis.finrank, ← Module.natCard_eq_pow_finrank, ← AddSubgroup.card_top, ← hs, ← Pr_ker]
  exact Pr_congr fun c => by
    simp only [← smul_eq_C_mul]; exact AdjoinRoot.mk_eq_zero.symm

theorem poles_occur {Xb : Fin (r + 1) → K[X]} (hX : IsBasis Xb) (hk : 1 ≤ k) {D₀ : K[X]}
    (h0 : ∀ x : Dom, ev D₀ x ≠ 0) (hd : D₀.natDegree ≤ r + 1) (hn : k + r + D₀.natDegree ≤ #Dom) :
    Pr (fun c : Fin (r + 1) → K => Consistent (k + r) 0 (fun (_ : Unit) (x : Dom) => 1 / ev D₀ x)
      (fun _ => ∑ j, C (c j) * Xb j) univ) = (1 / Fintype.card K) ^ D₀.natDegree ∧
    ∀ D P, Frac k r univ (fun (_ : Unit) (x : Dom) => 1 / ev D₀ x) D P → D₀ ∣ D := by
  obtain ⟨x, hx⟩ : Dom.Nonempty := card_pos.1 (by omega)
  have hz : ∀ c : Fin (r + 1) → K, (∑ j, C (c j) * Xb j).degree < (k + r : ℕ) := fun c =>
    deg_sum_lt _ fun j _ => deg_mul_lt (natDegree_C _).le (hX.2 j) (by omega)
  have hn' : k + r + D₀.natDegree ≤ #(univ : Finset Dom) := by simpa using hn
  refine ⟨(Pr_congr fun c => ⟨fun ⟨g, hg, h⟩ => pole_dvd isCoprime_one_right (fun x _ => h0 x)
    (by rw [mul_one]; exact deg_lt_mono (hz c) (by omega)) hg hn' fun x hx => by simp [h x hx],
    fun h => consistent_of_dvd (fun _ => hz c) fun _ => Or.inr ⟨D₀, h, fun x _ => ⟨h0 x, rfl⟩⟩⟩).trans
    (Pr_dvd hX (fun e => h0 ⟨x, hx⟩ (by simp [e])) hd), fun D P h => pole_dvd isCoprime_one_right
    (fun x _ => h0 x) (deg_mul_lt (n := 1) h.degD (by simp) (by omega)) (h.degP ()) hn'
    fun x hx => by rw [ev_one, h.eq () x hx]⟩

/-- any rows pass a uniform challenge on `N + j` points with probability at least `Q^(-j)` -/
lemma Pr_small {e j : ℕ} (Xb : Fin e → K[X]) (U : W → Dom → K) (hS : #S ≤ N + j) :
    (1 / Fintype.card K) ^ j ≤
      Pr fun c : W → Fin e → K => Consistent N 0 U (fun i => ∑ t, C (c i t) * Xb t) S := by
  have inj : Set.InjOn (fun x : Dom => (x : K)) S := Subtype.val_injective.injOn
  let f : (W → Fin e → K) →+ Fin j → K := AddMonoidHom.mk' (fun c t => (Lagrange.interpolate S
    (fun x => (x : K)) fun x => ∑ i, ev (∑ t, C (c i t) * Xb t) x * U i x).coeff (N + t))
    fun c c' => funext fun t => by
      rw [Pi.add_apply, ← coeff_add, ← map_add]
      refine congrArg (fun v => coeff (Lagrange.interpolate S _ v) _) (funext fun x => ?_)
      simp [add_mul, sum_add_distrib]
  refine le_trans ?_ ((Pr_ker f).ge.trans (Pr_mono fun c hc => ⟨_, (degree_lt_iff_coeff_zero _ _).2
    fun m hm => ?_, fun x hx => (Lagrange.eval_interpolate_at_node _ inj hx).trans (zero_add _).symm⟩))
  · rw [one_div_pow]
    refine one_div_le_one_div_of_le (by exact_mod_cast Nat.card_pos) ?_
    exact_mod_cast (AddSubgroup.card_le_card_addGroup _).trans_eq (by simp)
  · by_cases h : m < N + j
    · have := congrFun hc ⟨m - N, by omega⟩
      simp only [f, AddMonoidHom.mk'_apply, Nat.add_sub_cancel' hm] at this
      exact this
    · exact (degree_lt_iff_coeff_zero _ _).1 (Lagrange.degree_interpolate_lt _ inj) m (by omega)

omit [Fintype K] in
/-- the rows `p₀ / X^r` and `p₂` allow only `X^r` and `1` -/
lemma no_common_two {p₀ p₂ : K[X]} (hr : 1 ≤ r) (h0 : (0 : K) ∉ Dom) (hp : p₀.eval 0 ≠ 0)
    (hd : p₀.degree < r) (h2 : p₂.natDegree + 1 = k + r) (hk : 1 ≤ k) (hS : k + 2 * r ≤ #S) :
    ¬ ∃ D P, Frac k r S ![fun x : Dom => ev p₀ x / x ^ r, fun x => ev p₂ x] D P := fun ⟨D, P, h⟩ => by
  have h3 := h.degD
  have h4 := natDegree_le_of_dvd (pole_dvd (S := S) (D₀ := X ^ r) (p₀ := p₀)
    ((irreducible_X.coprime_iff_not_dvd.2 (by rwa [X_dvd_iff, coeff_zero_eq_eval_zero])).pow_left) (fun x _ => by
      rw [ev_pow, ev_X']; exact pow_ne_zero _ fun e => h0 (e ▸ x.2)) (deg_mul_lt h3 hd (by omega))
    (h.degP 0) (by rw [natDegree_X_pow]; omega) fun x hx => by
      rw [ev_pow, ev_X']; exact h.eq 0 x hx) h.ne
  have := poly_deg (S := S) (p := p₂) h.ne (fun e => by rw [e, natDegree_zero] at h2; omega) (by omega)
    (h.degP 1) (h.eq 1)
  rw [natDegree_X_pow] at h4
  omega

theorem threshold_two (Xb : Fin (r + 1) → K[X]) (hk : 1 ≤ k) (hr : 1 ≤ r) (h0 : (0 : K) ∉ Dom)
    (hS : #S = k + 2 * r) : let U := ![fun x : Dom => 1 / (x : K) ^ r, fun x => x ^ (k + r - 1)]
    (¬ ∃ D P, Frac k r S U D P) ∧ (1 / Fintype.card K) ^ r ≤ Pr fun c : Fin 2 → Fin (r + 1) → K =>
      Consistent (k + r) 0 U (fun i => ∑ j, C (c i j) * Xb j) S := by
  have := no_common_two (S := S) (p₀ := 1) (p₂ := X ^ (k + r - 1)) hr h0 (by simp)
    (by simp; omega) (by rw [natDegree_X_pow]; omega) hk hS.ge
  exact ⟨by simpa [ev_X'] using this,
    by convert Pr_small (N := k + r) (j := r) (S := S) Xb _ (by omega)⟩

theorem threshold_three (E : Type) [Field E] [Algebra K E] (hk : 1 ≤ k) (hr : 1 ≤ r)
    (h0 : (0 : K) ∉ Dom) (hS : #S + 1 = k + 3 * r) : ∃ U : Fin 2 → Dom → K,
    EachDenom E k r (fun i (_ : Unit) => U i) S ∧ (¬ ∃ D P, Frac k r S U D P) ∧
    (1 / Fintype.card K) ^ r ≤ Pr fun χ : Fin (r + 1) → K × K => Consistent (k + r) 0 U
      (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) S := by
  have hx0 : ∀ x : Dom, (x : K) ≠ 0 := fun x e => h0 (e ▸ x.2)
  obtain ⟨p₀, p₁, p₂, d0, d1, d2, hp, he⟩ : ∃ p₀ p₁ p₂ : K[X], p₀.degree < r ∧ p₁.degree < r ∧
      p₂.natDegree + 1 = k + r ∧ p₀.eval 0 ≠ 0 ∧
      ∀ x ∈ S, ev p₀ x + x ^ r * (ev p₁ x + x ^ r * ev p₂ x) = 0 := by
    let Z : K[X] := Lagrange.nodal S Subtype.val
    have hm : (X ^ r : K[X]).Monic := monic_X_pow r
    have e := modByMonic_add_div Z (X ^ r)
    refine ⟨Z %ₘ X ^ r, (Z /ₘ X ^ r) %ₘ X ^ r, (Z /ₘ X ^ r) /ₘ X ^ r,
      by simpa using degree_modByMonic_lt _ hm, by simpa using degree_modByMonic_lt _ hm, ?_,
      fun h => Lagrange.eval_nodal_not_at_node (s := S) (fun x _ => (hx0 x).symm) ?_, fun x hx => ?_⟩
    · rw [natDegree_divByMonic _ hm, natDegree_divByMonic _ hm, natDegree_X_pow,
        Lagrange.natDegree_nodal]; omega
    · show Z.eval 0 = 0
      rw [← e, eval_add, h]; simp [show r ≠ 0 by omega]
    · rw [← ev_X', ← ev_pow, ← ev_mul, ← ev_add, modByMonic_add_div, ← ev_mul, ← ev_add, e]
      exact Lagrange.eval_nodal_at_node (v := Subtype.val) hx
  have d2' : p₂.degree < (k + r : ℕ) := (deg_lt_iff _ _).2 (Or.inr (by omega))
  have dm : ∀ {F : Type} [Field F] (φ : K →+* F) (a b c : F),
      (C a * p₀.map φ + C b * p₁.map φ + C c * p₂.map φ).degree < (k + r : ℕ) := fun φ a b c =>
    deg_add_lt (deg_add_lt (deg_mul_lt (natDegree_C _).le (by rwa [degree_map]) (by omega))
      (deg_mul_lt (natDegree_C _).le (by rwa [degree_map]) (by omega)))
      (deg_mul_lt (natDegree_C _).le (by rwa [degree_map]) le_rfl)
  refine ⟨_, fun a => ?_, no_common_two hr h0 hp d0 d2 hk (by omega), ?_⟩
  · by_cases ha : a 0 = 0
    · exact ⟨1, _, one_ne_zero, by simp, fun _ => dm (algebraMap K E) 0 0 (a 1), fun _ x _ => by
        simp [ha, ev_map]⟩
    · refine ⟨C (a 0) * X ^ r + C (a 1), _, fun h => ha ?_, ?_,
        fun _ => dm (algebraMap K E) (a 0 ^ 2) (-(a 0 * a 1)) (a 1 ^ 2), fun _ x hx => ?_⟩
      · simpa [coeff_C, show r ≠ 0 by omega] using congrArg (coeff · r) h
      · rw [natDegree_add_C]; exact natDegree_C_mul_X_pow_le _ _
      · have h1 := congrArg (algebraMap K E) (he x hx)
        have h2 := (_root_.map_ne_zero (algebraMap K E)).2 (hx0 x)
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ev_add, ev_mul,
          ev_C, ev_pow, ev_X, ev_map, map_add, map_mul, map_pow, map_div₀, map_zero] at h1 ⊢
        field_simp
        linear_combination a 0 * a 1 * h1
  · have hl : (0 : Fin (r + 1)) ≠ Fin.last r := Fin.ne_of_val_ne (by simp; omega)
    refine le_trans (le_of_eq ?_) (Pr_ge_inj (f := fun (p : (Fin (r + 1) → K) × K) j =>
      (if j = 0 then p.2 * p.1 (Fin.last r) else if j = Fin.last r then p.2 else 0, p.1 j))
      (fun p p' e => Prod.ext (funext fun j => congrArg Prod.snd (congrFun e j)) (by
        simpa [hl.symm] using congrArg Prod.fst (congrFun e (Fin.last r)))) fun ⟨α, ξ⟩ =>
      ⟨_, dm (RingHom.id K) ξ (-(ξ * α (Fin.last r))) (ξ * α (Fin.last r) * α 0), fun x hx => ?_⟩)
    · have : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rw [one_div_pow]; field_simp; ring
    · have h1 := he x hx
      have h2 := hx0 x
      simp only [Fin.sum_univ_two]
      rw [Fintype.sum_eq_add 0 (Fin.last r) hl fun j hj => by simp [hj.1, hj.2],
        Fintype.sum_eq_add 0 (Fin.last r) hl fun j hj => by simp [hj.1, hj.2]]
      simp [hl.symm, ev_X']
      field_simp
      linear_combination -(ξ * α (Fin.last r)) * h1

theorem unscaled_half {d : ℕ} {θ : K} (hθ : θ ≠ 0) (hθ' : θ ≠ 1) (hk : 1 ≤ k) (hr : r + 1 = d + d)
    (h0 : ∀ (i : Fin 2) (x : Dom), 1 + θ ^ ((i : ℕ) + 1) * x ^ d ≠ 0) (hn : k + r + d ≤ #Dom) :
    let U := fun (i : Fin 2) (x : Dom) => 1 / (1 + θ ^ ((i : ℕ) + 1) * x ^ d)
    (¬ ∃ D P, Frac k r univ U D P) ∧ (1 / Fintype.card K) ^ d ≤ Pr fun α : Fin (d + d) → K =>
      Consistent (k + r) 0 U (fun i => ∑ j, C (α j ^ ((i : ℕ) + 1)) * X ^ (j : ℕ)) univ := by
  have he : ∀ (i : Fin 2) (x : Dom), ev (C (θ ^ ((i : ℕ) + 1)) * X ^ d + C 1) x =
      1 + θ ^ ((i : ℕ) + 1) * x ^ d := fun i x => by simp [ev_X', add_comm]
  have hd : ∀ i : Fin 2, (C (θ ^ ((i : ℕ) + 1)) * X ^ d + C 1).natDegree = d := fun i => by
    rw [natDegree_add_C, natDegree_C_mul_X_pow _ _ (pow_ne_zero _ hθ)]
  have hc : IsCoprime (C (θ ^ 1) * X ^ d + C 1) (C (θ ^ 2) * X ^ d + C 1 : K[X]) :=
    ⟨C (θ - 1)⁻¹ * C θ, -C (θ - 1)⁻¹, by
      have : (C (θ - 1)⁻¹ * (C θ - 1) : K[X]) = 1 := by
        rw [← C_1, ← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.2 hθ')]
      simp only [C_pow, C_1]
      linear_combination this⟩
  refine ⟨no_common id (fun i x _ => by rw [he]; rfl) (fun i x _ => he i x ▸ h0 i x) (fun i j h => ?_)
    (by simp only [hd, Fin.sum_univ_two]; omega) hk fun i => by rw [hd]; simpa using hn,
    le_trans (le_of_eq ?_) (Pr_ge_inj (f := fun a : Fin d → K => Fin.append a fun j => θ * a j)
      (fun a a' e => funext fun j => by simpa using congrFun e (Fin.castAdd d j)) fun a =>
      consistent_of_dvd (fun i => deg_lt_mono (degree_sum_fin_lt _) (by omega)) fun i => Or.inr
        ⟨_, ⟨∑ j : Fin d, C (a j ^ ((i : ℕ) + 1)) * X ^ (j : ℕ), ?_⟩, fun x _ =>
          ⟨he i x ▸ h0 i x, by rw [he]⟩⟩)⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl h, hc, hc.symm, absurd rfl h]
  · have : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [one_div_pow, pow_add]; field_simp
  · rw [Fin.sum_univ_add, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, mul_pow, C_mul, C_1]
    ring

lemma Pr_root (θ : K) : Pr (fun c : Fin (r + 1) → K => (∑ j, C (c j) * X ^ (j : ℕ)).eval θ = 0) =
    1 / Fintype.card K := by
  simpa only [dvd_iff_isRoot, IsRoot, natDegree_X_sub_C, pow_one] using Pr_dvd
    (isBasis_graded degree_X_pow (r + 1)) (X_sub_C_ne_zero θ) (by simp)

omit [Fintype K] in
lemma no_common_linear {J : Type} [Fintype J] {U : W → Dom → K} {t : J → K} (ht : t.Injective)
    (i : J → W) (hU : ∀ j x, U (i j) x = 1 / (x - t j)) (h0 : ∀ j, t j ∉ Dom) (hk : 1 ≤ k)
    (hr : r < Fintype.card J) (hn : k + r + 1 ≤ #Dom) : ¬ ∃ D P, Frac k r univ U D P :=
  no_common i (fun j x _ => by simp [hU, ev_X']) (fun j x _ e => h0 j (by
    rw [ev_sub, ev_X', ev_C, sub_eq_zero] at e; exact e ▸ x.2)) (pairwise_coprime_X_sub_C ht)
    (by simpa using hr) hk fun _ => by simpa using hn

theorem shifts {t : W → K} (ht : t.Injective) {θ : K} (h0 : ∀ i, θ - t i ∉ Dom) (hk : 1 ≤ k)
    (hw : r < Fintype.card W) (hn : k + r + 1 ≤ #Dom) :
    let U := fun i (x : Dom) => 1 / (x - (θ - t i))
    (¬ ∃ D P, Frac k r univ U D P) ∧ 1 / Fintype.card K ≤ Pr fun c : Fin (r + 1) → K =>
      Consistent (k + r) 0 U (fun i => (∑ j, C (c j) * X ^ (j : ℕ)).comp (X + C (t i))) univ :=
  ⟨no_common_linear (sub_right_injective.comp ht) id (fun _ _ => rfl) h0 hk hw hn,
    (Pr_root θ).ge.trans (Pr_mono fun c h => consistent_of_dvd (fun i => by
      rw [← taylor_apply, degree_taylor]; exact deg_lt_mono (degree_sum_fin_lt _) (by omega))
      fun i => Or.inr ⟨X - C (θ - t i), dvd_iff_isRoot.2 (by simpa only [IsRoot, eval_comp, eval_add,
        eval_X, eval_C, sub_add_cancel] using h), fun x _ => by
          rw [ev_sub, ev_X', ev_C]; exact ⟨fun e => h0 i (sub_eq_zero.1 e ▸ x.2), rfl⟩⟩)⟩

theorem frobenius [CharP K 2] {l : ℕ} {θ : K} (ht : Function.Injective fun j : Fin l => θ ^ 2 ^ (j : ℕ))
    (h0 : ∀ j : Fin l, θ ^ 2 ^ (j : ℕ) ∉ Dom) (hk : 1 ≤ k) (hn : k + r + 1 ≤ #Dom) :
    let U := fun (j : Fin l) (x : Dom) => 1 / (x - θ ^ 2 ^ (j : ℕ))
    (r < l → ¬ ∃ D P, Frac k r univ U D P) ∧ 1 / Fintype.card K ≤ Pr fun α : Fin (r + 1) → K =>
      Consistent (k + r) 0 U (fun j => ∑ t, C (α t ^ 2 ^ (j : ℕ)) * X ^ (t : ℕ)) univ :=
  ⟨fun h => no_common_linear ht id (fun _ _ => rfl) h0 hk (by simpa using h) hn,
    (Pr_root θ).ge.trans (Pr_mono fun c h => consistent_of_dvd
      (fun i => deg_lt_mono (degree_sum_fin_lt _) (by omega))
      fun j => Or.inr ⟨X - C (θ ^ 2 ^ (j : ℕ)), dvd_iff_isRoot.2 (by
        have := congrArg (iterateFrobenius K 2 j) h
        simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_sum, map_mul, map_pow,
          map_zero, IsRoot] at this ⊢
        exact this), fun x _ => by
          rw [ev_sub, ev_X', ev_C]; exact ⟨fun e => h0 j (sub_eq_zero.1 e ▸ x.2), rfl⟩⟩)⟩
end

theorem offsets_needed {K : Type} [Field K] [Fintype K] {Q : ℕ} [CharP K Q]
    (hK : Fintype.card K = Q) (hQ : 4 ^ 10 < Q) : ∃ Dom : Finset K,
    epsLong #Dom 7 1 3 3 (fun ν => (1 / Q) ^ ν) < Pr fun c : Fin 3 → K => ∃ S : Finset Dom, 7 ≤ #S ∧
      Consistent 3 (fun x => (x : K) ^ 8) (fun (_ : Unit) x => (x : K) ^ 4)
        (fun _ => ∑ j, C (c j) * X ^ (j : ℕ)) S ∧
      ¬ ∃ D P, Frac 1 3 S (fun (_ : Unit) x => (x : K) ^ 4) D P := by
  have cast : ∀ {a b : ℕ}, a < 4 ^ 10 → b < 4 ^ 10 → (a : K) = b → a = b := fun ha hb =>
    CharP.natCast_injOn_Iio K Q (ha.trans hQ) (hb.trans hQ)
  let pt : ℕ × Bool → K := fun p => bif p.2 then 2 ^ p.1 else -2 ^ p.1
  have sq : ∀ p, pt p ^ 2 = (4 ^ p.1 : ℕ) := fun ⟨j, b⟩ => by
    cases b <;> simp [pt] <;> rw [pow_right_comm] <;> norm_num
  have inj : Set.InjOn pt (range 10 ×ˢ univ : Finset (ℕ × Bool)) := fun ⟨i, a⟩ hi ⟨j, b⟩ hj e => by
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hi hj
    obtain rfl : i = j := Nat.pow_right_injective (by norm_num : 2 ≤ 4) (cast
      (Nat.pow_lt_pow_right (by norm_num) hi.1) (Nat.pow_lt_pow_right (by norm_num) hj.1)
      ((sq (i, a)).symm.trans (e ▸ sq (j, b))))
    have h2 : (2 : K) ≠ 0 := fun h => by
      simpa using cast (a := 2) (b := 0) (by norm_num) (by norm_num) (by simpa using h)
    have : (2 : K) ^ i ≠ -2 ^ i := fun h => mul_ne_zero h2 (pow_ne_zero i h2)
      (by linear_combination h)
    cases a <;> cases b
    exacts [rfl, absurd e.symm this, absurd e this, rfl]
  let Z : Finset ℕ → K[X] := fun J => ∏ j ∈ J, (X - C ((4 ^ j : ℕ) : K))
  refine ⟨(range 10 ×ˢ univ).image pt, lt_of_lt_of_le ?_ (Pr_ge_inj
    (f := fun J : powersetCard 4 (range 10) => ![(Z J).coeff 2, 0, (Z J).coeff 3])
    (fun ⟨J, hJ⟩ ⟨J', hJ'⟩ e => Subtype.ext ?_) fun ⟨J, hJ⟩ => ?_)⟩
  · have : (4 : ℝ) ^ 10 < Q := by exact_mod_cast hQ
    have h0 : (0 : ℝ) < Q := by linarith
    rw [card_image_of_injOn inj, Fintype.card_coe, card_powersetCard, Fintype.card_fun, hK,
      card_product, card_range, card_univ, Fintype.card_bool, Fintype.card_fin, epsLong, sum_range_one,
      bin, bin, show Nat.choose (10 * 2) (1 + 3 - 1 + (3 + 1)) = 77520 by decide +kernel]
    norm_num [Nat.choose]
    field_simp
    linarith
  · have key : ∀ J ∈ powersetCard 4 (range 10), (Z J).coeff 3 = -(∑ j ∈ J, 4 ^ j : ℕ) ∧
        ∑ j ∈ J, 4 ^ j < 4 ^ 10 := fun J hJ => by
      obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
      have := prod_X_sub_C_coeff_card_pred J (fun j => ((4 ^ j : ℕ) : K)) (by omega)
      rw [h2, ← Nat.cast_sum] at this
      exact ⟨this, Nat.geomSum_lt (by norm_num) fun j hj => mem_range.1 (h1 hj)⟩
    exact geomSum_injective (by norm_num : 2 ≤ 4) (cast (key J hJ).2 (key J' hJ').2 (neg_injective
      ((key J hJ).1.symm.trans ((congrFun e 2).trans (key J' hJ').1))))
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hJ
    have hs := product_subset_product_left (t := (univ : Finset Bool)) h1
    have hc : #(((J ×ˢ univ).image pt).subtype (· ∈ (range 10 ×ˢ univ).image pt)) = 8 := by
      rw [card_subtype, filter_true_of_mem fun x hx => image_subset_image hs hx,
        card_image_of_injOn (inj.mono hs)]
      simp [h2]
    refine ⟨_, le_of_lt hc.ge, ⟨-(C ((Z J).coeff 1) * X ^ 2 + C ((Z J).coeff 0)),
      by rw [degree_neg]; compute_degree!, fun x hx => ?_⟩, fun ⟨D, P, h⟩ => ?_⟩
    · obtain ⟨p, hp, e⟩ := mem_image.1 (mem_subtype.1 hx)
      have hd : (Z J).natDegree = 4 := (natDegree_finsetProd_X_sub_C_eq_card _ _).trans h2
      have hm : (Z J).coeff 4 = 1 := hd ▸ (monic_prod_X_sub_C _ _).coeff_natDegree
      have h0 : (Z J).eval ((x : K) ^ 2) = 0 := by
        rw [← e, sq, eval_prod]; exact prod_eq_zero (mem_product.1 hp).1 (by simp)
      rw [eval_eq_sum_range, hd] at h0
      simp only [sum_range_succ, sum_range_zero, hm] at h0
      simp [Fin.sum_univ_three, ev]
      linear_combination -h0
    · have := poly_deg (p := X ^ 4) h.ne (by simp) (by
        have := h.degD; rw [natDegree_X_pow, hc]; omega) (h.degP ()) fun x hx => by
          rw [ev_pow, ev_X']; exact h.eq () x hx
      rw [natDegree_X_pow] at this
      omega

lemma eps_small {n k j : ℕ} {Q : ℝ} (hk : 1 ≤ k) (hQ : (3 * n / k) ^ 3 ≤ Q) :
    (1 / Q) ^ (k + j + 1) * n.choose (k + 2 * (k + j) + 1) ≤ (1 / 3) ^ (j + 2) := by
  rcases lt_or_ge n k with h | h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]; positivity
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h3 : (3 : ℝ) ≤ 3 * n / k := by
    rw [le_div_iff₀ hk']; gcongr
  have h1 : ∀ a : ℕ, k ≤ a → (n.choose a : ℝ) ≤ (3 * n / k) ^ a := fun a ha => by
    have := (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg a) a).trans (show Real.exp a ≤ 3 ^ a by
      rw [← Real.exp_one_pow]; gcongr; exact Real.exp_one_lt_three.le)
    refine (Nat.choose_le_pow_div _ _).trans ?_
    rw [div_pow, mul_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div, mul_div_assoc, mul_comm]
    gcongr
    exact le_trans (by gcongr) this
  generalize 3 * (n : ℝ) / k = x at *
  have : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  calc _ ≤ (1 / x ^ 3) ^ (k + j + 1) * x ^ (k + 2 * (k + j) + 1) := by
        gcongr; exact h1 _ (by omega)
    _ = (1 / x) ^ (j + 2) := by simp only [one_div_pow]; field_simp; ring
    _ ≤ _ := by gcongr

theorem pole_at_infinity {K : Type} [Field K] [Fintype K] {Dom : Finset K} {k r d w : ℕ} (hk : 1 ≤ k)
    (hd : d ≤ r + 1) (π : Fin w → K) {Rt : Finset K} (hR : ∀ α ∈ Rt, ∑ i, π i * α ^ (i : ℕ) = 0) :
    ((#Rt : ℝ) / Fintype.card K + (1 - #Rt / Fintype.card K) / Fintype.card K) ^ d ≤
      Pr fun χ : Fin (r + 1) → K × K => Consistent (k + r) 0
        (fun i (x : Dom) => π i * (x : K) ^ (k - 1 + d))
        (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * X ^ (j : ℕ)) univ := by
  have hQ : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : Pr (fun c : K × K => c.1 = 0 ∨ c.2 ∈ Rt) =
      #Rt / Fintype.card K + (1 - #Rt / Fintype.card K) / Fintype.card K := by
    have h2 : Pr (fun a : K => a ∈ Rt) = #Rt / Fintype.card K := by simp [Pr]
    rw [Pr_prod, ← add_sum_erase _ _ (mem_univ 0), sum_congr rfl fun a ha => (Pr_congr fun b =>
      or_iff_right (ne_of_mem_erase ha)).trans h2, sum_const, card_erase_of_mem (mem_univ _),
      nsmul_eq_mul, Nat.cast_pred univ_nonempty.card_pos]
    simp only [true_or, Pr, filter_true, card_univ]
    field_simp
    ring
  refine le_trans (le_of_eq ?_) ((Pr_pi fun (j : Fin (r + 1)) (c : K × K) =>
    r + 1 - d ≤ j → c.1 = 0 ∨ c.2 ∈ Rt).ge.trans (Pr_le_equiv (Equiv.refl _) fun χ h =>
      ⟨∑ j, C ((χ j).1 * ∑ i, π i * (χ j).2 ^ (i : ℕ)) * X ^ ((j : ℕ) + (k - 1 + d)),
        deg_sum_lt _ fun j _ => ?_, fun x _ => ?_⟩))
  · rw [Fin.prod_univ_eq_prod_range fun j => Pr fun c : K × K => r + 1 - d ≤ j → c.1 = 0 ∨ c.2 ∈ Rt,
      ← prod_range_mul_prod_Ico _ (Nat.sub_le _ d), prod_eq_one fun j hj => by
        simp [Pr, (mem_range.1 hj).not_ge], one_mul, prod_congr rfl fun j hj => (Pr_congr fun c =>
        imp_iff_right (mem_Ico.1 hj).1).trans h1, prod_const, Nat.card_Ico, Nat.sub_sub_self hd]
  · by_cases hj : r + 1 - d ≤ j
    · rcases h j hj with h | h
      · simp [h]
      · simp [hR _ h]
    · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast by omega)
  · simp only [ev_sum, ev_mul, ev_C, ev_pow, ev_X', Pi.zero_apply, zero_add, sum_mul, mul_sum,
      Equiv.refl_apply, Algebra.algebraMap_self_apply]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma infinity_deg {K W : Type} [Field K] {Dom : Finset K} {k r d : ℕ} (hk : 1 ≤ k) {π : W → K} {i : W}
    (hi : π i ≠ 0) (hn : k + r + d ≤ #Dom) {D : K[X]} {P : W → K[X]}
    (h : Frac k r univ (fun i (x : Dom) => π i * (x : K) ^ (k - 1 + d)) D P) : D.natDegree + d ≤ r := by
  have := poly_deg (Dom := Dom) (S := univ) (p := C (π i) * X ^ (k - 1 + d)) h.ne (by simp [hi]) (by
    have := h.degD; rw [natDegree_C_mul_X_pow _ _ hi, card_univ, Fintype.card_coe]; omega) (h.degP i)
    fun x hx => by rw [ev_mul, ev_C, ev_pow, ev_X']; exact h.eq i x hx
  rw [natDegree_C_mul_X_pow _ _ hi] at this
  omega

lemma second_moment {α τ : Type} [Fintype α] (Ts : Finset τ) (Ev : τ → α → Prop) :
    (∑ T ∈ Ts, Pr (Ev T)) ^ 2 ≤
      (∑ T ∈ Ts, ∑ T' ∈ Ts, Pr fun a => Ev T a ∧ Ev T' a) * Pr fun a => ∃ T ∈ Ts, Ev T a := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun a => ∑ T ∈ Ts, if Ev T a then (1 : ℝ) else 0)
    fun a => if ∃ T ∈ Ts, Ev T a then (1 : ℝ) else 0
  simp only [Pr_eq_sum, ← sum_div, div_pow, div_mul_div_comm, ← sq]
  gcongr
  convert h using 2
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero]; exact sum_eq_zero fun T hT => ite_eq_right fun q => h ⟨T, hT, q⟩
  · simp only [sq, sum_mul_sum, ite_zero_mul_ite_zero, mul_one]
    rw [sum_comm]
    exact (sum_congr rfl fun _ _ => sum_comm).trans (sum_comm.trans (sum_congr rfl fun _ _ =>
      sum_comm.trans (by congr!)))
  · exact sum_congr rfl fun a _ => by split_ifs <;> simp

lemma overlap_sum {ι : Type} [Fintype ι] (T : Finset ι) {x : ℝ} (hx : 0 ≤ x) :
    ∑ T' ∈ powersetCard #T univ, x ^ #(T' \ T) ≤ Real.exp (Fintype.card ι ^ 2 / 4 * x) := by
  rw [← sum_fiberwise_of_maps_to (t := range (Fintype.card ι + 1)) (g := fun T' => #(T' \ T))
    fun T' _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ _))]
  refine (sum_le_sum fun j _ => ?_).trans (Real.sum_le_exp_of_nonneg (by positivity) _)
  rw [sum_congr rfl fun T' hT' => by rw [(mem_filter.1 hT').2], sum_const, nsmul_eq_mul, mul_pow,
    mul_div_right_comm]
  gcongr
  have h1 : #{T' ∈ powersetCard #T univ | #(T' \ T) = j} ≤ (#T).choose j * (#Tᶜ).choose j := by
    rw [← card_powersetCard, ← card_powersetCard, ← card_product]
    refine card_le_card_of_injOn (fun T' => (T \ T', T' \ T)) (fun T' hT' => ?_) fun a _ b _ e => ?_
    · simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, coe_product, Set.mem_prod,
        mem_coe] at hT' ⊢
      exact ⟨⟨sdiff_subset, (card_sdiff_comm hT'.1.2.symm).trans hT'.2⟩,
        fun x hx => mem_compl.2 (mem_sdiff.1 hx).2, hT'.2⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      ext x
      have h1 := Finset.ext_iff.1 e1 x
      have h2 := Finset.ext_iff.1 e2 x
      simp only [mem_sdiff] at h1 h2
      tauto
  have h2 : (#T : ℝ) * #Tᶜ ≤ Fintype.card ι ^ 2 / 4 := by
    rw [← card_add_card_compl T]; push_cast; nlinarith [sq_nonneg ((#T : ℝ) - #Tᶜ)]
  calc (_ : ℝ) ≤ (#T).choose j * (#Tᶜ).choose j := by exact_mod_cast h1
    _ ≤ #T ^ j * (#Tᶜ ^ j / j.factorial) := by
        gcongr
        exacts [by exact_mod_cast Nat.choose_le_pow _ _, Nat.choose_le_pow_div _ _]
    _ ≤ _ := by rw [← mul_div_assoc, ← mul_pow]; gcongr

variable {K : Type} [Field K] [Fintype K] {Dom : Finset K} {k r N ρ : ℕ}
lemma Pr_two {T T' : Finset Dom} (hT : #T = N + ρ) (hT' : #T' = N + ρ) :
    Pr (fun V : Dom → K => Fits N T (fun _ : Unit => V) ∧ Fits N T' fun _ : Unit => V) ≤
      (1 / Fintype.card K) ^ (ρ + min #(T' \ T) ρ) := by
  obtain ⟨R, hR, cR⟩ := exists_subset_card_eq (s := T) (n := ρ) (by omega)
  obtain ⟨J, hJ, cJ⟩ := exists_subset_card_eq (s := T' \ T) (min_le_left _ ρ)
  have key : ∀ {T R : Finset Dom} {V V' : Dom → K}, #T = N + ρ → #R ≤ ρ → Fits N T (fun _ : Unit => V) →
      Fits N T (fun _ : Unit => V') → (∀ x ∈ T, x ∉ R → V x = V' x) → ∀ x ∈ T, V x = V' x :=
    fun {T R V V'} hT hR ⟨P, hP⟩ ⟨P', hP'⟩ h x hx => by
      refine ((hP ()).2 x hx).trans (Eq.trans ?_ ((hP' ()).2 x hx).symm)
      rw [fit_eq hP (T := T \ R) (Q := P') (fun c => ⟨(hP' c).1,
        fun y hy => (h y (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2).trans ((hP' c).2 y (mem_sdiff.1 hy).1)⟩)
        (by rw [inter_eq_right.2 sdiff_subset]; have := le_card_sdiff R T; omega)]
  have hd : Disjoint R J := Finset.disjoint_left.2 fun x a b => (mem_sdiff.1 (hJ b)).2 (hR a)
  refine (Pr_le_of_card (n := #(univ : Finset (↥(R ∪ J)ᶜ → K))) (card_le_card_of_injOn
    (fun (V : Dom → K) x => V x) (fun _ _ => mem_univ _) fun V hV V' hV' e =>
      _root_.funext fun x => ?_)).trans_eq ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hV hV'
    have h0 : ∀ x, x ∉ R → x ∉ J → V x = V' x := fun x a b => congrFun e ⟨x, by simp [a, b]⟩
    have h1 := key hT cR.le hV.1 hV'.1 fun x a b => h0 x b fun q => (mem_sdiff.1 (hJ q)).2 a
    have h2 : ∀ x ∉ J, V x = V' x := fun x a => if h : x ∈ R then h1 x (hR h) else h0 x h a
    exact if h : x ∈ J then key hT' (cJ.trans_le (min_le_right _ _)) hV.2 hV'.2 (fun x _ => h2 x) x
      (mem_sdiff.1 (hJ h)).1 else h2 x h
  · have : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      ← card_add_card_compl (R ∪ J), card_union_of_disjoint hd, cR, cJ, one_div_pow]
    push_cast
    rw [pow_add]; field_simp

theorem eps_tight (Xb : Fin (r + 1) → K[X]) :
    let ε := (1 / Fintype.card K : ℝ) ^ (r + 1) * (#Dom).choose (k + 2 * r + 1)
    ∃ U₀ : Dom → K, ε / (ε + Real.exp (#Dom ^ 2 / (4 * Fintype.card K))) ≤
      Pr fun c : Fin (r + 1) → K => ∃ S : Finset Dom, k + 2 * r + 1 ≤ #S ∧ Consistent (k + r) U₀
        (fun (_ : Unit) x => (x : K) ^ (k + r)) (fun _ => ∑ j, C (c j) * Xb j) S ∧
        ¬ ∃ D P, Frac k r S (fun (_ : Unit) x => (x : K) ^ (k + r)) D P := by
  intro ε
  set q : ℝ := 1 / Fintype.card K with hq
  have hq0 : 0 ≤ q := by positivity
  have hε : 0 ≤ ε := by positivity
  let Ts := powersetCard (k + 2 * r + 1) (univ : Finset Dom)
  have hc : #Ts = (#Dom).choose (k + 2 * r + 1) := by simp [Ts]
  have h1 : ε ≤ ∑ T ∈ Ts, Pr fun V : Dom → K => Fits (k + r) T fun _ : Unit => V := by
    refine le_trans (by rw [hc, nsmul_eq_mul, mul_comm]) (card_nsmul_le_sum _ _ _ fun T hT => ?_)
    refine (Pr_small (N := k + r) (S := T) (fun _ : Fin 1 => 1) (fun i x => if i = x then 1 else 0)
      (by rw [(mem_powersetCard.1 hT).2]; omega)).trans (Pr_le_equiv ((Equiv.refl _).arrowCongr
        (Equiv.funUnique _ _)) fun c ⟨g, hg, h⟩ => ⟨fun _ => g, fun _ => ⟨hg, fun x hx => ?_⟩⟩)
    simp [h x hx]
  have h2 : (∑ T ∈ Ts, ∑ T' ∈ Ts, Pr fun V : Dom → K => Fits (k + r) T (fun _ : Unit => V) ∧
      Fits (k + r) T' fun _ : Unit => V) ≤ ε * (ε + Real.exp (#Dom ^ 2 / (4 * Fintype.card K))) := by
    refine (sum_le_card_nsmul _ _ (q ^ (r + 1) * (ε + _)) fun T hT => ?_).trans_eq
      (by rw [hc, nsmul_eq_mul, ← mul_assoc, mul_comm _ (q ^ _)])
    have hT := (mem_powersetCard.1 hT).2
    refine (sum_le_sum (g := fun T' => q ^ (r + 1) * (q ^ (r + 1) + q ^ #(T' \ T))) fun T' hT' =>
      (Pr_two (ρ := r + 1) (by omega) (by have := (mem_powersetCard.1 hT').2; omega)).trans ?_).trans ?_
    · rw [pow_add]
      gcongr
      rcases min_choice #(T' \ T) (r + 1) with h | h <;> rw [h]
      exacts [le_add_of_nonneg_left (by positivity), le_add_of_nonneg_right (by positivity)]
    · rw [← mul_sum, sum_add_distrib, sum_const, hc, nsmul_eq_mul, mul_comm _ (q ^ _)]
      gcongr
      have := overlap_sum T hq0
      rw [hT, Fintype.card_coe, hq, div_mul_div_comm, mul_one] at this
      convert this
  have h3 := (pow_le_pow_left₀ hε h1 2).trans ((second_moment Ts _).trans
    (mul_le_mul_of_nonneg_right h2 (Pr_nonneg _)))
  have h4 : ε / (ε + Real.exp (#Dom ^ 2 / (4 * Fintype.card K))) ≤
      Pr fun V : Dom → K => ∃ T ∈ Ts, Fits (k + r) T fun _ : Unit => V := by
    rcases hε.eq_or_lt with h | h
    · rw [← h, zero_div]; exact Pr_nonneg _
    · rw [div_le_iff₀' (by positivity)]
      exact le_of_mul_le_mul_left (by rwa [← sq, ← mul_assoc]) h
  let w : (Fin (r + 1) → K) → Dom → K := fun c x => ev (∑ j, C (c j) * Xb j) x * x ^ (k + r)
  have h5 := Pr_prod fun p : (Fin (r + 1) → K) × (Dom → K) =>
    ∃ T ∈ Ts, Fits (k + r) T fun _ : Unit => p.2 + w p.1
  have h7 : ∀ c, (Pr fun V : Dom → K => ∃ T ∈ Ts, Fits (k + r) T fun _ : Unit => V + w c) = _ :=
    fun c => Pr_equiv (Equiv.addRight (w c)) fun V => ∃ T ∈ Ts, Fits (k + r) T fun _ : Unit => V
  simp only [h7] at h5
  rw [sum_const, card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero),
    ← Pr_equiv (Equiv.prodComm _ _), Pr_prod] at h5
  rw [← h5, le_div_iff₀' (by exact_mod_cast Fintype.card_pos), ← nsmul_eq_mul, ← card_univ,
    ← sum_const] at h4
  obtain ⟨U₀, -, h6⟩ := exists_le_of_sum_le univ_nonempty h4
  refine ⟨U₀, h6.trans (Pr_mono fun c ⟨T, hT, P, hP⟩ => ?_)⟩
  have hT := (mem_powersetCard.1 hT).2
  refine ⟨T, hT.ge, ⟨P (), (hP ()).1, fun x hx => by simpa using ((hP ()).2 x hx).symm⟩,
    fun ⟨D, P, h⟩ => ?_⟩
  have := poly_deg (S := T) (p := X ^ (k + r)) h.ne (by simp) (by
    have := h.degD; rw [natDegree_X_pow]; omega) (h.degP ()) fun x hx => by
      rw [ev_pow, ev_X']; exact h.eq () x hx
  rw [natDegree_X_pow] at this
  omega
end PolyMultLevels
