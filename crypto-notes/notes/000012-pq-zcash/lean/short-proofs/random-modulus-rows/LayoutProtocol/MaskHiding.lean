import LayoutProtocol.BezoutDegrees
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {B K W L G V : Type} [Field B] [Field K] [Algebra B K] [Fintype B] [Fintype K] [Fintype W]
  [Fintype L] [Fintype V] {s dd : ℕ}

lemma numer_hat (κ : L → K) (M : K[X]) (f : L → B[X]) :
    numer (fun l => algebraMap K (AdjoinRoot M) (κ l)) f = (numer κ f).map (algebraMap K _) := by
  simp only [numer, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq]
lemma dot_hat (κ : L → K) (M : K[X]) (f : L → B[X]) :
    dot (AdjoinRoot.root M) (fun l => algebraMap K (AdjoinRoot M) (κ l)) f = AdjoinRoot.mk M (numer κ f) := by
  rw [← numer_eval, numer_hat, eval_map_algebraMap, AdjoinRoot.aeval_eq]
lemma hat_coord (κ : Basis L B K) (H : K[X]) : numer κ (fun l => piX (κ.coord l) H) = H := by
  ext n
  simp only [numer, finsetSum_coeff, coeff_C_mul, coeff_map, hX_coeff, Basis.coord_apply]
  conv_rhs => rw [← κ.sum_repr (H.coeff n)]
  exact sum_congr rfl fun l _ => by rw [Algebra.smul_def, mul_comm]
lemma coord_zero (κ : Basis L B K) (τ : K →ₗ[B] B) (l₀ : L) (κs : K)
    (hκ : ∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) (H : K[X]) :
    piX (κ.coord l₀) H = piX τ (C κs * H) := by
  ext n
  have : κ.coord l₀ = τ ∘ₗ LinearMap.mulLeft B κs := κ.ext fun l => by
    simp [mul_comm κs, hκ, Finsupp.single_apply]
  simp [hX_coeff, this]
lemma Pi_deg (τ : K →ₗ[B] B) (a κs : K) (c π₀ : Fin s → K) :
    (piX τ (C a * (C κs * Mod c + pol π₀))).natDegree ≤ s := by
  have : (piX τ (C a * (C κs * Mod c + pol π₀))).degree < (s + 1 : ℕ) :=
    hX_deg _ (deg_mul_lt (d := 0) (n := s + 1) (by simp) (deg_add_lt (deg_mul_lt (d := 0) (n := s + 1) (by simp)
      (by rw [Mod_degree]; exact_mod_cast by omega) le_rfl) (deg_lt_mono (pol_deg _) (by omega))) le_rfl)
  rcases (deg_lt_iff _ _).1 this with h | h
  · simp [h]
  · omega
lemma Pi_monic (τ : K →ₗ[B] B) {a κs : K} (h : τ (a * κs) = 1) (c π₀ : Fin s → K) :
    (piX τ (C a * (C κs * Mod c + pol π₀))).Monic ∧
      (piX τ (C a * (C κs * Mod c + pol π₀))).natDegree = s := by
  have e : (piX τ (C a * (C κs * Mod c + pol π₀))).coeff s = 1 := by
    have := (Mod_monic c).coeff_natDegree
    rw [Mod_deg] at this
    rw [hX_coeff, coeff_C_mul, coeff_add, coeff_C_mul, this, coeff_eq_zero_of_degree_lt (pol_deg _)]
    simpa
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one s (Pi_deg ..) e,
    natDegree_eq_of_le_of_coeff_ne_zero (Pi_deg ..) (by simp [e])⟩

theorem mask_rows_onto (κ : Basis L B K) (τ : K →ₗ[B] B) (l₀ : L) (κs : K)
    (hκ : ∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) (c π₀ : Fin s → K) (hc : CoprimeCoords κ τ κs c π₀)
    (T : Finset B) (hT : ∀ x ∈ T, Free (AdjoinRoot.root (Mod c)) x) {k : ℕ} (hk : 2 * s + #T ≤ k)
    (η : Rg c) (o : B → L → B) (y : B[X]) (hy : y.degree < k)
    (test : ∀ x ∈ T, y.eval x = o x l₀ +
      piOf τ c π₀ (qu (AdjoinRoot.root _) (fun l => algebraMap K (Rg c) (κ l)) η x (o x))) :
    ∃ M : L → B[X], (∀ l, (M l).degree < k) ∧
      dot (AdjoinRoot.root _) (fun l => algebraMap K (Rg c) (κ l)) M = η ∧
      (∀ x ∈ T, ∀ l, (M l).eval x = o x l) ∧
      M l₀ + piX (piOf τ c π₀) (Xi (AdjoinRoot.root _) (fun l => algebraMap K (Rg c) (κ l)) η (1, M)) = y := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective η
  have inj : Set.InjOn (algebraMap B K) T := (algebraMap B K).injective.injOn
  -- the quotient of z as a function of the combined mask
  have zq : ∀ (H : K[X]) η, piX (κ.coord l₀) H + piX (piOf τ c π₀) (Xi (AdjoinRoot.root _)
      (fun l => algebraMap K (Rg c) (κ l)) η (1, fun l => piX (κ.coord l) H)) =
      piX τ (C κs * H + (pol π₀ * H) /ₘ Mod c) := fun H η => by
    rw [Xi_one, numer_hat, hat_coord, quo_pi, coord_zero κ τ l₀ κs hκ, hX_add]
  obtain ⟨H, d0, e0, v0⟩ : ∃ H : K[X], H.degree < k ∧ AdjoinRoot.mk (Mod c) H = AdjoinRoot.mk (Mod c) h ∧
      ∀ x ∈ T, H.eval (algebraMap B K x) = ∑ l, o x l • κ l := by
    refine ⟨h %ₘ Mod c + Mod c * Lagrange.interpolate T (algebraMap B K) fun x =>
      (∑ l, o x l • κ l - (h %ₘ Mod c).eval (algebraMap B K x)) / (Mod c).eval (algebraMap B K x), ?_, ?_, ?_⟩
    · have := degree_modByMonic_lt h (Mod_monic c)
      rw [Mod_degree] at this
      exact deg_add_lt (deg_lt_mono this (by omega)) (deg_mul_lt (Mod_deg c).le
        (Lagrange.degree_interpolate_lt _ inj) (by omega))
    · rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
      conv_rhs => rw [← modByMonic_add_div h (Mod c)]
      simp
    · intro x hx
      rw [eval_add, eval_mul, Lagrange.eval_interpolate_at_node _ inj hx,
        mul_div_cancel₀ _ ((free_iff c x).1 (hT x hx))]
      ring
  have ev : ∀ H' : K[X], ∀ x, H'.eval (algebraMap B K x) = ∑ l, o x l • κ l → ∀ l,
      (piX (κ.coord l) H').eval x = o x l := fun H' x e l => by
    rw [hX_eval, e]; simp [Finsupp.single_apply]
  set y0 := piX τ (C κs * H + (pol π₀ * H) /ₘ Mod c) with hy0
  have dy : y0.degree < k := by
    rw [hy0, ← zq H 0]
    exact deg_add_lt (hX_deg _ d0) (hX_deg _ (Xi_deg _ _ _ fun l => hX_deg _ d0))
  obtain ⟨y', hy'⟩ : Lagrange.nodal T id ∣ y - y0 :=
    Finset.prod_dvd_of_coprime (fun _ _ _ _ e => isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero_of_ne e).isUnit) fun x hx => dvd_iff_isRoot.2 (by
      rw [IsRoot, id, eval_sub, test x hx, hy0, ← zq H 0, eval_add, ev H x (v0 x hx), hX_eval, Xi_ev _ _ _ (hT x hx),
        dot_hat, hat_coord, e0, funext (ev H x (v0 x hx)), sub_self])
  have dy' : y'.degree < (k - s - #T + s : ℕ) := deg_of_mul (Lagrange.nodal_ne_zero (s := T) (v := id)) (by
    rw [← hy', Lagrange.natDegree_nodal]
    exact deg_lt_mono (deg_sub_lt hy dy) (by omega))
  have m0 := Pi_monic τ (a := κ l₀) (κs := κs) (by simp [hκ]) c π₀
  obtain ⟨g, dg, eg⟩ := bezout_deg (fun l => piX τ (C (κ l) * (C κs * Mod c + pol π₀))) l₀ m0.1 m0.2
    (fun l => Pi_deg ..) hc (by omega) dy'
  set Z := (Lagrange.nodal T id).map (algebraMap B K) with hZ
  have dZ : Z.natDegree ≤ #T := natDegree_map_le.trans Lagrange.natDegree_nodal.le
  refine ⟨fun l => piX (κ.coord l) (H + Mod c * (Z * numer κ g)), fun l => hX_deg _ (deg_add_lt d0
    (deg_mul_lt (Mod_deg c).le (deg_mul_lt dZ (numer_deg _ dg) le_rfl) (by omega))), ?_,
    fun x hx => ev _ x ?_, ?_⟩
  · rw [dot_hat, hat_coord, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, e0]
  · have := Lagrange.eval_nodal_at_node (v := id) hx
    rw [id] at this
    rw [eval_add, eval_mul, eval_mul, hZ, eval_map, eval₂_hom, this, v0 x hx]
    simp
  · rw [zq, mul_add (pol π₀), add_divByMonic, mul_left_comm (pol π₀), mul_divByMonic_cancel_left _ (Mod_monic c),
      show C κs * (H + Mod c * (Z * numer κ g)) + (pol π₀ * H /ₘ Mod c + pol π₀ * (Z * numer κ g)) =
        (C κs * H + pol π₀ * H /ₘ Mod c) + Z * (numer κ g * (C κs * Mod c + pol π₀)) by ring,
      hX_add, ← hy0, hZ, hX_mul, numer, sum_mul, hX_sum, ← eq_sub_iff_add_eq', hy', ← eg]
    congr 1
    exact sum_congr rfl fun l _ => by rw [← hX_mul]; congr 1; ring

theorem mask_rows_hiding (x : First B K W L G V s dd) (hx : ∀ l, ∃ i, x.num i = (none, l)) (τ : K →ₗ[B] B) (l₀ : L)
    (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0) (o : Coin1 K V s) (π₀ : Fin s → K)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 π₀) {k : ℕ} (hk : 2 * s + #T ≤ k)
    (m : B[X]) (hm0 : m ≠ 0) (hm : ∀ a ∈ T, m.eval a ≠ 0) (R' : W → B[X]) (hR : ∀ i, (R' i).degree ≤ m.degree)
    (hM : ∀ i l, x.num i = (none, l) → R' i = if l = l₀ then m else 0)
    (f f' : W → B[X]) (hf : ∀ i, (f i).degree < k ∧ (f' i).degree < k)
    (same : ∀ a ∈ T, ∀ i, (x.num i).1 ≠ none → (f i).eval a = (f' i).eval a)
    (upg_form : m ∣ ∑ i, R' i * (f i - f' i)) (E : Rg o.1 × B[X] × (T → W → B) → Prop) :
    Pr (fun M : L → Fin k → B => E (view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T (x.rows f M))) =
    Pr (fun M : L → Fin k → B => E (view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T (x.rows f' M))) := by
  choose idx hidx using hx
  have inj : Function.Injective idx := fun a b h => by
    have := hidx a
    rw [h, hidx] at this
    exact (congrArg Prod.snd this).symm
  have cases : ∀ i, (∃ l, i = idx l) ∨ ∃ a l, x.num i = (some a, l) := fun i => by
    rcases h : x.num i with ⟨_ | a, l⟩
    · exact .inl ⟨l, x.num.injective (by rw [h, hidx])⟩
    · exact .inr ⟨a, l, rfl⟩
  have fr : ∀ a ∈ T, Free (AdjoinRoot.root (Mod o.1)) a := fun a ha => (free_iff _ a).2 (h1 a ha)
  let g : W → B[X] := fun i => (x.num i).1.elim 0 fun _ => f i - f' i
  have dg : ∀ i, (g i).degree < k := fun i => by
    rcases cases i with ⟨l, rfl⟩ | ⟨a, l, h⟩
    · simp [g, hidx]
    · simpa [g, h] using deg_sub_lt (hf i).1 (hf i).2
  have vg : ∀ a ∈ T, ∀ i, (g i).eval a = 0 := fun a ha i => by
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · simp [g, hidx]
    · simp [g, h, same a ha i (by simp [h])]
  obtain ⟨y0, hy0⟩ : m ∣ ∑ i, R' i * g i := by
    rw [← dvd_sub_right upg_form, ← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · rw [hM _ l (hidx l), ← mul_sub]
      split_ifs <;> simp
    · simp [g, h]
  have d0 : y0.degree < k := deg_of_mul hm0 (by
    rw [← hy0]
    exact deg_sum_lt _ fun i _ => deg_mul_lt (natDegree_le_natDegree (hR i)) (dg i) le_rfl)
  obtain ⟨Δ, a1, a2, a3, a4⟩ := mask_rows_onto x.κ τ l₀ κs hκ o.1 π₀ h2 T fr hk
    (dot (AdjoinRoot.root _) (x.ψ o) g) 0
    (y0 + piX (piOf τ o.1 π₀) (Xi (AdjoinRoot.root _) (x.ψ o) 0 (1, g)))
    (deg_add_lt d0 (hX_deg _ (Xi_deg _ _ _ dg))) fun a ha => by
      have := congrArg (eval a) hy0
      simp only [eval_finsetSum, eval_mul, vg a ha, mul_zero, sum_const_zero] at this
      rw [eval_add, hX_eval, Xi_ev _ _ _ (fr a ha), (mul_eq_zero.1 this.symm).resolve_left (hm a ha)]
      simp [qu, vg a ha]
  choose δ hδ using fun l => pol_surj (a1 l)
  let e : W → B[X] := x.rows 0 δ
  have e1 : ∀ l, e (idx l) = Δ l := fun l => by simp [e, First.rows, hidx, hδ]
  have e0 : ∀ i ∉ Set.range idx, e i = 0 := fun i hi => by
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · simp at hi
    · simp [e, First.rows, h]
  have n1 : numer (x.ψ o) e = numer (fun l => algebraMap K (Rg o.1) (x.κ l)) Δ :=
    (Fintype.sum_of_injective idx inj _ _ (fun i hi => by simp [e0 i hi]) fun l => by
      simp [e1, First.ψ, hidx]).symm
  have n2 : ∑ i, R' i * e i = m * Δ l₀ := by
    rw [← Fintype.sum_of_injective idx inj (fun l => if l = l₀ then m * Δ l else 0) _
      (fun i hi => by simp [e0 i hi]) fun l => by simp [e1, hM _ l (hidx l)]]
    simp
  have key : view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T e =
      view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T g := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [view]
      rw [← a2, ← numer_eval, n1, numer_eval]
    · simp only [view, zOf, Xi_one] at a4 ⊢
      rw [n1, n2, hy0, ← mul_add, a4, mul_add]
    · funext a i
      simp only [view]
      rw [vg a a.2]
      rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
      · rw [e1, a3 a a.2]; rfl
      · simp [e, First.rows, h]
  rw [← Pr_equiv (Equiv.addRight δ) fun M : L → Fin k → B =>
    E (view (AdjoinRoot.root _) (x.ψ o) m R' (piOf τ o.1 π₀) T (x.rows f' M))]
  refine Pr_congr fun M => ?_
  have r1 : x.rows f M = x.rows f' M + g := funext fun i => by
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · simp [g, First.rows, hidx]
    · simp [g, First.rows, h]
  have r2 : x.rows f' (Equiv.addRight δ M) = x.rows f' M + e := funext fun i => by
    rcases cases i with ⟨l, rfl⟩ | ⟨b, l, h⟩
    · simp [e, First.rows, hidx, pol_add]
    · simp [e, First.rows, h]
  rw [r1, r2, view_add, view_add, key]

theorem plain_root :
    Pr (fun c : Fin s → K => ¬ NoRoot B c) ≤ Fintype.card B / Fintype.card K := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [Pr_false fun c => by simp [NoRoot, Mod, pol]]; positivity
  refine (union_le univ (fun (a : B) (c : Fin s → K) => X - C (algebraMap B K a) ∣ X ^ s + pol c)
    (c := fun _ => 1 / Fintype.card K) (fun a _ => ?_) fun c hc => ?_).trans_eq (by simp [div_eq_mul_inv])
  · simpa using dvd_pr (s := s) (monic_X_sub_C (algebraMap B K a)) (by simpa) (X ^ s)
  · simp only [NoRoot, not_forall, not_not] at hc
    obtain ⟨a, ha⟩ := hc
    exact ⟨a, mem_univ _, dvd_iff_isRoot.2 ha⟩

theorem plain_coprime (κ : Basis L B K) (τ : K →ₗ[B] B) (l₀ : L) (κs : K)
    (hκ : ∀ l, τ (κ l * κs) = if l = l₀ then 1 else 0) (hq : Fintype.card B < Fintype.card K) (c : Fin s → K) :
    Pr (fun π₀ : Fin s → K => ¬ CoprimeCoords κ τ κs c π₀) ≤
      Fintype.card B / (Fintype.card K - Fintype.card B : ℝ) := by
  have q1 := Q_gt (B := B)
  have q2 : (Fintype.card B : ℝ) < Fintype.card K := by exact_mod_cast hq
  have q3 : (0 : ℝ) < Fintype.card K := by linarith
  refine (union_le (Ico 1 (s + 1)) (fun j π₀ => ∃ e : Fin j → B,
    (Mod e).map (algebraMap B K) ∣ C κs * Mod c + pol π₀)
    (c := fun j => (Fintype.card B / Fintype.card K : ℝ) ^ j) (fun j hj => ?_) fun π₀ h => ?_).trans ?_
  · refine (union_le univ (fun (e : Fin j → B) π₀ => (Mod e).map (algebraMap B K) ∣ C κs * Mod c + pol π₀)
      (c := fun _ => 1 / (Fintype.card K : ℝ) ^ j) (fun e _ => ?_) fun π₀ ⟨e, h⟩ => ⟨e, mem_univ _, h⟩).trans_eq
      (by simp [div_eq_mul_inv, mul_pow])
    have d : ((Mod e).map (algebraMap B K)).natDegree = j := by rw [(Mod_monic e).natDegree_map, Mod_deg]
    have := dvd_pr (s := s) ((Mod_monic e).map (algebraMap B K)) (by have := mem_Ico.1 hj; omega) (C κs * Mod c)
    rwa [d] at this
  · simp only [CoprimeCoords, not_forall] at h
    obtain ⟨p, h1, h2⟩ := h
    have m0 := Pi_monic τ (a := κ l₀) (κs := κs) (by simp [hκ]) c π₀
    have p0 : p ≠ 0 := ne_zero_of_dvd_ne_zero m0.1.ne_zero (h1 l₀)
    have d1 := natDegree_le_of_dvd (h1 l₀) m0.1.ne_zero
    have d2 : 0 < p.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_ne_zero_of_nonunit p0 h2)
    obtain ⟨e, he⟩ := Mod_surj (monic_mul_leadingCoeff_inv p0) (natDegree_mul_leadingCoeff_inv _ p0)
    refine ⟨p.natDegree, mem_Ico.2 ⟨d2, by omega⟩, e, ?_⟩
    have hm := (Mod_monic e).map (algebraMap B K)
    generalize C κs * Mod c + pol π₀ = Pi at h1 ⊢
    rw [← modByMonic_eq_zero_iff_dvd hm]
    have r1 := degree_modByMonic_lt Pi hm
    rw [(Mod_monic e).degree_map, Mod_degree] at r1
    have r2 := modByMonic_add_div Pi ((Mod e).map (algebraMap B K))
    generalize Pi %ₘ _ = r at r1 r2 ⊢
    have r3 : ∀ l, piX τ (C (κ l) * r) = 0 := fun l => by
      have := h1 l
      rw [← r2, mul_add, hX_add, mul_left_comm, hX_mul, he, mul_assoc,
        dvd_add_left (dvd_mul_right _ _)] at this
      refine eq_zero_of_dvd_of_degree_lt this ?_
      rw [degree_eq_natDegree p0]
      exact hX_deg _ (deg_mul_lt (d := 0) (by simp) r1 le_rfl)
    ext n
    by_contra hn
    have : τ ∘ₗ LinearMap.mulRight B (r.coeff n) = 0 := κ.ext fun l => by
      simpa [hX_coeff] using congrArg (coeff · n) (r3 l)
    have := congrArg (fun f => f (κ l₀ * κs / r.coeff n)) this
    simp [div_mul_cancel₀ _ (show r.coeff n ≠ 0 from hn), hκ] at this
  · refine (geom_sum_Ico_le_of_lt_one (by positivity) ((div_lt_one q3).2 q2)).trans_eq ?_
    have : (Fintype.card K - Fintype.card B : ℝ) ≠ 0 := by linarith
    field_simp
end
end ClaimLayer.LayerProofs
