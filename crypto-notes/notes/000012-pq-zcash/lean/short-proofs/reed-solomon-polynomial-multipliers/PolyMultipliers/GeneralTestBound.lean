import PolyMultipliers.ShortMultipliers
/-! The general bound for the test, for any challenge, from the bounds `𝗉(ν)`. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B K : Type} (E : Type) [Field B] [Field K] [Field E] [Algebra B K] [Algebra K E]
  [Algebra B E] [IsScalarTower B K E] {Dom : Finset B} {M W Ch Γ : Type} [Fintype W]
  [Fintype M] [Fintype Ch] {s e ν ς N As k κ r t : ℕ} {S T : Finset Dom}
  {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B}

lemma Pr_exists {τ : Type} (Ts : Finset τ) (Ev : τ → Ch → Prop) :
    Pr (fun χ => ∃ t ∈ Ts, Ev t χ) ≤ ∑ t ∈ Ts, Pr (Ev t) := by
  simpa using Pr_count Ts Ev one_pos fun χ ⟨t, a, b⟩ => card_pos.2 ⟨t, mem_filter.2 ⟨a, b⟩⟩

lemma uniqueFrac (hS : k + 2 * r ≤ #S) : UniqueFrac k r U S :=
  fun _ _ _ _ h h' i c => (h i).cross (h' i) (by omega) c

lemma CommonDenom.each [Nonempty W] (h : CommonDenom k r U S) : EachDenom E k r U S := fun a => by
  obtain ⟨D, h⟩ := h
  choose P h using h
  obtain ⟨i⟩ := ‹Nonempty W›
  refine ⟨D.map (algebraMap B E), fun c => ∑ i, C (a i) * (P i c).map (algebraMap B E),
    map_ne_zero (h i).ne, natDegree_map_le.trans (h i).degD, fun c => deg_sum_lt _ fun i _ =>
      deg_mul_lt (natDegree_C _).le (by rw [degree_map]; exact (h i).degP c) le_rfl, fun c x hx => ?_⟩
  simp only [ev_sum, ev_mul, ev_C, ev_map, mul_sum]
  exact sum_congr rfl fun i _ => by rw [← (h i).eq c x hx, map_mul]; ring

lemma RS_of_dual {V : M → Dom → E} (h : ∀ l : Dual B E, (fun c x => l (V c x)) ∈ RS N T) :
    V ∈ RS N T := by
  by_cases hT : #T ≤ N
  · exact RS_small hT V
  obtain ⟨P, hP⟩ := RS_small (le_refl #T) V
  refine ⟨P, fun c => ⟨(degree_lt_iff_coeff_zero _ _).2 fun m hm =>
    (forall_dual_apply_eq_zero_iff B _).1 fun l => ?_, (hP c).2⟩⟩
  obtain ⟨Q, hQ⟩ := h l
  rw [← desc_coeff, sub_eq_zero.1 (eq_zero_of_ev (S := T) (P := desc l (P c) - Q c) (deg_sub_lt
    ((desc_deg _ _).trans_lt (hP c).1) (deg_lt_mono (hQ c).1 (by omega))) fun x hx => by
      rw [ev_sub, desc_ev, ← (hP c).2 x hx, ← (hQ c).2 x hx, sub_self])]
  exact (degree_lt_iff_coeff_zero _ _).1 (hQ c).1 m hm

noncomputable def actL {R : Type} (L : Matrix R (W × Fin e) B) : (W → E[X]) →ₗ[E] R → E where
  toFun := act L
  map_add' _ _ := by funext x; simp [act, sum_add_distrib]
  map_smul' _ _ := by funext x; simp [act, mul_sum]

lemma act_map {R : Type} (L : Matrix R (W × Fin e) B) (ψ : W → K[X]) (x : R) :
    actL E L (fun i => (ψ i).map (algebraMap K E)) x = algebraMap K E (act L ψ x) := by
  simp [actL, act, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

/-- the map `ψ ↦ ψ · U mod C_N(T)` has a matrix over `B` -/
lemma parity (U : W → M → Dom → B) (e N : ℕ) (T : Finset Dom) :
    ∃ (R : ℕ) (L : Matrix (Fin R) (W × Fin e) B), ∀ ψ ∈ (Pd e : Submodule E (W → E[X])),
      actL E L ψ = 0 ↔ dot (lift E U) ψ ∈ RS N T := by
  let H : Submodule B (M → Dom → B) := RS N T
  let π := (Module.finBasis B (_ ⧸ H)).equivFun.toLinearMap ∘ₗ H.mkQ
  have hπ : ∀ v, π v = 0 ↔ v ∈ RS N T := fun v => by simp [π, H]
  refine ⟨_, Matrix.of fun x p => π (pm (X ^ (p.2 : ℕ)) (U p.1)) x, fun ψ hψ => ?_⟩
  have key : ∀ (l : Dual B E) x, l (actL E (Matrix.of fun x (p : W × Fin e) =>
      π (pm (X ^ (p.2 : ℕ)) (U p.1)) x) ψ x) = π (fun c y => l (dot (lift E U) ψ c y)) x := fun l x => by
    have : (fun c y => l (dot (lift E U) ψ c y)) =
        ∑ p : W × Fin e, l ((ψ p.1).coeff p.2) • pm (X ^ (p.2 : ℕ)) (U p.1) := by
      funext c y
      show l ((∑ i, _ : M → Dom → E) c y) = _
      simp only [Finset.sum_apply, pm_apply, map_sum, Fintype.sum_prod_type, Pi.smul_apply, lift]
      refine sum_congr rfl fun i _ => ?_
      rw [ev, eval_eq_sum_degreeLTEquiv (mem_degreeLT.2 (mem_Pd.1 hψ i)), sum_mul, map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← map_pow, mul_assoc, ← map_mul, mul_comm, ← Algebra.smul_def, map_smul, ev_pow, ev_X,
        smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    rw [this]
    simp [actL, act, mul_comm]
  refine ⟨fun h => RS_of_dual E fun l => (hπ _).1 (funext fun x => ?_), fun h => funext fun x =>
    (forall_dual_apply_eq_zero_iff B _).1 fun l => ?_⟩
  · rw [← key, h]; simp
  · rw [key, (hπ _).2 (RS_map l h)]; rfl

/-- `S` is consistent for the multipliers `z` -/
def ConsZ (N : ℕ) (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) (z : Fin s → W → K[X])
    (S : Finset Dom) : Prop := ∀ a, (fun c x => algebraMap K E (U₀ a c x)) +
      dot (lift E U) (fun i => (z a i).map (algebraMap K E)) ∈ RS N S

omit [Fintype M] in
lemma bad_consZ {z : Fin s → W → K[X]} {Concl : Finset Dom → Prop}
    (h : ¬ ForAllResponses N As U₀ U z Concl) : ∃ S, As ≤ #S ∧ ConsZ E N U₀ U z S ∧ ¬ Concl S := by
  by_contra hc
  push Not at hc
  refine h fun g hg S hS hA => hc S hA fun a => ⟨fun c => (g a c).map (algebraMap K E), fun c =>
    ⟨by rw [degree_map]; exact hg a c, fun x hx => ?_⟩⟩
  rw [ev_map, (mem_filter.1 (hS hx)).2 a c]
  show _ + (∑ i, _ : M → Dom → E) c x = _
  simp only [Finset.sum_apply, pm_apply, ev_map, lift, map_add, map_sum, map_mul,
    ← IsScalarTower.algebraMap_apply]

/-- at most `ς d_γ` chosen coordinates in group `γ` -/
def Quota (cls : Fin e → Γ) (ς : ℕ) (f : Fin ν → Fin e × W) : Prop :=
  ∀ γ, #{ι | cls (f ι).1 = γ} ≤ ς * #{j | cls j = γ}

variable {E} {cls : Fin e → Γ}
lemma Full.le {v : Fin e × W → M → Dom → E} {ν' : ℕ} (h : Full (Quota (ν := ν) cls ς) v N S)
    (hν : ν' ≤ ν) : Full (Quota (ν := ν') cls ς) v N S := by
  obtain ⟨f, hf, hi⟩ := h
  have inj := Fin.castLE_injective hν
  refine ⟨f ∘ Fin.castLE hν, fun γ => (card_le_card_of_injOn (Fin.castLE hν) (fun ι hι => by
    simpa using hι) inj.injOn).trans (hf γ), fun c hc => funext fun t => ?_⟩
  have := congrFun (hi (Function.extend (Fin.castLE hν) c 0) (by
    rw [← sum_subset (subset_univ (univ.map ⟨_, inj⟩)) fun j _ hj => by
      rw [Function.extend_apply' _ _ _ (by simpa using hj)]; simp, sum_map]
    simp only [Function.Embedding.coeFn_mk, inj.extend_apply]
    exact hc)) (Fin.castLE hν t)
  rwa [inj.extend_apply] at this

lemma Slots.quota {f : Fin ν → Fin e × W}
    (h : Slots (fun (q : Fin e × Fin ς) j => cls q.1 = cls j) f) : Quota cls ς f := fun γ => by
  obtain ⟨g, hg, hR⟩ := h
  refine (card_le_card_of_injOn (t := ({j | cls j = γ} : Finset _) ×ˢ univ) g
    (fun ι hι => by simpa [hR] using hι) hg.injOn).trans ?_
  simp [mul_comm]

/-- a set of spread `ν` is consistent with probability at most `𝗉(ν)` -/
lemma cons_bound {Xb : Fin e → K[X]} (hX : IsBasis Xb) {z : Ch → Fin s → W → K[X]}
    (hz : ∀ χ a i, (z χ a i).degree < e) {p : ℝ} (hp : SpreadBound B z Xb cls ς ν p)
    (h : Full (Quota (ν := ν) cls ς) (word E Xb U) N T) :
    Pr (fun χ => ConsZ E N U₀ U (z χ) T) ≤ p := by
  obtain ⟨f, hf, hi⟩ := h
  obtain ⟨R, L, hL⟩ := parity E U e N T
  by_cases hne : ∃ χ₀, ConsZ E N U₀ U (z χ₀) T
  swap
  · rw [Pr_false (not_exists.1 hne)]; exact hp.1
  obtain ⟨χ₀, h₀⟩ := hne
  have hP : ∀ χ a, (fun i => (z χ a i).map (algebraMap K E)) ∈ Pd e := fun χ a =>
    mem_Pd.2 fun i => by rw [degree_map]; exact hz χ a i
  refine (Pr_mono fun χ hχ a => funext fun x => (algebraMap K E).injective ?_).trans (hp.2 R L
    ⟨fun ι => Pi.single (f ι).2 (Xb (f ι).1), fun ι => cls (f ι).1, fun ι i => ?_, hf,
      Fintype.linearIndependent_iff.2 fun c hc ι => ?_⟩ fun a => act L (z χ₀ a))
  · have := (hL _ (sub_mem (hP χ a) (hP χ₀ a))).2 (by
      rw [map_sub]; simpa using sub_mem (hχ a) (h₀ a))
    rw [map_sub, sub_eq_zero] at this
    rw [← act_map, ← act_map, this]
  · by_cases h : i = (f ι).2
    · simp only [h, Pi.single_eq_same]; exact subset_span ⟨_, rfl, rfl⟩
    · simp [h]
  · have := (hL (∑ ι, algebraMap K E (c ι) • Pi.single (f ι).2 ((Xb (f ι).1).map (algebraMap K E)))
      (Submodule.sum_mem _ fun ι _ => smul_mem _ _ (single_Pd _ (by rw [degree_map]; exact hX.2 _)))).1
      (funext fun x => by
        have := congrArg (algebraMap K E) (congrFun hc x)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, ← act_map,
          Pi.zero_apply, map_zero] at this
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        convert this using 4 with ι
        funext i
        by_cases h : i = (f ι).2 <;> simp [h])
    simp only [map_sum, map_smul, dot_single] at this
    simpa using congrFun (hi _ this) ι

variable [Infinite E]
/-- the main steps for short multipliers -/
lemma step_short {Xb : Fin (t + 1) → K[X]} {cls : Fin (t + 1) → Γ} (hX : IsBasis Xb)
    (hN : Nested Xb cls) (h2 : 2 ≤ ς) (hς : Fintype.card M + 1 ≤ ς ∨ ∀ j j', cls j = cls j')
    (hr : r ≤ 2 * t) (hS : κ + 1 + t + r < #S)
    (h : ¬ Full (Quota (ν := r + 1) cls ς) (word E Xb U) (κ + 1 + t) S) :
    (CommonDenom (κ + 1) r U S ∧ ∀ S' ⊆ S, κ + 1 + t + r ≤ #S' → UniqueFrac (κ + 1) r U S') ∨
    ∃ ω, t + 1 + ω ≤ r ∧ Full (Quota (ν := t + 1 + ω) cls ς) (word E Xb U) (κ + 1 + t) S ∧
      Span κ (ω + 1) (t + 1) S (lift E U) = Rel κ (t + 1) S (lift E U) ∧
      finrank E (Pd (ω + 1) : Submodule E (W → E[X])) ≤
        finrank E (Rel κ (ω + 1) S (lift E U)) + (2 * ω + 1) := by
  have hex : ∃ n, ¬ Full (Quota (ν := n + 1) cls ς) (word E Xb U) (κ + 1 + t) S := ⟨r, h⟩
  obtain ⟨ν, hν, hn, hfull⟩ : ∃ ν ≤ r, ¬ Full (Quota (ν := ν + 1) cls ς) (word E Xb U) (κ + 1 + t) S ∧
      Full (Quota (ν := ν) cls ς) (word E Xb U) (κ + 1 + t) S := by
    refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
    have := fun m => Nat.find_min hex (m := m)
    generalize Nat.find hex = n at this
    cases n with
    | zero => exact ⟨Fin.elim0, fun _ => by simp, fun _ _ => Subsingleton.elim _ _⟩
    | succ n => exact not_not.1 (this n (Nat.lt_succ_self _))
  have h3 := Nat.mul_le_mul_left (t + 1) h2
  obtain ⟨J, F, μ, h4, h5, h6, h7⟩ := not_full (R := fun (q : Fin (t + 1) × Fin ς) j => cls q.1 = cls j)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega) fun ⟨f, a, b⟩ => hn ⟨f, a.quota, b⟩
  simp only [Fintype.card_prod, Fintype.card_fin] at h6
  let J' : Finset (Fin (t + 1)) := {j | ∃ q ∈ J, cls q.1 = cls j}
  obtain ⟨Z, hdeg, hZ⟩ := hN J' fun j hj j' e => mem_filter.2 ⟨mem_univ _, e ▸ (mem_filter.1 hj).2⟩
  have hJ : #J ≤ #J' * ς := (card_le_card (t := J' ×ˢ univ) fun q hq =>
    mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, q, hq, rfl⟩, mem_univ _⟩).trans (by simp)
  obtain ⟨q₀, hq₀⟩ : J.Nonempty := card_pos.1 (by omega)
  have hj₀ : q₀.1 ∈ J' := mem_filter.2 ⟨mem_univ _, q₀, hq₀, rfl⟩
  have hZ0 : Z.map (algebraMap K E) ≠ 0 := map_ne_zero
    (let ⟨_, _, e⟩ := hZ _ hj₀; left_ne_zero_of_mul (e ▸ hX.1.ne_zero q₀.1))
  obtain ⟨n, hn'⟩ : ∃ n, #J' = n + 1 := ⟨#J' - 1, by have := card_pos.2 ⟨_, hj₀⟩; omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, t = n + f := ⟨t - n, by omega⟩
  have hZf : (Z.map (algebraMap K E)).natDegree ≤ f := by rw [natDegree_map]; omega
  have h8 : μ + f * ς ≤ ν := by
    rw [hn'] at hJ
    have : (n + f + 1) * ς = (n + 1) * ς + f * ς := by ring
    omega
  have h9 := Nat.mul_le_mul_left f h2
  have h10 : finrank E (Pd (n + 1) : Submodule E (W → E[X])) ≤
      finrank E (Rel (κ + f) (n + 1) S fun i => pm (Z.map (algebraMap K E)) (lift E U i)) + μ := by
    have := Gn_link (κ := κ + f) (n := n + 1) (S := S)
      (V := fun i => pm (Z.map (algebraMap K E)) (lift E U i))
    rw [show κ + f + (n + 1) = κ + 1 + (n + f) by omega] at this
    have := finrank_mono (show Gn (κ + 1 + (n + f)) S (n + 1)
        (fun i => pm (Z.map (algebraMap K E)) (lift E U i)) ≤ F from _root_.sup_le h4 (span_le.2 (by
      rintro _ ⟨i, p, hp, rfl⟩
      rw [pm_pm, mul_comm]
      refine pm_span (span_mul hX.1 J' hZ (hn' ▸ hp)) fun j => ?_
      obtain ⟨q, a, b⟩ := (mem_filter.1 j.2).2
      exact h5 q a j i b)))
    omega
  rcases dichotomy (by omega) (by omega) h10 with ⟨⟨D, d1, d2, d3⟩, G, g1, g2⟩ | ⟨h11, -⟩
  · refine Or.inl ⟨descend (E := E) (D := D * Z.map (algebraMap K E)) fun i => denom_iff.2
      ⟨mul_ne_zero d1 hZ0, natDegree_mul_le.trans (by omega), ?_⟩, fun S' h' hS' => unique_of_rel
        (E := E) hS' (Γ := Z.map (algebraMap K E) • G) ?_ fun l => ⟨mem_Pd.2 fun i =>
          deg_mul_lt hZf (mem_Pd.1 (g2 l).1 i) (by omega), ?_⟩⟩
    · rw [← pm_pm]; exact RS_mono (by omega) (d3 i)
    · rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hZ0) g1
    · show dot (lift E U) (Z.map (algebraMap K E) • G l) ∈ RS (κ + (n + f + 1)) S'
      rw [dot_smul, ← dot_pm]
      exact RS_anti h' (RS_mono (by omega) (g2 l).2)
  · have h12 := h11 f
    have h13 := Rel_mul (κ := κ) (n := n + 1 + f) (S := S) (V := lift E U) hZ0 hZf (by omega)
    have h14 : Fintype.card M * f + f ≤ f * ς := by
      rcases hς with h | h
      · exact (by ring : _ = f * (Fintype.card M + 1)).trans_le (Nat.mul_le_mul_left f h)
      · have : J' = univ := eq_univ_of_forall fun j => mem_filter.2 ⟨mem_univ _, q₀, hq₀, h _ _⟩
        rw [this, card_univ, Fintype.card_fin] at hn'
        rw [show f = 0 by omega]; simp
    rw [show n + 1 + f = n + f + 1 by omega] at h12 h13
    rcases dichotomy (κ := κ) (t := n + f) (ν := ν) (S := S) (V := lift E U) (by omega) (by omega)
      (by omega) with ⟨⟨D, d1, d2, d3⟩, G, g1, g2⟩ | ⟨-, ω, a, b⟩
    · exact Or.inl ⟨descend fun i => denom_iff.2 ⟨d1, d2.trans hν, RS_mono (by omega) (d3 i)⟩,
        fun S' h' hS' => unique_of_rel hS' g1 fun l => ⟨(g2 l).1, RS_anti h' (g2 l).2⟩⟩
    · exact Or.inr ⟨ω, a.trans hν, hfull.le a, b⟩

variable {Col : Type} (cand : Dom → Finset Col)
omit [Infinite E] in
/-- Markov's inequality over sets with a choice of one column at each point -/
lemma markov_choices {ν : ℕ} {p c : ℝ} (hp : 0 ≤ p) (hc : choices cand (N + ν) ≤ c) (hA : N + ν ≤ As)
    (Ev : Finset Dom → (Dom → Col) → Ch → Prop) {Bad : Ch → Prop}
    (hEv : ∀ T σ₀ χ₀, Ev T σ₀ χ₀ → Pr (fun χ => ∃ σ, (∀ x ∈ T, σ x = σ₀ x) ∧ Ev T σ χ) ≤ p)
    (hBad : ∀ χ, Bad χ → ∃ (S : Finset Dom) (σ : Dom → Col), As ≤ #S ∧ (∀ x ∈ S, σ x ∈ cand x) ∧
      ∃ Ts ⊆ powersetCard (N + ν) S, (#S - ν).choose N ≤ #Ts ∧ ∀ T ∈ Ts, Ev T σ χ) :
    Pr Bad ≤ c / (As - ν).choose N * p := by
  refine (Pr_count ((powersetCard (N + ν) univ).sigma fun T => T.pi cand)
    (fun q χ => ∃ σ, (∀ x hx, σ x = q.2 x hx) ∧ Ev q.1 σ χ) (c := (As - ν).choose N)
    (Nat.choose_pos (by omega)) fun χ h => ?_).trans ?_
  · obtain ⟨S, σ, h1, h2, Ts, h3, h4, h5⟩ := hBad χ h
    refine (Nat.choose_le_choose _ (by omega)).trans (h4.trans (card_le_card_of_injOn
      (fun T => ⟨T, fun x _ => σ x⟩) (fun T hT => ?_) fun _ _ _ _ e => congrArg Sigma.fst e))
    have := mem_powersetCard.1 (h3 hT)
    simp only [coe_filter, mem_sigma, mem_powersetCard, Finset.mem_pi, Set.mem_ofPred_eq]
    exact ⟨⟨⟨subset_univ _, this.2⟩, fun x hx => h2 x (this.1 hx)⟩, σ, fun _ _ => rfl, h5 T hT⟩
  · rw [div_mul_eq_mul_div]
    gcongr
    refine (sum_le_card_nsmul _ _ p fun q _ => ?_).trans ?_
    · by_cases h : ∃ χ σ, (∀ x hx, σ x = q.2 x hx) ∧ Ev q.1 σ χ
      · obtain ⟨χ₀, σ₀, a, b⟩ := h
        exact (Pr_mono fun χ ⟨σ, c, d⟩ => ⟨σ, fun x hx => (c x hx).trans (a x hx).symm, d⟩).trans
          (hEv _ _ _ b)
      · rwa [Pr_false (not_exists.1 h)]
    · rw [nsmul_eq_mul, card_sigma]
      simp only [card_pi]
      exact mul_le_mul_of_nonneg_right hc hp

omit [Infinite E] in
lemma RS_congr {V V' : M → Dom → E} (h : ∀ c, ∀ x ∈ T, V c x = V' c x) (hV : V ∈ RS N T) :
    V' ∈ RS N T := let ⟨P, hP⟩ := hV; ⟨P, fun c => ⟨(hP c).1, fun x hx => h c x hx ▸ (hP c).2 x hx⟩⟩

variable (E)
/-- the general bound with candidate columns -/
theorem test_bound_candidates [Nonempty W] (off : Col → Fin s → M → K) (row : Col → W → M → B) {cnt : ℕ → ℝ}
    (hcnt : ∀ j, choices cand j ≤ cnt j) (hk : 1 ≤ k) (he : 1 ≤ e) (hς : 1 ≤ ς) {Xb : Fin e → K[X]}
    (hX : IsBasis Xb) (cls : Fin e → Γ) {z : Ch → Fin s → W → K[X]}
    (hz : ∀ χ a i, (z χ a i).degree < e) (p : ℕ → ℝ)
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls ς ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → off = 0 ∧ Nested Xb cls ∧ 2 ≤ ς ∧
      (Fintype.card M + 1 ≤ ς ∨ ∀ j j', cls j = cls j')) :
    Pr (fun χ => ∃ σ : Dom → Col, ¬ ForAllResponses (k + e - 1) As (fun a c x => off (σ x) a c)
      (fun i c x => row (σ x) i c) (z χ) fun S => (∀ x ∈ S, σ x ∈ cand x) →
        EachDenom E k r (fun i c x => row (σ x) i c) S ∧ (Nested Xb cls ∨ k + 3 * r ≤ #S →
          CommonDenom k r (fun i c x => row (σ x) i c) S ∧ ∀ S' ⊆ S, k + e - 1 + r ≤ #S' →
            UniqueFrac k r (fun i c x => row (σ x) i c) S')) ≤ eps1c cnt As k e r p := by
  obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  rw [eps1c, show κ + 1 + (t + 1) - 1 = κ + 1 + t from rfl]
  obtain ⟨U, hU⟩ : ∃ U : (Dom → Col) → W → M → Dom → B, ∀ σ, (fun i c x => row (σ x) i c) = U σ :=
    ⟨_, fun _ => rfl⟩
  simp only [hU]
  have hd : ∀ {σ σ' x}, σ x = σ' x → ∀ ψ c, dot (lift E (U σ)) ψ c x = dot (lift E (U σ')) ψ c x :=
    fun h ψ c => by simp [← hU, dot, lift, h]
  have s1 := markov_choices cand (As := As) (hp _ (Or.inl rfl)).1 (hcnt (κ + 1 + t + (r + 1))) (by omega)
    (fun T σ χ => ConsZ E (κ + 1 + t) (fun a c x => off (σ x) a c) (U σ) (z χ) T ∧
      Full (Quota (ν := r + 1) cls ς) (word E Xb (U σ)) (κ + 1 + t) T)
    (Bad := fun χ => ∃ (σ : Dom → Col) (S : Finset Dom), As ≤ #S ∧ (∀ x ∈ S, σ x ∈ cand x) ∧
      ConsZ E (κ + 1 + t) (fun a c x => off (σ x) a c) (U σ) (z χ) S ∧
      Full (Quota (ν := r + 1) cls ς) (word E Xb (U σ)) (κ + 1 + t) S)
    (fun T σ₀ _ h => (Pr_mono fun χ ⟨σ, a, b, _⟩ i => RS_congr (fun c x hx => by
      simp only [Pi.add_apply, hd (a x hx), a x hx]) (b i)).trans
        (cons_bound (U₀ := fun a c x => off (σ₀ x) a c) hX hz (hp _ (Or.inl rfl)) h.2))
    fun χ ⟨σ, S, h1, h2, h3, f, hf, hi⟩ => ⟨S, σ, h1, h2, _, filter_subset _ _,
      many (Fintype.linearCombination E fun t => word E Xb (U σ) (f t)) (by simp) (by omega),
      fun T hT => ⟨fun a => RS_anti (mem_powersetCard.1 (mem_filter.1 hT).1).1 (h3 a), f, hf,
        fun c hc => hi c ((mem_filter.1 hT).2.le hc)⟩⟩
  by_cases hrt : r ≤ t
  · rw [show r + 1 - (t + 1) = 0 by omega, range_zero, sum_empty, add_zero]
    refine (Pr_mono fun χ ⟨σ, h⟩ => ?_).trans s1
    obtain ⟨S, h1, h2, h3⟩ := bad_consZ E h
    rw [Classical.not_imp] at h3
    refine ⟨σ, S, h1, h3.1, h2, by_contra fun hc => ?_⟩
    have hf : ¬ Full (Slots (ρ := r + 1) fun j j' => cls j = cls j') (word E Xb (U σ)) (κ + 1 + t) S :=
      fun ⟨f, ⟨g, hg, hR⟩, b⟩ => hc ⟨f, Slots.quota ⟨fun t => (g t, ⟨0, hς⟩),
        fun _ _ e => hg (congrArg Prod.fst e), hR⟩, b⟩
    have ha := stepEach (R := fun j j' => cls j = cls j') hX hrt (fun _ => rfl) (by omega) hf
    exact h3.2 ⟨ha, fun h => ⟨h.elim (fun h => stepCommon_nested hX hrt h (fun _ _ => id) (by omega) hf)
      fun h => stepCommon_large h ha, fun _ _ _ => uniqueFrac (by omega)⟩⟩
  obtain ⟨rfl, hN, h2, h3⟩ := short (by omega)
  let Typ : ℕ → (Dom → Col) → Finset Dom → Prop := fun ω σ S =>
    Full (Quota (ν := t + 1 + ω) cls ς) (word E Xb (U σ)) (κ + 1 + t) S ∧
      Span κ (ω + 1) (t + 1) S (lift E (U σ)) = Rel κ (t + 1) S (lift E (U σ)) ∧
      finrank E (Pd (ω + 1) : Submodule E (W → E[X])) ≤
        finrank E (Rel κ (ω + 1) S (lift E (U σ))) + (2 * ω + 1)
  have hc : ∀ χ σ S, ConsZ E (κ + 1 + t) 0 (U σ) (z χ) S ↔
      ∀ a, (fun i => (z χ a i).map (algebraMap K E)) ∈ Rel κ (t + 1) S (lift E (U σ)) := fun χ σ S =>
    forall_congr' fun a => by
      simp only [Pi.zero_apply, map_zero]
      rw [show (fun (_ : M) (_ : Dom) => (0 : E)) = 0 from rfl, zero_add,
        show κ + 1 + t = κ + (t + 1) by omega]
      exact (and_iff_right (mem_Pd.2 fun i => by rw [degree_map]; exact hz χ a i)).symm
  refine (Pr_mono fun χ ⟨σ, h⟩ => ?_).trans ((Pr_or_le _ _).trans (add_le_add s1 ((Pr_exists _
    fun ω χ => ∃ (σ : Dom → Col) (S : Finset Dom), As ≤ #S ∧ (∀ x ∈ S, σ x ∈ cand x) ∧
      ConsZ E (κ + 1 + t) 0 (U σ) (z χ) S ∧ Typ ω σ S).trans (sum_le_sum fun ω hω => ?_))))
  · obtain ⟨S, a1, a2, a3⟩ := bad_consZ E h
    rw [Classical.not_imp] at a3
    refine or_iff_not_imp_left.2 fun hf => ?_
    rcases step_short hX hN h2 h3 (by omega) (by omega) fun q =>
      hf ⟨σ, S, a1, a3.1, a2, q⟩ with h | ⟨ω, a, b⟩
    · exact absurd ⟨h.1.each E, fun _ => h⟩ a3.2
    · exact ⟨ω, mem_range.2 (by omega), σ, S, a1, a3.1, a2, b⟩
  have := mem_range.1 hω
  have hpω := hp (t + 1 + ω) (Or.inr ⟨by omega, by omega⟩)
  rw [show κ + 1 + ω = κ + (ω + 1) by omega]
  refine markov_choices cand hpω.1 (hcnt _) (by omega) (fun T σ χ => ∃ S,
    ConsZ E (κ + 1 + t) 0 (U σ) (z χ) S ∧ Typ ω σ S ∧
    Rel κ (ω + 1) T (lift E (U σ)) = Rel κ (ω + 1) S (lift E (U σ))) ?_ ?_
  · rintro T σ₀ _ ⟨S₀, -, b1, b2⟩
    refine (Pr_mono fun χ ⟨σ, c0, S, c1, c2, c3⟩ => ?_).trans (cons_bound (U₀ := 0) hX hz hpω b1.1)
    have : Rel κ (ω + 1) T (lift E (U σ₀)) = Rel κ (ω + 1) T (lift E (U σ)) := Submodule.ext fun ψ =>
      and_congr_right' ⟨RS_congr fun c x hx => hd (c0 x hx).symm ψ c,
        RS_congr fun c x hx => hd (c0 x hx) ψ c⟩
    rw [hc] at c1 ⊢
    rwa [← b1.2.1, Span, ← b2, this, c3, ← Span, c2.2.1]
  · rintro χ ⟨σ, S, b1, b0, b2, b3⟩
    have hm : ∀ T, ((RS (κ + (ω + 1)) T).comap (dot (lift E (U σ)) ∘ₗ (Pd (ω + 1)).subtype)).map
        (Pd (ω + 1)).subtype = Rel κ (ω + 1) T (lift E (U σ)) := fun T => by
      rw [comap_comp, map_comap_subtype]; rfl
    exact ⟨S, σ, b1, b0, _, filter_subset _ _, many (dot (lift E (U σ)) ∘ₗ (Pd (ω + 1)).subtype)
      (by rw [← finrank_map_subtype_eq, hm]; exact b3.2.2) (by omega), fun T hT =>
        ⟨S, b2, b3, by rw [← hm, (mem_filter.1 hT).2, hm]⟩⟩

/-- the general bound -/
theorem test_bound [Nonempty W] (hk : 1 ≤ k) (he : 1 ≤ e) (hς : 1 ≤ ς) {Xb : Fin e → K[X]}
    (hX : IsBasis Xb) (cls : Fin e → Γ) {z : Ch → Fin s → W → K[X]}
    (hz : ∀ χ a i, (z χ a i).degree < e) (p : ℕ → ℝ)
    (hp : ∀ ν, ν = r + 1 ∨ (e ≤ ν ∧ ν ≤ r) → SpreadBound B z Xb cls ς ν (p ν))
    (hr : r ≤ 2 * e - 2) (hA : k + e + r ≤ As) (short : e ≤ r → U₀ = 0 ∧ Nested Xb cls ∧ 2 ≤ ς ∧
      (Fintype.card M + 1 ≤ ς ∨ ∀ j j', cls j = cls j')) :
    Pr (fun χ => ¬ ForAllResponses (k + e - 1) As U₀ U (z χ) fun S => EachDenom E k r U S ∧
        (Nested Xb cls ∨ k + 3 * r ≤ #S → CommonDenom k r U S ∧ UniqueFrac k r U S))
      ≤ bin #Dom As (k + e - 1) (r + 1) * p (r + 1) +
        ∑ ω ∈ range (r + 1 - e), bin #Dom As (k + ω) (2 * ω + 1) * p (e + ω) := by
  refine le_trans (Pr_mono fun χ h => ⟨id, fun q => h fun g hg S hS hA => ?_⟩) (test_bound_candidates E
    (fun x : Dom => {x}) (fun x a c => U₀ a c x) (fun x i c => U i c x)
    (cnt := fun j => (#Dom).choose j) (fun j => by simp [choices]) hk he hς hX cls hz p hp hr hA
    fun h => (short h).imp_left fun e => by rw [e]; rfl)
  exact (q g hg S hS hA fun _ _ => mem_singleton_self _).imp_right fun q h =>
    (q h).imp_right fun q => q S Subset.rfl (by omega)
end PolyMultLevels
