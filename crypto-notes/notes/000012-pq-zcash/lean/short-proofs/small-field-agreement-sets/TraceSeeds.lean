import PolyMultipliers.MainStatementBridges
import PolyMultipliers.ProtocolDefinitions
/-! Trace seeds. -/
open Polynomial Finset Module Submodule PolyMultLevels
open scoped Classical
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B K E : Type} [Field B] [Field K] [Field E] [Algebra B K] [Algebra K E] [Algebra B E]
  [IsScalarTower B K E] {Dom : Finset B} {W Ch : Type} [Fintype W] [Fintype Ch] {e ν N As k r : ℕ}
  {S T : Finset Dom}

lemma li_iff {V α : Type} [AddCommGroup V] [Module E V] [Fintype α] {u : α → V} {N : Submodule E V} :
    (∀ c : α → E, ∑ t, c t • u t ∈ N → c = 0) ↔ LinearIndependent E fun t => N.mkQ (u t) := by
  simp only [Fintype.linearIndependent_iff, ← map_smul, ← map_sum]
  simp only [mkQ_apply, Quotient.mk_eq_zero, funext_iff, Pi.zero_apply]

/-- at most two words a line, and every line is used -/
def Onto (f : Fin ν → Fin e × W) : Prop := Quota id 2 f ∧ ∀ j, ∃ t, (f t).1 = j

lemma onto {v : Fin e × W → Unit → Dom → E} (h1 : Full (Slots (ρ := e) Eq) v N S)
    (h2 : Full (Quota (ν := ν) id 2) v N S) (hν : e ≤ ν) : Full (Onto (ν := ν)) v N S := by
  obtain ⟨f1, ⟨g1, i1, r1⟩, l1⟩ := h1
  obtain ⟨f2, q2, l2⟩ := h2
  obtain ⟨σ, i2, r2⟩ := quota_inj (cls := id) (g := fun t => (f2 t).1) q2
  obtain ⟨θ, hθ⟩ : ∃ θ, e * 2 = ν + θ :=
    Nat.exists_eq_add_of_le (by simpa using Fintype.card_le_of_injective σ i2)
  let v' : (Fin e × W) ⊕ Fin θ → (Unit → Dom → E) × (Fin θ → E) :=
    Sum.elim (fun p => (v p, 0)) fun a => (0, Pi.single a 1)
  have both : ∀ {n} {f : Fin n → Fin e × W}, (∀ c : Fin n → E, ∑ t, c t • v (f t) ∈ RS N S → c = 0) →
      LinearIndependent E fun t => ((RS N S).prod ⊥).mkQ (v' (Sum.map f id t)) := fun h =>
    li_iff.1 fun c ⟨a, b⟩ => funext fun t => by
      cases t with
      | inl t => exact congrFun (h (fun t => c (.inl t)) (by simpa [v', Prod.fst_sum] using a)) t
      | inr t => simpa [v', Prod.snd_sum, Pi.single_apply] using congrFun ((mem_bot E).1 b) t
  obtain ⟨g, f, i3, r3, l3⟩ := rado' (ρ := e * 2) (ι := Fin e × Fin 2) (by simp)
    (fun q p => Sum.elim (fun p : Fin e × W => q.1 = p.1) (fun _ => q.2 = 1) p) v' ((RS N S).prod ⊥) fun J => by
      have key : ∀ {α : Type} [Fintype α] (u : α → _), (LinearIndependent E fun t =>
          ((RS N S).prod ⊥).mkQ (v' (u t))) → #J ≤ Fintype.card α → (∀ t, ∃ q ∈ J,
            Sum.elim (fun p : Fin e × W => q.1 = p.1) (fun _ => q.2 = 1) (u t)) → _ := fun u h c m =>
        (Nat.add_le_add_left c _).trans (rank_of_indep _ _ univ (fun c hc t _ => congrFun (li_iff.2 h c hc) t)
          _ (le_sup_left (b := ⨆ q ∈ J, span E (v' '' {p | Sum.elim (fun p : Fin e × W => q.1 = p.1)
            (fun _ => q.2 = 1) p}))) fun t _ => let ⟨q, a, b⟩ := m t
          mem_sup_right (mem_iSup_of_mem q (mem_iSup_of_mem a (subset_span ⟨_, b, rfl⟩))))
      refine le_add_right ?_
      by_cases h : ∃ q ∈ J, q.2 = 1
      · refine key _ ((both l2).comp (Sum.map (Subtype.val : {t // σ t ∈ J} → _) id)
          (Subtype.val_injective.sumMap Function.injective_id)) ?_ ?_
        · have := card_le_card_of_surjOn (s := {t | σ t ∈ J}) (t := J ∩ univ.image σ) σ fun q hq => by
            obtain ⟨t, -, rfl⟩ := mem_image.1 (mem_inter.1 hq).2
            exact ⟨t, by simpa using (mem_inter.1 hq).1, rfl⟩
          have := card_union_add_card_inter J (univ.image σ)
          have := card_le_univ (J ∪ univ.image σ)
          simp only [card_image_of_injective _ i2, card_univ, Fintype.card_fin, Fintype.card_prod,
            Fintype.card_sum, Fintype.card_subtype] at *
          omega
        · rintro (t | t)
          exacts [⟨_, t.2, r2 t⟩, h]
      · choose s hs using Finite.injective_iff_surjective.1 i1
        refine key _ ((both l1).comp (fun q : J => .inl (s q.1.1)) fun q q' e => Subtype.ext (Prod.ext
          (by rw [← hs q.1.1, Sum.inl.inj e, hs]) ?_)) (by simp) fun q => ⟨q, q.2, (hs _).symm.trans (r1 _)⟩
        have := mt (fun a => ⟨_, q.2, a⟩) h
        have := mt (fun a => ⟨_, q'.2, a⟩) h
        omega
  have l4 := li_iff.1 l3
  obtain ⟨A, a1, a2, a3⟩ := exists_subsuperset_card_eq (n := ν) (s := {t | (g t).2 = 0})
    (t := {t | ∃ p, f t = .inl p}) (fun t ht => by
      have := r3 t
      cases h : f t with
      | inl p => exact mem_filter.2 ⟨mem_univ _, p, h⟩
      | inr p => simp_all) ((card_le_card_of_injOn (t := univ) (fun t => (g t).1) (by simp) fun t a t' b c =>
        i3 (Prod.ext c ((mem_filter.1 a).2.trans (mem_filter.1 b).2.symm))).trans (by simpa)) (by
      have := card_filter_add_card_filter_not (s := univ) fun t => ∃ p, f t = .inl p
      have := (card_le_card_of_injOn (s := {t | ¬ ∃ p, f t = .inl p}) (t := univ.image Sum.inr) f
        (fun t ht => by
          cases h : f t with
          | inl p => exact absurd ⟨p, h⟩ (mem_filter.1 ht).2
          | inr p => simp) fun t _ t' _ c => l4.injective (by simp only [c])).trans
        card_image_le
      simp only [card_univ, Fintype.card_fin] at *
      omega)
  choose f' hf' using fun t : Fin ν => (mem_filter.1 (a2 (A.orderEmbOfFin_mem a3 t))).2
  have r4 : ∀ t, (g (A.orderEmbOfFin a3 t)).1 = (f' t).1 := fun t => by simpa [hf'] using r3 (A.orderEmbOfFin a3 t)
  refine ⟨f', ⟨Slots.quota ⟨_, i3.comp (A.orderEmbOfFin a3).injective, r4⟩, fun j => ?_⟩, fun c hc =>
    li_iff.2 (l4.comp _ (A.orderEmbOfFin a3).injective) c (by simpa [hf', v', Prod.fst_sum, Prod.snd_sum] using hc)⟩
  obtain ⟨t, ht⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨i3, by simp⟩).2 (j, 0)
  obtain ⟨t, rfl⟩ : t ∈ Set.range (A.orderEmbOfFin a3) := by
    rw [range_orderEmbOfFin]; exact a1 (by simp [ht])
  exact ⟨t, by rw [← r4, ht]⟩

theorem trace_seed_core [Infinite E] [Nonempty W] {κ t : ℕ} {Xb : Fin (t + 1) → K[X]} (hX : IsLagrange Xb)
    {z : Ch → Fin 1 → W → K[X]} (hz : ∀ χ a i, (z χ a i).degree < (t + 1 : ℕ)) (p : ℕ → ℝ)
    (h0 : ∀ ν, 0 ≤ p ν) (U : W → Unit → Dom → B) (hp : ∀ ν T, Full (Onto (ν := ν)) (word E Xb U) (κ + 1 + t) T →
      Pr (fun χ => ConsZ E (κ + 1 + t) 0 U (z χ) T) ≤ p ν)
    (ht : t ≤ r) (hr : r ≤ 2 * t) (hA : κ + 1 + (t + 1) + r ≤ As) :
    Pr (fun χ => ¬ ForAllResponses (κ + 1 + t) As 0 U (z χ) fun S => CommonDenom (κ + 1) r U S) ≤
      epsLong #Dom As (κ + 1) (t + 1) r p := by
  have hN := hX.coprime.nested hX.isBasis
  have mk := fun {N ν : ℕ} {p : ℝ} (hp : 0 ≤ p) (hA : N + ν ≤ As) (Ev : Finset Dom → Ch → Prop) Bad
    (h : ∀ T χ₀, Ev T χ₀ → Pr (Ev T) ≤ p) => markov_choices (fun _ => {()}) (c := (#Dom).choose (N + ν)) hp
      (by simp [choices]) hA (fun T _ => Ev T) (Bad := Bad)
      fun T _ χ₀ a => (Pr_mono fun _ ⟨_, _, b⟩ => b).trans (h T χ₀ a)
  let Typ : ℕ → Finset Dom → Prop := fun ω S =>
    Full (Onto (ν := t + 1 + ω)) (word E Xb U) (κ + 1 + t) S ∧
      Span κ (ω + 1) (t + 1) S (lift E U) = Rel κ (t + 1) S (lift E U) ∧
      finrank E (Pd (ω + 1) : Submodule E (W → E[X])) ≤ finrank E (Rel κ (ω + 1) S (lift E U)) + (2 * ω + 1)
  have hc : ∀ χ S, ConsZ E (κ + 1 + t) 0 U (z χ) S ↔
      ∀ a, (fun i => (z χ a i).map (algebraMap K E)) ∈ Rel κ (t + 1) S (lift E U) := fun χ S =>
    forall_congr' fun a => by
      simp only [Pi.zero_apply, map_zero]
      rw [show (fun (_ : Unit) (_ : Dom) => (0 : E)) = 0 from rfl, zero_add,
        show κ + 1 + t = κ + (t + 1) by omega]
      exact (and_iff_right (mem_Pd.2 fun i => by rw [degree_map]; exact hz χ a i)).symm
  refine (Pr_mono fun χ h => ?_).trans ((Pr_or_le _ _).trans (add_le_add (mk (h0 _) (by omega)
    (fun T χ => ConsZ E (κ + 1 + t) 0 U (z χ) T ∧ Full (Onto (ν := r + 1)) (word E Xb U) (κ + 1 + t) T)
    (fun χ => ∃ S, As ≤ #S ∧ ConsZ E (κ + 1 + t) 0 U (z χ) S ∧
      Full (Onto (ν := r + 1)) (word E Xb U) (κ + 1 + t) S)
    (fun T _ h => (Pr_mono fun χ a => a.1).trans (hp _ T h.2))
    fun χ ⟨S, h1, h3, f, hf, hi⟩ => ⟨S, fun _ => (), h1, by simp, _, filter_subset _ _,
      many (Fintype.linearCombination E fun t => word E Xb U (f t)) (by simp) (by omega),
      fun T hT => ⟨fun a => RS_anti (mem_powersetCard.1 (mem_filter.1 hT).1).1 (h3 a), f, hf,
        fun c hc => hi c ((mem_filter.1 hT).2.le hc)⟩⟩) ((Pr_exists _ fun ω χ => ∃ S, As ≤ #S ∧
      ConsZ E (κ + 1 + t) 0 U (z χ) S ∧ Typ ω S).trans (sum_le_sum fun ω hω => ?_))))
  · obtain ⟨S, a1, a2, a3⟩ := bad_consZ E h
    have one : Full (Slots (ρ := t + 1) Eq) (word E Xb U) (κ + 1 + t) S := by_contra fun hf => by
      obtain ⟨D, hD⟩ := stepCommon_nested hX.isBasis le_rfl hN (fun _ _ => id) (by omega) hf
      exact a3 ⟨D, fun i => (hD i).imp fun P h => h.mono ht⟩
    refine or_iff_not_imp_left.2 fun hf => ?_
    rcases step_short hX.isBasis hN le_rfl (Or.inl (by simp)) hr (by omega) fun q =>
      hf ⟨S, a1, a2, onto one q (by omega)⟩ with h | ⟨ω, a, b, c⟩
    · exact absurd h.1 a3
    · exact ⟨ω, mem_range.2 (by omega), S, a1, a2, onto one b (by omega), c⟩
  have := mem_range.1 hω
  rw [show κ + 1 + ω = κ + (ω + 1) by omega]
  refine mk (h0 _) (by omega) (fun T χ => ∃ S, ConsZ E (κ + 1 + t) 0 U (z χ) S ∧ Typ ω S ∧
    Rel κ (ω + 1) T (lift E U) = Rel κ (ω + 1) S (lift E U)) _ ?_ ?_
  · rintro T _ ⟨S₀, -, b1, b2⟩
    refine (Pr_mono fun χ ⟨S, c1, c2, c3⟩ => ?_).trans (hp _ _ b1.1)
    rw [hc] at c1 ⊢
    rwa [← b1.2.1, Span, ← b2, c3, ← Span, c2.2.1]
  · rintro χ ⟨S, b1, b2, b3⟩
    have hm : ∀ T, ((RS (κ + (ω + 1)) T).comap (dot (lift E U) ∘ₗ (Pd (ω + 1)).subtype)).map
        (Pd (ω + 1)).subtype = Rel κ (ω + 1) T (lift E U) := fun T => by
      rw [comap_comp, map_comap_subtype]; rfl
    exact ⟨S, fun _ => (), b1, by simp, _, filter_subset _ _, many (dot (lift E U) ∘ₗ (Pd (ω + 1)).subtype)
      (by rw [← finrank_map_subtype_eq, hm]; exact b3.2.2) (by omega), fun T hT =>
        ⟨S, b2, b3, by rw [← hm, (mem_filter.1 hT).2, hm]⟩⟩

/-- **Trace seeds.** z_i = ∑ Tr(ξ_j α_j^i) X_j for any nonzero K-linear Tr : L → K. With Q = |K|:
x = (1 + w/Q)/w, u = w/Q if |L| = Q²; x = 1 + w/Q, u = 1/Q if |L| = Q³. -/
theorem trace_seed_round [Fintype K] {L : Type} [Field L] [Fintype L] [Algebra K L] (Tr : L →ₗ[K] K) (hT : Tr ≠ 0)
    {w : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) {Xb : Fin e → K[X]} (hX : IsLagrange Xb) (h1 : e ≤ r + 1)
    (h2 : r + 1 < 2 * e) (hA : k + e + r ≤ As) {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u)
    (hη : ∀ d, d = 1 ∨ d = 2 → (1 / Fintype.card K : ℝ) ^ d + (w - 1 : ℕ) / Fintype.card L ≤ x * u ^ d) :
    FirstRound (Dom := Dom) (M := Unit) {0} (fun (χ : Fin e → L × L) (_ : Fin 1) (i : Fin w) =>
      ∑ j, C (Tr ((χ j).1 * (χ j).2 ^ (i : ℕ))) * Xb j) (k + e - 1) As (CommonDenom k r)
      (epsLong #Dom As k e r fun ν => x ^ e * u ^ ν) := by
  obtain ⟨t, rfl⟩ : ∃ t, e = t + 1 := ⟨e - 1, by omega⟩
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  rintro _ rfl U
  refine trace_seed_core (E := AlgebraicClosure K) hX (fun χ a i => deg_sum_lt _ fun j _ => deg_mul_lt
    (natDegree_C _).le (hX.isBasis.2 j) le_rfl) _ (fun ν => by positivity) U
    (fun ν T ⟨f, ⟨q1, q2⟩, hi⟩ => ?_) (by omega) (by omega) hA
  have : Nonempty (univ : Finset L) := ⟨⟨0, mem_univ _⟩⟩
  let b := Module.finBasis K L
  let γ := (Gen.powers w (univ : Finset L)).restrict b (LinearMap.pi fun _ : Unit => Tr)
  have hδ : γ.Delta _ := delta_restrict b (fun y => (LinearMap.surjective_of_ne_zero hT (y ())).imp
    fun a h => funext fun _ => h) (delta_powers w)
  let Φ : L × L ≃ γ.Coins univ :=
    ⟨fun χ => (⟨χ.2, mem_univ _⟩, fun q => ⟨b.repr χ.1 q.1, mem_univ _⟩),
      fun χ => (∑ x, (χ.2 (x, ()) : K) • b x, χ.1), fun χ => by simp,
      fun χ => Prod.ext rfl (funext fun q => Subtype.ext (by simp [Finsupp.single_apply]; rfl))⟩
  refine (Pr_le_equiv (Equiv.piCongrRight fun _ => Φ) fun χ h => ?_).trans ((seed' univ_nonempty
    (fun _ => γ) (fun t => (f t).1) _ (fun _ => by positivity) (fun j => eta_univ hδ (by positivity) _)
    (fun j p => word (AlgebraicClosure K) Xb U (j, p.2)) (fun t => word _ Xb U (f t))
    (fun t => subset_span ⟨((), (f t).2), rfl⟩) ((RS (κ + 1 + t) T).restrictScalars K) 0 fun c hc =>
      funext fun t => by simpa using congrFun (hi (fun t => algebraMap K _ (c t)) (by simpa using hc)) t).trans ?_)
  · rw [restrictScalars_mem]
    convert h 0 using 1
    funext c y
    simp only [Fintype.sum_prod_type, univ_unique, sum_singleton, γ, vec_restrict]
    simp [Φ, dot, word, Polynomial.map_sum, ev_sum, sum_mul, Algebra.smul_def, mul_comm (χ _).1, mul_assoc]
    rw [sum_comm]
    simp only [← Algebra.smul_def, b.sum_repr]
  · have e : ∀ j, Nat.card {t // (f t).1 = j} = #{t | (f t).1 = j} := fun j => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun j _ => hη _ ?_).trans_eq ?_
    · have : #{t | (f t).1 = j} ≤ 2 := by simpa [filter_eq'] using q1 j
      have : 0 < #{t | (f t).1 = j} := card_pos.2 ((q2 j).imp fun t h => by simpa using h)
      rw [e]; omega
    · simp only [e]
      rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← card_eq_sum_card_fiberwise (by simp)]
      simp
#print axioms trace_seed_round
end ShortAgreementSets
