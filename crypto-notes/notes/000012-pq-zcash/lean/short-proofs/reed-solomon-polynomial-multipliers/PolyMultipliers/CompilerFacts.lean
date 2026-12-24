import PolyMultipliers.UniqueDecodingFolds
import PolyMultipliers.ListCorollary
/-! Facts around the compiler theorem, and reading modulo a fixed polynomial. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
namespace Proto
variable {Out St Wit : Type} {Rel : St → Wit → Prop}

theorem all_bind {Out' : Type} {good : Out' → Prop} (π : Proto Out) (f : Out → Proto Out') :
    (π.bind f).All good ↔ π.All fun o => (f o).All good := by
  induction π <;> simp only [bind, All, *]

theorem all_of_forall {good : Out → Prop} (h : ∀ o, good o) (π : Proto Out) : π.All good := by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact ih
  | coin _ _ _ ih => exact ih

theorem All.rbr {good : Out → Prop} {π : Proto Out} (h : π.All good) : π.RBR good := by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih => exact rbr_coin_of_forall fun c => ih c (h c)

theorem Doomed.knowledge {π : Proto (Outcome St Wit)} (h : π.Doomed Rel) : π.Knowledge Rel := by
  induction π with
  | done o => exact fun ha => (h ha).elim
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    rcases h with ⟨st, w, hw, h⟩ | h
    · exact rbr_coin_of_forall fun c => (h c).rbr.mono fun o ho _ => ⟨w, ho.2, ho.1 ▸ hw⟩
    · exact ⟨_, h, fun c hc => ih c (not_not.1 hc)⟩

theorem doomed_of_rbr {π : Proto (Outcome St Wit)} (h : π.RBR fun o => ¬ o.accept) :
    π.Doomed Rel := by
  induction π with
  | done o => exact h
  | send _ _ ih => exact fun m => ih m (h m)
  | coin _ _ _ ih =>
    obtain ⟨bad, h1, h2⟩ := h
    exact Or.inr ((Pr_mono fun c hc => by_contra fun hb => hc (ih c (h2 c hb))).trans h1)

theorem doomed_of_witness {st : St} {w : Wit} (hw : Rel st w) {f : Out → Proto (Outcome St Wit)}
    (h1 : ∀ o, (f o).All fun o => o.st = st ∧ o.extracted = some w) (h2 : ∀ o, (f o).Doomed Rel)
    (π : Proto Out) : (π.bind f).Doomed Rel := by
  induction π with
  | done o => exact h2 o
  | send _ _ ih => exact ih
  | coin _ _ _ _ => exact Or.inl ⟨st, w, hw, fun c => (all_bind _ _).2 (all_of_forall h1 _)⟩

theorem bind_assoc {Out' Out'' : Type} (π : Proto Out) (f : Out → Proto Out')
    (g : Out' → Proto Out'') : (π.bind f).bind g = π.bind fun o => (f o).bind g := by
  induction π <;> simp only [bind, *]
end Proto

variable {B K L W M R Ch Q St Wit O : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s : ℕ}
  {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
  {N k r As Θ : ℕ} {pts : Q → Set Dom} {π : Ch → St → Proto (Final (W × M) L)}
  {ω : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}

theorem compile_doomed {ext : (W → M → Dom → B) → Finset Dom → Option Wit} :
    (compile Off ε₁ z N π εq pts ext).Knowledge Rel ↔
      (compile Off ε₁ z N π εq pts ext).Doomed Rel := by
  refine ⟨fun h U => ?_, Proto.Doomed.knowledge⟩
  obtain ⟨bad, h1, h2⟩ := h U
  refine Or.inr ((Pr_mono fun χ hc => by_contra fun hb => hc fun g st => ?_).trans h1)
  have h3 := h2 χ hb g st
  dsimp only at h3 ⊢
  rw [Proto.bind_assoc] at h3 ⊢
  generalize agree U.1.1 U.2 (z χ) (fun a c => g a c) = S at h3 ⊢
  by_cases hw : ∃ w ∈ ext U.2 S, Rel st w
  · obtain ⟨w, e, hw⟩ := hw
    refine Proto.doomed_of_witness hw (fun o => ?_) (fun o => ?_) _
    · exact fun q => ⟨rfl, e⟩
    · exact Or.inl ⟨st, w, hw, fun q => ⟨rfl, e⟩⟩
  · refine Proto.doomed_of_rbr ((Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 h3).mono ?_))
    exact fun o ⟨b, b1, b2⟩ => ⟨b, b1, fun q hq ha => hw (b2 q hq ha)⟩

/-! ### samplers -/
theorem lastRound_independent (t Θ : ℕ) :
    LastRound (fun x : Fin t → Dom => Set.range x) Θ (((Θ : ℝ) / #Dom) ^ t) := by
  intro T hT
  have e : Pr (fun x : Fin t → Dom => Set.range x ⊆ T) = ∏ _q : Fin t, Pr (fun x : Dom => x ∈ T) := by
    rw [← Pr_pi]
    convert Pr_congr (α := Fin t → Dom) fun x => ?_
    simp [Set.range_subset_iff]
  rw [e, prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (Pr_nonneg _) ?_ _
  simpa using Pr_le_of_card (E := fun x : Dom => x ∈ T) (n := Θ)
    ((card_le_card fun x hx => by simpa using hx).trans hT)

theorem lastRound_strata_distinct {t : ℕ} (str : Fin t → Finset Dom) (c : Fin t → ℕ)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (Θ : ℕ) {ε : ℝ}
    (h : ∀ θ : Fin t → ℕ, (∀ q, θ q ≤ #(str q)) → ∑ q, θ q ≤ Θ →
      ∏ q, ((θ q).choose (c q) : ℝ) / (#(str q)).choose (c q) ≤ ε) :
    LastRound (fun x : ∀ q, powersetCard (c q) (str q) => ⋃ q, ((x q).1 : Set Dom)) Θ ε := by
  intro T hT
  have e : Pr (fun x : ∀ q, powersetCard (c q) (str q) => ⋃ q, ((x q).1 : Set Dom) ⊆ T) =
      ∏ q, Pr (fun x : powersetCard (c q) (str q) => x.1 ∈ powersetCard (c q) (str q ∩ T)) := by
    rw [← Pr_pi]
    convert Pr_congr (α := ∀ q, powersetCard (c q) (str q)) fun x => ?_
    simp [mem_powersetCard, subset_inter_iff, fun q => mem_powersetCard.1 (x q).2]
  rw [e]
  refine le_trans (le_of_eq (prod_congr rfl fun q _ => ?_)) (h (fun q => #(str q ∩ T))
    (fun _ => card_le_card inter_subset_left) ?_)
  · rw [Pr_mem, inter_eq_right.2 (powersetCard_mono inter_subset_left), card_powersetCard,
      card_powersetCard]
  · rw [← card_biUnion fun i _ j _ hij => (hd hij).mono inter_subset_left inter_subset_left]
    exact (card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)).trans hT

/-! ### other last rounds -/
theorem commit_state (A : Solver k r Dom W M) (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st) (π χ st)) :
    (commit Off ε₁ z N π).RBR fun p => (∃ w ∈ ω (A.fracs p.U p.S), Rel p.st w) ∨ #p.S < As ∨
      ¬ p.fin.ok ∨ ∃ E ∈ p.fin.eqs, wt k r E ≤ Θ ∧
        #{x ∈ p.S | atPoint E x (fun i => p.U i.1 i.2 x) = 0} ≤ wt k r E := by
  refine fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_rbr (not_not.1 hχ) fun st S h5 => ?_⟩
  by_cases h : (∃ w ∈ ω (A.fracs U.2 S), Rel st w) ∨ #S < As
  · exact Proto.rbr_of_forall (fun o => h.imp_right Or.inl) _
  rw [not_or, not_lt] at h
  have hF := A.spec _ S (h5 S Subset.rfl h.2)
  exact (hπ χ st _ hF.isFr h.1).mono fun o ho => Or.inr (Or.inr (ho.imp_right
    fun ⟨E, hE, hwt, hne⟩ => ⟨E, hE, hwt, zeros_le_wt hF hne⟩))

theorem partial_tests {O Λ : Type} {π : Ch → St → Proto O} {ok : O → Prop}
    {E : O → Λ → MvPolynomial (W × M) L[X]} (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁) (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st)
      ((π χ st).bind fun o => .done ⟨ok o, Set.range (E o)⟩))
    {part : O → Λ → Q → Set Dom} (hp : ∀ o l q, part o l q ⊆ pts q) (hq : LastRound pts (As - 1) εq)
    (hq' : ∀ o l, wt k r (E o l) ≤ Θ → LastRound (part o l) (wt k r (E o l)) εq) :
    (Proto.send (Off × (W → M → Dom → B)) fun U => .coin ε₁ Ch fun χ =>
      .send (Fin s → M → degreeLT K N) fun g => .send St fun st => (π χ st).bind fun o =>
      .coin εq Q fun q => .done ⟨st, ok o ∧ pts q ⊆ agree U.1.1 U.2 (z χ) (fun a c => g a c) ∧
        ∀ l, ∀ x ∈ part o l q, atPoint (E o l) x (fun i => U.2 i.1 i.2 x) = 0,
        ω (A.fracs U.2 (agree U.1.1 U.2 (z χ) fun a c => g a c))⟩).Knowledge Rel := by
  intro U
  obtain ⟨bad, b1, b2⟩ := commit_state A h1 hπ U
  refine ⟨bad, b1, fun χ hχ g st => (Proto.rbr_bind _ _).2
    (((Proto.rbr_bind _ _).1 ((Proto.rbr_bind _ _).1 (b2 χ hχ g st))).mono ?_)⟩
  rintro o (h | h | h | ⟨_, ⟨l, rfl⟩, hwt, h⟩)
  · refine Proto.rbr_coin_of_forall fun q => ?_
    exact fun _ => h
  · exact ⟨_, hq _ (Nat.le_sub_one_of_lt h), fun q hb ha => (hb ha.2.1).elim⟩
  · exact Proto.rbr_coin_of_forall fun q ha => (h ha.1).elim
  · exact ⟨_, hq' o l hwt _ h, fun q hb ha =>
      (hb fun x hx => mem_filter.2 ⟨ha.2.1 (hp o l q hx), ha.2.2 l x hx⟩).elim⟩

theorem merged_checks {Γ : Type} [Fintype Γ] {ε' : ℝ≥0} (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) {merged : State St W M L Dom → Q → Γ → Prop}
    (hm : ∀ p q, ¬ p.accepts (pts q) → Pr (merged p q) ≤ ε')
    {later : State St W M L Dom → Q × Γ → Proto Prop}
    (hl : ∀ p c, ¬ merged p c.1 c.2 → (later p c).RBR Not) :
    ((commit Off ε₁ z N π).bind fun p => .coin (εq + ε') (Q × Γ) fun c =>
      (later p c).bind fun acc => .done ⟨p.st, acc, ω (A.fracs p.U p.S)⟩).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 ((commit_state A h1 hπ).mono ?_)
  rintro p (h | h)
  · refine Proto.rbr_coin_of_forall fun c => (Proto.rbr_bind _ _).2
      (Proto.rbr_of_forall (fun acc => ?_) _)
    exact fun _ => h
  obtain ⟨T, t1, t2⟩ : p.Few (max (As - 1) Θ) := h.elim (fun h => State.few_of_small (by omega))
    fun h => State.few_of (h.imp_right fun ⟨E, hE, a, b⟩ => ⟨E, hE, by omega⟩)
  refine ⟨fun c => merged p c.1 c.2, ?_, fun c hc => (Proto.rbr_bind _ _).2
    ((hl p c hc).mono fun acc hn => ?_)⟩
  · refine (Pr_prod_le (E := fun c : Q × Γ => merged p c.1 c.2) (Bad := fun q => p.accepts (pts q))
      zero_le_one ε'.2 (fun _ _ => Pr_le_one _) (hm p)).trans ?_
    rw [mul_one, NNReal.coe_add]
    exact add_le_add ((Pr_mono fun q => t2 _).trans (hq T t1)) le_rfl
  · exact fun ha => (hn ha).elim

/-! ### wrong columns, packed rows, one denominator each -/
theorem wrong_columns {E : Type} [Field E] [Algebra B E] {S S' T : Finset Dom} {V V' : M → Dom → E}
    {D : E[X]} {P : M → E[X]} {j : ℕ} (h : Frac k r S V D P) (hS : T ⊆ S) (hS' : T ⊆ S')
    (hV : ∀ c, ∀ x ∈ T, V' c x = V c x) (hj : #(S' \ T) ≤ j) (hT : k + 2 * r + j ≤ #T) :
    (∃ D', Denom k (r + j) S' V' D') ∧
      ∀ D' P', Frac k (r + j) S' V' D' P' → ∀ c, rat (P' c) / rat D' = rat (P c) / rat D := by
  constructor
  · have hd : (∏ x ∈ S' \ T, (X - C (algebraMap B E x))).natDegree ≤ j := by
      rwa [natDegree_finsetProd_X_sub_C_eq_card]
    refine ⟨D * ∏ x ∈ S' \ T, (X - C (algebraMap B E x)),
      fun c => (∏ x ∈ S' \ T, (X - C (algebraMap B E x))) * P c,
      mul_ne_zero h.ne (monic_prod_X_sub_C _ _).ne_zero, natDegree_mul_le_of_le h.degD hd,
      fun c => deg_mul_lt hd (h.degP c) (by omega), fun c x hx => ?_⟩
    by_cases e : x ∈ T
    · rw [ev_mul, ev_mul, hV c x e, ← h.eq c x (hS e)]; ring
    · rw [ev_mul, ev_mul, ev_prod, prod_eq_zero (mem_sdiff.2 ⟨hx, e⟩) (by simp [ev_X])]; ring
  · intro D' P' h' c
    have h2 : Frac k (r + j) T V D' P' :=
      ⟨h'.ne, h'.degD, h'.degP, fun c x hx => hV c x hx ▸ h'.eq c x (hS' hx)⟩
    rw [div_eq_div_iff (rat_ne h'.ne) (rat_ne h.ne), rat, rat, rat, rat, ← map_mul, ← map_mul,
      mul_comm (P' c), mul_comm (P c), (h.subset hS).cross h2 (by omega)]

theorem packed_rows {E : Type} [Field E] [Algebra B E] [FiniteDimensional B E] {S : Finset Dom}
    {V : M → Dom → E} {D : E[X]} (h : Denom k r S V D) : ∃ D₀ : B[X],
      ∀ θ : E →ₗ[B] B, Denom k (finrank B E * r) S (fun c x => θ (V c x)) D₀ := by
  obtain ⟨P, h⟩ := h
  obtain ⟨N, D', hN, hd, e⟩ := conorm (B₀ := B) X h.ne
  rw [aeval_X_left_eq_map] at e
  have hD' : D' ≠ 0 := fun h0 => (hN.map _).ne_zero (by rw [← e, h0, mul_zero])
  have h1 := congrArg natDegree e
  rw [natDegree_mul h.ne hD', natDegree_map] at h1
  have hβ : 0 < finrank B E := finrank_pos
  have hP : ∀ c, (D' * P c).degree < (k + finrank B E * r : ℕ) := fun c =>
    deg_mul_lt le_rfl (h.degP c) (by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h.degD
      have := Nat.le_mul_of_pos_left x hβ
      rw [mul_add]; omega)
  refine ⟨N, fun θ => ?_⟩
  choose P' p1 p2 using fun c => exists_coeff_map (Dom := Dom) θ (hP c)
  refine ⟨P', hN.ne_zero, hd.trans (Nat.mul_le_mul_left _ h.degD), p1, fun c x hx => ?_⟩
  rw [p2, ev_mul, ← h.eq c x hx, ← mul_assoc, ← ev_mul, mul_comm D', e, ev_map, ← Algebra.smul_def,
    map_smul, smul_eq_mul]

theorem packed_first_round {A : Type} [Fintype A] [Algebra L K] [IsScalarTower B L K]
    (θ : Basis A B L) {Dom' : Finset L} (e : Dom ≃ Dom') (he : ∀ x, (e x : L) = algebraMap B L x)
    {ε : ℝ} {Off' : Set (Fin s → M → Dom' → K)} (hO : ∀ U₀ ∈ Off, (fun a c x => U₀ a c (e.symm x)) ∈ Off')
    (h1 : FirstRound Off' z N As (CommonDenom k r) ε) :
    FirstRound Off (fun χ a (i : W × A) => C (algebraMap L K (θ i.2)) * z χ a i.1) N As
      (CommonDenom k (finrank B L * r)) ε := by
  have := Module.Finite.of_basis θ
  have evK : ∀ (p : K[X]) x, ev p (e x) = ev p x := fun p x => by
    rw [ev, ev, he, ← IsScalarTower.algebraMap_apply]
  have evL : ∀ (p : L[X]) x, ev p (e x) = ev p x := fun p x => by rw [ev, ev, he]; rfl
  intro U₀ h₀ U
  have h2 := h1 (fun a c x => U₀ a c (e.symm x)) (hO _ h₀)
    fun i c x => ∑ a, U (i, a) c (e.symm x) • θ a
  refine le_trans ?_ h2
  apply Pr_mono
  intro χ hn h
  refine hn fun g hg S hS hA => ?_
  obtain ⟨A'⟩ := solver_exists (Dom := Dom') (W := W) (M := M) k r
  have hS' : S.map e.toEmbedding ⊆ agree (fun a c x => U₀ a c (e.symm x))
      (fun i c x => ∑ a, U (i, a) c (e.symm x) • θ a) (z χ) g := by
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    have := hS hx
    simp only [agree, mem_filter, mem_univ, true_and, Fintype.sum_prod_type, ev_mul, ev_C] at this
    simp only [agree, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, evK, e.symm_apply_apply,
      this, map_sum, mul_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact fun _ _ => congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have hF := A'.spec _ _ (h g hg _ hS' (by rwa [card_map]))
  obtain ⟨D, hD⟩ := packed_rows (S := S) (V := fun (i : W × M) x => ∑ a, U (i.1, a) i.2 x • θ a)
    ⟨_, hF.ne, hF.degD, hF.degP, fun c x hx => by
      simpa only [evL, e.symm_apply_apply] using hF.eq c (e x) (mem_map_of_mem _ hx)⟩
  refine ⟨D, fun i => ?_⟩
  obtain ⟨P, hP⟩ := hD (θ.coord i.2)
  exact ⟨fun c => P (i.1, c), hP.ne, hP.degD, fun c => hP.degP _, fun c x hx => by
    simpa [Finsupp.single_apply] using hP.eq (i.1, c) x hx⟩

theorem first_round_each {ε : ℝ} {Concl : (W → Unit → Dom → B) → Finset Dom → Prop}
    (h1 : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As Concl ε)
    (U₀ : Fin s → M → Dom → K) (U : W → M → Dom → B) :
    Pr (fun χ => ∃ p : M, ¬ ForAllResponses N As (fun a (_ : Unit) => U₀ a p) (fun i _ => U i p) (z χ)
      (Concl fun i _ => U i p)) ≤ Fintype.card M * ε := by
  simpa using Pr_union univ _ fun (p : M) _ => h1 (fun a _ => U₀ a p) trivial fun i _ => U i p

/-! ### reading modulo a fixed polynomial -/
theorem reading_fractions {d : ℕ} (hk : 0 < k) {sg : B[X]} {Rel : (R → AdjoinRoot sg) → Prop}
    {π : Proto O} {Mu : O → R → B[X]} {Adm : O → Set (AdjoinRoot sg)}
    (hM : ∀ o i, (Mu o i).natDegree ≤ d)
    (h1 : ∀ f, ¬ Rel f → π.RBR fun o => ∑ i, .mk sg (Mu o i) * f i ∉ Adm o)
    (h2 : ∀ p : B[X], Irreducible p → p ∣ sg → ∀ P : R → B[X], (∃ i, ¬ p ∣ P i) →
      π.RBR fun o => ¬ p ∣ ∑ i, Mu o i * P i) :
    SoundForFractions k r (k + d + r - 1) (modulo sg) Rel (reading sg π Mu Adm (k + d)) := by
  intro φ _ hw
  suffices h : ∃ (D : B[X]) (P : R → B[X]), D ≠ 0 ∧ (∀ i, φ i = rat (P i) / rat D) ∧
      π.RBR fun o => ∀ g : B[X], .mk sg g ∈ Adm o → D * g ≠ ∑ i, Mu o i * P i by
    obtain ⟨D, P, hD, hP, h⟩ := h
    refine (Proto.rbr_bind _ _).2 (h.mono fun o ho g => or_iff_not_imp_left.2 fun hok =>
      ⟨_, rfl, wt_linEq hk (mem_degreeLT.1 g.2) (hM o), ?_⟩)
    rw [atFracs_linEq, sub_ne_zero]
    simp only [subst_X_self, hP]
    exact fun e => ho _ (not_not.1 hok) ((rat_eq_iff hD _ _).1 e)
  unfold modulo at hw
  split_ifs at hw with h
  · obtain ⟨D, P, ⟨a, b, hc⟩, hD, hP⟩ := h.choose_spec
    refine ⟨D, P, hD, fun i => (hP i).1,
      (h1 _ fun hr => hw ⟨_, rfl, hr⟩).mono fun o ho g hg e => ho ?_⟩
    have e1 := congrArg (AdjoinRoot.mk sg) hc
    have e2 := congrArg (AdjoinRoot.mk sg) e
    simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at e1
    simp only [map_mul, map_sum, ← (hP _).2, mul_left_comm _ (AdjoinRoot.mk sg D), ← mul_sum] at e2
    rwa [← one_mul (∑ _, _), ← e1, mul_assoc, ← e2, ← mul_assoc, e1, one_mul]
  · have ex : ∃ n, ∃ (D : B[X]) (P : R → B[X]), D.natDegree = n ∧ D ≠ 0 ∧
        ∀ i, φ i = rat (P i) / rat D :=
      let ⟨D, P, h1, h2⟩ := common_denom φ; ⟨_, D, P, rfl, h1.ne_zero, h2⟩
    obtain ⟨D, P, hn, hD, hP⟩ := Nat.find_spec ex
    obtain ⟨p, hp, ⟨D', e⟩, hs⟩ : ∃ p, Irreducible p ∧ p ∣ D ∧ p ∣ sg := by
      by_contra hc
      have hco : IsCoprime D sg := isCoprime_of_irreducible_dvd (fun e => hD e.1)
        fun p hp a b => hc ⟨p, hp, a, b⟩
      obtain ⟨a, b, hab⟩ := id hco
      have e1 := congrArg (AdjoinRoot.mk sg) hab
      simp only [map_add, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at e1
      exact h ⟨fun i => .mk sg a * .mk sg (P i), D, P, hco, hD, fun i => ⟨hP i, by
        rw [← mul_assoc, mul_comm _ (AdjoinRoot.mk sg a), e1, one_mul]⟩⟩
    refine ⟨D, P, hD, hP, (h2 p hp hs P (by_contra fun hc => ?_)).mono fun o ho g _ e' => ho ?_⟩
    swap
    · exact e' ▸ Dvd.dvd.mul_right ⟨D', e⟩ g
    push Not at hc
    choose P' hP' using hc
    have hD' : D' ≠ 0 := fun h0 => hD (by rw [e, h0, mul_zero])
    refine Nat.find_min ex (m := D'.natDegree) ?_ ⟨D', P', rfl, hD', fun i => ?_⟩
    · rw [← hn, e, natDegree_mul hp.ne_zero hD']
      exact Nat.lt_add_of_pos_left hp.natDegree_pos
    · rw [hP i, hP' i, e, rat, rat, map_mul, map_mul, mul_div_mul_left _ _ (rat_ne hp.ne_zero)]
end PolyMultLevels
