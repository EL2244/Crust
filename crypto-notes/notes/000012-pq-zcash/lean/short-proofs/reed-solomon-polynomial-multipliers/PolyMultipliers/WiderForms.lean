import PolyMultipliers.CompilerFacts
import PolyMultipliers.PolynomialCommitment
import PolyMultipliers.MainStatementBridges
import PolyMultipliers.IntegerCertificates
/-! Wider forms of some statements, and the link from rows to `test_bound`. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace PolyMultLevels
variable {B₀ B K F L I W M R Ch Q O St Wit : Type} [Field B₀] [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B L] [Fintype I] [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q]
  {Dom : Finset B} {s t μ N k r As Θ : ℕ} {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0}
  {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom}

section
variable [Algebra B₀ B] [Algebra B₀ F] [FiniteDimensional B₀ B] (σ : Split B₀ B I μ) {H d : ℕ}
  {Adm : O → Set F[X]} {Z : Finset F}

theorem second_after_h (hH : 0 < H) (pr : Projection B₀ H) {π : Proto O} {y : O → R × I → F}
    {Φ : O → F[X] → F → B[X] → F} {Mu : O → F[X] → F → R → B[X]}
    (hR : ∀ o h, ∀ ζ ∈ Z, Realises σ ζ (y o) d (Φ o h ζ) (Mu o h ζ))
    {Rel : Table B₀ (R × I) H → Prop} (s1 : S1 Rel π y Adm) :
    SoundForFractions (μ * H) r (μ * H + d + r - 1)
      (fun φ => some fun j => pr.pr (σ.cmpRat (φ j.1) j.2)) Rel
      (π.bind fun o => .send (degreeLT F H) fun h =>
        .coin ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z fun ζ => .send (degreeLT B (μ * H + d)) fun g₂ =>
        .done ⟨h.1 ∈ Adm o ∧ Φ o h ζ g₂ = h.1.eval ζ.1, {linEq g₂ (Mu o h ζ)}⟩) := by
  refine fun φ hφ hw => (Proto.rbr_bind _ _).2 ((avoid_proj pr s1 fun hrel =>
    hw ⟨_, rfl, hrel⟩).mono fun o ho h => ?_)
  exact second_core σ hH (π := .done o) (Adm := Adm) (fun o => hR o h) le_rfl
    (ω := fun φ' => if φ' = φ then none else some ()) (Rel := fun _ => True) (fun φ' hw' => by
      obtain rfl : φ' = φ := by_contra fun ne => hw' ⟨(), by simp [ne], trivial⟩
      exact ho) φ hφ (by simp) h

theorem dual_projected [FiniteDimensional B₀ F] {τ : B →ₗ[B₀] B₀} {bs : I → B[X]}
    {π : St → Proto O} {y : O → (W × M) × I → F} {Rel : St → Table B₀ ((W × M) × I) H → Prop}
    (hb : σ.IsDual τ bs) (hZ : ∀ ζ ∈ Z, IsGenerator B₀ ζ) (A : Solver (μ * H) r Dom W M)
    (pr : Projection B₀ H) (hH : 0 < H) (h1 : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
    (s1 : ∀ st, S1 (Rel st) (π st) y Adm)
    (hq : LastRound pts (max As (μ * H + finrank B₀ F * μ - 1 + r) - 1) εq) :
    (compile Off ε₁ z N (fun _ st => second (π st) Adm H
      ((H + finrank B₀ B * r - 1 : ℕ) / #Z) Z (μ * H + finrank B₀ F * μ - 1)
      (fun _ ζ p => aeval ζ (σ.lam τ p)) fun o => σ.multiplier bs (y o)) εq pts
      fun U S => some fun j : (W × M) × I => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)).Knowledge Rel := by
  rw [padded_degree_eq σ] at hq ⊢
  exact compile_knowledge (ω := fun φ => some fun j : (W × M) × I => pr.pr (σ.cmpRat (φ j.1) j.2)) A h1
    (fun _ st => second_projected σ hH (fun o ζ h => realises_dual σ (hZ ζ h) hb (y o)) (by omega) pr
      (s1 st)) (by omega) hq
end

/-- the components of a solution over the larger field -/
theorem packed_unique (θ : Basis I B L) {S : Finset Dom} {U : R → I → Dom → B} {D : L[X]}
    {P : R → L[X]} (h : Frac k r S (fun i x => ∑ a, U i a x • θ a) D P) :
    ∃ (D₀ : B[X]) (P₀ : R × I → B[X]), Frac k (finrank B L * r) S (fun j => U j.1 j.2) D₀ P₀ ∧
      ∀ i, rat (P i) / rat D = ∑ a, rat (C (θ a)) * subst (rat (P₀ (i, a)) / rat D₀) (rat X) := by
  have := Module.Finite.of_basis θ
  obtain ⟨N, D', hN, hd, e⟩ := conorm (B₀ := B) X h.ne
  rw [aeval_X_left_eq_map] at e
  have hD' : D' ≠ 0 := fun h0 => (hN.map _).ne_zero (by rw [← e, h0, mul_zero])
  have h1 := congrArg natDegree e
  rw [natDegree_mul h.ne hD', natDegree_map] at h1
  refine ⟨N, fun j => desc (θ.coord j.2) (D' * P j.1), ⟨hN.ne_zero,
    hd.trans (Nat.mul_le_mul_left _ h.degD), fun j => (desc_deg _ _).trans_lt
      (deg_mul_lt le_rfl (h.degP _) ?_), fun j x hx => ?_⟩, fun i => ?_⟩
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h.degD
    have := Nat.le_mul_of_pos_left x (finrank_pos (R := B) (M := L))
    rw [mul_add]; omega
  · rw [desc_ev, ev_mul, ← h.eq _ x hx, ← mul_assoc, ← ev_mul, mul_comm D', e, ev_map,
      ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp [Finsupp.single_apply]
  · have : ∑ a, C (θ a) * (desc (θ.coord a) (D' * P i)).map (algebraMap B L) = D' * P i := by
      ext n
      simp only [finsetSum_coeff, coeff_C_mul, coeff_map, desc_coeff, mul_comm (θ _),
        ← Algebra.smul_def]
      exact θ.sum_repr _
    simp only [subst_X_div, ← mul_div_assoc, ← sum_div, rat, ← map_mul, ← map_sum, this, ← e]
    rw [map_mul, map_mul, mul_comm, mul_div_mul_right _ _ (rat_ne hD')]

lemma foldRat_inj (θ : Basis I B L) : Function.Injective (foldRat θ : (I → RatFunc B) → _) := by
  intro φ φ' h
  obtain ⟨N, m, hN, hm⟩ := common_denom (Sum.elim φ φ')
  obtain rfl : φ = fun a => rat (m (.inl a)) / rat N := funext fun a => hm (.inl a)
  obtain rfl : φ' = fun a => rat (m (.inr a)) / rat N := funext fun a => hm (.inr a)
  rw [foldRat_div, foldRat_div, div_left_inj' (rat_ne (hN.map _).ne_zero), rat_inj.eq_iff] at h
  funext a
  congr 2
  ext n
  simpa [fold, mul_comm (θ _), ← Algebra.smul_def, Finsupp.single_apply] using
    congrArg (fun p => θ.repr (coeff p n) a) h

theorem packed_columns [Algebra B F] [Algebra F K] [IsScalarTower B F K] (θ : Basis I B F)
    {Dom' : Finset F} (e : Dom ≃ Dom') (he : ∀ x, (e x : F) = algebraMap B F x) {εq : ℝ}
    {Off' : Set (Fin s → M → Dom' → K)} (hO : ∀ U₀ ∈ Off, (fun a c x => U₀ a c (e.symm x)) ∈ Off')
    {π : Ch → St → Proto (Final ((W × I) × M) L)} {ω : ((W × I) × M → RatFunc B) → Option Wit}
    {Rel : St → Wit → Prop}
    (h1 : FirstRound Off' z N As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st, SoundForFractions k (finrank B F * r) Θ ω (Rel st) (π χ st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (commit Off ε₁ (fun χ a (i : W × I) => C (algebraMap F K (θ i.2)) * z χ a i.1) N π).RBR fun p =>
      ∀ 𝒜 : Finset Dom, εq < Pr (fun q => p.accepts (pts q) ∧ pts q ⊆ 𝒜) →
        (∃ D P, Frac k r (p.S ∩ 𝒜) (fun (i : W × M) x => ∑ a, p.U (i.1, a) i.2 x • θ a) D P) ∧
        ∀ D P, Frac k r (p.S ∩ 𝒜) (fun (i : W × M) x => ∑ a, p.U (i.1, a) i.2 x • θ a) D P →
          ∀ φ, (∀ i, rat (P i) / rat D = foldRat θ fun a => φ ((i.1, a), i.2)) →
            ∃ w ∈ ω φ, Rel p.st w := by
  have evK : ∀ (p : K[X]) x, ev p (e x) = ev p x := fun p x => by
    rw [ev, ev, he, ← IsScalarTower.algebraMap_apply]
  have evF : ∀ (p : F[X]) x, ev p (e x) = ev p x := fun p x => by rw [ev, ev, he]; rfl
  have tr : ∀ {S : Finset Dom} {V : W × M → Dom → F} {D P}, Frac k r S V D P ↔
      Frac k r (S.map e.toEmbedding) (fun i x => V i (e.symm x)) D P := fun {S V D P} =>
    ⟨fun h => ⟨h.ne, h.degD, h.degP, fun c x hx => by
      obtain ⟨x, hx', rfl⟩ := mem_map.1 hx
      simpa only [Equiv.coe_toEmbedding, evF, e.symm_apply_apply] using h.eq c x hx'⟩,
    fun h => ⟨h.ne, h.degD, h.degP, fun c x hx => by
      simpa only [evF, e.symm_apply_apply] using h.eq c (e x) (mem_map_of_mem _ hx)⟩⟩
  obtain ⟨A⟩ := solver_exists (Dom := Dom') (W := W) (M := M) k r
  refine fun U => ⟨_, h1 _ (hO _ U.1.2) fun i c x => ∑ a, U.2 (i, a) c (e.symm x) • θ a, fun χ hχ =>
    respond_rbr (As := As) (fun g hg S hS hA => not_not.1 hχ g hg (S.map e.toEmbedding) (fun x' hx' => ?_)
      (by rwa [card_map])) fun st S h5 => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    have := hS hx
    simp only [agree, mem_filter, mem_univ, true_and, Fintype.sum_prod_type, ev_mul, ev_C] at this
    simp only [agree, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, evK, e.symm_apply_apply,
      this, map_sum, mul_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact fun _ _ => congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  have few : ∀ (p : State St (W × I) M L Dom) (𝒜 : Finset Dom), p.Few (max (As - 1) Θ) →
      ¬ εq < Pr fun q => p.accepts (pts q) ∧ pts q ⊆ 𝒜 :=
    fun p 𝒜 ⟨T, h1, h2⟩ => ((Pr_mono fun q hq => h2 _ hq.1).trans (hq T h1)).not_gt
  by_cases hS : As ≤ #S
  swap
  · exact Proto.rbr_of_forall (fun o 𝒜 h => absurd h
      (few _ _ (State.few_of_small (by dsimp only; omega)))) _
  have hF := (tr (V := fun i x => ∑ a, U.2 (i.1, a) i.2 x • θ a)).2 (A.spec _ _ (h5 S Subset.rfl hS).1)
  obtain ⟨D₀, P₀, f0, e0⟩ := packed_unique θ (U := fun (i : W × M) a => U.2 (i.1, a) i.2) hF
  have f1 : Frac k (finrank B F * r) S (fun j : (W × I) × M => U.2 j.1 j.2) D₀
      fun j => P₀ ((j.1.1, j.2), j.1.2) :=
    ⟨f0.ne, f0.degD, fun _ => f0.degP _, fun j => f0.eq ((j.1.1, j.2), j.1.2)⟩
  by_cases hw : ∃ w ∈ ω fun j => rat (P₀ ((j.1.1, j.2), j.1.2)) / rat D₀, Rel st w
  swap
  · exact ((hπ χ st).mono (le_max_right _ _) _ f1.isFr hw).mono fun o ho 𝒜 h =>
      absurd h (few _ _ (State.few_of_fracs f1 ho))
  refine Proto.rbr_of_forall (fun o 𝒜 h => ⟨⟨_, _, hF.subset inter_subset_left⟩,
    fun D P hP φ hφ => ?_⟩) _
  have hA : As ≤ #(S ∩ 𝒜) := by
    by_contra hc
    refine absurd ((Pr_mono fun q hq x hx => ?_).trans (hq (S ∩ 𝒜) (by omega))) (not_le.2 h)
    exact mem_inter.2 ⟨(hq.1.2 x hx).1, hq.2 hx⟩
  refine (?_ : _ = φ) ▸ hw
  symm
  funext ⟨⟨i, a⟩, c⟩
  refine congrFun (foldRat_inj θ (a₂ := fun a => rat (P₀ ((i, c), a)) / rat D₀)
    ((hφ (i, c)).symm.trans (Eq.trans ?_ (e0 (i, c))))) a
  rw [div_eq_div_iff (rat_ne hP.ne) (rat_ne hF.ne), rat, rat, rat, rat, ← map_mul, ← map_mul,
    mul_comm (P _), mul_comm _ D]
  exact congrArg _ ((h5 _ inter_subset_left hA).2 _ _ _ _ (tr.1 (hF.subset inter_subset_left)).row
    (tr.1 hP).row i c)

theorem each_knowledge {ε : ℝ≥0} {π : M → St → Proto (Final (W × Unit) L)}
    {ω : M → (W × Unit → RatFunc B) → Option Wit} {Rel : St → Wit → Prop} (A : Solver k r Dom W Unit)
    (h1 : FirstRound (M := Unit) (Dom := Dom) Set.univ z N As (CommonDenom k r) ε)
    (hπ : ∀ p st, SoundForFractions k r Θ (ω p) (Rel st) (π p st))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (Proto.send ((Fin s → M → Dom → K) × (W → M → Dom → B)) fun U =>
      .coin (Fintype.card M * ε) Ch fun χ => .send M fun p =>
      (respond (fun a _ => U.1 a p) (fun i _ => U.2 i p) (z χ) N (π p)).bind
        (points εq pts fun U S => ω p (A.fracs U S))).Knowledge Rel :=
  fun U => ⟨_, (first_round_each h1 U.1 U.2).trans_eq (by simp), fun χ hχ p =>
    respond_fracs A (le_max_left _ _) hq (not_not.1 fun h => hχ ⟨p, h⟩)
      fun st φ hφ => (hπ p st).mono (le_max_right _ _) φ (fracList_isFr hφ)⟩

/-- provers that share the points and may drop out: the last round pays their number -/
theorem shared_points {Rel : M → St → Wit → Prop} (p : M → State St W Unit L Dom)
    {ext : M → (W → Unit → Dom → B) → Finset Dom → Option Wit}
    (h : ∀ j, (points εq pts (ext j) (p j)).Knowledge (Rel j)) :
    Pr (fun q => ∃ j, (p j).accepts (pts q) ∧ ¬ ∃ w ∈ ext j (p j).U (p j).S, Rel j (p j).st w) ≤
      Fintype.card M * εq := by
  simpa only [mem_univ, true_and, card_univ] using Pr_union univ _ fun (j : M) _ =>
    let ⟨_, b1, b2⟩ := h j
    (Pr_mono fun q (hq : (p j).accepts (pts q) ∧ ¬ ∃ w ∈ ext j (p j).U (p j).S, Rel j (p j).st w) =>
      by_contra fun hb => hq.2 (b2 q hb hq.1)).trans b1

theorem composed {past : Proto St} {π : St → Ch → Proto (Final (W × M) L)}
    {ω : St → (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop} (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : past.RBR fun a => ∀ χ, SoundForFractions k r Θ (ω a) (Rel a) (π a χ))
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (past.bind fun a => (compile Off ε₁ z N (fun χ (_ : Unit) => π a χ) εq pts
      fun U S => ω a (A.fracs U S)).bind fun o => .done ⟨a, o.accept, o.extracted⟩).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 (hπ.mono fun a ha => (Proto.rbr_bind _ _).2 ?_)
  exact compile_knowledge' (Rel := fun _ : Unit => Rel a) A h1 (fun χ _ => ha χ) hq

theorem early_statement {Co : Type} [Fintype Co] {ε₂ : ℝ≥0} {ℓ : ℕ} {Rel : St → Wit → Prop}
    {next : St → Co → Proto (Final (W × M) L)} {ω : (W × M → RatFunc B) → Option Wit}
    (A : Solver k r Dom W M) (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ st, SoundForFractions k r Θ ω (Rel st) (.coin ε₂ Co (next st)))
    (hℓ : ∀ U : W × M → Dom → B, (fracList k r As U).encard ≤ ℓ)
    (hq : LastRound pts (max (As - 1) Θ) εq) :
    (Proto.send St fun st => (compile Off (ε₁ + ℓ * ε₂) (fun c : Ch × Co => z c.1) N
      (fun c (_ : Unit) => next st c.2) εq pts fun U S => ω (A.fracs U S)).bind
        fun o => .done ⟨st, o.accept, o.extracted⟩).Knowledge Rel := by
  refine fun st => (Proto.rbr_bind _ _).2 ?_
  exact list_knowledge A h1 ((hπ st).mono (le_max_right _ _)) hℓ (le_max_left _ _) hq

lemma Proto.RBR.and_all {good P : O → Prop} {π : Proto O} (h : π.RBR good) (h' : π.All P) :
    π.RBR fun o => good o ∧ P o := by
  induction π with
  | done o => exact ⟨h, h'⟩
  | send _ _ ih => exact fun m => ih m (h m) (h' m)
  | coin _ _ _ ih => exact h.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc) (h' c)⟩

theorem settled_doomed {π : Proto O} {Rel : St → Wit → Prop} {ε : O → ℝ≥0} {st : O → St}
    {ext : O → Option Wit} {rest : O → Q → Proto (Outcome St Wit)}
    (h : ∀ p q, (rest p q).All fun o => o.st = st p ∧ o.extracted = ext p) :
    (π.bind fun p => .coin (ε p) Q (rest p)).Knowledge Rel ↔
      (π.bind fun p => .coin (ε p) Q (rest p)).Doomed Rel := by
  refine ⟨fun hk => ?_, Proto.Doomed.knowledge⟩
  induction π with
  | done p =>
    by_cases hw : ∃ w ∈ ext p, Rel (st p) w
    · obtain ⟨w, e, hw⟩ := hw
      exact Or.inl ⟨_, w, hw, Option.mem_def.1 e ▸ h p⟩
    · have := Proto.RBR.and_all (π := .coin (ε p) Q (rest p))
        (P := fun o : Outcome St Wit => o.st = st p ∧ o.extracted = ext p) hk (h p)
      refine Proto.doomed_of_rbr (π := .coin (ε p) Q (rest p)) (this.mono fun o ho => ?_)
      refine fun ha => hw ?_
      rw [← ho.2.1, ← ho.2.2]
      exact ho.1 ha
  | send _ _ ih => exact fun m => ih m (hk m)
  | coin _ _ _ ih =>
    obtain ⟨bad, h1, h2⟩ := hk
    exact Or.inr ((Pr_mono fun c hc => by_contra fun hb => hc (ih c (h2 c hb))).trans h1)

theorem row_last_strata {x : Shape} (h : x.Holds) {l : List (ℕ × ℕ)} (hl : x.pts = .strata l)
    (str : Fin t → Finset Dom) (hd : Pairwise fun q q' => Disjoint (str q) (str q'))
    (ht : t = (l.map (·.2)).sum) (hs : ∏ q, #(str q) = (l.map fun p => p.1 ^ p.2).prod) :
    ∃ ε, x.last.Holds ε ∧ LastRound (stratified str) x.Θ ε := by
  refine ⟨_, h.2.2.2.2, ?_⟩
  rw [hl, Points.q, ← ht, ← hs, Nat.cast_prod]
  exact lastRound_strata str hd _

section Rows
variable [Fintype K] [Nonempty M] {x : Shape} (h : x.Holds) (hK : Fintype.card K = x.Q)
  (hn : #Dom = x.n) {Xb : Fin x.e → K[X]} (hX : IsBasis Xb)
include h hK hn hX

theorem row_first_powers (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra B Ω] [IsScalarTower B K Ω]
    [Infinite Ω] (hl : x.law = .powers) : ∃ ε, x.first.Holds ε ∧
    FirstRound (Set.univ : Set (Fin x.s → M → Dom → K)) (fun (χ : Fin x.s × Fin x.e → K × K) a
      (i : Fin x.w) => ∑ j, C ((χ (a, j)).1 * (χ (a, j)).2 ^ (i : ℕ)) * Xb j) (x.k + x.e - 1) x.As
      (fun U S => EachDenom Ω x.k x.r U S ∧
        (x.clause = .large → CommonDenom x.k x.r U S ∧ UniqueFrac x.k x.r U S)) ε := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, -, -, hw, -, -, -, -, -, -, hs, -, -, -, h3, -⟩, -, h1, -⟩ := h
  have : Nonempty (Fin x.w) := ⟨⟨0, hw⟩⟩
  refine ⟨_, h1, fun U₀ _ U => ?_⟩
  have := spread_bound_coprime Ω a1 a2 le_rfl hX (fun χ => mult_deg hX _)
    (fun ν _ => bound_powers (B := B) (ν := ν) (ι := fun x : K => x) (fun _ _ => id) hw) a3 a4 U₀ U
    fun he => by simpa [hl] using (hs he).1
  simp only [Shape.η, Shape.c, hl, Fr.val, Nat.cast_one, div_one, one_mul, ← hK, ← hn]
  refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) this
  exact (q g hg S hS hA).imp_right fun q hc => q (.inr ((h3 hc).trans hA))

theorem row_first_uniform [Nonempty W] (hl : x.law = .uniform) : ∃ ε, x.first.Holds ε ∧
    FirstRound {U₀ : Fin x.s → M → Dom → K | x.offsets ∨ U₀ = 0}
      (fun (c : (Fin x.s × Fin x.e) × W → (univ : Finset K)) a i => ∑ j, C (c ((a, j), i) : K) * Xb j)
      (x.k + x.e - 1) x.As (fun U S => CommonDenom x.k x.r U S ∧ UniqueFrac x.k x.r U S) ε := by
  obtain ⟨⟨⟨a1, a2, a3, a4⟩, -, -, -, -, -, -, -, -, -, hs, -⟩, -, h1, -⟩ := h
  refine ⟨_, h1, fun U₀ h₀ U => ?_⟩
  have := spread_bound_coprime (AlgebraicClosure K) a1 a2 one_le_two hX (fun χ => mult_deg hX _)
    (fun ν _ => bound_uniform (B := B) (ν := ν) univ_nonempty) a3 a4 U₀ U
    fun he => ⟨h₀.resolve_left (hs he).2, coprime_one hX, .inr ⟨le_rfl, fun _ _ => rfl⟩⟩
  simp only [Shape.η, Shape.c, hl, Fr.val, Nat.cast_one, div_one, one_mul, ← hK, ← hn]
  refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_) this
  exact (q g hg S hS hA).2 (.inl (coprime_one hX))
end Rows
end PolyMultLevels
