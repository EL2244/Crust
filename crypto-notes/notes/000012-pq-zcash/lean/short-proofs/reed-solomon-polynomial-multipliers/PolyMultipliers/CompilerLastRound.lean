import PolyMultipliers.FractionSubstitution
/-! Protocol trees and the last round. -/
open Polynomial Finset
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
namespace Proto
variable {Out Out' : Type} {good good' : Out → Prop}

theorem rbr_bind {good : Out' → Prop} (π : Proto Out) (f : Out → Proto Out') :
    (π.bind f).RBR good ↔ π.RBR fun o => (f o).RBR good := by
  induction π <;> simp only [bind, RBR, *]

theorem complete_bind {good : Out' → Prop} (π : Proto Out) (f : Out → Proto Out') :
    (π.bind f).Complete good ↔ π.Complete fun o => (f o).Complete good := by
  induction π <;> simp only [bind, Complete, *]

theorem RBR.mono (h : ∀ o, good o → good' o) {π : Proto Out} : π.RBR good → π.RBR good' := by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact fun s m => ih m (s m)
  | coin _ _ _ ih => exact fun ⟨bad, h1, h2⟩ => ⟨bad, h1, fun c hc => ih c (h2 c hc)⟩

theorem Complete.mono (h : ∀ o, good o → good' o) {π : Proto Out} :
    π.Complete good → π.Complete good' := by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact fun ⟨m, s⟩ => ⟨m, ih m s⟩
  | coin _ _ _ ih => exact fun s c => ih c (s c)

theorem rbr_coin_of_forall {ε : ℝ≥0} {Ch : Type} [Fintype Ch] {next : Ch → Proto Out}
    (h : ∀ c, (next c).RBR good) : (coin ε Ch next).RBR good :=
  ⟨fun _ => False, (Pr_false fun _ => id).trans_le ε.2, fun c _ => h c⟩

theorem rbr_of_forall (h : ∀ o, good o) (π : Proto Out) : π.RBR good := by
  induction π with
  | done o => exact h o
  | send _ _ ih => exact ih
  | coin _ _ _ ih => exact rbr_coin_of_forall ih

lemma failure_le_one (π : Proto Out) (p : π.Prover) : π.failure good p ≤ 1 := by
  induction π with
  | done o => simp only [failure]; split_ifs <;> norm_num
  | send _ _ ih => exact ih _ _
  | coin _ _ _ ih =>
    refine div_le_one_of_le₀ ((sum_le_sum fun c _ => ih c (p c)).trans ?_) (by positivity)
    simp

theorem failure_le {π : Proto Out} (h : π.RBR good) {e : ℝ} (he : π.Total e) (p : π.Prover) :
    π.failure good p ≤ e := by
  induction π generalizing e with
  | done o => simp only [failure, ite_eq_left (show good o from h)]; exact he
  | send _ _ ih => exact ih _ (h _) (he _) _
  | coin ε Ch next ih =>
    obtain ⟨bad, h1, h2⟩ := h
    have h0 : 0 ≤ e - ε := sub_nonneg.2 he.1
    rw [Pr_eq_sum] at h1
    calc _ ≤ (∑ c, ((if bad c then (1 : ℝ) else 0) + (e - ε))) / Fintype.card Ch := by
          simp only [failure]
          gcongr with c
          split_ifs with hb
          · linarith [failure_le_one (good := good) (next c) (p c)]
          · linarith [ih c (h2 c hb) (he.2 c) (p c)]
      _ ≤ ε + (e - ε) := by
          rw [sum_add_distrib, add_div, sum_const, card_univ, nsmul_eq_mul]
          refine add_le_add h1 (div_le_of_le_mul₀ (by positivity) h0 (mul_comm _ _).le)
      _ = e := by ring

theorem Complete.prover {π : Proto Out} (h : π.Complete good) :
    ∃ p : π.Prover, π.failure good p = 0 := by
  induction π with
  | done o => exact ⟨(), ite_eq_left h⟩
  | send _ _ ih =>
    obtain ⟨m, hm⟩ := h
    obtain ⟨p, hp⟩ := ih m hm
    exact ⟨⟨m, p⟩, hp⟩
  | coin _ _ _ ih =>
    choose p hp using fun c => ih c (h c)
    exact ⟨p, by simp [failure, hp]⟩
end Proto

variable {B K L W M R Ch Q St Wit : Type} [Field B] [Field K] [Field L] [Algebra B K] [Algebra B L]
  [Fintype W] [Fintype M] [Fintype R] [Fintype Ch] [Fintype Q] {Dom : Finset B} {s : ℕ}

/-! ### the last round -/
lemma amgm {t : ℕ} (z : Fin t → ℝ) (hz : ∀ i, 0 ≤ z i) : ∏ i, z i ≤ ((∑ i, z i) / t) ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | h
  · simp
  have hq : (0 : ℝ) < t := by exact_mod_cast h
  have key := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (t : ℝ)⁻¹) z
    (fun _ _ => by positivity) (by simp [mul_inv_cancel₀ hq.ne']) (fun i _ => hz i)
  have h2 : (∏ i, z i ^ (t : ℝ)⁻¹) ^ t = ∏ i, z i := by
    rw [← prod_pow]
    exact prod_congr rfl fun i _ => Real.rpow_inv_natCast_pow (hz i) h.ne'
  rw [← h2]
  apply pow_le_pow_left₀ (prod_nonneg fun i _ => Real.rpow_nonneg (hz i) _)
  rwa [← mul_sum, ← div_eq_inv_mul] at key

lemma Pr_mem {α : Type} [DecidableEq α] (Z T : Finset α) : Pr (fun x : Z => x.1 ∈ T) = #(Z ∩ T) / #Z := by
  rw [Pr, Fintype.card_coe]
  congr 2
  refine card_bij (fun x _ => x.1) (by simp) (fun _ _ _ _ => Subtype.ext) fun x hx => ?_
  exact ⟨⟨x, (mem_inter.1 hx).1⟩, by simpa using (mem_inter.1 hx).2, rfl⟩

theorem lastRound_strata {t : ℕ} (str : Fin t → Finset Dom)
    (hd : Pairwise fun q q' => Disjoint (str q) (str q')) (Θ : ℕ) :
    LastRound (stratified str) Θ (((Θ : ℝ) / t) ^ t / ∏ q, (#(str q) : ℝ)) := by
  intro T hT
  have e : Pr (fun x => stratified str x ⊆ T) = ∏ q, Pr (fun x : str q => x.1 ∈ T) := by
    rw [← Pr_pi]
    convert Pr_congr (α := ∀ q, str q) fun x => ?_
    simp [stratified, Set.range_subset_iff]
  have h2 : ∑ q, #(str q ∩ T) ≤ Θ := by
    rw [← card_biUnion fun i _ j _ hij => (hd hij).mono inter_subset_left inter_subset_left]
    exact (card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)).trans hT
  simp only [e, Pr_mem, prod_div_distrib]
  refine div_le_div_of_nonneg_right ((amgm _ fun _ => by positivity).trans ?_) (by positivity)
  gcongr
  exact_mod_cast h2

theorem lastRound_distinct (t Θ : ℕ) :
    LastRound (fun x : powersetCard t (univ : Finset Dom) => (x.1 : Set Dom)) Θ
      ((Θ.choose t : ℝ) / (#Dom).choose t) := by
  intro T hT
  have e : Pr (fun x : powersetCard t (univ : Finset Dom) => (x.1 : Set Dom) ⊆ T) =
      Pr (fun x : powersetCard t (univ : Finset Dom) => x.1 ∈ powersetCard t T) :=
    Pr_congr fun x => by simp [mem_powersetCard, (mem_powersetCard.1 x.2).2]
  rw [e, Pr_mem, card_powersetCard, card_univ, Fintype.card_coe]
  gcongr
  refine (card_le_card inter_subset_right).trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose _ hT

/-! ### clearing denominators in an equation -/
lemma clear_denoms {A : Type} [CommRing A] (E : MvPolynomial R L[X]) (D : L[X]) (P : R → L[X])
    (f : L[X] →+* A) (v : R → A) (h : ∀ i, f D * v i = f (P i)) :
    f (∑ b ∈ E.support, E.coeff b * (∏ i, P i ^ b i) * D ^ (E.totalDegree - ∑ i, b i)) =
      f D ^ E.totalDegree * E.eval₂ f v := by
  rw [MvPolynomial.eval₂_eq', map_sum, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hle : ∑ i, b i ≤ E.totalDegree := by
    have := MvPolynomial.le_totalDegree hb
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  conv_rhs => rw [← Nat.add_sub_cancel' hle, pow_add, ← prod_pow_eq_pow_sum]
  simp only [map_mul, map_prod, map_pow, ← h, mul_pow, prod_mul_distrib]
  ring

theorem zeros_le_wt {k r : ℕ} {S : Finset Dom} {U : R → Dom → B} {D : B[X]} {P : R → B[X]}
    (hF : Frac k r S U D P) {E : MvPolynomial R L[X]}
    (hE : atFracs E (fun i => rat (P i) / rat D) ≠ 0) :
    #{x ∈ S | atPoint E x (fun i => U i x) = 0} ≤ wt k r E := by
  have cl := fun (A : Type) [CommRing A] => clear_denoms (A := A) E (D.map (algebraMap B L))
    fun i => (P i).map (algebraMap B L)
  set G := ∑ b ∈ E.support, E.coeff b * (∏ i, (P i).map (algebraMap B L) ^ b i) *
    D.map (algebraMap B L) ^ (E.totalDegree - ∑ i, b i)
  have hD := rat_ne (map_ne_zero (f := algebraMap B L) hF.ne)
  have hG : G ≠ 0 := fun e => by
    have := cl _ (algebraMap _ (RatFunc L)) (fun i => subst (rat (P i) / rat D) (rat X)) fun i => by
      rw [subst_X_div, mul_div_cancel₀ _ hD]
    rw [e, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hD) hE this.symm
  have hdeg : G.natDegree ≤ wt k r E := by
    refine natDegree_sum_le_of_forall_le _ _ fun b hb => le_trans ?_ (le_sup (f := fun b =>
      (E.coeff b).natDegree + (∑ i, b i) * (k + r - 1) + (E.totalDegree - ∑ i, b i) * r) hb)
    refine natDegree_mul_le_of_le (natDegree_mul_le_of_le le_rfl ?_)
      (natDegree_pow_le_of_le _ (by rw [natDegree_map]; exact hF.degD))
    rw [sum_mul]
    refine (natDegree_prod_le _ _).trans (sum_le_sum fun i _ => natDegree_pow_le_of_le _ ?_)
    rw [natDegree_map]
    rcases (deg_lt_iff _ _).1 (hF.degP i) with h | h
    · simp [h]
    · omega
  by_contra hc
  refine hG (eq_zero_of_ev (S := {x ∈ S | atPoint E x (fun i => U i x) = 0})
    ((deg_lt_iff _ _).2 (Or.inr (by omega))) fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  have := cl _ (evalRingHom (algebraMap B L x)) (fun i => algebraMap B L (U i x)) fun i => by
    change ev _ x * _ = ev _ x
    rw [ev_map, ev_map, ← map_mul, hF.eq i x h1]
  refine this.trans (mul_eq_zero_of_right _ (Eq.trans ?_ h2))
  rw [atPoint, MvPolynomial.aeval_def]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp_left (evalRingHom (algebraMap B L x)) _ _ E).symm
  congr 1
  funext i
  simp

lemma atPoint_linEq (g : L[X]) (Mu : R → L[X]) (x : Dom) (v : R → B) :
    atPoint (linEq g Mu) x v = 0 ↔ ev g x = ∑ i, ev (Mu i) x * algebraMap B L (v i) := by
  simp [atPoint, linEq, ev_sum, sub_eq_zero]

lemma atFracs_linEq (g : L[X]) (Mu : R → L[X]) (φ : R → RatFunc B) :
    atFracs (linEq g Mu) φ = rat g - ∑ i, rat (Mu i) * subst (φ i) (rat X) := by
  simp only [atFracs, linEq, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]

lemma wt_linEq {k r d : ℕ} (hk : 0 < k) {g : L[X]} {Mu : R → L[X]} (hg : g.degree < (k + d : ℕ))
    (hM : ∀ i, (Mu i).natDegree ≤ d) : wt k r (linEq g Mu) ≤ k + d + r - 1 := by
  have he : (linEq g Mu).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      (MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  refine Finset.sup_le fun b hb => ?_
  have hle : ∑ i, b i ≤ (linEq g Mu).totalDegree := by
    have := MvPolynomial.le_totalDegree hb
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at this
  have hc : (linEq g Mu).coeff b = (if 0 = b then g else 0) -
      ∑ i, Mu i * if Finsupp.single i 1 = b then 1 else 0 := by
    simp only [linEq, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases h0 : 0 = b
  · subst h0
    have h1 : g.natDegree ≤ k + d - 1 := by
      rcases (deg_lt_iff _ _).1 hg with h | h
      · simp [h]
      · omega
    have h2 := Nat.mul_le_mul_right r he
    simp [hc]
    omega
  · have h1 : ∑ i, b i ≠ 0 := fun e => h0 (by
      ext i; exact ((sum_eq_zero_iff.1 e) i (mem_univ i)).symm)
    have h2 : ((linEq g Mu).coeff b).natDegree ≤ d := by
      rw [hc, ite_eq_right h0, zero_sub, natDegree_neg]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      split_ifs
      · simpa using hM i
      · simp
    rw [show ∑ i, b i = 1 by omega, show (linEq g Mu).totalDegree = 1 by omega]
    omega

/-! ### the compiler -/
theorem solver_exists (k r : ℕ) : Nonempty (Solver k r Dom W M) := by
  have : ∀ (U : W → M → Dom → B) S, ∃ D P, CommonDenom k r U S →
      Frac k r S (fun i : W × M => U i.1 i.2) D P := fun U S => by
    by_cases h : CommonDenom k r U S
    · obtain ⟨D, hD⟩ := h
      choose P hP using hD
      rcases isEmpty_or_nonempty W with hW | ⟨⟨i⟩⟩
      · exact ⟨1, 0, fun _ => ⟨one_ne_zero, by simp, fun c => isEmptyElim c.1, fun c => isEmptyElim c.1⟩⟩
      · exact ⟨D, fun i => P i.1 i.2, fun _ =>
          ⟨(hP i).ne, (hP i).degD, fun c => (hP c.1).degP c.2, fun c => (hP c.1).eq c.2⟩⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose D P h using this
  exact ⟨⟨D, P, h⟩⟩

lemma Frac.isFr {k r : ℕ} {S : Finset Dom} {U : R → Dom → B} {D : B[X]} {P : R → B[X]}
    (h : Frac k r S U D P) : IsFr k r fun i => rat (P i) / rat D :=
  ⟨D, P, h.ne, h.degD, fun i => ⟨h.degP i, rfl⟩⟩

lemma Frac.fracs_eq {k r : ℕ} {S : Finset Dom} {U : R → Dom → B} {D D' : B[X]} {P P' : R → B[X]}
    (h : Frac k r S U D P) (h' : Frac k r S U D' P') (hS : k + 2 * r ≤ #S) (i : R) :
    rat (P i) / rat D = rat (P' i) / rat D' := by
  rw [div_eq_div_iff (rat_ne h.ne) (rat_ne h'.ne), rat, rat, rat, rat, ← map_mul, ← map_mul,
    mul_comm (P i), mul_comm (P' i), h.cross h' (by omega)]

lemma Frac.subset {E M : Type} [Field E] [Algebra B E] {k r : ℕ} {S S' : Finset Dom}
    {V : M → Dom → E} {D : E[X]} {P : M → E[X]} (h : Frac k r S V D P) (hS : S' ⊆ S) :
    Frac k r S' V D P := ⟨h.ne, h.degD, h.degP, fun c x hx => h.eq c x (hS hx)⟩

lemma Frac.row {k r : ℕ} {S : Finset Dom} {U : W → M → Dom → B} {D : B[X]} {P : W × M → B[X]}
    (h : Frac k r S (fun i => U i.1 i.2) D P) (i : W) : Frac k r S (U i) D fun c => P (i, c) :=
  ⟨h.ne, h.degD, fun c => h.degP (i, c), fun c => h.eq (i, c)⟩

variable {Off : Set (Fin s → M → Dom → K)} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]}
  {N k r As Θ : ℕ} {pts : Q → Set Dom}
  {ω : (W × M → RatFunc B) → Option Wit} {Rel : St → Wit → Prop}
  {ext : (W → M → Dom → B) → Finset Dom → Option Wit}

/-- all accepted sets of points lie in one set of at most `Θ` points -/
def State.Few (p : State St W M L Dom) (Θ : ℕ) : Prop :=
  ∃ T : Finset Dom, #T ≤ Θ ∧ ∀ T', p.accepts T' → T' ⊆ T

lemma State.few_of_small {p : State St W M L Dom} (h : #p.S ≤ Θ) : p.Few Θ :=
  ⟨p.S, h, fun _ ha x hx => (ha.2 x hx).1⟩

lemma State.few_of {p : State St W M L Dom} (h : ¬ p.fin.ok ∨ ∃ E ∈ p.fin.eqs,
    #{x ∈ p.S | atPoint E x (fun i => p.U i.1 i.2 x) = 0} ≤ Θ) : p.Few Θ := by
  rcases h with h | ⟨E, hE, h⟩
  · exact ⟨∅, by simp, fun _ ha => (h ha.1).elim⟩
  · exact ⟨_, h, fun _ ha x hx => mem_filter.2 ⟨(ha.2 x hx).1, (ha.2 x hx).2 E hE⟩⟩

lemma State.few_of_fracs {p : State St W M L Dom} {D : B[X]} {P : W × M → B[X]}
    (hF : Frac k r p.S (fun i => p.U i.1 i.2) D P) (h : ¬ p.fin.ok ∨ ∃ E ∈ p.fin.eqs,
      wt k r E ≤ Θ ∧ atFracs E (fun i => rat (P i) / rat D) ≠ 0) : p.Few Θ :=
  State.few_of (h.imp_right fun ⟨E, hE, hwt, hne⟩ => ⟨E, hE, (zeros_le_wt hF hne).trans hwt⟩)

lemma points_knowledge (hq : LastRound pts Θ εq) {p : State St W M L Dom}
    (h : (¬ ∃ w ∈ ext p.U p.S, Rel p.st w) → p.Few Θ) : (points εq pts ext p).Knowledge Rel := by
  by_cases hw : ∃ w ∈ ext p.U p.S, Rel p.st w
  · refine Proto.rbr_coin_of_forall fun q => ?_
    exact fun _ => hw
  · obtain ⟨T, h1, h2⟩ := h hw
    exact ⟨_, hq T h1, fun q hb ha => (hb (h2 _ ha)).elim⟩

section
variable {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B} {z : Fin s → W → K[X]}
  {π : St → Proto (Final (W × M) L)} {Concl : Finset Dom → Prop}

lemma respond_rbr {good : State St W M L Dom → Prop} (h3 : ForAllResponses N As U₀ U z Concl)
    (h : ∀ st S, (∀ S' ⊆ S, As ≤ #S' → Concl S') → (π st).RBR fun o => good ⟨st, U, S, o⟩) :
    (respond U₀ U z N π).RBR good := fun g st => (Proto.rbr_bind _ _).2
  (h st _ (h3 (fun a c => g a c) fun a c => mem_degreeLT.1 (g a c).2))

/-- The rounds after a good first challenge. -/
theorem respond_core (hq : LastRound pts Θ εq) (h3 : ForAllResponses N As U₀ U z Concl)
    (h4 : ∀ st S, Θ < #S → (As ≤ #S → Concl S) → (¬ ∃ w ∈ ext U S, Rel st w) →
      (π st).RBR fun o => State.Few ⟨st, U, S, o⟩ Θ) :
    ((respond U₀ U z N π).bind (points εq pts ext)).Knowledge Rel := by
  refine (Proto.rbr_bind _ _).2 (respond_rbr h3 fun st S h5 => ?_)
  by_cases h : Θ < #S ∧ ¬ ∃ w ∈ ext U S, Rel st w
  · exact (h4 st S h.1 (h5 S Subset.rfl) h.2).mono fun o ho => points_knowledge hq fun _ => ho
  · exact Proto.rbr_of_forall (fun o => points_knowledge hq fun hw =>
      State.few_of_small (not_lt.1 fun hS => h ⟨hS, hw⟩)) _

theorem respond_fracs (A : Solver k r Dom W M) (hΘ : As - 1 ≤ Θ) (hq : LastRound pts Θ εq)
    (h3 : ForAllResponses N As U₀ U z (CommonDenom k r U))
    (h4 : ∀ st, ∀ φ ∈ fracList k r As (fun i : W × M => U i.1 i.2), (¬ ∃ w ∈ ω φ, Rel st w) →
      (π st).RBR fun o => ¬ o.ok ∨ ∃ E ∈ o.eqs, wt k r E ≤ Θ ∧ atFracs E φ ≠ 0) :
    ((respond U₀ U z N π).bind (points εq pts fun U S => ω (A.fracs U S))).Knowledge Rel :=
  respond_core hq h3 fun st S hS hc hw =>
    have hF := A.spec U S (hc (by omega))
    (h4 st _ ⟨S, _, _, by omega, hF, rfl⟩ hw).mono fun _ ho => State.few_of_fracs hF ho
end

lemma fracList_isFr {U : R → Dom → B} {φ : R → RatFunc B} (h : φ ∈ fracList k r As U) :
    IsFr k r φ := by
  obtain ⟨S, D, P, -, h, rfl⟩ := h
  exact h.isFr

variable {π : Ch → St → Proto (Final (W × M) L)}
theorem compile_knowledge (A : Solver k r Dom W M)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st) (π χ st)) (hΘ : As - 1 ≤ Θ)
    (hq : LastRound pts Θ εq) :
    (compile Off ε₁ z N π εq pts fun U S => ω (A.fracs U S)).Knowledge Rel :=
  fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_fracs A hΘ hq (not_not.1 hχ)
    fun st φ hφ => hπ χ st φ (fracList_isFr hφ)⟩

/-- the column form -/
theorem commit_columns {εq : ℝ}
    (h1 : FirstRound Off z N As (fun U S => CommonDenom k r U S ∧ UniqueFrac k r U S) ε₁)
    (hπ : ∀ χ st, SoundForFractions k r Θ ω (Rel st) (π χ st)) (hΘ : As - 1 ≤ Θ)
    (hq : LastRound pts Θ εq) :
    (commit Off ε₁ z N π).RBR fun p => p.Columns k r ω Rel εq pts := by
  refine fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_rbr (not_not.1 hχ) fun st S h5 => ?_⟩
  have few : ∀ p : State St W M L Dom, p.Few Θ → p.Columns k r ω Rel εq pts :=
    fun p ⟨T, h1, h2⟩ 𝒜 h => absurd ((Pr_mono fun q hq => h2 _ hq.1).trans (hq T h1)) (not_le.2 h)
  by_cases hS : As ≤ #S
  swap
  · exact Proto.rbr_of_forall (fun o => few _ (State.few_of_small (by dsimp only; omega))) _
  obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := W) (M := M) k r
  have hF := A.spec _ S (h5 S Subset.rfl hS).1
  by_cases hw : ∃ w ∈ ω (A.fracs U.2 S), Rel st w
  swap
  · exact (hπ χ st _ hF.isFr hw).mono fun o ho => few _ (State.few_of_fracs hF ho)
  refine Proto.rbr_of_forall (fun o 𝒜 h => ?_) _
  have hA : As ≤ #(S ∩ 𝒜) := by
    by_contra hc
    refine absurd ((Pr_mono fun q hq x hx => ?_).trans (hq (S ∩ 𝒜) (by omega))) (not_le.2 h)
    exact mem_inter.2 ⟨(hq.1.2 x hx).1, hq.2 hx⟩
  obtain ⟨c1, c2⟩ := h5 _ inter_subset_left hA
  refine ⟨c1, fun D P hP => ?_⟩
  have e : (fun i => rat (P i) / rat D) = A.fracs U.2 S := funext fun i => by
    rw [Solver.fracs, div_eq_div_iff (rat_ne hP.ne) (rat_ne hF.ne), rat, rat, rat, rat, ← map_mul,
      ← map_mul, mul_comm (P i), mul_comm _ D]
    exact congrArg _ (c2 _ _ _ _ (hF.subset inter_subset_left).row hP.row i.1 i.2)
  rwa [e]

/-- honest rows `f`, honest offsets `f₀` -/
theorem compile_complete {e : ℕ} (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N)
    (f₀ : Fin s → M → K[X]) (h₀ : ∀ a c, (f₀ a c).degree < N) (hOff : (fun a c => ev (f₀ a c)) ∈ Off)
    (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ∀ χ, (π χ st).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (compile Off ε₁ z N π εq pts ext).Complete fun o => o.st = st ∧ o.accept := by
  refine (Proto.complete_bind _ _).2 ⟨(⟨_, hOff⟩, fun i c => ev (f (i, c))), fun χ => ⟨fun a c =>
    ⟨f₀ a c + ∑ i, z χ a i * (f (i, c)).map (algebraMap B K), mem_degreeLT.2 (deg_add_lt (h₀ a c)
      (deg_sum_lt _ fun i _ => deg_mul_lt (hz χ a i) (by rw [degree_map]; exact hf _) hN))⟩, st,
    (Proto.complete_bind _ _).2 ((hπ χ).mono fun o ho q =>
      ⟨rfl, ho.1, fun x _ => ⟨?_, fun E hE => ho.2 E hE x⟩⟩)⟩⟩
  simp [agree, ev_sum, ev_map]
end PolyMultLevels
