import PolyMultipliers.UniqueDecodingFolds
import PolyMultipliers.CurveAgreement
/-! The direct test as a unique-decoding test on short agreement sets. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F O R : Type} [Field B] [Field F] [Algebra B F] [Fintype R] {Dom : Finset B}

variable {a k e n : ℕ} {y : O → R → F} {π π' : Proto O} {v : R → MvPolynomial (Fin n) F}
  {good : O → Prop} {S T : Finset Dom} {U : R → Dom → B}

theorem Folds.rbr (h : Folds a y π π' n v) (hg : π.RBR good) : π'.RBR good := by
  induction h with
  | done o => exact hg
  | send _ ih => exact fun m => ih m (hg m)
  | other _ ih => exact hg.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc)⟩
  | fold δ _ _ ih => exact hg.imp fun bad hb =>
      ⟨hb.1.trans (NNReal.coe_le_coe.2 le_self_add), fun c hc => ih c (hb.2 c hc)⟩

lemma coeff_subst {p : MvPolynomial (Fin (n + 1)) F} {δ : ℕ} (h : p.degreeOf 0 ≤ δ) (ξ : F)
    (m : Fin n →₀ ℕ) : (MvPolynomial.aeval (Fin.cons (.C ξ) .X) p : MvPolynomial (Fin n) F).coeff m =
      ∑ l : Fin (δ + 1), ξ ^ (l : ℕ) * p.coeff (m.cons l) := by
  have e : (MvPolynomial.aeval (Fin.cons (.C ξ) .X) p : MvPolynomial (Fin n) F) =
      (MvPolynomial.finSuccEquiv F n p).eval (.C ξ) := by
    clear h
    induction p using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.finSuccEquiv_apply]
    | add p q hp hq => rw [map_add, map_add, eval_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, eval_mul, hp]
      refine Fin.cases ?_ (fun i => ?_) i <;>
        simp [MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  rw [e, eval_eq_sum_range' (n := δ + 1) (by rw [MvPolynomial.natDegree_finSuccEquiv]; omega),
    sum_range, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← map_pow, mul_comm, MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff]

/-- the words of the coefficients of `∑ v_i U_i` -/
noncomputable def coeffWords (v : R → MvPolynomial (Fin n) F) (U : R → Dom → B) :
    (Fin n →₀ ℕ) → Dom → F := fun m x => ∑ i, (v i).coeff m * algebraMap B F (U i x)

theorem Folds.fits (h : Folds a y π π' n v) (hg : π.RBR good) (ha : #S ≤ a) (hS : k + 2 * e ≤ #S) :
    π'.RBR fun o => good o ∧ ∀ T ⊆ S, #S ≤ #T + e → ∀ h : F[X], h.degree < k →
      (∀ x ∈ T, ev h x = ∑ i, y o i * algebraMap B F (U i x)) → coeffWords v U ∈ RS k T := by
  induction h with
  | done o => exact ⟨hg, fun T _ _ h hk hT => ⟨fun _ => h, fun m => ⟨hk, fun x hx => by
      simp [coeffWords, hT x hx, Subsingleton.elim m 0]⟩⟩⟩
  | send _ ih => exact fun m => ih m (hg m)
  | other _ ih => exact hg.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc)⟩
  | @fold ε Al next next' n v δ hδ _ ih =>
    obtain ⟨bad, b1, b2⟩ := hg
    obtain ⟨bad', c1, c2⟩ := curves (k := k)
      (fun (l : Fin (δ + 1)) (m : Fin n →₀ ℕ) => coeffWords v U (m.cons l)) hS
    refine ⟨fun ξ => bad ξ ∨ ξ.1 ∈ bad', (Pr_or_le _ _).trans ?_, fun ξ hξ =>
      (ih ξ (b2 ξ fun h => hξ (Or.inl h))).mono fun o ho => ⟨ho.1, fun T hT hc h hk hh => ?_⟩⟩
    · rw [Pr_mem]
      push_cast
      gcongr
      exact_mod_cast (card_le_card inter_subset_right).trans (c1.trans (Nat.mul_le_mul_right _ ha))
    · have := c2 ξ (fun h => hξ (Or.inr h)) T hT hc (by
        convert ho.2 T hT hc h hk hh using 1
        funext m x
        simp only [coeffWords, coeff_subst (hδ _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_sum, sum_mul, mul_assoc]
        exact sum_comm)
      choose P hP using this
      have : ∀ m : Fin (n + 1) →₀ ℕ, ∃ Q : F[X], Q.degree < k ∧
          ∀ x ∈ T, coeffWords v U m x = ev Q x := fun m => by
        by_cases hm : m 0 < δ + 1
        · exact ⟨_, by simpa only [Finsupp.cons_tail] using hP ⟨m 0, hm⟩ m.tail⟩
        · refine ⟨0, by simp, fun x _ => ?_⟩
          refine (sum_eq_zero fun i _ => mul_eq_zero_of_left (by_contra fun h0 => hm ?_) _).trans
            (ev_zero x).symm
          exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0
            (MvPolynomial.mem_support_iff.2 h0)).trans (hδ i))
      choose Q hQ using this
      exact ⟨Q, hQ⟩

lemma rows_fit (hv : LinearIndependent B v) (h : coeffWords v U ∈ RS k T) :
    ∃ f : Table B R k, ∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U i x := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 hv)
  let Ms := univ.biUnion fun i => (v i).support
  choose p p1 p2 using fun i m => exists_coeff_map (Dom := Dom)
    (Finsupp.lapply i ∘ₗ g ∘ₗ (MvPolynomial.monomial m).restrictScalars B) (hP m).1
  refine ⟨fun i => ⟨∑ m ∈ Ms, p i m, mem_degreeLT.2 (deg_sum_lt _ fun m _ => p1 i m)⟩,
    fun i x hx => ?_⟩
  have e : ∑ m ∈ Ms, MvPolynomial.monomial m (ev (P m) x) =
      Finsupp.linearCombination B v ((Finsupp.linearEquivFunOnFinite B B R).symm fun j => U j x) := by
    ext m
    rw [Finsupp.linearCombination_eq_fintype_linearCombination_apply, Fintype.linearCombination_apply]
    have : (∑ j, U j x • v j).coeff m = coeffWords v U m x := by
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, coeffWords]
      simp only [Algebra.smul_def, mul_comm]
    simp only [MvPolynomial.coeff_sum (X := Fin n →₀ ℕ), MvPolynomial.coeff_monomial, sum_ite_eq',
      this, ← (hP m).2 x hx]
    refine ite_eq_left_iff.2 fun hm => (sum_eq_zero fun j _ => mul_eq_zero_of_left
      (by_contra fun h0 => hm (mem_biUnion.2 ⟨j, mem_univ _, MvPolynomial.mem_support_iff.2 h0⟩)) _).symm
  have e2 := LinearMap.congr_fun hg ((Finsupp.linearEquivFunOnFinite B B R).symm fun j => U j x)
  rw [LinearMap.comp_apply, ← e, map_sum] at e2
  simpa [ev_sum, p2] using congrArg (· i) e2

theorem FoldsAfter.rbr (h : FoldsAfter B a y π π') (hg : π.RBR good) : π'.RBR good := by
  induction h with
  | start _ h => exact h.rbr hg
  | send _ ih => exact fun m => ih m (hg m)
  | coin _ ih => exact hg.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc)⟩

theorem FoldsAfter.fits (h : FoldsAfter B a y π π') (hg : π.RBR good) (ha : #S ≤ a)
    (hS : k + 2 * e ≤ #S) : π'.RBR fun o => good o ∧ ∀ T ⊆ S, #S ≤ #T + e → ∀ h : F[X], h.degree < k →
      (∀ x ∈ T, ev h x = ∑ i, y o i * algebraMap B F (U i x)) →
      ∃ f : Table B R k, ∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U i x := by
  induction h with
  | start hv h => exact (h.fits hg ha hS).mono fun o ho =>
      ⟨ho.1, fun T a b g c d => rows_fit hv (ho.2 T a b g c d)⟩
  | send _ ih => exact fun m => ih m (hg m)
  | coin _ ih => exact hg.imp fun bad hb => ⟨hb.1, fun c hc => ih c (hb.2 c hc)⟩

theorem half_core {Adm : O → Set F[X]} {Rel : Table B R k → Prop} (h : FoldsAfter B a y π π')
    (s1 : S1 Rel π y Adm) (ha : #S ≤ a) (hS : k + 2 * e ≤ #S)
    (hw : ¬ ∃ w ∈ decode k e U S, Rel w) : π'.RBR fun o => ∀ h ∈ Adm o, h.degree < k →
      #{x ∈ S | ev h x = ∑ i, y o i * algebraMap B F (U i x)} + e < #S := by
  have : π.RBR fun o => ∀ f ∈ decode k e U S, fold (y o) (fun j => (f j : B[X])) ∉ Adm o := by
    cases hd : decode k e U S with
    | none => exact Proto.rbr_of_forall (fun _ _ h => nomatch h) _
    | some f => exact (s1 f fun hr => hw ⟨f, hd, hr⟩).mono fun o ho g hg => Option.some_inj.1 hg ▸ ho
  refine (h.fits (U := U) this ha hS).mono fun o ho g hg hk => not_le.1 fun hc => ?_
  obtain ⟨f, hf⟩ := ho.2 _ (filter_subset _ _) hc g hk fun x hx => (mem_filter.1 hx).2
  refine ho.1 f ((decode_eq hS).2 fun i => ?_) ?_
  · have := card_sdiff_add_card_eq_card
      (filter_subset (fun x => ev g x = ∑ i, y o i * algebraMap B F (U i x)) S)
    refine le_trans (card_le_card (t := S \ {x ∈ S | ev g x = ∑ i, y o i * algebraMap B F (U i x)})
      fun x hx => ?_) (by omega)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_sdiff.2 ⟨h1, fun h => h2 (hf i x h)⟩
  · convert hg
    rw [← sub_eq_zero]
    refine eq_zero_of_ev (deg_lt_mono (deg_sub_lt (fold_deg _ fun j => mem_degreeLT.1 (f j).2) hk)
      (show k ≤ #{x ∈ S | ev g x = ∑ i, y o i * algebraMap B F (U i x)} by omega)) fun x hx => ?_
    simp [fold, ev_sum, ev_map, hf _ x hx, (mem_filter.1 hx).2]

variable {K W M Ch Q St : Type} [Field K] [Algebra B K] [Fintype W] [Fintype M] [Fintype Ch]
  [Fintype Q] {s N r As : ℕ} {ε₁ εq : ℝ≥0} {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom}
  {π π' : Ch → St → Proto O} {Adm : O → Set F[X]}

theorem half_common {Off : Set (Fin s → M → Dom → K)} {y : O → W × M → F}
    {Rel : St → Table B (W × M) k → Prop}
    (A : Solver k r Dom W M) (pr : Projection B k) (hk : 0 < k)
    (h1 : FirstRound Off z N As (CommonDenom k r) ε₁) (s1 : ∀ χ st, S1 (Rel st) (π χ st) y Adm)
    (hP : ∀ χ st, FoldsAfter B (As - 1) y (π χ st) (π' χ st))
    (hq : LastRound pts (max (k + r) ((As + k) / 2) - 1) εq) :
    (compile Off ε₁ z N (fun χ st => direct (π' χ st) y Adm k) εq pts fun U S =>
      if As ≤ #S then some fun i => pr.pr (A.fracs U S i)
      else decode k ((#S - k) / 2) (fun i => U i.1 i.2) S).Knowledge Rel := by
  refine fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_core hq (not_not.1 hχ)
    fun st S hS hc hw => ?_⟩
  split_ifs at hw with hA
  · have hF := A.spec _ S (hc hA)
    exact (direct_projected hk (by omega) pr (fun f hf => (hP χ st).rbr (s1 χ st f hf)) _ hF.isFr
      hw).mono fun _ ho => State.few_of_fracs hF ho
  · refine direct_few ((half_core (hP χ st) (s1 χ st) (by omega) (by omega) hw).mono
      fun o ho h hh hk => ?_)
    have := ho h hh hk
    omega

theorem half_each {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra B Ω] [IsScalarTower B F Ω]
    {Off : Set (Fin s → Unit → Dom → K)} {y : O → W × Unit → F}
    {Rel : St → Table B (W × Unit) k → Prop}
    (hA : k + 2 * r ≤ As) (h1 : FirstRound Off z N As (EachDenom Ω k r) ε₁)
    (s1 : ∀ χ st, S1 (Rel st) (π χ st) y Adm)
    (hP : ∀ χ st, FoldsAfter B #Dom y (π χ st) (π' χ st))
    (hq : LastRound pts (max (k + r) ((As + k) / 2) - 1) εq) :
    (compile Off ε₁ z N (fun χ st => direct (π' χ st) y Adm k) εq pts fun U S =>
      decode k (if As ≤ #S then r else (#S - k) / 2) (fun i => U i.1 i.2) S).Knowledge Rel := by
  refine fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_core hq (not_not.1 hχ)
    fun st S hS hc hw => direct_few ((half_core (hP χ st) (s1 χ st)
      ((card_le_univ S).trans_eq (Fintype.card_coe _)) (by split_ifs <;> omega) hw).mono
      fun o ho h hh hk => ?_)⟩
  have h2 := ho h hh hk
  split_ifs at h2 with hS'
  swap
  · omega
  by_contra h3
  obtain ⟨D, P, hF⟩ := hc hS' fun i => algebraMap F Ω (y o (i, ()))
  have h4 := card_filter_add_card_filter_not (s := S)
    fun x => ev h x = ∑ i, y o i * algebraMap B F (U.2 i.1 i.2 x)
  have e : #{x ∈ S | ∃ c : Unit, ev (h.map (algebraMap F Ω)) x ≠
      ∑ i, algebraMap F Ω (y o (i, ())) * algebraMap B Ω (U.2 i c x)} =
      #{x ∈ S | ¬ ev h x = ∑ i, y o i * algebraMap B F (U.2 i.1 i.2 x)} := by
    congr 1
    refine filter_congr fun x _ => ?_
    simp only [Unique.exists_iff, ev_map, IsScalarTower.algebraMap_apply B F Ω, ← map_mul, ← map_sum,
      Ne, (algebraMap F Ω).injective.eq_iff]
    simp [Fintype.sum_prod_type]
  have h5 := hF.eq_mul (f := fun _ => h.map (algebraMap F Ω)) (fun _ => by rwa [degree_map]) (by
    convert (congrArg (· + (k + r)) e).trans_le (show _ ≤ #S by omega))
  have h6 := (h5 ▸ hF).errors_le
  have h7 : _ ≤ r := e.symm.trans_le (by convert h6)
  omega
end PolyMultLevels
