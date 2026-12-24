import ShiftedNormRelations
import AlgebraicCore
import StratifiedQueries

/-! The proximity bound and the rational opening composed: knowledge soundness of the interactive oracle proof against an adaptive prover,
with the PIOP and descent steps and the query distribution as abstract parameters. -/
open Polynomial Finset

namespace ComposedSoundness

open Classical in
/-- probability under the uniform distribution -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : ℚ :=
  ((univ.filter p).card : ℚ) / Fintype.card Ω

lemma mf {α : Type*} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p i s) : p a := (mem_filter.1 h).2

lemma Pr_nonneg {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : 0 ≤ Pr p := by
  unfold Pr; positivity

lemma Pr_le_one {Ω : Type*} [Fintype Ω] (p : Ω → Prop) : Pr p ≤ 1 := by
  classical
  unfold Pr
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast card_le_univ _

lemma Pr_mono {Ω : Type*} [Fintype Ω] {p p' : Ω → Prop} (h : ∀ ω, p ω → p' ω) : Pr p ≤ Pr p' := by
  classical
  unfold Pr
  gcongr
  exact h _

lemma Pr_false {Ω : Type*} [Fintype Ω] {p : Ω → Prop} (h : ∀ ω, ¬ p ω) : Pr p = 0 := by
  simp [Pr, h]

lemma Pr_step {A B : Type*} [Fintype A] [Fintype B] (bad : A → Prop) (p : A × B → Prop)
    {δ ε : ℚ} (hε : 0 ≤ ε) (hb : Pr bad ≤ δ) (h : ∀ a, ¬ bad a → Pr (fun b => p (a, b)) ≤ ε) :
    Pr p ≤ δ + ε := by
  classical
  refine le_trans ?_ (add_le_add hb le_rfl)
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [Pr_false (fun ω => isEmptyElim ω.1)]; exact add_nonneg (Pr_nonneg _) hε
  have hA' : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have e1 : Pr p = (∑ a, Pr (fun b => p (a, b))) / Fintype.card A := by
    simp only [Pr, card_filter, Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div]
    push_cast
    rw [div_div, mul_comm]
  have e2 : ∑ a, Pr (fun b => p (a, b)) ≤ ∑ a, ((if bad a then 1 else 0) + ε) :=
    sum_le_sum fun a _ => by
      split_ifs with ha
      · exact (Pr_le_one _).trans (by linarith)
      · simpa using h a ha
  rw [e1, div_le_iff₀ hA']
  refine e2.trans (le_of_eq ?_)
  rw [sum_add_distrib, Pr, card_filter]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  push_cast
  field_simp

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G]
variable {ι R J : Type*} [Fintype ι] [Fintype R] [DecidableEq R] [Fintype J]

omit [Fintype K] in
/-- outside probability pinError over c, EVERY response z1 leaves a state to which core applies -/
theorem pin (x : ι → F) (v : ι → R → F) (κ e s0 : ℕ) (he : 1 ≤ e) :
    Pr (fun c : R → Fin e → G => ∃ z : Fin (κ + e) → G,
      ¬ RationalOpening.PinGood κ e s0 x v (LigeroProximity.agree x v c z)) ≤
    LigeroProximity.pinError (Fintype.card ι) (Fintype.card R) (κ + 1) e s0 (Fintype.card G) := by
  classical
  refine le_trans ?_ (LigeroProximity.bad_challenge_le (G := G) x v (κ + 1) e s0 (by omega) he)
  unfold Pr
  gcongr
  intro c hc
  obtain ⟨z, hz⟩ := mf hc
  refine mem_filter.2 ⟨mem_univ _, z, ?_, fun h => hz (Or.inr h)⟩
  have : ¬ RationalOpening.nx x (LigeroProximity.agree x v c z) ≤ κ + e + s0 := fun h => hz (Or.inl h)
  rw [show κ + 1 + e - 1 + s0 = κ + e + s0 by omega]
  exact not_le.1 this

/-- Specification of the extractor's output s on the agreement set E: if the linear system for
(p,g) has a solution, take ANY solution (p,g), divide out the gcd h, evaluate g'/p' at the ζ_j
(x/0 = 0); otherwise output anything.  It does not mention the relation or the statement. -/
def IsExt (κ s0 : ℕ) (x : ι → F) (v : ι → R → F) (ζ : J → K) (E : Finset ι) (s : R → J → K) :
    Prop :=
  (∃ p g, RationalOpening.Explained κ s0 x v E p g) → ∃ (h p' : F[X]) (g' : R → F[X]),
    RationalOpening.Explained κ s0 x v E (h * p') (fun i => h * g' i) ∧
    (∀ a : K, aeval a p' = 0 → (fun i => aeval a (g' i)) ≠ 0) ∧
    s = fun i j => aeval (ζ j) (g' i) / aeval (ζ j) p'

omit [Fintype F] [Fintype K] [Fintype ι] [DecidableEq R] [Fintype J] in
theorem ext_exists (κ s0 : ℕ) (x : ι → F) (v : ι → R → F) (ζ : J → K) (E : Finset ι) :
    ∃ s, IsExt κ s0 x v ζ E s := by
  by_cases H : ∃ p g, RationalOpening.Explained κ s0 x v E p g
  · obtain ⟨p, g, H⟩ := H
    obtain ⟨h, p', g', -, hp, hg, hc⟩ := RationalOpening.gcd_reduce (K := K) H.1 g
    exact ⟨_, fun _ => ⟨h, p', g', by rw [← hp, ← funext hg]; exact H, hc, rfl⟩⟩
  · exact ⟨0, fun h => absurd h H⟩

omit [Fintype F] [Fintype ι] [DecidableEq R] in
/-- round-by-round form of the final extraction steps for the explicit extractor -/
theorem rbr_ext {Ω : Type*} [Fintype Ω] {ψ0 : Ω → R → J → K} (hK : RationalOpening.Killer ψ0)
    {κ e s0 : ℕ} (he : e ≤ κ) {x : ι → F} {v : ι → R → F} {E : Finset ι}
    (H : RationalOpening.PinGood κ e s0 x v E) (ζ : J → K) (s : R → J → K) (hs : IsExt κ s0 x v ζ E s) :
    ∃ B : Finset Ω, B.card * Fintype.card K ≤ Fintype.card Ω ∧
      ∀ (ψ' : R → J → K) (y' : K), RationalOpening.pair ψ' s ≠ y' → ∀ ω ∉ B, ∀ y0 : K, ∃ γ0 : K, ∀ γ ≠ γ0,
        ∀ (hat : R → F[X]) (z : F[X]), (∀ i, (hat i).natDegree ≤ κ) →
          (∀ i j, aeval (ζ j) (hat i) = ψ' i j + γ * ψ0 ω i j) → z.natDegree ≤ 2 * κ →
          ∑ j, aeval (ζ j) z = y' + γ * y0 → RationalOpening.nx x (RationalOpening.pass x v E hat z) ≤ 2 * κ + s0 := by
  classical
  rcases H with H | H
  · refine ⟨∅, by simp, fun _ _ _ _ _ _ => ⟨0, fun _ _ hat z _ _ _ _ => ?_⟩⟩
    have : RationalOpening.nx x (RationalOpening.pass x v E hat z) ≤ RationalOpening.nx x E :=
      card_le_card (image_subset_image (filter_subset _ _))
    omega
  obtain ⟨h, p', g', H, hc, rfl⟩ := hs H
  have key : ∀ (hat : R → F[X]) (z : F[X]), (∀ i, (hat i).natDegree ≤ κ) → z.natDegree ≤ 2 * κ →
      RationalOpening.nx x (RationalOpening.pass x v E hat z) ≤ 2 * κ + s0 ∨ p' * z = ∑ i, hat i * g' i :=
    fun hat z hh hz => (RationalOpening.T_zero_or_few H hh hz).symm.imp_right
      (RationalOpening.T_cancel (left_ne_zero_of_mul H.1))
  by_cases hz : ∀ j, aeval (ζ j) p' ≠ 0
  · refine ⟨∅, by simp, fun ψ' y' hy ω _ y0 => ?_⟩
    obtain ⟨γ0, h0⟩ := RationalOpening.batch_false_claim hy (ψ0 ω) y0
    refine ⟨γ0, fun γ hγ hat z hh hψ hd hsum => (key hat z hh hd).resolve_right fun h => ?_⟩
    exact hγ (h0 γ ((RationalOpening.pole_free_relation hψ hz h).symm.trans hsum))
  · push Not at hz
    obtain ⟨j, hj⟩ := hz
    refine ⟨_, hK j _ (hc _ hj), fun ψ' y' _ ω hω y0 => ?_⟩
    obtain ⟨γ0, h0⟩ := RationalOpening.batch_pole_killer (a := fun i => ψ' i j) (u := fun i => ψ0 ω i j)
      (w := fun i => aeval (ζ j) (g' i)) (by simpa using hω)
    exact ⟨γ0, fun γ hγ hat z hh hψ hd _ => (key hat z hh hd).resolve_right fun h =>
      hγ (h0 γ (RationalOpening.pole_kills_inner (ψ := fun i j => ψ' i j + γ * ψ0 ω i j) hψ hj h))⟩

/-- **Knowledge soundness of the interactive oracle proof** (k = κ+1).
The committed points (x,v) are arbitrary and x may repeat, so a commitment may offer several columns at one x; a query
is an x-value and the prover may answer it with any committed point over that x.
Ext is any function meeting IsExt: it reads only the points, c and z1.  Θ is the randomness of the PIOP and descent steps, which for an adaptive prover
pass their own checks (okP) and output a claim (ψ', y') that is true of a fixed non-witness with probability at most εP.
Qs is the query randomness, landing in a fixed set of a = 2k-2+s0 x-values w.p. at most εQ. -/
theorem rot_sound {Θ Ω Qs : Type*} [Fintype Θ] [Fintype Ω] [Nonempty Ω] [Fintype Qs]
    (x : ι → F) (v : ι → R → F) (κ e s0 : ℕ) (he : 1 ≤ e) (hek : e ≤ κ) (ζ : J → K)
    (ψ0 : Ω → R → J → K) (hK : RationalOpening.Killer ψ0)
    (hat : (R → J → K) → R → F[X]) (hdeg : ∀ ψ i, (hat ψ i).natDegree ≤ κ)
    (hval : ∀ ψ i j, aeval (ζ j) (hat ψ i) = ψ i j)
    (pos : Qs → Finset F) (εQ : ℚ)
    (hQ : ∀ A : Finset F, A.card ≤ 2 * κ + s0 → Pr (fun q => pos q ⊆ A) ≤ εQ)
    (Ext : (R → Fin e → G) → (Fin (κ + e) → G) → (R → J → K))
    (hExt : ∀ c z, IsExt κ s0 x v ζ (LigeroProximity.agree x v c z) (Ext c z)) :
      ∀ (Wit : (R → J → K) → Prop) (εP : ℚ)
        (z1 : (R → Fin e → G) → Fin (κ + e) → G)
        (ψ' : (R → Fin e → G) → Θ → R → J → K) (y' : (R → Fin e → G) → Θ → K)
        (okP : (R → Fin e → G) → Θ → Prop)
        (y0 : (R → Fin e → G) → Θ → Ω → K) (z2 : (R → Fin e → G) → Θ → Ω → K → F[X]),
        0 ≤ εP →
        (∀ c s, ¬ Wit s → Pr (fun θ => okP c θ ∧ RationalOpening.pair (ψ' c θ) s = y' c θ) ≤ εP) →
        Pr (fun (⟨c, θ, ω, γ, q⟩ : (R → Fin e → G) × Θ × Ω × K × Qs) =>
          ¬ Wit (Ext c (z1 c)) ∧ okP c θ ∧
          (z2 c θ ω γ).natDegree ≤ 2 * κ ∧
          ∑ j, aeval (ζ j) (z2 c θ ω γ) = y' c θ + γ * y0 c θ ω ∧
          ∀ a ∈ pos q, ∃ s, x s = a ∧
            ∑ t : Fin (κ + e), x s ^ (t : ℕ) • z1 c t =
              ∑ i, v s i • ∑ t : Fin e, x s ^ (t : ℕ) • c i t ∧
            (z2 c θ ω γ).eval (x s) =
              ∑ i, (hat (fun i j => ψ' c θ i j + γ * ψ0 ω i j) i).eval (x s) * v s i)
        ≤ LigeroProximity.pinError (Fintype.card ι) (Fintype.card R) (κ + 1) e s0 (Fintype.card G) +
          (εP + (1 / Fintype.card K + (1 / Fintype.card K + εQ))) := by
  classical
  have H := fun (c : R → Fin e → G) (z : Fin (κ + e) → G)
    (h : RationalOpening.PinGood κ e s0 x v (LigeroProximity.agree x v c z)) => rbr_ext hK hek h ζ _ (hExt c z)
  choose! B hB hs using H
  intro Wit εP z1 ψ' y' okP y0 z2 hP0 hP
  have hQ0 : 0 ≤ εQ := (Pr_nonneg _).trans (hQ ∅ (by simp))
  have hK0 : (0 : ℚ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hΩ0 : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  refine Pr_step _ _ (by positivity) (pin (G := G) x v κ e s0 he) fun c hc => ?_
  have hg : RationalOpening.PinGood κ e s0 x v (LigeroProximity.agree x v c (z1 c)) := by
    by_contra h; exact hc ⟨_, h⟩
  by_cases hw : Wit (Ext c (z1 c))
  · rw [Pr_false (fun ω h => h.1 hw)]; positivity
  refine Pr_step _ _ (by positivity) (hP c _ hw) fun θ hθ => ?_
  by_cases hok : okP c θ
  swap
  · rw [Pr_false (fun ω h => hok h.2.1)]; positivity
  replace hθ := fun h => hθ ⟨hok, h⟩
  refine Pr_step (· ∈ B c (z1 c)) _ (by positivity) ?_ fun ω hω => ?_
  · unfold Pr
    rw [div_le_div_iff₀ hΩ0 hK0, one_mul]
    have := hB c _ hg
    simp only [filter_mem_eq_inter, univ_inter]
    exact_mod_cast this
  obtain ⟨γ0, h0⟩ := hs c _ hg _ _ hθ ω hω (y0 c θ ω)
  refine Pr_step (· = γ0) _ hQ0 ?_ fun γ hγ => ?_
  · unfold Pr
    gcongr
    exact_mod_cast card_le_one.2 fun a ha b hb => by
      have h1 := mf ha
      have h2 := mf hb
      exact Eq.trans h1 (Eq.symm h2)
  by_cases hz : (z2 c θ ω γ).natDegree ≤ 2 * κ ∧
      ∑ j, aeval (ζ j) (z2 c θ ω γ) = y' c θ + γ * y0 c θ ω
  · refine le_trans (Pr_mono ?_) (hQ _ (h0 γ hγ _ _ (hdeg _) (hval _) hz.1 hz.2))
    intro q hq a ha
    obtain ⟨t, h1, h2, h3⟩ := hq.2.2.2.2 a ha
    exact mem_image.2 ⟨t, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h2⟩, h3⟩, h1⟩
  · rw [Pr_false (fun q h => hz ⟨h.2.2.1, h.2.2.2.1⟩)]; exact hQ0

omit [Field F] [Fintype F] in
/-- instance of hQ: q distinct uniform positions of a domain Dom -/
theorem hQ_distinct (Dom : Finset F) (q a : ℕ) (A : Finset F) (hA : A.card ≤ a) :
    Pr (fun Q : powersetCard q Dom => Q.1 ⊆ A) ≤ (a.choose q : ℚ) / Dom.card.choose q := by
  classical
  unfold Pr
  rw [Fintype.card_coe, card_powersetCard]
  gcongr
  refine le_trans ?_ (Nat.choose_le_choose q hA)
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (fun Q => Q.1) (fun Q hQ => ?_) (fun _ _ _ _ h => Subtype.ext h)
  have h := mf (mem_coe.1 hQ)
  exact mem_coe.2 (mem_powersetCard.2 ⟨h, (mem_powersetCard.1 Q.2).2⟩)

omit [Fintype F] [DecidableEq R] in
/-- completeness of the proximity test: the honest response z1 = Σ c_i f_i has degree < k+e-1 and agrees everywhere -/
theorem pin_complete {G' : Type*} [Field G'] [Algebra F G'] (x : ι → F) (f : R → F[X]) (k e : ℕ)
    (hf : ∀ i, f i ∈ degreeLT F k) (c : R → G'[X]) (hc : ∀ i, c i ∈ degreeLT G' e) :
    (∑ i, c i * (f i).map (algebraMap F G')) ∈ degreeLT G' (k + e - 1) ∧
    LigeroProximity.agreeP x (fun s i => (f i).eval (x s)) c (∑ i, c i * (f i).map (algebraMap F G')) = univ := by
  constructor
  · refine Submodule.sum_mem _ fun i _ => ?_
    have h1 := mem_degreeLT.1 (hf i)
    have h2 := mem_degreeLT.1 (hc i)
    by_cases a : c i = 0
    · simp [a]
    by_cases b : f i = 0
    · simp [b]
    rw [← natDegree_lt_iff_degree_lt b] at h1
    rw [← natDegree_lt_iff_degree_lt a] at h2
    refine mem_degreeLT.2 (degree_le_natDegree.trans_lt ?_)
    have := natDegree_mul_le (p := c i) (q := (f i).map (algebraMap F G'))
    rw [natDegree_map] at this
    exact_mod_cast (by omega : _ < k + e - 1)
  · ext s; simp [LigeroProximity.agreeP, eval_finsetSum, eval_map_algebraMap, aeval_algebraMap_apply]

omit [Field F] [Fintype F] in
/-- instance of hQ: one uniform position in each of q pairwise disjoint strata -/
theorem hQ_strata [DecidableEq F] {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → Finset F)
    (hD : Pairwise fun i j => Disjoint (D i) (D j)) (a : ℕ) (A : Finset F) (hA : A.card ≤ a) :
    Pr (fun f : Fintype.piFinset D => univ.image f.1 ⊆ A) ≤
      ((a : ℚ) / Fintype.card σ) ^ Fintype.card σ / ∏ i, ((D i).card : ℚ) := by
  have h := LayeredSumcheck.StratifiedQueries.unequal D hD A a hA
  have h' : (((Fintype.piFinset D).filter fun f => ∀ i, f i ∈ A).card : ℚ) /
      (Fintype.piFinset D).card ≤
      ((a : ℚ) / Fintype.card σ) ^ Fintype.card σ / ∏ i, ((D i).card : ℚ) := by
    rw [← Rat.cast_le (K := ℝ)]; push_cast; exact h
  refine le_trans ?_ h'
  unfold Pr
  rw [Fintype.card_coe]
  gcongr
  refine card_le_card_of_injOn (fun f => f.1) (fun f hf => ?_) (fun _ _ _ _ h => Subtype.ext h)
  have h := mf (mem_coe.1 hf)
  exact mem_coe.2 (mem_filter.2 ⟨f.2, fun i => h (mem_image.2 ⟨i, mem_univ _, rfl⟩)⟩)

end ComposedSoundness
#print axioms ComposedSoundness.pin
#print axioms ComposedSoundness.ext_exists
#print axioms ComposedSoundness.rbr_ext
#print axioms ComposedSoundness.rot_sound
#print axioms ComposedSoundness.hQ_distinct
#print axioms ComposedSoundness.hQ_strata
#print axioms ComposedSoundness.pin_complete
