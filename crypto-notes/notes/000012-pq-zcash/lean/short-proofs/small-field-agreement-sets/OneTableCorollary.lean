import OneTableLemma
/-! The one-table corollary for c = 3, d_0 = 2. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F K I W R Ch Q St O O₁ O₂ : Type} [Field B] [Field F] [Field K] [Algebra B F] [Algebra B K]
  [Finite B] [Fintype I] [Nonempty I] [Fintype W] [Fintype R] [Fintype Ch] [Fintype Q]
  {μ H : ℕ} (σ : Split B B I μ) {Dom : Finset B}

/-- the row rounds on a family of sets -/
lemma fits_many {a a' k e n : ℕ} {y : O → R → F} {π π' : Proto O} {v : R → MvPolynomial (Fin n) F}
    {good : O → Prop} (U : R → Dom → B) (L : Finset (Finset Dom)) (h : Folds a y π π' n v) (hg : π.RBR good)
    (ha : #L * a' ≤ a) (hL : ∀ S ∈ L, #S ≤ a' ∧ k + 2 * e ≤ #S) : π'.RBR fun o => good o ∧ ∀ S ∈ L,
    ∀ T ⊆ S, #S ≤ #T + e → ∀ h : F[X], h.degree < k →
      (∀ x ∈ T, ev h x = ∑ i, y o i * algebraMap B F (U i x)) → coeffWords v U ∈ RS k T := by
  refine (Folds.inv (fun n u => ∀ S ∈ L, ∀ T ⊆ S, #S ≤ #T + e → coeffWords u U ∈ RS k T →
    coeffWords v U ∈ RS k T) (fun n u δ hδ hi => ?_) h hg fun _ _ _ _ _ => id).mono fun o ho => ⟨ho.1,
      fun S a T b c h hk hT => ho.2 S a T b c ⟨fun _ => h, fun m => ⟨hk, fun x hx => by
        simp [coeffWords, hT x hx, Subsingleton.elim m 0]⟩⟩⟩
  choose! bad c1 c2 using fun S (hS : S ∈ L) => curves (k := k)
    (fun (l : Fin (δ + 1)) (m : Fin n →₀ ℕ) => coeffWords u U (m.cons l)) (hL S hS).2
  refine ⟨L.biUnion bad, (card_biUnion_le_card_mul _ _ (a' * δ) fun S hS => (c1 S hS).trans
    (Nat.mul_le_mul_right _ (hL S hS).1)).trans (by rw [← mul_assoc]; gcongr),
    fun ξ hξ S hS T hT hc h => hi S hS T hT hc ?_⟩
  have := c2 S hS ξ (fun h => hξ (mem_biUnion.2 ⟨S, hS, h⟩)) T hT hc (by
    convert h using 1
    funext m x
    simp only [coeffWords, coeff_subst (hδ _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_sum, sum_mul, mul_assoc]
    exact sum_comm)
  choose P hP using this
  have : ∀ m : Fin (n + 1) →₀ ℕ, ∃ Q : F[X], Q.degree < k ∧
      ∀ x ∈ T, coeffWords u U m x = ev Q x := fun m => by
    by_cases hm : m 0 < δ + 1
    · exact ⟨_, by simpa only [Finsupp.cons_tail] using hP ⟨m 0, hm⟩ m.tail⟩
    · refine ⟨0, by simp, fun x _ => ?_⟩
      refine (sum_eq_zero fun i _ => mul_eq_zero_of_left (by_contra fun h0 => hm ?_) _).trans
        (ev_zero x).symm
      exact Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0
        (MvPolynomial.mem_support_iff.2 h0)).trans (hδ i))
  choose Q hQ using this
  exact ⟨Q, hQ⟩

lemma two {s : Dom → F} {S : Finset Dom} (hS : S.Nonempty) {Δ : F[X]} (h0 : Δ ≠ 0) (h2 : Δ.natDegree ≤ 2) :
    ∃ q ∈ S ×ˢ S, ∀ x ∈ S, Δ.eval (s x) = 0 → ((X - C (s q.1)) * (X - C (s q.2))).eval (s x) = 0 := by
  by_contra! h
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff, sub_ne_zero] at h
  obtain ⟨x0, a0⟩ := hS
  obtain ⟨x1, a1, b1, -⟩ := h (x0, x0) (mk_mem_product a0 a0)
  obtain ⟨x2, a2, b2, c2, -⟩ := h (x1, x1) (mk_mem_product a1 a1)
  obtain ⟨x3, a3, b3, c3, d3⟩ := h (x1, x2) (mk_mem_product a1 a2)
  refine h0 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero Δ (f := ![s x1, s x2, s x3]) (fun i j => ?_)
    (fun i => by fin_cases i <;> assumption) (by simp; omega))
  fin_cases i <;> fin_cases j <;> simp [c2, c3, d3, c2.symm, c3.symm, d3.symm]

/-- on short sets: a table that agrees with all rows on n₁ points -/
noncomputable def extract1 {r : ℕ} (A : Solver (μ * H) r Dom W Unit) (pr : Projection B H) (As n₁ : ℕ)
    (U : W → Unit → Dom → B) (S : Finset Dom) : Option (Table B ((W × Unit) × I) H) :=
  if As ≤ #S then some fun j => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)
  else if h : ∃ f : Table B (W × Unit) (μ * H), n₁ ≤ #(S ∩ Agr U f) then some (toT σ h.choose) else none

/-- **One-table corollary**: k₃ = k + 2μ, with the error ε of `one_table` and (A-1)³ bad values per degree in a row round -/
theorem one_table_soundness {N r As Θ Lζ a r' : ℕ} {ε₁ ε εq : ℝ≥0} {z : Ch → Fin 1 → W → K[X]}
    {pts : Q → Set Dom} {Z : Finset F} {π₁ π₁' : St → Proto O₁} {π₂ π₂' : St → O₁ → Proto O₂}
    {y₁ : O₁ → W × Unit → F} {y₂ : O₂ → I → F} {Adm : O₁ × O₂ → Set F[X]}
    {Rel : St → Table B ((W × Unit) × I) H → Prop}
    (A : Solver (μ * H) r Dom W Unit) (pr : Projection B H) (hH : 0 < H)
    (h1 : FirstRound (Dom := Dom) (M := Unit) {0} z N As (CommonDenom (μ * H) r) ε₁)
    (h2 : FirstRound (Dom := Dom) {0} z N 0 (fun U S => #S ≤ As - 1 → One (μ * H) (Θ + 1 - 2 * μ) U S) ε)
    (s1 : ∀ st, S1 (Rel st) (seq (π₁ st) (π₂ st)) (fun o j => y₁ o.1 j.1 * y₂ o.2 j.2) Adm)
    (rows : ∀ st, FoldsAfter B ((As - 1) ^ 3) y₁ (π₁ st) (π₁' st))
    (cols : ∀ st o, FoldsAfter F a y₂ (π₂ st o) (π₂' st o)) (hq : LastRound pts Θ εq)
    (hL₀ : H + r ≤ Lζ) (hA : As = Θ + 2 + r') (hu : μ * H + 2 * μ + r' ≤ Θ + 1)
    (h3 : Module.finrank B F = 3) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
    (hL : ((Θ + 1) * r' * 3 + (H + 27) + 3).choose 3 ≤ Lζ) (ha : ((Θ + 1) * r' * 3 + 3).choose 3 ≤ a)
    (hΘ : μ * H + 2 * μ + r ≤ Θ + 1) (h4 : μ * H + 2 * μ + 4 * μ ≤ Θ + 1) :
    (compile {0} (ε₁ + ε) z N (fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + 2 * μ)
      (fun o ζ p => ∑ u, y₂ o.2 u * aeval ζ (σ.cmp p u)) fun o ζ i => aeval σ.sg (rep B ζ (y₁ o.1 i)))
      εq pts (extract1 σ A pr As (Θ + 1 - 2 * μ))).Knowledge Rel := by
  have hF := form_product (y₁ := y₁) (Dom := Dom) σ hH cols h3 hZ hL ha hu h4
  refine fun U => ⟨_, (Pr_or_le _ _).trans (add_le_add (h1 _ U.1.2 U.2) (h2 _ U.1.2 U.2)), fun χ hχ =>
    respond_core (As := 0) hq (fun g hg S hS _ => And.intro (not_not.1 (not_or.1 hχ).1 g hg S hS)
      (not_not.1 (not_or.1 hχ).2 g hg S hS (Nat.zero_le _))) fun st S hS hc hw => ?_⟩
  obtain ⟨c1, c2⟩ := hc (Nat.zero_le _)
  by_cases hl : As ≤ #S
  · exact long σ pr hH s1 cols hL₀ hF rows hΘ (A.spec _ S (c1 hl)) fun h => hw ⟨_, if_pos hl, h⟩
  have sb : ∀ (f : Table B (W × Unit) (μ * H)), ∀ T ⊆ S, Θ + 1 ≤ #T + 2 * μ →
      (∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U.2 i.1 i.2 x) → Θ + 1 - 2 * μ ≤ #(S ∩ Agr U.2 f) := fun f T a b c =>
    le_trans (by omega) (card_le_card (s := T) fun x hx => mem_inter.2 ⟨a hx, by simp [Agr, c _ x hx]⟩)
  obtain ⟨Δ', e⟩ : ∃ Δ' : Dom × Dom → F[X], ∀ q, Δ' q = (X - C (ev (σ.sg.map (algebraMap B F)) q.1)) *
    (X - C (ev (σ.sg.map (algebraMap B F)) q.2)) := ⟨_, fun _ => rfl⟩
  have oc := fun P q => off_card σ (Dom := Dom) P (Δ := Δ' q) (e q ▸ mul_ne_zero (X_sub_C_ne_zero _)
    (X_sub_C_ne_zero _)) (by rw [e]; compute_degree)
  refine (short (t := #S - (Θ + 1)) σ s1 hF (by omega) (by omega) (if h : ∃ f : Table B (W × Unit) (μ * H),
    Θ + 1 - 2 * μ ≤ #(S ∩ Agr U.2 f) then some h.choose else none) (fun f T a b c => ?_) (by omega)
    fun good => FoldsAfter.lift (fun _ _ _ v hv hf hg => (fits_many (a' := As - 1) (k := μ * H) (e := #S - (Θ + 1)) (fun i : W × Unit => U.2 i.1 i.2)
      ((S ×ˢ S).image fun q => {x ∈ S | ¬ ev (aeval (σ.sg.map (algebraMap B F)) (Δ' q)) x = 0}) hf hg
      ?_ fun S' hS' => ?_).mono fun o ho => ⟨ho.1, fun P p1 p2 Δ G d0 d2 g1 g2 => ?_⟩) (rows st)).mono
    fun o ho => ho.resolve_right fun ⟨f, a, b, _⟩ => hw ⟨_, ?_, b⟩
  · have h := Exists.intro (p := fun f => Θ + 1 - 2 * μ ≤ #(S ∩ Agr U.2 f)) f (sb f T a b c)
    rw [dif_pos h, c2 (by omega) _ _ h.choose_spec (sb f T a b c)]
  · rw [pow_succ, sq]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (by rw [card_product]; gcongr <;> omega))
  · obtain ⟨q, -, rfl⟩ := mem_image.1 hS'
    have := oc S q
    exact ⟨(card_filter_le _ _).trans (by omega), by omega⟩
  · obtain ⟨q, q1, q2⟩ := two (s := ev (σ.sg.map (algebraMap B F))) (card_pos.1 (show 0 < #S by omega)) d0 d2
    simp only [← e, ← ev_aeval] at q2
    have g3 := fun x (hx : x ∈ P.filter fun x => ¬ ev (aeval (σ.sg.map (algebraMap B F)) (Δ' q)) x = 0) =>
      g2 x (mem_filter.1 hx).1 (mt (q2 x (p1 (mem_filter.1 hx).1)) (mem_filter.1 hx).2)
    refine ⟨_, filter_subset _ _, oc P q, g3, rows_fit hv (ho.2 _ (mem_image_of_mem _ q1) _
      (filter_subset_filter _ p1) ?_ G g1 g3)⟩
    have := card_sdiff_add_card_eq_card p1
    refine (card_le_card fun x hx => ?_).trans ((card_union_le _ (S \ P)).trans (Nat.add_le_add_left (by omega) _))
    exact mem_union.2 ((em (x ∈ P)).imp (fun h => mem_filter.2 ⟨h, (mem_filter.1 hx).2⟩)
      fun h => mem_sdiff.2 ⟨(mem_filter.1 hx).1, h⟩)
  · rw [extract1, if_neg hl]
    split_ifs at a ⊢
    cases a; rfl
#print axioms one_table_soundness
end ShortAgreementSets
