import DualColumnRounds
/-! Round-by-round knowledge soundness of the compiled protocol for c = 3, d_0 = 2. -/
open Polynomial Finset PolyMultLevels
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace ShortAgreementSets
variable {B F K I W M Ch Q St O₁ O₂ : Type} [Field B] [Field F] [Field K] [Algebra B F] [Algebra B K]
  [Finite B] [Fintype I] [Nonempty I] [Fintype W] [Fintype M] [Fintype Ch] [Fintype Q]
  {μ H : ℕ} (σ : Split B B I μ) {Dom : Finset B}

/-- the rounds up to the last row round, then the rest -/
def seq (π₁ : Proto O₁) (π₂ : O₁ → Proto O₂) : Proto (O₁ × O₂) :=
  π₁.bind fun o => (π₂ o).bind fun o' => .done (o, o')

/-- the extractor: solve D U = P and project on long sets, decode each row on short sets -/
noncomputable def extract {r : ℕ} (A : Solver (μ * H) r Dom W M) (pr : Projection B H) (As : ℕ)
    (U : W → M → Dom → B) (S : Finset Dom) : Option (Table B ((W × M) × I) H) :=
  if As ≤ #S then some fun j => pr.pr (σ.cmpRat (A.fracs U S j.1) j.2)
  else (decode (μ * H) ((#S - μ * H) / 2) (fun i : W × M => U i.1 i.2) S).map fun f j =>
    ⟨σ.cmp (f j.1) j.2, mem_degreeLT.2 (σ.cmp_deg (mem_degreeLT.1 (f j.1).2) _)⟩

lemma rbr_seq {π₁ : Proto O₁} {π₂ : O₁ → Proto O₂} {good : O₁ × O₂ → Prop} :
    (seq π₁ π₂).RBR good ↔ π₁.RBR fun o => (π₂ o).RBR fun o' => good (o, o') := by
  simp only [seq, Proto.rbr_bind, Proto.RBR]

variable {s N r As Θ Lζ a r' : ℕ} {ε₁ εq : ℝ≥0} {Off : Set (Fin s → M → Dom → K)}
  {z : Ch → Fin s → W → K[X]} {pts : Q → Set Dom} {Z : Finset F}
  {π₁ π₁' : St → Proto O₁} {π₂ π₂' : St → O₁ → Proto O₂} {y₁ : O₁ → W × M → F} {y₂ : O₂ → I → F}
  {Adm : O₁ × O₂ → Set F[X]} {Rel : St → Table B ((W × M) × I) H → Prop}
  (A : Solver (μ * H) r Dom W M) (pr : Projection B H) (hH : 0 < H)
  (h1 : FirstRound Off z N As (CommonDenom (μ * H) r) ε₁)
  (s1 : ∀ st, S1 (Rel st) (seq (π₁ st) (π₂ st)) (fun o j => y₁ o.1 j.1 * y₂ o.2 j.2) Adm)
  (rows : ∀ st, FoldsAfter B (As - 1) y₁ (π₁ st) (π₁' st))
  (cols : ∀ st o, FoldsAfter F a y₂ (π₂ st o) (π₂' st o)) (hq : LastRound pts Θ εq)
  (hL₀ : H + r ≤ Lζ) (hA : As = Θ + 2 + r') (hu : μ * H + 4 * μ + r' ≤ Θ + 1)

/-- the table of components of rows -/
noncomputable def toT (f : Table B (W × M) (μ * H)) : Table B ((W × M) × I) H := fun j =>
  ⟨σ.cmp (f j.1) j.2, mem_degreeLT.2 (σ.cmp_deg (mem_degreeLT.1 (f j.1).2) _)⟩

/-- the points that pass all tests -/
noncomputable def Pass (p : State St W M B Dom) : Finset Dom :=
  {x ∈ p.S | ∀ E ∈ p.fin.eqs, atPoint E x (fun i => p.U i.1 i.2 x) = 0}

/-- what the two forms supply -/
structure Form (π₂ π₂' : St → O₁ → Proto O₂) (y₁ : O₁ → W × M → F) (y₂ : O₂ → I → F) (Z : Finset F)
    (H Θ Lζ r' d : ℕ) (Φ : O₂ → F → B[X] → F) (Mu : O₁ × O₂ → F → W × M → B[X]) (c : O₂ → Dom → F) : Prop where
  real : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (fun j => y₁ o.1 j.1 * y₂ o.2 j.2) d (Φ o.2 ζ) (Mu o ζ)
  word : ∀ o, ∀ ζ ∈ Z, ∀ (x : Dom) (u : W × M → B), ∑ i, ev (Mu o ζ i) x * u i =
    ev (aeval σ.sg (rep B ζ (c o.2 x * ∑ i, y₁ o.1 i * algebraMap B F (u i)))) x
  col : ∀ st o (S : Finset Dom) (V : Dom → F) good t, t ≤ r' → #S = Θ + 1 + t → (π₂ st o).RBR good →
    (π₂' st o).RBR fun o' => good o' ∧
      Zeta σ S V Z H (μ * H + d) Θ Lζ (y₂ o') (fun x => c o' x * V x) (Φ o')

variable {d : ℕ} {Φ : O₂ → F → B[X] → F} {Mu : O₁ × O₂ → F → W × M → B[X]} {c : O₂ → Dom → F}
  (hF : Form σ π₂ π₂' y₁ y₂ Z H Θ Lζ r' d Φ Mu c)

include s1 hF in
/-- one short set S with at most one candidate table dec -/
theorem short {st : St} {U : W → M → Dom → B} {S : Finset Dom} {t : ℕ} (ht : t ≤ r') (hS : #S = Θ + 1 + t)
    (dec : Option (Table B (W × M) (μ * H))) (hdec : ∀ (f : Table B (W × M) (μ * H)), ∀ T ⊆ S,
      Θ + 1 ≤ #T + 2 * μ → (∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U i.1 i.2 x) → dec = some f)
    (hk : μ * H + 2 * μ ≤ Θ + 1) (hrow : ∀ good, (π₁ st).RBR good → (π₁' st).RBR fun o => good o ∧
      ∀ P ⊆ S, Θ < #P → ∀ Δ G : F[X], Δ ≠ 0 → Δ.natDegree ≤ 2 → G.degree < (μ * H : ℕ) →
        (∀ x ∈ P, ev (aeval (σ.sg.map (algebraMap B F)) Δ) x ≠ 0 →
          ev G x = ∑ i, y₁ o i * algebraMap B F (U i.1 i.2 x)) → ∃ T ⊆ P, #P ≤ #T + 2 * μ ∧
        (∀ x ∈ T, ev G x = ∑ i, y₁ o i * algebraMap B F (U i.1 i.2 x)) ∧
        ∃ f : Table B (W × M) (μ * H), ∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U i.1 i.2 x) :
    (second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + d) (fun o => Φ o.2) Mu).RBR fun o =>
      State.Few ⟨st, U, S, o⟩ Θ ∨ ∃ f, dec = some f ∧ Rel st (toT σ f) ∧ ∃ T ⊆ Pass ⟨st, U, S, o⟩,
        #(Pass ⟨st, U, S, o⟩) ≤ #T + 2 * μ ∧ ∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U i.1 i.2 x := by
  have : (seq (π₁ st) (π₂ st)).RBR fun o => ∀ f, dec = some f → PolyMultLevels.fold (fun j => y₁ o.1 j.1 * y₂ o.2 j.2)
      (fun j : (W × M) × I => σ.cmp (f j.1) j.2) ∈ Adm o → Rel st (toT σ f) := by
    by_cases h : ∀ f, dec = some f → Rel st (toT σ f)
    · exact Proto.rbr_of_forall (fun _ f a _ => h f a) _
    · obtain ⟨f, rfl, hf⟩ := by simpa only [not_forall, exists_prop] using h
      exact (s1 st _ hf).mono fun o ho g hg a => by cases hg; exact (ho a).elim
  refine (Proto.rbr_bind _ _).2 (rbr_seq.2 ((hrow _ (rbr_seq.1 this)).mono fun o ⟨g1, g2⟩ => (hF.col st o S
    (fun x => ∑ i, y₁ o i * algebraMap B F (U i.1 i.2 x)) _ t ht hS g1).mono fun o' ⟨g3, g4⟩ h => ?_))
  obtain ⟨bad, b1, b2⟩ := g4 h (mem_degreeLT.1 h.2)
  refine ⟨(· ∈ bad), (Pr_le_of_card (n := Lζ) ((card_le_card fun _ h => by simpa using h).trans b1)).trans
    (by simp), fun ζ hζ g => or_iff_not_imp_left.2 fun hn => ?_⟩
  obtain ⟨hok, hc⟩ := not_or.1 (mt State.few_of hn)
  obtain ⟨k1, k2⟩ := not_not.1 hok
  replace hc := not_le.1 fun a => hc ⟨_, rfl, a⟩
  simp only [Pass, Set.mem_singleton_iff, forall_eq, atPoint_linEq, Algebra.algebraMap_self,
    RingHom.id_apply, hF.word _ _ ζ.2] at hc ⊢
  obtain ⟨Δ, G, t1, t2, t3, t4, t5⟩ := b2 ζ hζ g (mem_degreeLT.1 g.2) k2 hc
  obtain ⟨T, u1, u2, u3, f, hf⟩ := g2 _ (filter_subset _ _) hc Δ G t1 t2 t3 t4
  have e := hdec f T (u1.trans (filter_subset _ _)) (by omega) hf
  refine ⟨f, e, g3 f e ?_, T, by convert u1, by convert u2, hf⟩
  obtain rfl : G = PolyMultLevels.fold (y₁ o) fun i => (f i : B[X]) := sub_eq_zero.1 (eq_zero_of_ev (S := T)
    (deg_lt_mono (deg_sub_lt t3 (fold_deg _ fun j => mem_degreeLT.1 (f j).2)) (by omega)) fun x hx => by
      simp [PolyMultLevels.fold, ev_sum, ev_map, hf _ x hx, u3 x hx])
  convert k1
  rw [t5, PolyMultLevels.fold, Fintype.sum_prod_type_right]
  simp only [PolyMultLevels.fold, C_mul', map_sum, map_smul, cF_map, smul_sum, smul_smul]
  simp only [mul_comm]

include hH s1 cols hL₀ hF in
/-- on a long set -/
theorem long {a₁ : ℕ} (rows : ∀ st, FoldsAfter B a₁ y₁ (π₁ st) (π₁' st)) (hΘ : μ * H + d + r ≤ Θ + 1) {st : St}
    {U : W → M → Dom → B} {S : Finset Dom} {D P} (h : Frac (μ * H) r S (fun i : W × M => U i.1 i.2) D P)
    (hw : ¬ Rel st fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat D) j.2)) :
    (second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + d) (fun o => Φ o.2) Mu).RBR fun o =>
      State.Few ⟨st, U, S, o⟩ Θ := by
  refine (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1 ((second_projected σ hH hF.real (Θ := Θ) (by omega)
    pr (fun f hf => rbr_seq.2 ((rows st).rbr ((rbr_seq.1 (s1 st f hf)).mono fun o => (cols st o).rbr))) _
      h.isFr (by simpa using hw)).mono fun _ ho => State.few_of_fracs (p := ⟨st, U, S, _⟩) h ho)).mono
    fun o ho h => (ho h).imp fun bad b => ⟨b.1.trans (NNReal.coe_le_coe.2 ?_), b.2⟩)
  gcongr
  rw [Module.finrank_self]; omega

include s1 rows hA hu hF in
theorem short1 (st : St) (U : W → M → Dom → B) {S : Finset Dom} (hS : Θ < #S) (hl : ¬ As ≤ #S) :
    (second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + d) (fun o => Φ o.2) Mu).RBR fun o =>
      State.Few ⟨st, U, S, o⟩ Θ ∨ ∃ f, decode (μ * H) ((#S - μ * H) / 2) (fun i : W × M => U i.1 i.2) S =
        some f ∧ Rel st (toT σ f) ∧ ∃ T ⊆ Pass ⟨st, U, S, o⟩,
        #(Pass ⟨st, U, S, o⟩) ≤ #T + 2 * μ ∧ ∀ i, ∀ x ∈ T, ev (f i : B[X]) x = U i.1 i.2 x := by
  have hS' : μ * H + 2 * ((#S - μ * H) / 2) ≤ #S := by omega
  refine short (t := #S - (Θ + 1)) σ s1 hF (by omega) (by omega) _ (fun f T t1 t2 hf =>
    (decode_eq hS').2 fun i => ?_) (by omega) fun good hg => ((rows st).fits (U := fun i : W × M => U i.1 i.2)
      hg (by omega) hS').mono fun o ho => ⟨ho.1, fun P p1 p2 Δ G d0 d2 g1 g2 => ?_⟩
  · have := card_sdiff_add_card_eq_card t1
    refine le_trans (card_le_card (t := S \ T) fun x hx => ?_) (by omega)
    exact mem_sdiff.2 ⟨(mem_filter.1 hx).1, fun h => (mem_filter.1 hx).2 (hf i x h)⟩
  · have := off_card σ P d0 d2
    have g3 := fun x (hx : x ∈ P.filter fun x => ¬ ev (aeval (σ.sg.map (algebraMap B F)) Δ) x = 0) =>
      g2 x (mem_filter.1 hx).1 (mem_filter.1 hx).2
    exact ⟨_, filter_subset _ _, this, g3,
      ho.2 _ ((filter_subset _ _).trans p1) (by omega) G g1 g3⟩

include hH h1 s1 rows cols hq hL₀ hA hu

include hF in
theorem assemble (hΘ : μ * H + d + r ≤ Θ + 1) :
    (compile Off ε₁ z N (fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + d)
      (fun o => Φ o.2) Mu) εq pts (extract σ A pr As)).Knowledge Rel := by
  refine fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ => respond_core hq (not_not.1 hχ) fun st S hS hc hw => ?_⟩
  unfold extract at hw
  split_ifs at hw with hl
  · exact long σ pr hH s1 cols hL₀ hF rows hΘ (A.spec _ S (hc hl)) fun h => hw ⟨_, rfl, h⟩
  · exact (short1 σ s1 rows hA hu hF st U.2 hS hl).mono fun o ho => ho.resolve_right
      fun ⟨f, a, b, _⟩ => hw ⟨_, by rw [a]; rfl, b⟩

include hF in
/-- **The clause on subsets**: solve D U = P on the passing points of 𝒜 -/
theorem subsets (hΘ : μ * H + d + r ≤ Θ + 1) (h2 : μ * H + 2 * r ≤ Θ + 1) (hμ : 2 * μ ≤ r) :
    (commit Off ε₁ z N fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + d)
      (fun o => Φ o.2) Mu).RBR fun p => ∀ 𝒜 : Finset Dom, εq < Pr (fun q => p.accepts (pts q) ∧ pts q ⊆ 𝒜) →
      (∃ D P, Frac (μ * H) r (Pass p ∩ 𝒜) (fun i : W × M => p.U i.1 i.2) D P) ∧
      ∀ D P, Frac (μ * H) r (Pass p ∩ 𝒜) (fun i : W × M => p.U i.1 i.2) D P →
        Rel p.st fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat D) j.2) := by
  refine Proto.RBR.mono (good := fun p => p.Few Θ ∨ ∃ D P, Frac (μ * H) r (Pass p)
    (fun i : W × M => p.U i.1 i.2) D P ∧ Rel p.st fun j => pr.pr (σ.cmpRat (rat (P j.1) / rat D) j.2))
    (fun p hp 𝒜 h => ?_) fun U => ⟨_, h1 _ U.1.2 U.2, fun χ hχ g st => (Proto.rbr_bind _ _).2 ?_⟩
  · obtain ⟨D, P, a, b⟩ := hp.resolve_left fun ⟨T, h1, h2⟩ =>
      absurd ((Pr_mono fun q hq => h2 _ hq.1).trans (hq T h1)) (not_le.2 h)
    have a' : Frac _ r (Pass p ∩ 𝒜) _ D P := ⟨a.ne, a.degD, a.degP, fun c x hx => a.eq c x (mem_inter.1 hx).1⟩
    have : Θ < #(Pass p ∩ 𝒜) := not_le.1 fun c => absurd ((Pr_mono fun q hq x hx => mem_coe.2
      (mem_inter.2 ⟨mem_filter.2 (hq.1.2 x hx), hq.2 hx⟩)).trans (hq _ c)) (not_le.2 h)
    refine ⟨⟨D, P, a'⟩, fun D' P' c => ?_⟩
    convert b using 4 with j
    rw [div_eq_div_iff (rat_ne c.ne) (rat_ne a.ne), ← map_mul, ← map_mul, mul_comm,
      a'.cross c (by omega), mul_comm]
  have hc := not_not.1 hχ _ (fun a c => mem_degreeLT.1 (g a c).2) _ Subset.rfl
  generalize agree U.1.1 U.2 (z χ) (fun a c => g a c) = S at hc ⊢
  by_cases hl : As ≤ #S
  · obtain ⟨A⟩ := solver_exists (Dom := Dom) (W := W) (M := M) (μ * H) r
    have a := A.spec _ S (hc hl)
    by_cases hw : Rel st fun j => pr.pr (σ.cmpRat (rat (A.P U.2 S j.1) / rat (A.D U.2 S)) j.2)
    · exact Proto.rbr_of_forall (fun o => Or.inr ⟨_, _, ⟨a.ne, a.degD, a.degP, fun c x hx =>
        a.eq c x (mem_filter.1 hx).1⟩, hw⟩) _
    · exact (long σ pr hH s1 cols hL₀ hF rows hΘ a hw).mono fun o => Or.inl
  by_cases hS : Θ < #S
  swap
  · exact Proto.rbr_of_forall (fun o => Or.inl (State.few_of_small (not_lt.1 hS))) _
  refine (short1 σ s1 rows hA hu hF st U.2 hS hl).mono fun o ho => ho.imp_right
    fun ⟨f, _, b, T, t1, t2, t3⟩ => ?_
  generalize Pass (⟨st, U.2, S, o⟩ : State St W M B Dom) = Ps at t1 t2 ⊢
  have := card_sdiff_add_card_eq_card t1
  have hd : (∏ x ∈ Ps \ T, (X - C (x : B))).natDegree ≤ r :=
    (natDegree_finsetProd_X_sub_C_eq_card _ _).trans_le (by omega)
  have h0 : ∏ x ∈ Ps \ T, (X - C (x : B)) ≠ 0 := prod_ne_zero_iff.2 fun x _ => X_sub_C_ne_zero _
  refine ⟨_, fun i => _ * (f i : B[X]), ⟨h0, hd, fun i => deg_mul_lt hd (mem_degreeLT.1 (f i).2) le_rfl,
    fun i x hx => ?_⟩, ?_⟩
  · rw [ev_mul]
    by_cases hT : x ∈ T
    · rw [t3 i x hT]
    · rw [ev_prod, prod_eq_zero (mem_sdiff.2 ⟨hx, hT⟩) (by simp [ev_X]), zero_mul, zero_mul]
  · convert b using 2 with j
    rw [show rat (_ * (f j.1 : B[X])) = rat _ * rat _ from map_mul _ _ _,
      mul_div_cancel_left₀ _ (rat_ne h0), ← pr.fix (toT σ f j)]
    exact congrArg _ (congrFun (σ.asmRat_inj (a₂ := fun u => rat (σ.cmp (f j.1) u)) (by
      rw [σ.asmRat_cmpRat, σ.asmRat_rat, σ.asm_cmp])) j.2)

omit h1 s1 rows hq hL₀ hu
variable (h3 : Module.finrank B F = 3) (hZ : ∀ ζ ∈ Z, IsGenerator B ζ)
  (hL : ((Θ + 1) * r' * 3 + (H + 27) + 3).choose 3 ≤ Lζ)
include h3 hZ hL

omit hA in
theorem form_product (ha : ((Θ + 1) * r' * 3 + 3).choose 3 ≤ a) (hu : μ * H + 2 * μ + r' ≤ Θ + 1)
    (h4 : μ * H + 2 * μ + 4 * μ ≤ Θ + 1) : Form (Dom := Dom) σ π₂ π₂' y₁ y₂ Z H Θ Lζ r' (2 * μ)
      (fun o ζ p => ∑ u, y₂ o u * aeval ζ (σ.cmp p u)) (fun o ζ i => aeval σ.sg (rep B ζ (y₁ o.1 i))) 1 := by
  have := Module.finite_of_finrank_eq_succ h3
  refine ⟨fun o ζ h => by simpa only [h3] using realises_product σ (hZ ζ h) (y₁ o.1) (y₂ o.2),
    fun o ζ h x u => by simp [rep_sum (hZ ζ h), ev_sum, mul_comm], fun st o S V good t ht hS hg => ?_⟩
  have := Nat.mul_le_mul_left (Θ + 1) ht
  refine FoldsAfter.lift (fun _ _ _ κ hκ hf hg => ?_) (cols st o) hg
  simpa only [Pi.one_apply, one_mul] using col_product (V := V) σ h3 hZ hS ((Nat.choose_le_choose 3
    (by omega)).trans hL) hκ hg hH hf ((Nat.choose_le_choose 3 (by omega)).trans ha) (by omega) (by omega)

omit hH in
theorem form_dual {τ : B →ₗ[B] B} {bs : I → B[X]} (hb : σ.IsDual τ bs) {a' j : ℕ}
    (ha : As - 1 + a' ≤ a) (hj : j ≤ r') (ha' : ((Θ + 1) * (r' - j) + 4) *
      ((Θ + 1) * (r' - j) + 2).choose 2 * (As - 1).choose j ≤ a' * r'.choose j)
    (hu : μ * H + 4 * μ + r' ≤ Θ + 1) (h4 : μ * H + 3 * μ - 1 + 5 * μ - 1 ≤ Θ + 1)
    (h2 : μ * H + 3 * μ - 1 + 2 * μ + r' ≤ Θ + 1 + j) (γ : O₂ → F) (hγ : ∀ o, γ o ≠ 0) :
    Form (Dom := Dom) σ π₂ π₂' y₁ y₂ Z H Θ Lζ r' (3 * μ - 1) (fun o ζ p => γ o * aeval ζ (σ.lam τ p))
      (fun o => σ.multiplier bs fun j => (γ o.2)⁻¹ * (y₁ o.1 j.1 * y₂ o.2 j.2))
      fun o x => (γ o)⁻¹ * ev (yh bs (y₂ o)) x := by
  have := Module.finite_of_finrank_eq_succ h3
  have hμ := σ.pos
  have e : μ * H + 3 * μ - 1 = μ * H + (3 * μ - 1) := by omega
  refine ⟨fun o ζ h => ?_, fun o ζ h x u => ?_, fun st o S V good t ht hS hg => ?_⟩
  · obtain ⟨r1, r2, r3, r4⟩ := realises_dual σ (hZ ζ h) hb fun j => (γ o.2)⁻¹ * (y₁ o.1 j.1 * y₂ o.2 j.2)
    exact ⟨fun p q => (congrArg _ (r1 p q)).trans (mul_add _ _ _), fun q p => (congrArg _ (r2 q p)).trans
      (mul_left_comm _ _ _), h3 ▸ r3, fun i u => (congrArg _ (r4 i u)).trans (mul_inv_cancel_left₀ (hγ _) _)⟩
  · rw [show (γ o.2)⁻¹ * ev (yh bs (y₂ o.2)) x * ∑ i, y₁ o.1 i * algebraMap B F (u i) = ∑ j : (W × M) × I,
      (γ o.2)⁻¹ * (y₁ o.1 j.1 * y₂ o.2 j.2) * algebraMap B F (ev (bs j.2) x * u j.1) by
        rw [Fintype.sum_prod_type_right (α₂ := I), yh, ev_sum, mul_sum _ _ (γ o.2)⁻¹, sum_mul_sum]
        simp only [ev_mul, ev_C, ev_map, map_mul, mul_comm, mul_left_comm, mul_assoc],
      rep_sum (hZ ζ h), Fintype.sum_prod_type (α₂ := I)]
    simp only [Split.multiplier, map_sum, map_mul, aeval_C, algebraMap_eq, ev_sum, ev_mul, ev_C, sum_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · have := Nat.mul_le_mul_left (Θ + 1) ht
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [show As - 1 = Θ + 1 + (t + d) by omega] at ha ha'
    refine FoldsAfter.lift (fun _ _ _ κ hκ hf hg => ?_) (cols st o) hg
    exact e ▸ col_dual σ hb h3 hZ hS ((Nat.choose_le_choose 3 (by omega)).trans hL) hκ hg hf
      (a' := a') (j := j - d) (by omega) (by omega) (hS ▸ shrink (fun x => ((Θ + 1) * x + 4) *
        ((Θ + 1) * x + 2).choose 2) (fun x y h => by dsimp only; gcongr) d t j hj ha')
      (by omega) (by omega) (by omega) γ hγ

include h1 s1 rows hq hL₀ hu
/-- **Knowledge soundness, product form**: k₂ = k + 2μ, Θ + 1 ≥ k₂ + r, k₂ + 4μ, (A - 1 + k + 4μ) / 2. -/
theorem compiled_knowledge_sound_prod (ha : ((Θ + 1) * r' * 3 + 3).choose 3 ≤ a)
    (hΘ : μ * H + 2 * μ + r ≤ Θ + 1) (h4 : μ * H + 2 * μ + 4 * μ ≤ Θ + 1) :
    (compile Off ε₁ z N (fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + 2 * μ)
      (fun o ζ p => ∑ u, y₂ o.2 u * aeval ζ (σ.cmp p u)) fun o ζ i => aeval σ.sg (rep B ζ (y₁ o.1 i)))
      εq pts (extract σ A pr As)).Knowledge Rel :=
  assemble σ A pr hH h1 s1 rows cols hq hL₀ hA hu
    (form_product σ hH cols h3 hZ hL ha (by omega) h4) hΘ

/-- **Knowledge soundness, dual form**, with j deleted points and a nonzero scalar γ fixed before ζ: k₂ = k + 3μ - 1,
Θ + 1 ≥ k₂ + r, k₂ + 5μ - 1, (A - 1 + k + 4μ) / 2, (A - 1 + k₂ + 2μ - j) / 2. -/
theorem compiled_knowledge_sound_dual {τ : B →ₗ[B] B} {bs : I → B[X]} (hb : σ.IsDual τ bs) {a' j : ℕ}
    (ha : As - 1 + a' ≤ a) (hj : j ≤ r') (ha' : ((Θ + 1) * (r' - j) + 4) *
      ((Θ + 1) * (r' - j) + 2).choose 2 * (As - 1).choose j ≤ a' * r'.choose j)
    (hΘ : μ * H + 3 * μ - 1 + r ≤ Θ + 1) (h4 : μ * H + 3 * μ - 1 + 5 * μ - 1 ≤ Θ + 1)
    (h2 : μ * H + 3 * μ - 1 + 2 * μ + r' ≤ Θ + 1 + j) (γ : O₂ → F) (hγ : ∀ o, γ o ≠ 0) :
    (compile Off ε₁ z N (fun _ st => second (seq (π₁' st) (π₂' st)) Adm H (Lζ / #Z) Z (μ * H + 3 * μ - 1)
      (fun o ζ p => γ o.2 * aeval ζ (σ.lam τ p))
      fun o => σ.multiplier bs fun j => (γ o.2)⁻¹ * (y₁ o.1 j.1 * y₂ o.2 j.2))
      εq pts (extract σ A pr As)).Knowledge Rel := by
  have hμ := σ.pos
  rw [show μ * H + 3 * μ - 1 = μ * H + (3 * μ - 1) by omega]
  exact assemble σ A pr hH h1 s1 rows cols hq hL₀ hA hu
    (form_dual σ cols hA h3 hZ hL hb ha hj ha' hu h4 h2 γ hγ) (by omega)
#print axioms subsets
#print axioms compiled_knowledge_sound_prod
#print axioms compiled_knowledge_sound_dual
end ShortAgreementSets
