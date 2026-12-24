import ParamCounts.TowerOracleDefinitions
import ParamCounts.EarlyValueTowers
/-! Levels with the list property, plain or packed; early values that read a view of the table. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace SeedParamCount
variable {B F I W J Ch St O Q Ξ Y A Γ T V : Type} [Field B] [Field F] [Algebra B F] [Fintype I]
  [Fintype W] [Fintype J] [Fintype Ch] [Fintype Q] [Fintype Ξ] [Fintype A] [Fintype Γ] [Fintype T]
  [AddCommGroup V] [Module B V] {Dom : Finset B} {μ H n : ℕ}

theorem view_pinned {Tb O₁ : Type} {T : Finset Tb} {ℒ : ℕ} (hT : #T ≤ ℒ) (view : Tb → V)
    {pin : Ξ → V → Y} {η εq εγ : ℝ≥0} (hp : KeepsRank B pin 1 η) {Rel : Tb → Prop}
    {early : Ξ → Y → Proto O₁} {holds : V → O₁ → Q → Prop} {rest : Ξ → Y → O₁ → Q → Γ → Proto O}
    {good : Tb → O → Prop} (h₁ : ∀ ξ υ f, ¬ Rel f → (early ξ υ).RBR fun o => Pr (holds (view f) o) ≤ εq)
    (h₂ : ∀ ξ υ o q f, ¬ (holds (view f) o q ∧ pin ξ (view f) = υ) →
      (Proto.coin εγ Γ (rest ξ υ o q)).RBR (good f)) :
    (Proto.coin (ℒ.choose 2 * η) Ξ fun ξ => .send Y fun υ => (early ξ υ).bind fun o =>
      .coin (εq + ℒ * εγ) (Q × Γ) fun c => (rest ξ υ o c.1 c.2).times ℒ).RBR
      fun o => ∀ f ∈ T, ¬ Rel f → good f o := by
  refine ⟨_, (names_separate η.2 hp (A := (T.image view : Set V)) (L := ℒ) (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast card_image_le.trans hT)).trans_eq (by simp),
    fun ξ hξ υ => (Proto.rbr_bind _ _).2 ?_⟩
  have one : (early ξ υ).RBR fun o =>
      Pr (fun q => ∃ f ∈ T, ¬ Rel f ∧ holds (view f) o q ∧ pin ξ (view f) = υ) ≤ εq := by
    by_cases h : ∃ f ∈ T, ¬ Rel f ∧ pin ξ (view f) = υ
    · obtain ⟨f, a, b, c⟩ := h
      refine (h₁ ξ υ f b).mono fun o ho => le_trans ?_ ho
      apply Pr_mono
      rintro q ⟨f', a', -, b', c'⟩
      exact not_not.1 hξ (mem_image_of_mem _ a') (mem_image_of_mem _ a) (c'.trans c.symm) ▸ b'
    · exact Proto.rbr_of_forall (fun o => (Pr_false fun q ⟨f, a, b, _, c⟩ =>
        h ⟨f, a, b, c⟩).trans_le εq.2) _
  refine one.mono fun o ho => ⟨fun c => ¬ ((rest ξ υ o c.1 c.2).times ℒ).RBR
    fun o => ∀ f ∈ T, ¬ Rel f → good f o, ?_, fun _ => not_not.1⟩
  refine (Pr_prod_le (Bad := fun q => ∃ f ∈ T, ¬ Rel f ∧ holds (view f) o q ∧ pin ξ (view f) = υ)
    (q := ((ℒ * εγ : ℝ≥0) : ℝ)) zero_le_one (NNReal.coe_nonneg _) (fun _ _ => Pr_le_one _)
    fun q hq => ?_).trans (by rw [mul_one, NNReal.coe_add]; exact add_le_add ho le_rfl)
  obtain ⟨bad, b1, b2⟩ := rbr_scale (A := {f ∈ T | ¬ Rel f}) ((card_filter_le _ _).trans hT)
    (.coin εγ Γ (rest ξ υ o q)) fun f hf => h₂ ξ υ o q f fun h =>
      hq ⟨f, (mem_filter.1 hf).1, (mem_filter.1 hf).2, h⟩
  refine le_trans ?_ b1
  apply Pr_mono
  exact fun γ hn => by_contra fun hb => hn ((b2 γ hb).mono fun _ ho f a b =>
    ho f (mem_filter.2 ⟨a, b⟩))

theorem view_early [Fintype F] {ℒ Θ : ℕ} {η εq εm : ℝ≥0} (view : Table B J H → V)
    {pin : Ξ → V → Y}
    (hp : KeepsRank B pin 1 η) {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F}
    (hm : Merges cf εm) (eqs : V → Prop) (pass : V → Dom → Prop)
    (idx : J → Fin n → Bool) (w : Ξ → Y → Q → A → (Fin n → Bool) → Dual F F[X])
    (tm : Ξ → Y → Q → A → T → Term F n) (v : Ξ → Y → Q → A → F)
    (h : ∀ ξ υ q f, Meets idx (w ξ υ q) (tm ξ υ q) (v ξ υ q) f →
      (eqs (view f) ∧ ∀ x ∈ pts q, pass (view f) x) ∧ pin ξ (view f) = υ) :
    SoundAll ℒ (fun f => eqs (view f) ∧ Θ < #{x | pass (view f) x}) (earlyDown ℒ η εq εm cf w tm v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} := by
  intro 𝒯 h𝒯
  refine view_pinned h𝒯 view hp (early := fun _ _ => .done ())
    (holds := fun f _ q => eqs f ∧ ∀ x ∈ pts q, pass f x) (εγ := εm)
    (rest := fun ξ υ _ q γ => (cubeRounds n (fun b => ∑ a, cf γ a • w ξ υ q a b)
      (∑ a, cf γ a * v ξ υ q a)).bind fun o =>
      .done (o.1, o.2.1, o.2.2 - ∑ a, cf γ a * ∑ t, (tm ξ υ q a t).at o.1))
    (fun ξ υ f hf => invalid_rare hq hf) fun ξ υ _ q f hn => ?_
  obtain ⟨bad, b1, b2⟩ := deferred_tables (Dom := ({0} : Finset B)) (Θ := 0) (εq := 0)
    (pts := fun _ : Unit => Set.univ) (fun S hS => (Pr_false fun _ e => by
      have := e (Set.mem_univ ⟨0, mem_singleton_self _⟩)
      rw [card_eq_zero.1 (Nat.le_zero.1 hS)] at this
      simp at this).trans_le le_rfl) hm (fun g => g ≠ f) (fun _ _ => True) idx
    (fun _ => w ξ υ q) (fun _ => tm ξ υ q) (fun _ => v ξ υ q)
    (fun g _ e => ⟨fun hg => hn (h ξ υ q f (hg ▸ e)), fun _ _ => trivial⟩) f (by simp)
  refine ⟨fun γ => bad ((), γ), ?_, fun γ hγ => b2 ((), γ) hγ⟩
  rw [zero_add] at b1
  exact le_trans (le_of_eq (Pr_equiv (Equiv.uniqueProd Γ Unit).symm bad)) b1

lemma coin_merge {C : Type} [Fintype C] {a b ε : ℝ≥0} {f : A → C → Proto O} {g : O → Prop}
    (h : (Proto.coin a A fun x => .coin b C (f x)).RBR g) (hε : a + b ≤ ε) :
    (Proto.coin ε (A × C) fun c => f c.1 c.2).RBR g := by
  obtain ⟨bad, b1, b2⟩ := h
  refine ⟨fun c => ¬ (f c.1 c.2).RBR g, (Pr_prod_le (Bad := bad) (q := b) zero_le_one b.2
    (fun _ _ => Pr_le_one _) fun x hx => ?_).trans ?_, fun _ => not_not.1⟩
  · obtain ⟨bad', c1, c2⟩ := b2 x hx
    refine le_trans ?_ c1
    apply Pr_mono
    exact fun c hn => by_contra fun hb => hn (c2 c hb)
  · rw [mul_one]
    exact (add_le_add b1 le_rfl).trans (by exact_mod_cast hε)

variable [FiniteDimensional B F]

theorem packs_list (σ : Split B B I μ) {As k s t d ℒ : ℕ} {εz : ℝ≥0}
    (hk : k ≤ μ * (H + s))
    {τ : B →+* B} (hD : ∀ x : Dom, τ x = x) (hσ : σ.sg.map τ = σ.sg) {θ lam lam' : A → B}
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t)
    (hA : k + finrank B F * μ + t + 2 * (finrank B F * μ + d) ≤ As)
    (hℒ : pack Dom As (k + 2 * (finrank B F * μ + d)) ≤ ℒ)
    (hC : FirstRound (M := Unit) (Dom := Dom) Set.univ (fun χ (_ : Fin 1) => z χ)
      (k + finrank B F * μ + t) As (CommonDenom (k + finrank B F * μ) d) εz)
    {Z : Finset F} {Mu : O → F → W × A → B[X]}
    (hM : ∀ o, ∀ ζ ∈ Z, ∀ j, (Mu o ζ j).natDegree ≤ finrank B F * μ + t)
    (Sol : Solver (k + finrank B F * μ) d Dom W Unit) (V : W × A → Dom → B)
    (hV : ∀ x, Packs τ θ lam lam' fun j => V j x) :
    let ψ := fun (p : Hand (W × A → Dom → B) O F Ch) j =>
      Mu p.out p.ζ j + aeval σ.sg (minpoly B p.ζ) * (C (θ j.2) * z p.late j.1)
    ∃ Λ, ListProperty σ H ℒ (2 * (finrank B F + s + d)) (.done V) (fun _ => Λ) 0 Z εz
      (fun p (G : B[X]) => G.degree < (k + finrank B F * μ + t : ℕ) ∧ As ≤ #(passing univ p.past (ψ p) G))
      (fun _ G => G) ψ fun p G => packedFr σ Sol τ θ lam lam' p.ζ p.past (passing univ p.past (ψ p) G) := by
  intro ψ
  let m := fun ζ : F => aeval σ.sg (minpoly B ζ)
  let Ls : (W × A → Dom → B) → Set (W × A → RatFunc B) := fun V => {φ |
    ∃ (T : Finset Dom) (ζ : F) (D : B[X]) (P : W → B[X]), As ≤ #T ∧ Frac (k + finrank B F * μ) d T
      (fun i x => ev (m ζ) x * ∑ a, θ a * V (i, a) x) D P ∧ φ = halves τ lam lam' (m ζ * D) P}
  have hl : ∀ V, (Ls V).encard ≤ ℒ := fun V => by
    choose! T ζ D P hT using fun φ (h : φ ∈ Ls V) => h
    refine (encard_le_pack T (by omega) (fun φ h => (hT φ h).1) fun φ h φ' h' hc => ?_).trans
      (Nat.cast_le.2 hℒ)
    have a := ((hT φ h).2.1.unmask (mask_ne σ _) (mask_deg σ _)).subset (inter_subset_left (s₂ := T φ'))
    have b := ((hT φ' h').2.1.unmask (mask_ne σ _) (mask_deg σ _)).subset (inter_subset_right (s₁ := T φ))
    exact (hT φ h).2.2.trans ((halves_congr a.ne b.ne (a.fracs_eq b hc)).trans (hT φ' h').2.2.symm)
  have hf := fun V => Set.finite_of_encard_le_coe (hl V)
  refine ⟨(hf V).toFinset, ⟨?_, fun φ hφ => ?_, fun o h =>
    Proto.rbr_coin_of_forall fun ζ => ?_⟩⟩
  · have := hl V
    rwa [(hf V).encard_eq_coe_toFinset_card, Nat.cast_le] at this
  · obtain ⟨T, ζ, D, P, -, b, rfl⟩ := (hf V).mem_toFinset.1 hφ
    refine Split.Height.halves hσ (mul_ne_zero (mask_ne σ ζ) b.ne) ?_
    obtain ⟨N, D', hN, h1, e, -, h2⟩ := σ.components (B₀ := B) b.ne b.degD
    rw [finrank_self, one_mul] at h1 h2
    have hD' : D' ≠ 0 := right_ne_zero_of_mul (e ▸ σ.aeval_ne hN.ne_zero)
    refine ⟨minpoly B ζ * N, fun i => D' * P i, mul_ne_zero (minpoly.ne_zero_of_finite B ζ) hN.ne_zero,
      natDegree_mul_le_of_le ((minpoly.natDegree_le _).trans (Nat.le_add_right _ s)) h1, fun i => ⟨?_, ?_⟩⟩
    · dsimp only
      rw [← σ.asm_cmp (D' * P i), ← add_assoc]
      exact σ.asm_deg (h2 (H + (finrank B F + s)) _ (deg_lt_mono (b.degP i) (by nlinarith)))
    · have := rat_ne hD'
      rw [map_mul, ← e, ← mul_assoc, mul_comm _ D']
      simp only [rat, map_mul _ D'] at this ⊢
      rw [mul_div_mul_left _ _ this]
  refine ⟨_, hC (fun _ _ x => ∑ j, ev (Mu o ζ j) x * V j x) (Set.mem_univ _)
    (fun i _ x => ev (m ζ) x * ∑ a, θ a * V (i, a) x), fun χ hχ G ⟨hG, hS⟩ => ?_⟩
  have hF' := Sol.spec _ _ (not_not.1 hχ (fun _ _ => G) (fun _ _ => hG) _ (fun x hx => by
    refine mem_agree.2 fun _ _ => (mem_filter.1 hx).2.trans ?_
    simp only [ψ, m, ev_add, ev_mul, ev_C, add_mul, sum_add_distrib, Algebra.algebraMap_self,
      RingHom.id_apply, mul_sum]
    rw [Fintype.sum_prod_type (f := fun j : W × A => ev (aeval σ.sg (minpoly B ζ.1)) x *
      (θ j.2 * ev (z χ j.1) x) * V j x)]
    exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)) hS)
  dsimp only [packedFr, m] at hS hF' ⊢
  generalize Sol.D _ _ = D₀ at hF' ⊢
  generalize Sol.P _ _ = P₀ at hF' ⊢
  have hF : Frac (k + finrank B F * μ) d _
      (fun i x => ev (m ζ) x * ∑ a, θ a * V (i, a) x) D₀ fun i => P₀ (i, ()) :=
    ⟨hF'.ne, hF'.degD, fun i => hF'.degP (i, ()), fun i => hF'.eq (i, ())⟩
  refine ⟨(hf V).mem_toFinset.2 ⟨_, ζ.1, _, _, hS, hF, rfl⟩, by_contra fun hn => ?_⟩
  have h1 := hF.unmask (mask_ne σ _) (mask_deg σ _)
  have h2 := h1.halves (V := fun j x => V j x) (lam := lam) (lam' := lam') hD fun j x => hV x j
  simp only [halves_eq (show aeval σ.sg (minpoly B ζ.1) * D₀ ≠ 0 from h1.ne)] at hn
  have := passing_lt h2 (fun j => natDegree_add_le_of_degree_le (hM o ζ ζ.2 j) (natDegree_mul_le_of_le
    (mask_deg σ ζ.1) ((natDegree_C_mul_le _ _).trans (hz χ j.1)))) (add_assoc k _ t ▸ hG) hn
  simp only [passing, ψ, filter_filter, and_self] at this hS
  omega

lemma Level.real (lv : Level F I W Ch Dom H) {ζ : F} (hζ : ζ ∈ lv.Z) (y' : W → F) (y'' : I → F) :
    Realises lv.σ ζ (fun j => y' j.1 * y'' j.2) (finrank B F * lv.μ + lv.t)
      (fun p => ∑ u, y'' u * aeval ζ (lv.σ.cmp p u)) fun i => aeval lv.σ.sg (rep B ζ (y' i)) :=
  have h := realises_product lv.σ (lv.hZ ζ hζ) y' y''
  ⟨h.add, h.semi, fun i => (h.deg i).trans
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)), h.weight⟩

theorem level_equations (lv : Level F I W Ch Dom H) (y' : O → W → F) (y'' : O → I → F)
    (Adm : O → Set F[X]) {H' t : ℕ} {idx : J → Fin n → Bool} (hi : idx.Injective)
    (read : Table B J H' →ₗ[B] lv.Row) (p : Late St W O F Ch Dom) (x : Fin t → Dom)
    (pin : A → Table B J H' →ₗ[B] F) (υ : A → F) (tm : Option (Fin t) ⊕ A → T → Term F n) :
    ∃ w v, ∀ f, Meets idx w tm v f ↔
      (lv.eqs y'' Adm p (read f) ∧ ∀ i, lv.pass y' p (read f) (x i)) ∧ ∀ a, pin a f = υ a := by
  have one : ∀ o : Option (Fin t), ∃ (ℓ : lv.Row →ₗ[B] F) (c : F), ∀ G, ℓ G = c ↔
      o.elim (lv.eqs y'' Adm p G) fun i => lv.pass y' p G (x i) := by
    rintro (_ | i)
    · by_cases h : p.ζ ∈ lv.Z ∧ p.h ∈ Adm p.out
      · have hR := lv.real h.1 (y' p.out) (y'' p.out)
        refine ⟨⟨⟨fun G => ∑ u, y'' p.out u * aeval p.ζ (lv.σ.cmp G u), fun G G' => hR.add _ _⟩,
          fun c G => ?_⟩, p.h.eval p.ζ, fun G => (and_iff_right h).symm⟩
        have := hR.semi (C c) G
        rw [aeval_C, aeval_C, ← Algebra.smul_def, ← Algebra.smul_def] at this
        exact this
      · exact ⟨0, 1, fun G => iff_of_false zero_ne_one fun a => h a.1⟩
    · exact ⟨Algebra.linearMap B F ∘ₗ ⟨⟨fun G => ev G.1 (x i), fun _ _ => by simp⟩, fun _ _ => by simp⟩,
        algebraMap B F _, fun G => (algebraMap B F).injective.eq_iff⟩
  choose ℓ c hℓ using one
  choose w hw using fun o : Option (Fin t) ⊕ A => linear_form hi (o.elim (fun o => ℓ o ∘ₗ read) pin)
  refine ⟨w, fun o => o.elim c υ + ∑ t, (tm o t).value, fun f => ?_⟩
  simp only [Meets, ← hw, add_left_inj, Sum.forall, Sum.elim_inl, Sum.elim_inr, LinearMap.comp_apply, hℓ,
    Option.forall, Option.elim]

/-- The columns fix a list of at most ℒ tables, before the statement, and the solver returns one of them. -/
theorem level_list (lv : Level F I W Ch Dom H) (y' : O → W → F) (U : W → Dom → B)
    (hU : ∀ x, lv.ok fun i => U i x) : ∃ 𝒯 : Finset (Table B (W × I) H), #𝒯 ≤ lv.ℒ ∧
    ∀ (π : Proto O) (y'' : O → I → F) (Adm : O → Set F[X]) (Rel : Table B (W × I) H → Prop),
      SoundAll lv.ℒ Rel π (fun o j => y' o j.1 * y'' o j.2) Adm → ∀ st : St,
      π.RBR fun o => ∀ h : degreeLT F H, (Proto.coin lv.ε (lv.Z × Ch) .done).RBR fun c => ∀ G,
        lv.Valid y' y'' Adm ⟨st, U, o, h, c.1, c.2⟩ G → lv.solve y' ⟨st, U, o, h, c.1, c.2⟩ G ∈ 𝒯 ∧
          Rel (lv.solve y' ⟨st, U, o, h, c.1, c.2⟩ G) := by
  obtain ⟨Λ, hΛ⟩ := lv.list O (fun o ζ i => aeval lv.σ.sg (rep B ζ (y' o i)))
    (fun o ζ h => (lv.real h (y' o) 0).deg) U hU
  refine ⟨Λ.image fun φ j => lv.pr.pr (lv.σ.cmpRat (φ j.1) j.2), card_image_le.trans hΛ.1,
    fun π y'' Adm Rel s st => ?_⟩
  have := list_joint lv.σ hΛ (π := fun _ => π) (y := fun o j => y' o j.1 * y'' o j.2) (Adm := Adm)
    (Wit := fun _ _ φ => φ ∈ Λ ∧ Rel fun j => lv.pr.pr (lv.σ.cmpRat (φ j.1) j.2))
    (fun _ hl => (s (Λ.image fun φ j => lv.pr.pr (lv.σ.cmpRat (φ j.1) j.2)) (card_image_le.trans hl)).mono
      fun o ho φ hφ hn h hh e => ho _ (mem_image_of_mem _ hφ) (fun r => hn ⟨hφ, r⟩) (by
        rwa [← lv.pr.fold_eq (mem_degreeLT.1 h.2) e]))
    (Φ := fun t p => ∑ u, y'' t.out u * aeval t.ζ (lv.σ.cmp p u))
    fun t h => ⟨_, (lv.real h _ _).late (lv.hz _)⟩
  refine ((Proto.rbr_bind π _).1 this).mono fun o ho h => ?_
  obtain ⟨bad, b1, b2⟩ := coin_merge (ε := lv.ε) (ho h) (by rw [zero_add]; exact lv.hε)
  refine ⟨bad, b1, fun c hc G ⟨a, b⟩ => ?_⟩
  have e : passing univ U (fun i => aeval lv.σ.sg (rep B c.1.1 (y' o i)) +
      aeval lv.σ.sg (minpoly B c.1.1) * lv.z c.2 i) G =
      ({x | lv.pass y' (⟨st, U, o, h, c.1, c.2⟩ : Late St W O F Ch Dom) G x} : Finset Dom) := by
    ext x; rw [passing, mem_filter, mem_filter]; rfl
  have := b2 c hc G ⟨mem_degreeLT.1 G.2, by dsimp only; rw [e]; omega⟩ a.1.2 a.2
  dsimp only at this
  rw [e] at this
  exact ⟨mem_image_of_mem _ this.1, this.2⟩

end SeedParamCount
