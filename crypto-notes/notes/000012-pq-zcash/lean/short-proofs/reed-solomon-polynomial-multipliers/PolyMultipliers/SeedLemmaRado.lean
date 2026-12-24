import PolyMultipliers.UniformProbability
/-! The seed lemma for block generators, and Rado's theorem for vectors modulo a subspace. -/
open Finset Module Submodule Matrix
open scoped Classical
namespace PolyMultLevels
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {Y : Finset K}

/-- one scalar with a vector outside `N` costs a factor `1/|Y|` -/
lemma slice {L Z : Type} [Fintype L] [Fintype Z] (hY : Y.Nonempty) (N : Submodule K V) (v : L → V)
    (b : Z → V) {t₀ : L} (h : v t₀ ∉ N) :
    Pr (fun p : (L → Y) × Z => b p.2 + ∑ t, (p.1 t : K) • v t ∈ N) ≤
      1 / #Y * Pr (fun p : (L → Y) × Z => b p.2 + ∑ t, (p.1 t : K) • v t ∈ N ⊔ span K {v t₀}) := by
  have hc : (0 : ℝ) < #Y := by exact_mod_cast hY.card_pos
  have key : ∀ (y : L → Y) (a : Y), ∑ t, (Function.update y t₀ a t : K) • v t =
      ∑ t, (y t : K) • v t + ((a : K) - y t₀) • v t₀ := by
    intro y a
    rw [← add_sum_erase _ _ (mem_univ t₀), ← add_sum_erase _ _ (mem_univ t₀), Function.update_self,
      sum_congr rfl fun t ht => by rw [Function.update_of_ne (ne_of_mem_erase ht)], sub_smul]
    abel
  unfold Pr
  rw [← mul_div_assoc, one_div, inv_mul_eq_div]
  gcongr
  rw [le_div_iff₀ hc, ← Fintype.card_coe Y, ← card_univ, ← Nat.cast_mul, ← card_product, Nat.cast_le]
  refine card_le_card_of_injOn (fun q => (Function.update q.1.1 t₀ q.2, q.1.2)) ?_ ?_
  · intro q hq
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq] at hq ⊢
    rw [key, ← add_assoc]
    exact add_mem_sup hq.1 (smul_mem _ _ (mem_span_singleton_self _))
  · rintro ⟨⟨y, z⟩, a⟩ hq ⟨⟨y', z'⟩, a'⟩ hq' e
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
      Prod.mk.injEq] at hq hq' e ⊢
    obtain ⟨e, rfl⟩ := e
    have ha : a = a' := by simpa using congrFun e t₀
    subst ha
    have e1 := key y a
    rw [e, key] at e1
    have h2 : ((y t₀ : K) - y' t₀) • v t₀ ∈ N := by
      convert N.sub_mem hq.1 hq'.1 using 1
      rw [add_sub_add_left_eq_sub, eq_sub_iff_add_eq, ← sub_eq_iff_eq_add.2 e1]
      module
    have h3 : y t₀ = y' t₀ := by
      by_contra hne
      exact h ((N.smul_mem_iff (sub_ne_zero.2 fun q => hne (Subtype.ext q))).1 h2)
    refine ⟨⟨funext fun t => ?_, rfl⟩, rfl⟩
    by_cases ht : t = t₀
    · rw [ht, h3]
    · simpa [Function.update_of_ne ht] using congrFun e t

lemma indep_sup {P : Type} [AddCommGroup P] [Module K P] {Φ : P →ₗ[K] V} {Q : P → Prop}
    {N : Submodule K V} {x : V} (hx : x ∉ N ⊔ LinearMap.range Φ) (h : ∀ d, Φ d ∈ N → Q d) (d : P)
    (hd : Φ d ∈ N ⊔ span K {x}) : Q d := by
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 hd
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 hz
  by_cases ht : t = 0
  · exact h d (by rw [← e, ht]; simpa using hy)
  · refine absurd ((smul_mem_iff _ ht).1 ?_) hx
    rw [eq_sub_of_add_eq' e]
    exact sub_mem (mem_sup_right ⟨d, rfl⟩) (mem_sup_left hy)

/-- `t` independent columns cost a factor `|Y|^(-t)` -/
lemma mslice {L Z P R : Type} [Fintype L] [Fintype Z] [AddCommGroup P] [Module K P] [AddCommGroup R]
    [Module K R] [FiniteDimensional K R] (hY : Y.Nonempty) (Φ : P →ₗ[K] V) (Q : P → Prop)
    (rest : Z → V) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ (N : Submodule K V) b, (∀ d, Φ d ∈ N → Q d) → Pr (fun z => b + rest z ∈ N) ≤ p)
    (col : L → V) (π : V →ₗ[K] R) (b : V) (t : ℕ) : ∀ (N : Submodule K V) (Z₀ : Submodule K R),
    (∀ d, Φ d ∈ N → Q d) → N ⊔ LinearMap.range Φ ≤ Z₀.comap π →
    finrank K Z₀ + t ≤ finrank K (Z₀ ⊔ span K (Set.range fun l => π (col l)) : Submodule K R) →
    Pr (fun q : (L → Y) × Z => (b + rest q.2) + ∑ l, (q.1 l : K) • col l ∈ N) ≤ (1 / #Y) ^ t * p := by
  induction t with
  | zero =>
    intro N Z₀ h _ _
    rw [pow_zero, one_mul]
    refine Pr_prod_le' hp0 fun y => (Pr_mono fun z hz => ?_).trans
      (hp N (b + ∑ l, (y l : K) • col l) h)
    rwa [add_right_comm]
  | succ t ih =>
    intro N Z₀ h hN hr
    obtain ⟨l, hl⟩ : ∃ l, π (col l) ∉ Z₀ := by
      by_contra hc
      push Not at hc
      rw [sup_eq_left.2 (span_le.2 (Set.range_subset_iff.2 hc))] at hr
      omega
    have hl' : col l ∉ N ⊔ LinearMap.range Φ := fun q => hl (hN q)
    refine (slice hY N col (fun z => b + rest z) fun q => hl' (mem_sup_left q)).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (ih _ (Z₀ ⊔ span K {π (col l)}) (indep_sup hl' h) ?_ ?_)
      (by positivity)
    · rw [sup_right_comm]
      refine _root_.sup_le (hN.trans (comap_mono le_sup_left)) ?_
      rw [span_singleton_le_iff_mem]
      exact mem_sup_right (mem_span_singleton_self _)
    · rw [finrank_sup_span_singleton hl, sup_assoc, sup_eq_right (a := span K {π (col l)}).2
        (span_mono (by simp))]
      omega

lemma Pr_resample {ι Z : Type} [Fintype ι] [Fintype Z] {A : ι → Type} [∀ i, Fintype (A i)] (i : ι)
    [Nonempty (A i)] (E : (∀ i, A i) × Z → Prop) :
    Pr E = Pr fun q : A i × (∀ i, A i) × Z => E (Function.update q.2.1 i q.1, q.2.2) := by
  let e : (A i × (∀ i, A i) × Z) ≃ (A i × (∀ i, A i) × Z) := Function.Involutive.toPerm
    (fun q => (q.2.1 i, Function.update q.2.1 i q.1, q.2.2)) fun q => by simp
  have := Pr_equiv e fun q => E q.2
  rw [Pr_prod fun q : A i × (∀ i, A i) × Z => E q.2] at this
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)] at this
  exact this.symm

/-- a linear map that kills `H` and has full rank on the vectors `v` -/
lemma exists_proj {I : Type} [Fintype I] {d : ℕ} (H : Submodule K V) (v : I → V) (u : Fin d → V)
    (hu : ∀ x, u x ∈ span K (Set.range v)) (h : ∀ c : Fin d → K, ∑ x, c x • u x ∈ H → c = 0) :
    ∃ π : V →ₗ[K] Fin d → K, (∀ x ∈ H, π x = 0) ∧ (Matrix.of fun x i => π (v i) x).rank = d := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (H.mkQ ∘ₗ Fintype.linearCombination K u)
    (eq_bot_iff.2 fun a ha => h a ((Quotient.mk_eq_zero H).1 ha))
  refine ⟨g ∘ₗ H.mkQ, fun x hx => by simp [(Quotient.mk_eq_zero H).2 hx], ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols, show Set.range (Matrix.of fun x i => (g ∘ₗ H.mkQ) (v i) x).col
    = (g ∘ₗ H.mkQ) '' Set.range v from Set.range_comp (g ∘ₗ H.mkQ) v, ← map_span,
    show (span K (Set.range v)).map (g ∘ₗ H.mkQ) = ⊤ from eq_top_iff.2 fun a _ =>
      ⟨∑ x, a x • u x, Submodule.sum_mem _ fun x _ => smul_mem _ _ (hu x), LinearMap.congr_fun hg a⟩]
  simp

/-- **Seed lemma.** Block `β` has vectors `v β`, and `d β` vectors `u β` in their span; all `u`
together, and the image of `Φ₀` for a last term `rest`, are independent modulo `N`. -/
theorem seed {Blk Z P : Type} [Fintype Blk] [Fintype Z] [AddCommGroup P] [Module K P]
    {I : Blk → Type} [∀ β, Fintype (I β)] (hY : Y.Nonempty)
    (γ : ∀ β, Gen K (I β)) (d : Blk → ℕ) (η : Blk → ℝ) (h0 : ∀ β, 0 ≤ η β)
    (hη : ∀ β, (γ β).Eta Y (d β) (η β)) (v : ∀ β, I β → V) (u : ∀ β, Fin (d β) → V)
    (hu : ∀ β x, u β x ∈ span K (Set.range (v β))) (Φ₀ : P →ₗ[K] V) (rest : Z → V) {p₀ : ℝ}
    (hp0 : 0 ≤ p₀)
    (hp₀ : ∀ (N : Submodule K V) b, (∀ c, Φ₀ c ∈ N → c = 0) → Pr (fun z => b + rest z ∈ N) ≤ p₀)
    (s : Finset Blk) : ∀ (N : Submodule K V) (b : V),
    (∀ (c : ∀ β, Fin (d β) → K) c₀, ∑ β ∈ s, ∑ x, c β x • u β x + Φ₀ c₀ ∈ N →
      (∀ β ∈ s, c β = 0) ∧ c₀ = 0) →
    Pr (fun χ : (∀ β, (γ β).Coins Y) × Z =>
      b + (∑ β ∈ s, ∑ i, (γ β).vec (χ.1 β) i • v β i + rest χ.2) ∈ N) ≤ (∏ β ∈ s, η β) * p₀ := by
  induction s using Finset.induction_on with
  | empty =>
    intro N b h
    simp only [sum_empty, zero_add, prod_empty, one_mul] at h ⊢
    exact Pr_prod_le' hp0 fun _ => hp₀ N b fun c hc => (h 0 c hc).2
  | insert β s hβ ih =>
    intro N b h
    have : Nonempty Y := hY.to_subtype
    let Φ : (∀ β, Fin (d β) → K) × P →ₗ[K] V :=
      (∑ β ∈ s, Fintype.linearCombination K (u β) ∘ₗ LinearMap.proj β).coprod Φ₀
    have hΦ : ∀ c, Φ c = ∑ β ∈ s, ∑ x, c.1 β x • u β x + Φ₀ c.2 := fun c => by
      simp [Φ, Fintype.linearCombination_apply]
    have hup : ∀ c (a : Fin (d β) → K), ∑ x, a x • u β x + Φ c ∈ N →
        a = 0 ∧ (∀ β ∈ s, c.1 β = 0) ∧ c.2 = 0 := fun c a hc => by
      have := h (Function.update c.1 β a) c.2 (by
        rwa [sum_insert hβ, Function.update_self, sum_congr (s₁ := s) rfl fun β' hb => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hb hβ)], add_assoc, ← hΦ])
      exact ⟨by simpa using this.1 β (mem_insert_self _ _), fun β' hb => by
        simpa [Function.update_of_ne (ne_of_mem_of_not_mem hb hβ)] using
          this.1 β' (mem_insert_of_mem hb), this.2⟩
    obtain ⟨π, hπ, hA⟩ := exists_proj (N ⊔ LinearMap.range Φ) (v β) (u β) (hu β) fun a ha => by
      obtain ⟨y, hy, _, ⟨c, rfl⟩, e⟩ := Submodule.mem_sup.1 ha
      exact (hup (-c) a (by rw [← e, map_neg, add_neg_cancel_right]; exact hy)).1
    let A : Matrix (Fin (d β)) (I β) K := Matrix.of fun x i => π (v β i) x
    have hp : 0 ≤ (∏ β ∈ s, η β) * p₀ := mul_nonneg (prod_nonneg fun β _ => h0 β) hp0
    rw [Pr_resample β, ← Pr_equiv (Equiv.prodAssoc _ _ _).symm, Pr_prod, prod_insert hβ, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hη β A hA) hp)
    rw [Ex, div_mul_eq_mul_div, sum_mul]
    gcongr with σ
    refine (Pr_mono fun q hq => ?_).trans (mslice hY Φ (fun c => (∀ β ∈ s, c.1 β = 0) ∧ c.2 = 0)
      (fun χ : (∀ β, (γ β).Coins Y) × Z => ∑ β ∈ s, ∑ i, (γ β).vec (χ.1 β) i • v β i + rest χ.2) hp
      (fun N b hN => ih N b fun c c₀ hc => hN (c, c₀) (by rwa [hΦ]))
      (fun l => ∑ i, (γ β).G σ i l • v β i) π (b + ∑ i, (γ β).shift σ i • v β i) _ N ⊥
      (fun c hc => (hup c 0 (by simpa using hc)).2) hπ ?_)
    · simp only [Equiv.prodAssoc_symm_apply] at hq
      rw [sum_insert hβ, Function.update_self, sum_congr (s₁ := s) rfl fun β' hb => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hb hβ)]] at hq
      convert hq using 1
      simp only [Gen.vec, Pi.add_apply, add_smul, sum_add_distrib, mulVec, dotProduct, sum_smul,
        smul_sum, smul_smul]
      rw [sum_comm]
      simp only [mul_comm]
      abel
    · rw [finrank_bot, zero_add, bot_sup_eq, Matrix.rank_eq_finrank_span_cols]
      rw [show (A * (γ β).G σ).col = fun l => π (∑ i, (γ β).G σ i l • v β i) from ?_]
      funext l x
      simp [A, Matrix.mul_apply, mul_comm]

/-- a family indexed by `Q`, cut into the fibres of `asg` -/
lemma indep_fibres {O Q : Type} [Fintype O] [Fintype Q] (asg : Q → O) {u : Q → V} {N : Submodule K V}
    (h : ∀ c : Q → K, ∑ q, c q • u q ∈ N → c = 0) (c : ∀ o, Fin (Nat.card {q // asg q = o}) → K)
    (hc : ∑ o, ∑ x, c o x • u ((Finite.equivFin {q // asg q = o}).symm x) ∈ N) (o : O) : c o = 0 := by
  have := h (fun q => c _ (Finite.equivFin _ ⟨q, rfl⟩)) (by
    convert hc using 1
    rw [← Fintype.sum_fiberwise asg]
    refine sum_congr rfl fun β _ => Fintype.sum_equiv (Finite.equivFin _) _ _ ?_
    rintro ⟨q, rfl⟩
    simp)
  funext x
  obtain ⟨⟨q, rfl⟩, rfl⟩ := (Finite.equivFin _).surjective x
  exact congrFun this q

variable {Blk Q : Type} [Fintype Blk] [Fintype Q] {I : Blk → Type} [∀ β, Fintype (I β)]
/-- the seed lemma for independent vectors `u q`, each given to a block `asg q` -/
theorem seed' (hY : Y.Nonempty) (γ : ∀ β, Gen K (I β)) (asg : Q → Blk) (η : Blk → ℝ)
    (h0 : ∀ β, 0 ≤ η β) (hη : ∀ β, (γ β).Eta Y (Nat.card {q // asg q = β}) (η β))
    (v : ∀ β, I β → V) (u : Q → V) (hu : ∀ q, u q ∈ span K (Set.range (v (asg q))))
    (N : Submodule K V) (b : V) (h : ∀ c : Q → K, ∑ q, c q • u q ∈ N → c = 0) :
    Pr (fun χ : ∀ β, (γ β).Coins Y => b + ∑ β, ∑ i, (γ β).vec (χ β) i • v β i ∈ N) ≤ ∏ β, η β := by
  have := seed (Z := Unit) hY γ _ η h0 hη v (fun β x => u ((Finite.equivFin _).symm x).1)
    (fun β x => by obtain ⟨q, rfl⟩ := (Finite.equivFin _).symm x; exact hu q) (0 : PUnit →ₗ[K] V) 0 zero_le_one
    (fun _ _ _ => Pr_le_one _) univ N b fun c _ hc =>
      ⟨fun β _ => indep_fibres asg h c (by simpa using hc) β, rfl⟩
  rw [← Pr_equiv (Equiv.prodUnique _ Unit)]
  simpa using this

/-- the same with one more block `none` of any law -/
theorem seed_free {Z I₀ : Type} [Fintype Z] [Fintype I₀] (hY : Y.Nonempty) (γ : ∀ β, Gen K (I β))
    (asg : Q → Option Blk) (η : Blk → ℝ) (h0 : ∀ β, 0 ≤ η β)
    (hη : ∀ β, (γ β).Eta Y (Nat.card {q // asg q = some β}) (η β)) (c₀ : Z → I₀ → K) {η₀ : ℝ}
    (h0' : 0 ≤ η₀) (hη₀ : Hit c₀ (Nat.card {q // asg q = none}) η₀)
    (v : ∀ β, I β → V) (v₀ : I₀ → V) (u : Q → V)
    (hu : ∀ q β, asg q = some β → u q ∈ span K (Set.range (v β)))
    (hu₀ : ∀ q, asg q = none → u q ∈ span K (Set.range v₀))
    (N : Submodule K V) (b : V) (h : ∀ c : Q → K, ∑ q, c q • u q ∈ N → c = 0) :
    Pr (fun χ : (∀ β, (γ β).Coins Y) × Z => b + (∑ β, ∑ i, (γ β).vec (χ.1 β) i • v β i +
      ∑ i, c₀ χ.2 i • v₀ i) ∈ N) ≤ (∏ β, η β) * η₀ := by
  refine seed hY γ _ η h0 hη v (fun β x => u ((Finite.equivFin _).symm x).1)
    (fun β x => hu _ _ ((Finite.equivFin _).symm x).2)
    (Fintype.linearCombination K fun x => u ((Finite.equivFin {q // asg q = none}).symm x).1)
    (fun z => ∑ i, c₀ z i • v₀ i) h0' (fun N b hN => ?_) univ N b fun c c' hc => ?_
  · obtain ⟨π, hπ, hr⟩ := exists_proj N v₀ _ (fun x => hu₀ _ ((Finite.equivFin _).symm x).2) hN
    refine (Pr_mono fun z hz => funext fun x => ?_).trans (hη₀ _ hr (-π b))
    have := congrFun (hπ _ hz) x
    simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_comm (c₀ z _)] at this
    exact eq_neg_of_add_eq_zero_right this
  · have := indep_fibres asg h (fun o => Option.rec c' c o) (by rwa [Fintype.sum_option, add_comm])
    exact ⟨fun β _ => this (some β), this none⟩

/-- **Rado's theorem**, defect form, for sets of vectors modulo a subspace. -/
theorem rado [FiniteDimensional K V] {ι : Type} (A : ι → Set V) (s : Finset ι) :
    ∀ (N : Submodule K V) (θ : ℕ),
    (∀ J ⊆ s, finrank K N + #J ≤ finrank K (N ⊔ ⨆ j ∈ J, span K (A j) : Submodule K V) + θ) →
    ∃ s' ⊆ s, #s ≤ #s' + θ ∧ ∃ u : ι → V, (∀ j ∈ s', u j ∈ A j) ∧
      ∀ c : ι → K, ∑ j ∈ s', c j • u j ∈ N → ∀ j ∈ s', c j = 0 := by
  induction s using Finset.induction_on with
  | empty => exact fun N _ _ => ⟨∅, Subset.rfl, by simp, 0, by simp, by simp⟩
  | insert a s ha ih =>
    intro N θ h
    let F : Finset ι → Submodule K V := fun J => N ⊔ ⨆ j ∈ J, span K (A j)
    have mono : ∀ {J J'}, J ⊆ J' → F J ≤ F J' := fun hJ =>
      sup_le_sup_left (biSup_mono fun j hj => hJ hj) _
    have un : ∀ J J', F (J ∪ J') = F J ⊔ F J' := fun J J' => by
      simp only [F, Finset.iSup_union]; exact sup_sup_distrib_left _ _ _
    have h' : ∀ J ⊆ s, finrank K N + #J ≤ finrank K (F J) + θ := fun J hJ =>
      h J (hJ.trans (subset_insert _ _))
    rw [card_insert_of_notMem ha]
    by_cases hne : ∀ J ⊆ s, finrank K N + #J < finrank K (F J) + θ
    · have h0 := hne ∅ (empty_subset _)
      rw [show F ∅ = N by simp [F]] at h0
      obtain ⟨s', h1, h2, h3⟩ := ih N (θ - 1) fun J hJ => by
        have := hne J hJ
        simp only [F] at this
        omega
      exact ⟨s', h1.trans (subset_insert _ _), by omega, h3⟩
    push Not at hne
    obtain ⟨T, hT, hmax⟩ := exists_max_image
      {J ∈ s.powerset | finrank K (F J) + θ ≤ finrank K N + #J} card
      (let ⟨J, h1, h2⟩ := hne; ⟨J, mem_filter.2 ⟨mem_powerset.2 h1, h2⟩⟩)
    simp only [mem_filter, mem_powerset] at hT hmax
    have big : ∀ J ⊆ s, finrank K (F J) + θ ≤ finrank K N + #J → J ⊆ T := fun J hJ ht => by
      have h1 := finrank_sup_add_finrank_inf_eq (F J) (F T)
      have h2 := h' (J ∩ T) (inter_subset_left.trans hJ)
      have h2' := finrank_mono (_root_.le_inf (mono (inter_subset_left (s₁ := J) (s₂ := T)))
        (mono inter_subset_right))
      have h3 := card_union_add_card_inter J T
      have h4 := hmax (J ∪ T) ⟨union_subset hJ hT.1, by rw [un]; omega⟩
      rw [eq_of_subset_of_card_le subset_union_right h4]
      exact subset_union_left
    obtain ⟨x, hx, hxT⟩ : ∃ x ∈ A a, x ∉ F T := by
      by_contra hc
      push Not at hc
      have h1 := h (insert a T) (insert_subset_insert _ hT.1)
      rw [Finset.iSup_insert, sup_left_comm, sup_eq_right.2 (span_le.2 hc),
        card_insert_of_notMem fun q => ha (hT.1 q)] at h1
      have := hT.2
      simp only [F] at this
      omega
    have hxN : x ∉ N := fun q => hxT (mem_sup_left q)
    obtain ⟨s', hs', hcard, u, hu, hi⟩ := ih (N ⊔ span K {x}) θ fun J hJ => by
      rw [finrank_sup_span_singleton hxN, sup_right_comm]
      by_cases ht : finrank K (F J) + θ ≤ finrank K N + #J
      · have := finrank_sup_span_singleton (p := F J) fun q => hxT (mono (big J hJ ht) q)
        have := h' J hJ
        simp only [F] at *
        omega
      · have := finrank_mono (le_sup_left (a := F J) (b := span K {x}))
        simp only [F] at *
        omega
    have ha' : a ∉ s' := fun q => ha (hs' q)
    refine ⟨insert a s', insert_subset_insert _ hs', by rw [card_insert_of_notMem ha']; omega,
      Function.update u a x, fun j hj => ?_, fun c hc => ?_⟩
    · rcases mem_insert.1 hj with rfl | hj
      · simpa using hx
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha')]; exact hu j hj
    · rw [sum_insert ha', Function.update_self, sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha')]] at hc
      have h1 := hi c (by
        rw [← add_sub_cancel_left (c a • x) (∑ j ∈ s', c j • u j)]
        exact sub_mem (mem_sup_left hc) (mem_sup_right (smul_mem _ _ (mem_span_singleton_self _))))
      rw [sum_eq_zero fun j hj => by rw [h1 j hj, zero_smul], add_zero] at hc
      intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · by_contra hne
        exact hxN ((N.smul_mem_iff hne).1 hc)
      · exact h1 j hj

/-- `ρ` independent vectors `v (f t)` from distinct families `g t` -/
theorem rado' [FiniteDimensional K V] {P ι : Type} [Fintype ι] {ρ : ℕ} (hρ : ρ ≤ Fintype.card ι)
    (R : ι → P → Prop) (v : P → V) (N : Submodule K V) (h : ∀ J : Finset ι, finrank K N + #J ≤
      finrank K (N ⊔ ⨆ j ∈ J, span K (v '' {p | R j p}) : Submodule K V) + (Fintype.card ι - ρ)) :
    ∃ (g : Fin ρ → ι) (f : Fin ρ → P), g.Injective ∧ (∀ t, R (g t) (f t)) ∧
      ∀ c : Fin ρ → K, ∑ t, c t • v (f t) ∈ N → c = 0 := by
  obtain ⟨s', -, h1, u, hu, hi⟩ := rado (fun j => v '' {p | R j p}) univ N _ fun J _ => h J
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin ρ) (s := s')
    (by simp only [card_univ, Fintype.card_fin] at h1 ⊢; omega)
  have hg' : ∀ t, g t ∈ s' := fun t => hg ⟨t, rfl⟩
  choose f hf hf' using fun t => hu _ (hg' t)
  refine ⟨g, f, g.injective, hf, fun c hc => funext fun t => ?_⟩
  have := hi (Function.extend g c 0) (by
    rw [← sum_subset (s₁ := univ.map g) (fun j hj => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hj; exact hg' t) fun j _ hj => by
      rw [Function.extend_apply' _ _ _ (by simpa using hj)]; simp, sum_map]
    simpa only [g.injective.extend_apply, hf'] using hc) _ (hg' t)
  rwa [g.injective.extend_apply] at this

/-- vectors that are independent modulo `N` raise the dimension by their number -/
lemma rank_of_indep [FiniteDimensional K V] {ι : Type} (u : ι → V) (N : Submodule K V) (s : Finset ι)
    (h : ∀ c : ι → K, ∑ j ∈ s, c j • u j ∈ N → ∀ j ∈ s, c j = 0) (F : Submodule K V) (hN : N ≤ F)
    (hu : ∀ j ∈ s, u j ∈ F) : finrank K N + #s ≤ finrank K F := by
  have h' : ∀ c : s → K, ∑ j, c j • u j ∈ N → ∀ j, c j = 0 := fun c hc j => by
    have := h (fun j => if hj : j ∈ s then c ⟨j, hj⟩ else 0) (by
      rw [← sum_coe_sort]; simpa using hc) j j.2
    simpa using this
  have li : LinearIndependent K fun j : s => u j :=
    Fintype.linearIndependent_iff.2 fun c hc => h' c (hc ▸ N.zero_mem)
  have h1 := finrank_sup_add_finrank_inf_eq N (span K (Set.range fun j : s => u j))
  have h2 : N ⊓ span K (Set.range fun j : s => u j) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx'
    simp [h' c hx]
  rw [h2, finrank_bot, finrank_span_eq_card li, Fintype.card_coe] at h1
  have := finrank_mono (_root_.sup_le hN
    (span_le.2 (Set.range_subset_iff.2 fun j : s => hu j j.2)))
  omega
end PolyMultLevels
