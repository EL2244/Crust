import ProjectedQuotients.StaggeredNames
import ProjectedQuotients.ExtraRoundSoundness
import ProjectedQuotients.CertifiedRowConclusion
import ProjectedQuotients.SmallFacts
/-! The union bound and the convexity of the solution dimensions; `staggered_test` over all of `K`; binding and completeness; small facts. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace ProjQuotientTest
open PolyMultLevels (Pr IsGenerator Pr_mono Proto LastRound)
variable {B K W ι : Type} [Field B] [Fintype B] [Field K] [Algebra B K] [Fintype K] [Fintype W] [Fintype ι]
  {d n : ℕ} {x : ι → B} {U : ι → W → B} {ξ v : K} {ψ : W → K} {Pl : Submodule B[X] (Vec B W)}

lemma JS_step (hξ : IsGenerator B ξ) (T : Finset ι) (p : ι) :
    finrank B (JS hξ d x U ψ v Pl T) ≤ finrank B (JS hξ d x U ψ v Pl (insert p T)) + 1 := by
  have : Module.Finite B K := .of_finite
  by_cases h : JS hξ d x U ψ v Pl T ≤ JS hξ d x U ψ v Pl (insert p T)
  · exact (Submodule.finrank_mono h).trans (Nat.le_succ _)
  obtain ⟨a, ⟨g, a1, a2, a3⟩, na⟩ := SetLike.not_le_iff_exists.1 h
  have ne : ¬ Agrees1 x U ξ ψ v a g p := fun e => na ⟨g, a1, a2, forall_mem_insert _ _ _ |>.2 ⟨e, a3⟩⟩
  have le : JS hξ d x U ψ v Pl T ≤ JS hξ d x U ψ v Pl (insert p T) ⊔ B ∙ a := fun b ⟨g', b1, b2, b3⟩ => by
    let δ := fun (a : K) (g : B[X]) => g.eval (x p) -
      (repL hξ (a * ((∑ i, U p i • ψ i - v) / (algebraMap B K (x p) - ξ)))).coeff (finrank B K - 1)
    have d0 : δ a g ≠ 0 := sub_ne_zero.2 ne
    obtain ⟨t, ht⟩ : ∃ t : B, δ b g' = t * δ a g := ⟨_, (div_mul_cancel₀ _ d0).symm⟩
    refine Submodule.mem_sup.2 ⟨b - t • a, ⟨g' - t • g, sub_mem b1 (Submodule.smul_mem _ _ a1), fun φ h =>
      mem_Lam.2 ?_, forall_mem_insert _ _ _ |>.2 ⟨?_, fun q hq => ?_⟩⟩, t • a,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a), sub_add_cancel _ _⟩
    · have h1 := mem_Lam.1 (a2 h)
      have h2 := mem_Lam.1 (b2 h)
      simp only [rep_eq hξ, sub_mul, smul_mul_assoc, map_sub, map_smul, mul_sub, sum_sub_distrib, mul_smul_comm,
        ← smul_sum] at h1 h2 ⊢
      rw [h1, h2]
      simp only [smul_eq_C_mul]; ring
    · simp only [Agrees1, δ, rep_eq hξ, sub_mul, smul_mul_assoc, map_sub, map_smul, eval_sub, eval_smul, coeff_sub,
        coeff_smul, smul_eq_mul] at ht ⊢
      linear_combination ht
    · have h1 := a3 q hq
      have h2 := b3 q hq
      simp only [Agrees1, rep_eq hξ, sub_mul, smul_mul_assoc, map_sub, map_smul, eval_sub, eval_smul, coeff_sub,
        coeff_smul] at h1 h2 ⊢
      rw [h1, h2]
  exact (Submodule.finrank_mono le).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left ((finrank_span_le_card _).trans (by simp)) _))

lemma choose_up {n a : ℕ} : ∀ b, a ≤ b → 2 * b ≤ n → n.choose a ≤ n.choose b := fun b h => by
  induction h with
  | refl => exact fun _ => le_rfl
  | step _ ih => exact fun h => (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma greedy_sub' {T : Finset ι} (J : Finset ι → Submodule B K) (anti : ∀ S T, S ⊆ T → J T ≤ J S)
    (h : ∀ T', (∀ p ∈ T, J T' ≤ J (insert p T')) → J T' ≤ J T) :
    ∀ ν, finrank B (J T) + ν ≤ finrank B (J ∅) → ∃ T' ⊆ T, #T' ≤ ν ∧ finrank B (J T') + ν ≤ finrank B (J ∅)
  | 0, _ => ⟨∅, empty_subset _, le_rfl, le_rfl⟩
  | ν + 1, hν => by
    obtain ⟨T', a, b, c⟩ := greedy_sub' J anti h ν (by omega)
    by_cases e : ∀ p ∈ T, J T' ≤ J (insert p T')
    · exact ⟨T', a, by omega, by have := Submodule.finrank_mono (h T' e); omega⟩
    · push Not at e
      obtain ⟨p, hp, e⟩ := e
      have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti _ _ (subset_insert p T')) e)
      exact ⟨insert p T', insert_subset hp a, (card_insert_le _ _).trans (by omega), by omega⟩

theorem unionStaggered' (hξ : IsGenerator B ξ) (hn : Fintype.card ι ≤ n) (h0 : ∃ a ∈ Pl, a.1 ≠ 0) {ν : ℕ} (hν : 2 * ν ≤ n) :
    Pr (fun γ₀ => ∃ T, finrank B (JS hξ d x U ψ v Pl T) + ν ≤ finrank B K ∧ γ₀ ∈ JS hξ d x U ψ v Pl T) ≤
      ws (Fintype.card B) n 1 (0, ν) := by
  have anti : ∀ S T, S ⊆ T → JS hξ d x U ψ v Pl T ≤ JS hξ d x U ψ v Pl S :=
    fun S T h _ ⟨g, a, b, c⟩ => ⟨g, a, b, fun p hp => c p (h hp)⟩
  have low : ∀ T, finrank B (JS hξ d x U ψ v Pl ∅) ≤ finrank B (JS hξ d x U ψ v Pl T) + #T := fun T => by
    induction T using Finset.induction_on with
    | empty => rfl
    | insert p T hp ih => have := JS_step (d := d) (x := x) (U := U) (ψ := ψ) (v := v) (Pl := Pl) hξ T p
                          rw [card_insert_of_notMem hp]; omega
  have top := (JS hξ d x U ψ v Pl ∅).finrank_le
  refine (union_le' {T ∈ powersetCard (finrank B (JS hξ d x U ψ v Pl ∅) + ν - finrank B K) univ |
    finrank B (JS hξ d x U ψ v Pl T) + ν ≤ finrank B K} (fun T γ => γ ∈ JS hξ d x U ψ v Pl T) (N := n.choose ν)
    (by positivity) ?_ (fun T h => (Pr_sub_iff _ ν).2 (mem_filter.1 h).2) ?_).trans
    (le_of_eq (by simp [ws, div_eq_mul_inv]))
  · exact_mod_cast (card_filter_le _ _).trans ((card_powersetCard _ _).trans_le ((Nat.choose_le_choose _ hn).trans
      (choose_up _ (by omega) hν)))
  · rintro γ₀ ⟨T, t2, t3⟩
    have := Submodule.finrank_mono (anti ∅ T (empty_subset _))
    obtain ⟨T', a, b, c⟩ := greedy_sub' (T := T) _ anti (fun T' h γ ⟨g, a, b, c⟩ => ⟨g, a, b, fun p hp => by
      obtain ⟨g', -, b', c'⟩ := h p hp ⟨g, a, b, c⟩
      exact g1_unique h0 b' b ▸ c' p (mem_insert_self _ _)⟩)
      (finrank B (JS hξ d x U ψ v Pl ∅) + ν - finrank B K) (by omega)
    have := low T'
    exact ⟨T', mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, by omega⟩, by omega⟩, anti _ _ a t3⟩

variable {As r r₀ c' e' : ℕ} {𝒜 : Finset K}
lemma NamesStaggered.mono {a b c a' b' c'' : ℝ} (h : NamesStaggered d x U 𝒜 As r r₀ c' e' a b c) (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c'') : NamesStaggered d x U 𝒜 As r r₀ c' e' a' b' c'' :=
  ((Pr_mono fun o => mt fun h v => ((Pr_mono fun γ => mt fun h g => (h g).imp fun φs h =>
    ⟨h.1, fun R' _ _ _ _ _ g e ψ' v' => (h.2 R' g e ψ' v').trans hc⟩).trans (h v)).trans hb).trans h).trans ha

lemma Pr_univ {Ψ : Type} [Fintype Ψ] (𝒜 : Finset K) (E : {ξ // ξ ∈ (univ : Finset K)} × Ψ → Prop) :
    Pr E ≤ Pr (fun o : 𝒜 × Ψ => E (⟨o.1.1, mem_univ _⟩, o.2)) + #𝒜ᶜ / Fintype.card K :=
  (PolyMultLevels.Pr_equiv ((Equiv.subtypeUnivEquiv mem_univ).symm.prodCongr (Equiv.refl Ψ)) E).ge.trans (Pr_restrict 𝒜 _)

lemma NamesStaggered.field {a b c : ℝ} (h : NamesStaggered d x U ({ξ | IsGenerator B ξ} : Finset K) As r r₀ c' e' a b c) :
    NamesStaggered d x U (univ : Finset K) As r r₀ c' e'
      (a + 2 * Fintype.card B ^ (finrank B K / 2) / Fintype.card B ^ finrank B K) b c := by
  refine (Pr_univ {ξ : K | IsGenerator B ξ} _).trans (add_le_add h ?_)
  rw [compl_filter, Module.card_eq_pow_finrank (K := B) (V := K), Nat.cast_pow]
  gcongr
  exact_mod_cast nongen_card

theorem honest_name {R R' : Type} [AddCommGroup R] [Module B R] [Module B[X] R] [IsScalarTower B B[X] R] [Finite R]
    [AddCommGroup R'] [Module B R'] [Module B[X] R'] [IsScalarTower B B[X] R'] [Finite R'] (hR : Gap B R 2)
    (hR' : Gap B R' 2) {ψ : W → R} {ψ' : W → R'} {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ))
    {S : Finset ι} (hS : Tr x S) (hd : d < #S) {s m : ℕ} {φs : Option (Vec B W)} (hφ : ∀ φ ∈ φs, IsFrac φ)
    (h : Pr (fun γ : (R × R') × ((∅ : Finset W) → B) →ₗ[B] Fin s → B => ¬ Found d x (fun p i => (f i).eval (x p))
      #S m r₀ ∅ ψ (∑ i, f i • ψ i) ψ' (∑ i, f i • ψ' i) φs γ) < 1) : φs = some (1, f) := by
  obtain ⟨γ, hγ⟩ : ∃ γ : (R × R') × ((∅ : Finset W) → B) →ₗ[B] Fin s → B, Found d x (fun p i => (f i).eval (x p))
      #S m r₀ ∅ ψ (∑ i, f i • ψ i) ψ' (∑ i, f i • ψ' i) φs γ := by
    by_contra c
    rw [PolyMultLevels.Pr_congr (F := fun _ => True) fun γ => iff_true_intro (not_exists.1 c γ)] at h
    simp [Pr] at h
  have e : defect (fun i => (ψ i, ψ' i)) (∑ i, f i • ψ i, ∑ i, f i • ψ' i) ((1, f) : Vec B W) = 0 := by
    rw [defect_apply, one_smul, sub_eq_zero]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  obtain ⟨g, hg⟩ := honest_all (hR.prod hR') x hf (O := ∅) (by simp) e γ
  obtain ⟨φ, a, -, -, -, b⟩ := hγ g S hS rfl fun p _ => hg p
  obtain ⟨t, ht⟩ := b (1, f) (mem_NS.2 ⟨⟨by simpa using hd, fun i => PolyMultLevels.deg_lt_mono (hf i) (by omega),
    fun p _ i => by simp⟩, e, by simp⟩)
  rw [Option.mem_def.1 a, frac_unique (φ := (1, f)) ⟨monic_one, fun g h _ => isUnit_of_dvd_one h⟩ (hφ φ a)
    one_ne_zero ((one_smul _ _).trans ht)]

variable {Out St Or Wit Qs : Type} [Fintype Qs] {R' : Out → Type} [∀ o, AddCommGroup (R' o)] [∀ o, Module B (R' o)]
  [∀ o, Module B[X] (R' o)] [∀ o, IsScalarTower B B[X] (R' o)] [∀ o, Finite (R' o)] {Dom : Finset B} {E : Ends W R'}
  {π : 𝒜 × (W → K) → K → K → degreeLT B d → St → Proto Out} {ε₁ εγ₁ εγ₂ εq : ℝ≥0}
  {Rd : Vec B W → Option Wit} {pts : Qs → Set Dom}

theorem staggered_complete (h𝒜 : ∀ ξ ∈ 𝒜, PolyMultLevels.IsGenerator B ξ) (he : 2 ≤ finrank B K)
    (hg' : ∀ o', Gap B (R' o') 2) {x : ι → B} {f : W → B[X]} (hf : ∀ i, (f i).degree < (d + 1 : ℕ))
    (hx : ∀ q, ∀ b ∈ pts q, ∃ p, x p = b) (o : 𝒜 × (W → K)) (γ₀ : K) :
    ∃ g₁ : degreeLT B d, ∀ (st : St) (π : Proto Out),
      (π.Complete fun o' => E.ok o' ∧ ∑ i, f i • E.ψ o' i = E.v o') →
      ((openingStaggered d x (fun p i => (f i).eval (x p)) E π εγ₂ o.1.1 o.2 (∑ i, aeval o.1.1 (f i) * o.2 i) γ₀ g₁ st).bind
        (points As Rd εq pts)).Complete fun out => out.accept := by
  have hξ := h𝒜 _ o.1.2
  have hg := (gap_field hξ).mono he
  obtain ⟨g₁, h1⟩ := honest (x := x) hg (O := ∅) (ψ := fun i => AEval.of B K _ (o.2 i)) hf (by simp) (gam1 hξ W γ₀)
  refine ⟨g₁ 0, fun st π hπ => (Proto.complete_bind _ _).2 ((Proto.complete_bind _ _).2 (hπ.mono fun o' h γ => ?_))⟩
  obtain ⟨g, h2⟩ := honest_all (hg.prod (hg' o')) x hf (O := ∅) (by simp)
    (ψ := fun i => (AEval.of B K _ (o.2 i), E.ψ o' i))
    (v := (AEval.of B K _ (∑ i, aeval o.1.1 (f i) * o.2 i), E.v o')) (by
      rw [defect_apply, one_smul, sub_eq_zero, ← h.2, ← sum_field]
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]) γ
  refine ⟨g, fun q => ⟨h.1, fun b hb => ?_⟩⟩
  obtain ⟨p, hp⟩ := hx q b hb
  refine ⟨p, mem_univ _, mem_filter.2 ⟨mem_univ _, ?_, h2 p⟩, hp⟩
  have := h1 p
  rw [sum_field, Agrees, Fin.forall_fin_one, word, quo_alg hg, Ring.inverse_eq_inv', ← div_eq_mul_inv] at this
  exact this

theorem staggered_fixed {x : ι → B} {U : ι → W → B} {a b : ℝ} {Rel : St → Wit → Prop}
    (h1 : NamesStaggered d x U 𝒜 As r r₀ c' e' a b εγ₂) (hgap : ∀ o', Gap B (R' o') c') (hdim : ∀ o', finrank B (R' o') ≤ e')
    (hπ : ∀ o v γ₀ g₁ st, SoundFF d r₀ E Rd (Rel st) (π o v γ₀ g₁ st)) (hq : LastRound pts (As - 1) εq) :
    Pr (fun o : 𝒜 × (W → K) => ¬ ∀ v : K, Pr (fun γ₀ : K => ¬ ∀ g₁ : degreeLT B d, ∃ w₀ : Option Wit, ∀ st,
      ((openingStaggered d x U E (π o v γ₀ g₁ st) εγ₂ o.1.1 o.2 v γ₀ g₁ st).bind (points As Rd εq pts)).RBR
        fun out => out.accept → out.extracted = w₀ ∧ ∃ w ∈ w₀, Rel st w) ≤ b) ≤ a := by
  refine (Pr_mono fun o => mt fun ho v => (Pr_mono fun γ₀ => mt fun hγ g₁ => ?_).trans (ho v)).trans h1
  obtain ⟨φs, hc, hφ⟩ := hγ g₁
  refine ⟨φs.bind Rd, fun st => (Proto.rbr_bind _ _).2 (Proto.RBR.mono (good := fun p => p.st = st ∧ p.Named As φs Rd Rel)
    (fun p hp => (hp.2.last hq).mono fun out h2 h3 => ⟨(h2.2 h3).1, (h2.2 h3).1 ▸ hp.1 ▸ (h2.2 h3).2⟩) ?_)⟩
  rw [openingStaggered, Proto.rbr_bind]
  have key : (π o v γ₀ g₁ st).RBR fun o' => ∀ φ ∈ φs, nrm d φ ≤ r₀ → E.ok o' →
      defect (E.ψ o') (E.v o') φ = 0 → ∃ w ∈ Rd φ, Rel st w := by
    by_cases h : ∃ φ ∈ φs, nrm d φ ≤ r₀ ∧ ¬ ∃ w ∈ Rd φ, Rel st w
    · obtain ⟨φ, h2, h3, h4⟩ := h
      refine (hπ o v γ₀ g₁ st φ (hc φ h2).1 h3 h4).mono fun o' h5 φ' h6 _ h7 h8 => ?_
      obtain rfl : φ = φ' := Option.mem_unique h2 h6
      exact (h5.elim (fun h => h h7) fun h => h h8).elim
    · exact Proto.rbr_of_forall (fun o' φ h2 h3 _ _ => by_contra fun h4 => h ⟨φ, h2, h3, h4⟩) _
  refine key.mono fun o' ho' => ⟨_, hφ (R' o') (hgap o') (hdim o') (E.ψ o') (E.v o'), fun γ hγ g =>
    ⟨rfl, fun hok S h1 h2 h3 => ?_⟩⟩
  obtain ⟨φ, h4, h8, h9, h5, h6⟩ := not_not.1 hγ g S h2 h3 fun p hp => (mem_filter.1 (h1 hp)).2
  exact ⟨φ, h4, (hc φ h4).1, ho' φ h4 h8.1 hok h9, h5, h6⟩

set_option exponentiation.threshold 20000 in
set_option maxRecDepth 100000 in
theorem main_numbers {a : ℕ} (h : (2 ^ 32) ^ 242 ≤ a + 2 * (2 ^ 32) ^ (242 / 2)) :
    bb 230685 (414 - 1) 729 (70 + 1) / ((2 ^ 32 : ℕ) : ℝ) ^ (2 * 70 + 2) + 2 * (1 / 2 ^ 130) +
      1.3 / ((2 ^ 32 : ℕ) : ℝ) ^ (2 * 4) ≤ 1 / 2 ^ 128 ∧
    ((414 : ℕ) + 2 * (70 : ℕ)) / a * (7 * ((70 : ℕ) + 1) / (1 / 2 ^ 130) * (Nat.choose 230685 414 / Nat.choose 729 414)) ^ 2 +
      2 * ((70 : ℕ) + 1) * bb 230685 (414 - 1) 729 (70 + 2) / (1 / 2 ^ 130 * ((2 ^ 32 : ℕ) : ℝ) ^ 242) ≤ (1 / 2 ^ 128 : ℝ) := by
  have k : ∀ a b c e t : ℕ, PolyMultLevels.ch a b ≤ 2 ^ t * PolyMultLevels.ch c e → (a.choose b / c.choose e : ℝ) ≤ 2 ^ t := fun a b c e t h => by
    rw [PolyMultLevels.ch_eq, PolyMultLevels.ch_eq] at h
    exact div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast h)
  have k1 : bb 230685 (414 - 1) 729 (70 + 1) ≤ 2 ^ 4380 := k 230685 484 658 413 _ (by decide +kernel)
  have k2 : bb 230685 (414 - 1) 729 (70 + 2) ≤ 2 ^ 4400 := k 230685 485 657 413 _ (by decide +kernel)
  have k3 := k 230685 414 729 414 3655 (by decide +kernel)
  have k4 : (2 ^ 7743 : ℝ) ≤ a := by
    have : 2 ^ 7743 + 2 * (2 ^ 32) ^ (242 / 2) ≤ (2 ^ 32) ^ 242 := by decide +kernel
    exact_mod_cast Nat.le_of_add_le_add_right (this.trans h)
  generalize bb 230685 (414 - 1) 729 (70 + 1) = y at *
  generalize bb 230685 (414 - 1) 729 (70 + 2) = y' at *
  have z0 : (0 : ℝ) ≤ Nat.choose 230685 414 / Nat.choose 729 414 := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  generalize (Nat.choose 230685 414 / Nat.choose 729 414 : ℝ) = z at *
  constructor
  · calc _ ≤ (2 ^ 4380 / ((2 ^ 32 : ℕ) : ℝ) ^ (2 * 70 + 2) + 2 * (1 / 2 ^ 130) +
        1.3 / ((2 ^ 32 : ℕ) : ℝ) ^ (2 * 4) : ℝ) := by gcongr
      _ ≤ _ := by norm_num
  · calc _ ≤ (((414 : ℕ) + 2 * (70 : ℕ)) / 2 ^ 7743 * (7 * ((70 : ℕ) + 1) / (1 / 2 ^ 130) * 2 ^ 3655) ^ 2 +
        2 * ((70 : ℕ) + 1) * 2 ^ 4400 / (1 / 2 ^ 130 * ((2 ^ 32 : ℕ) : ℝ) ^ 242) : ℝ) := by gcongr
      _ ≤ _ := by norm_num

theorem main_ex (Dom : Finset B) (U : Dom → W → B) (hB : Fintype.card B = 2 ^ 32) (hn : #Dom = 230685)
    (hK : finrank B K = 242) :
    Pr (fun o : gens B K × (W → K) => ¬ ∀ v : K, ∃ φs, ∀ (M : B[X]) [Finite (AdjoinRoot M)],
      (∀ p, Irreducible p → p ∣ M → 4 ≤ p.natDegree) → ∀ ψ' v',
      Pr (fun γ : K × AdjoinRoot M →ₗ[B] Fin 2 → B => ¬ Finds 414 U o.1.1 o.2 v ψ' v' 729 70 4 φs γ) ≤
        1 / 2 ^ 128) ≤ 1 / 2 ^ 128 := by
  have g : Fintype.card B ^ finrank B K ≤ #(gens B K) + 2 * Fintype.card B ^ (finrank B K / 2) := by
    convert gen_card (B := B) (K := K)
    ext; simp [gens, IsGenerator]
  have m := main_thm (K := K) U (k := 414) (r := 70) (As := 729) (c' := 4) (ε := 1 / 2 ^ 130) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by positivity)
  rw [hB, hK] at g
  rw [hB, hK, hn] at m
  refine ((Pr_mono fun o => mt fun h v => (h v).imp fun _ h => ?_).trans m).trans (main_numbers g).2
  intro M _ a b c
  exact (h M a b c).trans (main_numbers g).1
end ProjQuotientTest
