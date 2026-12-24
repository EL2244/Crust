import PolyMultipliers.OracleProofDefinitions
import PolyMultipliers.NonzeroDeterminants
import PolyMultipliers.SumcheckComposition
/-! Pinned folds. -/
open Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels

lemma mul_le_card_prod {α β : Type} {s s' : Finset α} {t : Finset β} (p : α × β → Prop) {b : ℕ}
    (hs : s' ⊆ s) (h : ∀ a ∈ s', b ≤ #{y ∈ t | p (a, y)}) : #s' * b ≤ #{x ∈ s ×ˢ t | p x} := by
  rw [card_filter, sum_product]
  refine le_trans (card_nsmul_le_sum s' _ b fun a ha => ?_) (sum_le_sum_of_subset hs)
  rw [← card_filter]
  exact h a ha

lemma markov_step {α β : Type} [Fintype α] [Fintype β] (E : α × β → Prop) {θ η : ℝ} (hθ : 0 < θ)
    (h : Pr E ≤ η * θ) : Pr (fun a => θ ≤ Pr fun b => E (a, b)) ≤ η := by
  refine le_of_mul_le_mul_right (le_trans ?_ h) hθ
  rw [Pr_prod, Pr_eq_sum, div_mul_eq_mul_div, sum_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) (Nat.cast_nonneg _)
  split_ifs with h
  · rwa [one_mul]
  · rw [zero_mul]; exact Pr_nonneg _

lemma coins_rbr {Msg A : Type} [Fintype A] {η : ℝ≥0} (hη : 0 < η) : ∀ (i : ℕ) (E : (Fin i → A) → Prop),
    Pr E < η ^ i → (coins Msg A η i).RBR fun o => ¬ E o
  | 0, E, h => fun hE => by
    rw [Pr_congr (F := fun _ => True) fun a => by simpa [Subsingleton.elim a ![]] using hE] at h
    simp [Pr] at h
  | i + 1, E, h => fun _ => by
    rw [← Pr_equiv (Fin.consEquiv fun _ => A), pow_succ'] at h
    refine ⟨_, markov_step _ (by positivity) h.le, fun c hc => (Proto.rbr_bind _ _).2 ?_⟩
    exact coins_rbr hη i (fun o => E (Fin.cons c o)) (not_le.1 hc)

theorem spread_rounds {Msg A A₀ : Type} [Fintype A] [Fintype A₀] {η : ℝ≥0} (hη : 0 < η) {i : ℕ}
    {E : A₀ × (Fin i → A) → Prop} (h : Pr E ≤ η ^ (i + 1)) :
    (Proto.coin η A₀ fun a => (coins Msg A η i).bind fun o => .done (a, o)).RBR fun o => ¬ E o :=
  ⟨_, markov_step E (θ := η ^ i) (by positivity) (by rwa [← pow_succ']), fun a ha =>
    (Proto.rbr_bind _ _).2 (coins_rbr hη i (fun o => E (a, o)) (not_le.1 ha))⟩

variable {F V C X Pt : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [AddCommGroup C]
  [Module F C] [Fintype X] [Fintype Pt]

lemma on_line (col : X → V →ₗ[F] C) (W₀ W₁ : X → C) (f₀ f₁ : V) {j : ℕ} (G : Finset F)
    (h : ∀ α ∈ G, j < #{x | col x (f₀ + α • f₁) = W₀ x + α • W₁ x ∧
      ¬ (col x f₀ = W₀ x ∧ col x f₁ = W₁ x)}) : #G * j ≤ Fintype.card X := by
  have := card_mul_le_card_mul (s := G) (t := (univ : Finset X)) (fun α x =>
    col x (f₀ + α • f₁) = W₀ x + α • W₁ x ∧ ¬ (col x f₀ = W₀ x ∧ col x f₁ = W₁ x)) (m := j) (n := 1)
    (fun α hα => (h α hα).le.trans (card_le_card fun x hx =>
      (mem_bipartiteAbove _).2 (mem_filter.1 hx)))
    fun x _ => card_le_one.2 fun α hα β hβ => by_contra fun hne => by
      obtain ⟨-, a, c⟩ := (mem_bipartiteBelow _).1 hα
      obtain ⟨-, b, -⟩ := (mem_bipartiteBelow _).1 hβ
      rw [map_add, map_smul] at a b
      have e : (α - β) • (col x f₁ - W₁ x) = 0 := by
        rw [sub_smul, smul_sub, smul_sub, eq_sub_of_add_eq' a, eq_sub_of_add_eq' b]; abel
      have e1 := sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hne))
      exact c ⟨add_right_cancel (e1 ▸ a), e1⟩
  simpa using this

theorem one_fold (col : X → V →ₗ[F] C) (W₀ W₁ : X → C) (val : Pt → V →ₗ[F] F) {η₀ : ℝ} (h₀ : 0 ≤ η₀)
    (hv : ∀ v ≠ 0, Pr (fun p => val p v = 0) ≤ η₀) {A ℒ j₂ j₃ : ℕ} (h₂ : 0 < j₂) (h₃ : 0 < j₃)
    (hℒ : ∀ W : X → C, {f | A ≤ #{x | col x f = W x}}.encard ≤ ℒ) (τ : ℕ) :
    Pr (fun χ : Fin τ → Pt => ∃ a s, (Fintype.card X / j₂ + j₃ : ℝ) <
      #{α | Breaks col W₀ W₁ (fun t => val (χ t)) a s A j₂ α}) ≤
      (Fintype.card F * ℒ / j₃) ^ 3 * η₀ ^ τ := by
  have hf := fun α : F => Set.finite_of_encard_le_coe (hℒ fun x => W₀ x + α • W₁ x)
  let P : Finset (F × V) := univ.biUnion fun α => (hf α).toFinset.image fun f => (α, f)
  have hP : #P ≤ Fintype.card F * ℒ := card_biUnion_le_card_mul _ _ _ fun α _ =>
    card_image_le.trans (by
      have := hℒ fun x => W₀ x + α • W₁ x
      rwa [(hf α).encard_eq_coe_toFinset_card, Nat.cast_le] at this)
  let df : (F × V) × (F × V) × F × V → V := fun t =>
    (t.2.1.1 - t.2.2.1) • t.1.2 + (t.2.2.1 - t.1.1) • t.2.1.2 + (t.1.1 - t.2.1.1) • t.2.2.2
  refine (Pr_count (P ×ˢ P ×ˢ P) (fun t (χ : Fin τ → Pt) => df t ≠ 0 ∧ ∀ j, val (χ j) (df t) = 0)
    (c := j₃ * (j₃ * j₃)) (by positivity) ?_).trans ?_
  · rintro χ ⟨a, s, hb⟩
    generalize hG : ({α | Breaks col W₀ W₁ (fun t => val (χ t)) a s A j₂ α} : Finset F) = G at hb
    have hm : ∀ α ∈ G, Breaks col W₀ W₁ (fun t => val (χ t)) a s A j₂ α := fun α h => by
      rw [← hG] at h; exact (mem_filter.1 h).2
    choose! f f1 f2 f3 using hm
    have hj : j₃ < #G := by
      have : (0 : ℝ) ≤ Fintype.card X / j₂ := by positivity
      exact_mod_cast (show (j₃ : ℝ) < #G by linarith)
    have inj : Function.Injective fun α => (α, f α) := fun _ _ e => congrArg Prod.fst e
    have sub : ∀ {G' : Finset F}, G' ⊆ G → G'.image (fun α => (α, f α)) ⊆ P := fun h x hx => by
      obtain ⟨α, hα, rfl⟩ := mem_image.1 hx
      exact mem_biUnion.2 ⟨α, mem_univ _, mem_image.2 ⟨_, (hf α).mem_toFinset.2 (f2 α (h hα)), rfl⟩⟩
    refine le_trans (Nat.mul_le_mul_right _ (hj.le.trans_eq (card_image_of_injective G inj).symm))
      ((mul_le_card_prod (t := P ×ˢ P) (fun t => df t ≠ 0 ∧ ∀ j, val (χ j) (df t) = 0)
        (sub Subset.rfl) fun x hx => ?_).trans_eq (by congr))
    obtain ⟨α, hα, rfl⟩ := mem_image.1 hx
    refine le_trans (Nat.mul_le_mul_right _ (le_trans (by rw [card_erase_of_mem hα]; omega)
      (card_image_of_injective (G.erase α) inj).ge)) ((mul_le_card_prod (t := P)
        (fun t => df ((α, f α), t) ≠ 0 ∧ ∀ j, val (χ j) (df ((α, f α), t)) = 0)
        (sub (erase_subset α G)) fun y hy => ?_).trans_eq (by congr))
    obtain ⟨β, hβ, rfl⟩ := mem_image.1 hy
    obtain ⟨hne, hβ⟩ := mem_erase.1 hβ
    have hd : β - α ≠ 0 := sub_ne_zero.2 hne
    let g₁ : V := (β - α)⁻¹ • (f β - f α)
    have v1 : ∀ t, val (χ t) g₁ = s t := fun t => by
      simp only [g₁, map_smul, map_sub, f1 α hα t, f1 β hβ t, smul_eq_mul]; field_simp; ring
    have hl := on_line col W₀ W₁ (f α - α • g₁) g₁ (j := j₂) {γ ∈ G | f γ = f α - α • g₁ + γ • g₁}
      fun γ hγ => by
        obtain ⟨c, e⟩ := mem_filter.1 hγ
        rw [← e]
        exact not_le.1 fun h => f3 γ c ⟨_, _, fun t => ⟨by
          simp only [map_sub, map_smul, v1, f1 α hα t, smul_eq_mul]; ring, v1 t⟩, e, h⟩
    have hc := card_filter_add_card_filter_not (s := G) fun γ => f γ = f α - α • g₁ + γ • g₁
    have h1 : (#{γ ∈ G | f γ = f α - α • g₁ + γ • g₁} : ℝ) ≤ Fintype.card X / j₂ := by
      rw [le_div_iff₀ (by exact_mod_cast h₂)]; exact_mod_cast hl
    rw [← hc, Nat.cast_add] at hb
    have h2 : j₃ ≤ #{γ ∈ G | ¬ f γ = f α - α • g₁ + γ • g₁} := by
      exact_mod_cast (show (j₃ : ℝ) ≤ #{γ ∈ G | ¬ f γ = f α - α • g₁ + γ • g₁} by linarith)
    refine h2.trans ((card_image_of_injective _ inj).ge.trans (card_le_card fun y hy => ?_))
    have hy' := sub (filter_subset _ _) hy
    obtain ⟨γ, hγ, rfl⟩ := mem_image.1 hy
    obtain ⟨c, e⟩ := mem_filter.1 hγ
    simp only [mem_filter]
    refine ⟨hy', fun h0 => e (smul_right_injective V hd ?_), fun t => ?_⟩
    · simp only [df] at h0
      have e1 : (β - α) • g₁ = f β - f α := smul_inv_smul₀ hd _
      show (β - α) • f γ = (β - α) • (f α - α • g₁ + γ • g₁)
      rw [smul_add, smul_sub, smul_comm _ α, smul_comm _ γ, e1, ← sub_eq_zero, ← neg_eq_zero, ← h0]
      module
    · simp only [df, map_add, map_smul, f1 α hα t, f1 β hβ t, f1 γ c t, smul_eq_mul]; ring
  · have h1 := sum_le_card_nsmul (P ×ˢ P ×ˢ P) (fun t => Pr fun χ : Fin τ → Pt =>
      df t ≠ 0 ∧ ∀ j, val (χ j) (df t) = 0) (η₀ ^ τ) fun t _ => by
      by_cases h : df t = 0
      · exact (Pr_false fun _ h' => h'.1 h).trans_le (by positivity)
      refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) (hv _ h) τ)
      rw [← Fin.prod_const, ← Pr_pi]
      convert Pr_mono (α := Fin τ → Pt) (F := fun χ => ∀ j, val (χ j) (df t) = 0) ?_
      exact fun _ h => h.2
    have h2 : (#P : ℝ) ≤ Fintype.card F * ℒ := by exact_mod_cast hP
    rw [card_product, card_product, nsmul_eq_mul] at h1
    rw [div_pow, div_mul_eq_mul_div, pow_three, pow_three]
    push_cast at h1 ⊢
    refine div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      (by positivity)
    exact mul_le_mul h2 (mul_le_mul h2 h2 (by positivity) (by positivity)) (by positivity) (by positivity)

/-- after `i` more coins the next fold has many breaking coins -/
def Heavy {T : Type} (col : X → V →ₗ[F] C) (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F) (j j₃ : ℕ) :
    (R : ℕ) → ℕ → (X → (Fin R → Bool) → C) → (i : ℕ) → (Fin i → F) → Prop
  | 0, _, _, _, _ => False
  | R + 1, A, W, 0, _ => ∃ a s, (Fintype.card X / j + j₃ : ℝ) < #{α | Breaks (fun x => (col x).compLeft _)
      (fun x b => W x (Fin.cons false b)) (fun x b => W x (Fin.cons true b) - W x (Fin.cons false b))
      (val R) a s (A + j) j α}
  | R + 1, A, W, i + 1, c => Heavy col val j j₃ R (A + j) (fun x => (fun b => W x (Fin.cons false b)) +
      c 0 • fun b => W x (Fin.cons true b) - W x (Fin.cons false b)) i (Fin.tail c)

lemma Pr_exists_le {α : Type} [Fintype α] (R : ℕ) (E : ℕ → α → Prop) (θ : ℕ → ℝ)
    (h : ∀ i < R, Pr (E i) ≤ θ i) : Pr (fun a => ∃ i ∈ range R, E i a) ≤ ∑ i ∈ range R, θ i := by
  have := Pr_count (range R) E (Bad := fun a => ∃ i ∈ range R, E i a) one_pos
    fun a ⟨t, h1, h2⟩ => card_pos.2 ⟨t, mem_filter.2 ⟨h1, h2⟩⟩
  rw [Nat.cast_one, div_one] at this
  exact this.trans (sum_le_sum fun i hi => h i (mem_range.1 hi))

lemma folds_rbr {T : Type} (col : X → V →ₗ[F] C) (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F)
    {ε : ℝ≥0} {j j₃ : ℕ} (R : ℕ) : ∀ (θ : ℕ → ℝ) (A : ℕ) (W : X → (Fin R → Bool) → C), (∀ i, 0 < θ i) →
      (Fintype.card X / j + j₃) / Fintype.card F + ∑ i ∈ range R, θ i ≤ ε →
      (∀ i < R, Pr (Heavy col val j j₃ R A W i) < θ i ^ i) → (folds col val ε j R A W).RBR id := by
  induction R with
  | zero => exact fun _ _ _ _ _ _ => trivial
  | succ R ih =>
    intro θ A W hθ hε h m
    rw [sum_range_succ'] at hε
    have h0 : ¬ Heavy col val j j₃ (R + 1) A W 0 ![] := fun hE => by
      have := h 0 (Nat.succ_pos _)
      rw [Pr_congr (E := Heavy col val j j₃ (R + 1) A W 0) (F := fun _ => True)
        fun a => iff_true_intro hE] at this
      simp [Pr] at this
    have h1 := Pr_exists_le R (fun i (α : F) => θ (i + 1) ^ i ≤ Pr fun c : Fin i → F =>
      Heavy col val j j₃ (R + 1) A W (i + 1) (Fin.cons α c)) (fun i => θ (i + 1)) fun i hi => by
        have := h (i + 1) (by omega)
        rw [← Pr_equiv (Fin.consEquiv fun _ => F), pow_succ'] at this
        simp only [Fin.consEquiv, Equiv.coe_fn_mk] at this
        exact markov_step (fun x : F × (Fin i → F) => Heavy col val j j₃ (R + 1) A W (i + 1)
          (Fin.cons x.1 x.2)) (pow_pos (hθ _) _) this.le
    have h2 := div_le_div_of_nonneg_right (not_lt.1 fun h => h0 ⟨m.1, m.2, h⟩)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card F))
    have h3 : (Fintype.card X / j + j₃) / Fintype.card F + ∑ i ∈ range R, θ (i + 1) ≤ ε := by
      clear h1 h2 h
      linarith [hθ 0]
    refine ⟨_, (Pr_or_le _ _).trans ((add_le_add h2 h1).trans h3), fun α hα =>
      (Proto.rbr_bind _ _).2 ((ih (fun i => θ (i + 1)) _ _ (fun _ => hθ _) h3
        fun i hi => not_le.1 fun h => hα (Or.inr ⟨i, mem_range.2 hi, h.trans_eq ?_⟩)).mono
          fun ok ho => ?_)⟩
    · refine congrArg Pr (funext fun c => ?_)
      simp only [Heavy, Fin.cons_zero, Fin.tail_cons]
    · exact ⟨fun h => hα (Or.inl h), ho⟩

theorem pinned_folds (col : X → V →ₗ[F] C) (val : ∀ R : ℕ, Pt → ((Fin R → Bool) → V) →ₗ[F] F)
    {A₁ ℒ j₂ j₃ τ R : ℕ} {η₀ : ℝ} (h₀ : 0 ≤ η₀)
    (hv : ∀ R' ≤ R, ∀ v ≠ 0, Pr (fun p => val R' p v = 0) ≤ η₀)
    (h₂ : 0 < j₂) (h₃ : 0 < j₃) (hℒ : ∀ R' ≤ R, ∀ W : X → (Fin R' → Bool) → C,
      {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}}.encard ≤ ℒ) {θ : ℕ → ℝ} (hθ : ∀ i, 0 < θ i)
    (hη : ∀ i < R, (Fintype.card F * ℒ / j₃) ^ 3 * η₀ ^ τ ≤ θ i ^ (i + 1)) {ε₁ ε : ℝ≥0}
    (hε₁ : ℒ.choose 2 * η₀ ^ τ + ∑ i ∈ range R, θ i ≤ ε₁)
    (hε : (Fintype.card X / j₂ + j₃) / Fintype.card F + ∑ i ∈ range R, θ i ≤ ε)
    (W : X → (Fin R → Bool) → C) :
    (Proto.coin ε₁ (Fin τ → Pt) fun χ => (folds col (fun R t => val R (χ t)) ε j₂ R A₁ W).bind fun ok =>
      .done (Set.InjOn (fun f t => val R (χ t) f) {f | A₁ ≤ #{x | (col x).compLeft _ f = W x}} ∧
        ok)).RBR id := by
  have key : ∀ R' ≤ R, ∀ (A : ℕ) (W : X → (Fin R' → Bool) → C) (i : ℕ) (c : Fin i → F), A₁ ≤ A →
      Pr (fun χ : Fin τ → Pt => Heavy col (fun R t => val R (χ t)) j₂ j₃ R' A W i c) ≤
        (Fintype.card F * ℒ / j₃) ^ 3 * η₀ ^ τ := by
    intro R'
    induction R' with
    | zero => exact fun _ _ _ _ _ _ => (Pr_false fun _ h => h).trans_le (by positivity)
    | succ R' ih =>
      rintro hR A W (_ | i) c hA
      · refine one_fold _ _ _ (val R') h₀ (hv R' (Nat.le_of_succ_le hR)) h₂ h₃ (fun W => le_trans
          (Set.encard_le_encard fun f hf => ?_) (hℒ R' (Nat.le_of_succ_le hR) W)) τ
        simp only [Set.mem_ofPred_eq] at hf ⊢
        exact le_trans (by omega) (hf.trans_eq (by congr))
      · exact ih (Nat.le_of_succ_le hR) _ _ _ _ (by omega)
  have h1 := names_separate (K := F) (name := fun (χ : Fin τ → Pt) f t => val R (χ t) f)
    (ε := η₀ ^ τ) (by positivity) (fun g₀ g hg => by
      refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) (hv R le_rfl _ (hg.ne_zero 0)) τ)
      rw [← Fin.prod_const, ← Pr_pi]
      convert Pr_mono (α := Fin τ → Pt) (F := fun χ => ∀ t, val R (χ t) (g 0 - g₀) = 0) ?_
      exact fun χ h t => by rw [map_sub, sub_eq_zero]; exact congrFun (h 0) t) (hℒ R le_rfl W)
  have h2 := Pr_exists_le R (fun i (χ : Fin τ → Pt) => θ i ^ i ≤
    Pr (Heavy col (fun R t => val R (χ t)) j₂ j₃ R A₁ W i)) θ fun i hi => by
      refine markov_step (fun x : (Fin τ → Pt) × (Fin i → F) =>
        Heavy col (fun R t => val R (x.1 t)) j₂ j₃ R A₁ W i x.2) (pow_pos (hθ _) _) ?_
      rw [Pr_swap, ← pow_succ']
      exact Pr_prod_le' (pow_pos (hθ _) _).le fun c => (key R le_rfl A₁ W i c le_rfl).trans (hη i hi)
  refine ⟨_, (Pr_or_le _ _).trans ((add_le_add h1 h2).trans hε₁), fun χ hχ => (Proto.rbr_bind _ _).2
    ((folds_rbr col _ R θ A₁ W hθ hε fun i hi => not_le.1 fun h =>
      hχ (Or.inr ⟨i, mem_range.2 hi, h⟩)).mono fun ok ho => ?_)⟩
  exact ⟨by_contra fun h => hχ (Or.inl h), ho⟩
end PolyMultLevels
