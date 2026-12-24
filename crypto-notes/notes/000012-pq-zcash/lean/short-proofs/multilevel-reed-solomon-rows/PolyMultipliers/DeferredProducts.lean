import PolyMultipliers.MergingCoins
/-! Fixed inner products that ride on the rounds. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F Q J V T : Type} [Field B] [Field F] [Algebra B F] [Fintype Q] [Fintype J] [Fintype T]
  [AddCommGroup V] [Module F V] {Dom : Finset B} {n : ℕ}

lemma sum_split (S : Finset (Fin n)) (p : (S → Bool) → F) (g : Fin n → Bool → F) :
    ∑ b : Fin n → Bool, p (fun i => b i) * ∏ i ∈ Sᶜ, g i (b i) =
      (∑ c, p c) * ∏ i ∈ Sᶜ, (g i true + g i false) := by
  simp only [prod_subtype (p := (· ∉ S)) (F := inferInstance) Sᶜ fun _ => mem_compl, ← Fintype.sum_bool]
  rw [Fintype.prod_sum, sum_mul_sum, ← Fintype.sum_prod_type',
    ← (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => Bool).sum_comp]
  rfl

theorem deferred_pad (τ : Term F n) :
    let P := fun b : Fin n → Bool => τ.p (fun i => b i) * ∏ i ∈ τ.usesᶜ, if b i then 1 else 0
    let R := fun b : Fin n → Bool => τ.q fun i => b i
    ∑ b, P b * R b = τ.value ∧ ∀ ξ, (∑ b, eqw ξ b * P b) * ∑ b, eqw ξ b * R b = τ.at ξ := by
  refine ⟨?_, fun ξ => ?_⟩
  · have := sum_split τ.uses (fun c => τ.p c * τ.q c) fun _ x => if x then 1 else 0
    simp only [mul_right_comm (τ.p _) (τ.q _)] at this
    rw [this]
    simp [Term.value]
  have e : ∀ b : Fin n → Bool, eqw ξ b = (∏ i : τ.uses, if b i then ξ i else 1 - ξ i) *
      ∏ i ∈ τ.usesᶜ, if b i then ξ i else 1 - ξ i := fun b => by
    rw [prod_coe_sort τ.uses fun i => if b i then ξ i else 1 - ξ i, prod_mul_prod_compl, eqw]
  have h1 := sum_split τ.uses (fun c => (∏ i : τ.uses, if c i then ξ i else 1 - ξ i) * τ.p c)
    fun i x => (if x then ξ i else 1 - ξ i) * if x then 1 else 0
  have h2 := sum_split τ.uses (fun c => (∏ i : τ.uses, if c i then ξ i else 1 - ξ i) * τ.q c)
    fun i x => if x then ξ i else 1 - ξ i
  rw [Term.at, mul_right_comm]
  congr 1
  · refine Eq.trans (sum_congr rfl fun b _ => ?_) (h1.trans (by simp))
    rw [e, prod_mul_distrib]; ring
  · refine Eq.trans (sum_congr rfl fun b _ => ?_) (h2.trans (by simp))
    rw [e]; ring

variable [Fintype F]
lemma cube_eq {V' : Type} [AddCommGroup V'] [Module F V'] : ∀ (n : ℕ) (w : (Fin n → Bool) → Dual F V)
    (w' : (Fin n → Bool) → Dual F V') (v : F), cubeRounds n w v =
      (cubeRounds n w' v).bind fun o => .done (o.1, ∑ b, eqw o.1 b • w b, o.2.2)
  | 0, w, w', v => by
    simp [cubeRounds, Proto.bind, eqw, Fintype.sum_subsingleton _ ![], - univ_unique]
  | n + 1, w, w', v => by
    simp only [cubeRounds, Proto.bind]
    congr 1; funext q; congr 1; funext ξ
    rw [cube_eq n _ (fun b => (1 - ξ) • w' (Fin.cons false b) + ξ • w' (Fin.cons true b)),
      Proto.bind_assoc, Proto.bind_assoc]
    congr 1; funext o
    simp only [Proto.bind]
    rw [← sum_eqw_cons ξ o.1 w]

lemma lift_terms (w : (Fin n → Bool) → Dual F V) (f : (Fin n → Bool) → V) (c : T → F)
    (tm : T → Term F n) : ∃ (w' : (Fin n → Bool) → Dual F (V × (T → F)))
      (f' : (Fin n → Bool) → V × (T → F)),
      ∑ b, w' b (f' b) = ∑ b, w b (f b) + ∑ t, c t * (tm t).value ∧
      ∀ ξ, (∑ b, eqw ξ b • w' b) (∑ b, eqw ξ b • f' b) =
        (∑ b, eqw ξ b • w b) (∑ b, eqw ξ b • f b) + ∑ t, c t * (tm t).at ξ := by
  have := fun t => (⟨_, _, deferred_pad (tm t)⟩ : ∃ P R : (Fin n → Bool) → F,
    ∑ b, P b * R b = (tm t).value ∧ ∀ ξ, (∑ b, eqw ξ b * P b) * ∑ b, eqw ξ b * R b = (tm t).at ξ)
  choose P R h1 h2 using this
  refine ⟨fun b => (w b).coprod (∑ t, (c t * P t b) • LinearMap.proj t), fun b => (f b, fun t => R t b),
    ?_, fun ξ => ?_⟩
  · simp only [LinearMap.coprod_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, sum_add_distrib, ← h1, mul_sum, mul_assoc]
    rw [sum_comm]
  · have e : ∑ b, eqw ξ b • ((f b, fun t => R t b) : V × (T → F)) =
        (∑ b, eqw ξ b • f b, fun t => ∑ b, eqw ξ b * R t b) := by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum]
    rw [e]
    simp only [LinearMap.coprod_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul, mul_add, sum_add_distrib, ← h2]
    congr 1
    rw [sum_congr rfl fun b _ => mul_sum univ _ (eqw ξ b), sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun b _ => by ring

theorem deferred_sound (w : (Fin n → Bool) → Dual F V) (c : T → F) (tm : T → Term F n) (v : F)
    (f : (Fin n → Bool) → V) (h : ∑ b, w b (f b) + ∑ t, c t * (tm t).value ≠ v) :
    (cubeRounds n w v).RBR fun o =>
      o.2.1 (∑ b, eqw o.1 b • f b) + ∑ t, c t * (tm t).at o.1 ≠ o.2.2 := by
  obtain ⟨w', f', h1, h2⟩ := lift_terms w f c tm
  have := cube_sound n w' v f' (h1 ▸ h)
  rw [cube_eq n w' w', Proto.rbr_bind] at this
  rw [cube_eq n w w', Proto.rbr_bind]
  simpa only [Proto.RBR, h2] using this

theorem deferred_honest (w : (Fin n → Bool) → Dual F V) (c : T → F) (tm : T → Term F n)
    (f : (Fin n → Bool) → V) :
    (cubeRounds n w (∑ b, w b (f b) + ∑ t, c t * (tm t).value)).Complete fun o =>
      o.2.1 (∑ b, eqw o.1 b • f b) + ∑ t, c t * (tm t).at o.1 = o.2.2 := by
  obtain ⟨w', f', h1, h2⟩ := lift_terms w f c tm
  have := cube_complete n w' f'
  rw [cube_eq n w' w', Proto.complete_bind, h1] at this
  rw [cube_eq n w w', Proto.complete_bind]
  simpa only [Proto.Complete, h2] using this

lemma fibre_sum {A : Type} [AddCommMonoid A] (idx : J → Fin n → Bool) (g : (Fin n → Bool) → J → A) :
    ∑ b, ∑ j with idx j = b, g b j = ∑ j, g (idx j) j := by
  rw [← sum_fiberwise univ idx]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

lemma merged_eq {A : Type} [Fintype A] {H : ℕ} (idx : J → Fin n → Bool) (w : A → (Fin n → Bool) → Dual F F[X])
    (tm : A → T → Term F n) (γ : A → F) (f : Table B J H) :
    ∑ b, (∑ a, γ a • w a b) (∑ j with idx j = b, (f j : B[X]).map (algebraMap B F)) +
      ∑ x : A × T, γ x.1 * (tm x.1 x.2).value =
      ∑ a, γ a * (∑ j, w a (idx j) ((f j : B[X]).map (algebraMap B F)) + ∑ t, (tm a t).value) := by
  simp only [map_sum, fibre_sum idx, Fintype.sum_prod_type, mul_add, sum_add_distrib, mul_sum,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [sum_comm]

lemma folded_eq {H : ℕ} (idx : J → Fin n → Bool) (ξ : Fin n → F) (f : Table B J H) :
    ∑ b, eqw ξ b • ∑ j with idx j = b, (f j : B[X]).map (algebraMap B F) =
      fold (fun j => eqw ξ (idx j)) fun j => (f j : B[X]) := by
  simp only [smul_sum, fibre_sum idx, fold, C_mul']

theorem deferred_tables {A Γ : Type} [Fintype A] [Fintype Γ] {H Θ : ℕ} {εq εm : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Q → A → T → Term F n)
    (v : Q → A → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
      ∑ t, (tm q a t).value = v q a) → eqs f ∧ ∀ x ∈ pts q, pass f x) :
    S1 (fun f => eqs f ∧ Θ < #{x | pass f x}) (handDownDeferred εq εm cf w tm v)
      (fun o j => eqw o.1 (idx j)) fun o => {h | o.2.1 h = o.2.2} := by
  intro f hf
  have h0 : Pr (fun q => ∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
      ∑ t, (tm q a t).value = v q a) ≤ εq := by
    by_cases h0 : eqs f
    · refine le_trans ?_ (hq {x | pass f x} (not_lt.1 fun hc => hf ⟨h0, hc⟩))
      apply Pr_mono
      exact fun q hq x hx => mem_filter.2 ⟨mem_univ _, (h f q hq).2 x hx⟩
    · exact (Pr_false fun q hq => h0 (h f q hq).1).trans_le εq.2
  refine ⟨fun c => ∑ a, cf c.2 a • (∑ j, w c.1 a (idx j) ((f j : B[X]).map (algebraMap B F)) +
    ∑ t, (tm c.1 a t).value - v c.1 a) = 0, ?_, fun c hc => (Proto.rbr_bind _ _).2
      ((deferred_sound _ (fun x : A × T => cf c.2 x.1) (fun x => tm c.1 x.1 x.2) _
        (fun b => ∑ j with idx j = b, (f j : B[X]).map (algebraMap B F)) fun e => hc ?_).mono
        fun o ho e => ho ?_)⟩
  · refine (Pr_prod_le (Bad := fun q => ∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
      ∑ t, (tm q a t).value = v q a) (q := εm)
      zero_le_one εm.2 (fun _ _ => Pr_le_one _) fun q hq => ?_).trans ?_
    · exact hm (fun a => ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
        ∑ t, (tm q a t).value - v q a) fun h0 => hq fun a => sub_eq_zero.1 (congrFun h0 a)
    · push_cast
      linarith
  · rw [merged_eq idx (w c.1) (tm c.1) (cf c.2)] at e
    simp only [smul_eq_mul, mul_sub, sum_sub_distrib, e, sub_self]
  · rw [folded_eq, Fintype.sum_prod_type, ← eq_sub_iff_add_eq]
    simpa only [mul_sum, Set.mem_ofPred_eq] using e

theorem deferred_complete {A Γ : Type} [Fintype A] [Fintype Γ] {H : ℕ} {εq εm : ℝ≥0}
    (cf : Γ → A → F) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (tm : Q → A → T → Term F n)
    (v : Q → A → F) (f : Table B J H)
    (h : ∀ q a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) +
      ∑ t, (tm q a t).value = v q a) :
    (handDownDeferred εq εm cf w tm v).Complete fun o =>
      o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2 := by
  intro c
  have := deferred_honest (fun b => ∑ a, cf c.2 a • w c.1 a b)
    (fun x : A × T => cf c.2 x.1) (fun x => tm c.1 x.1 x.2)
    fun b => ∑ j with idx j = b, (f j : B[X]).map (algebraMap B F)
  rw [merged_eq idx (w c.1) (tm c.1) (cf c.2)] at this
  simp only [h] at this
  refine (Proto.complete_bind _ _).2 (this.mono fun o ho => ?_)
  rw [folded_eq, Fintype.sum_prod_type, ← eq_sub_iff_add_eq] at ho
  simpa only [Proto.Complete, mul_sum] using ho
end PolyMultLevels
