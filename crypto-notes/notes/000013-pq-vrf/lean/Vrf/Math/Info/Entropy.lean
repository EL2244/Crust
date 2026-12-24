import Vrf.Math.Info.KL
import LowerBounds.Seeds.Proof.Info
/-! # Conditional entropy: codes, Fano, chain rules, and information as divergence -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Math.Info
open Finset Real LowerBounds.Entropy
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {α β γ : Type*}

theorem Hc_eq_sum (w : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) :
    Hc w X Z = ∑ ω, w ω * (log (pa w Z ω) - log (pa w (fun ω => (X ω, Z ω)) ω)) := by
  rw [Hc, H, H, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- **Conditional Gibbs.** For each value of Z let v be weights of total at most one on the values of X. Then
H(X | Z) ≤ E log (1 / v(X)). -/
theorem Hc_le_code [Fintype α] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (v : γ → α → ℝ) (hv : ∀ z a, 0 ≤ v z a)
    (hv1 : ∀ z, ∑ a, v z a ≤ 1) (hpos : ∀ ω, 0 < w ω → 0 < v (Z ω) (X ω)) :
    Hc w X Z ≤ ∑ ω, w ω * -log (v (Z ω) (X ω)) := by
  have k := LowerBounds.Seeds.Stock.gibbs_atoms hw (fun ω => (X ω, Z ω)) (fun c => mass w Z c.2 * v c.2 c.1)
    (fun c => mul_nonneg (mass_nonneg hw _ _) (hv _ _)) (fun ω h => mul_pos (pa_pos hw Z h) (hpos ω h)) (by
      calc _ ≤ ∑ c ∈ (univ : Finset α) ×ˢ univ.image Z, mass w Z c.2 * v c.2 c.1 :=
            sum_le_sum_of_subset_of_nonneg (fun c hc => by
              simp only [mem_image] at hc
              obtain ⟨ω, -, rfl⟩ := hc; simp) fun c _ _ => mul_nonneg (mass_nonneg hw _ _) (hv _ _)
        _ = ∑ z ∈ univ.image Z, mass w Z z * ∑ a, v z a := by
            rw [sum_product_right]; simp [mul_sum]
        _ ≤ ∑ z ∈ univ.image Z, mass w Z z :=
            sum_le_sum fun z _ => mul_le_of_le_one_right (mass_nonneg hw _ _) (hv1 z)
        _ = 1 := sum_mass hw Z)
  rw [Hc_eq_sum, ← sub_nonneg, ← sum_sub_distrib]
  refine k.trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
  rcases (hw.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · have h1 : mass w Z (Z ω) ≠ 0 := (pa_pos hw Z h0).ne'
    simp only [pa] at *
    rw [log_mul h1 (hpos ω h0).ne']; ring

theorem Hc_le_log_card [Fintype α] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) : Hc w X Z ≤ log (Fintype.card α) :=
  (Hc_le_H hw X Z).trans (H_le_log_fintype hw X)

/-- A mixed cost is at most the binary entropy at any bound up to one half. -/
theorem mix_le_binEntropy {s η : ℝ} (hs : s ≤ η) (h0 : 0 ≤ s) (hη : η ≤ 1 / 2) :
    (1 - s) * -log (1 - η) + s * -log η ≤ binEntropy η := by
  rcases (h0.trans hs).eq_or_lt with e | e
  · have : s = 0 := le_antisymm (e ▸ hs) h0
    simp [← e, this]
  · have := log_le_log e (by linarith : η ≤ 1 - η)
    rw [binEntropy, log_inv, log_inv]; nlinarith

/-- **Codes with an exception.** Outside an event B of chance at most η ≤ 1/2 use the code v, and inside it name X
outright. -/
theorem Hc_le_code_except [Fintype α] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (B : Ω → Prop) {η : ℝ}
    (hB : prob w B ≤ η) (hη : η ≤ 1 / 2) (v : γ → α → ℝ) (hv : ∀ z a, 0 ≤ v z a) (hv1 : ∀ z, ∑ a, v z a ≤ 1)
    (hpos : ∀ ω, 0 < w ω → ¬B ω → 0 < v (Z ω) (X ω)) :
    Hc w X Z ≤ (∑ ω, if B ω then 0 else w ω * -log (v (Z ω) (X ω))) + η * log (Fintype.card α) + binEntropy η := by
  have s0 := prob_nonneg hw.nonneg B
  have η0 : 0 ≤ η := s0.trans hB
  obtain ⟨ω₀, -, -⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := w) (s := univ) (by simp [hw.sum_one])
  have : Nonempty α := ⟨X ω₀⟩
  have N1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hBη : ∀ ω, 0 < w ω → B ω → 0 < η := fun ω h hb => lt_of_lt_of_le (h.trans_le (le_prob hw.nonneg hb)) hB
  have a0 : ∀ z a, 0 ≤ (1 - η) * v z a := fun z a => mul_nonneg (by linarith) (hv z a)
  have b0 : 0 ≤ η / Fintype.card α := by positivity
  refine (Hc_le_code hw X Z (fun z a => (1 - η) * v z a + η / Fintype.card α) (fun z a => add_nonneg (a0 z a) b0)
    (fun z => by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
      nlinarith [hv1 z])
    (fun ω h => by
      by_cases hb : B ω
      · have := hBη ω h hb
        exact add_pos_of_nonneg_of_pos (a0 _ _) (by positivity)
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hpos ω h hb)) b0)).trans ?_
  have key : ∀ ω, w ω * -log ((1 - η) * v (Z ω) (X ω) + η / Fintype.card α) ≤
      (if B ω then 0 else w ω * -log (v (Z ω) (X ω))) + ((if B ω then w ω else 0) * (log (Fintype.card α) + -log η)
        + (if ¬B ω then w ω else 0) * -log (1 - η)) := by
    intro ω
    rcases (hw.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    by_cases hb : B ω
    · have := hBη ω h0 hb
      have l := log_le_log (by positivity : 0 < η / Fintype.card α) (le_add_of_nonneg_left (a0 (Z ω) (X ω)))
      rw [log_div this.ne' (by positivity)] at l
      simp only [hb, if_true, not_true, if_false]; nlinarith
    · have := hpos ω h0 hb
      have l := log_le_log (mul_pos (by linarith : 0 < 1 - η) this) (le_add_of_nonneg_right b0)
      rw [log_mul (by linarith) this.ne'] at l
      simp only [hb, if_false, not_false_iff, if_true]; nlinarith
  refine (sum_le_sum fun ω _ => key ω).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
  have e1 : (∑ ω, if ¬B ω then w ω else 0) = 1 - prob w B := by
    have := prob_add_not hw B; rw [prob_eq w fun a => ¬B a] at this; linarith
  have e2 : (∑ ω, if B ω then w ω else 0) = prob w B := rfl
  rw [e1, e2]
  nlinarith [mix_le_binEntropy hB s0 hη, log_nonneg N1]

/-- **Fano's inequality.** If a guess from Z misses X with chance at most η ≤ 1/2, then
H(X | Z) ≤ η log |values| + h(η). -/
theorem fano [Fintype α] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (g : γ → α) {η : ℝ}
    (hB : prob w (fun ω => g (Z ω) ≠ X ω) ≤ η) (hη : η ≤ 1 / 2) :
    Hc w X Z ≤ η * log (Fintype.card α) + binEntropy η := by
  have := Hc_le_code_except hw X Z _ hB hη (fun z a => if g z = a then 1 else 0)
    (fun z a => by split_ifs <;> norm_num) (fun z => by simp) (fun ω _ h => by simp at h; simp [h])
  refine this.trans (le_of_eq ?_)
  rw [sum_eq_zero, zero_add]
  intro ω _; by_cases h : g (Z ω) = X ω <;> simp [h]

theorem Hc_pair_le (hw : IsProb w) (X : Ω → α) (X' : Ω → β) (Z : Ω → γ) :
    Hc w (fun ω => (X ω, X' ω)) Z ≤ Hc w X Z + Hc w X' Z := by
  rw [Hc_pair hw]; linarith [submod hw X Z X']

/-- **Subadditivity** over a finite set of variables. -/
theorem Hc_on_le_sum {ι : Type*} {A : ι → Type*} (hw : IsProb w) (X : (i : ι) → Ω → A i) (Z : Ω → γ) (s : Finset ι) :
    Hc w (fun ω (i : s) => X i ω) Z ≤ ∑ i ∈ s, Hc w (X i) Z := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact (Hc_eq_zero_of_det hw fun _ _ _ => by funext i; exact absurd i.2 (notMem_empty _)).le
  | insert i s hi ih =>
    rw [sum_insert hi]
    refine le_trans (Hc_le_of_det hw (X' := fun ω => (X i ω, fun j : s => X j ω)) ?_)
      ((Hc_pair_le hw _ _ _).trans (by linarith))
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    funext ⟨j, hj⟩
    rcases mem_insert.1 hj with rfl | h
    · exact e.1.1
    · exact congrFun e.1.2 ⟨j, h⟩
theorem Hc_pi_le_sum {ι : Type*} [Fintype ι] {A : ι → Type*} (hw : IsProb w) (X : (i : ι) → Ω → A i) (Z : Ω → γ) :
    Hc w (fun ω i => X i ω) Z ≤ ∑ i, Hc w (X i) Z :=
  le_trans (Hc_le_of_det hw fun ω ω' e => by
    simp only [Prod.mk.injEq] at e
    funext i; exact congrFun e.1 ⟨i, mem_univ i⟩) (Hc_on_le_sum hw X Z univ)

/-- The first n variables of a sequence. -/
def upTo {A : ℕ → Type*} (X : (i : ℕ) → Ω → A i) (n : ℕ) (ω : Ω) : (i : Fin n) → A i := fun i => X i ω
/-- **Chain rule** for a sequence. -/
theorem Hc_chain {A : ℕ → Type*} (hw : IsProb w) (X : (i : ℕ) → Ω → A i) (Z : Ω → γ) (n : ℕ) :
    Hc w (upTo X n) Z = ∑ i ∈ range n, Hc w (X i) fun ω => (Z ω, upTo X i ω) := by
  induction n with
  | zero => simp only [range_zero, sum_empty]; exact Hc_eq_zero_of_det hw fun _ _ _ => by funext i; exact i.elim0
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← Hc_pair hw]
    have d1 : Det (upTo X (n + 1)) fun ω => (X n ω, upTo X n ω) := fun ω ω' e => by
      simp only [Prod.mk.injEq] at e
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact e.1
      · exact congrFun e.2 j
    have d2 : Det (fun ω => (X n ω, upTo X n ω)) (upTo X (n + 1)) := fun ω ω' e =>
      Prod.ext (congrFun e (Fin.last n)) (funext fun j => congrFun e j.castSucc)
    exact le_antisymm (Hc_le_of_det hw (det_trans d1 (det_fst _ _))) (Hc_le_of_det hw (det_trans d2 (det_fst _ _)))
/-- The falls in the entropy of S along growing views add up to at most H(S | first view). -/
theorem sum_falls_le (hw : IsProb w) (S : Ω → α) (V : ℕ → Ω → γ) (V' : ℕ → Ω → β) (n : ℕ)
    (h : ∀ i, Det (V' i) (V (i + 1))) : ∑ i ∈ range n, (Hc w S (V i) - Hc w S (V' i)) ≤ Hc w S (V 0) := by
  have : ∀ n, ∑ i ∈ range n, (Hc w S (V i) - Hc w S (V' i)) ≤ Hc w S (V 0) - Hc w S (V n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith [cond_mono hw (X := S) (h n)]
  linarith [this n, Hc_nonneg hw S (V n)]

theorem MI_nonneg (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) : 0 ≤ MI w X Z Y :=
  sub_nonneg.2 (submod hw X Y Z)
theorem MI_eq_sum (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    MI w X Z Y = ∑ ω, w ω * log (pa w (fun ω => (X ω, Z ω, Y ω)) ω /
      (pa w (fun ω => (X ω, Y ω)) ω * pa w (fun ω => (Z ω, Y ω)) ω / pa w Y ω)) := by
  rw [MI, Hc_eq_sum, Hc_eq_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rcases (hw.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  have e1 : pa w (fun ω => (Y ω, Z ω)) ω = pa w (fun ω => (Z ω, Y ω)) ω := by
    simp only [pa, mass, Prod.mk.injEq, and_comm]
  have e2 : pa w (fun ω => (X ω, Y ω, Z ω)) ω = pa w (fun ω => (X ω, Z ω, Y ω)) ω := by
    simp only [pa, mass, Prod.mk.injEq, and_comm]
  have := pa_pos hw (fun ω => (X ω, Z ω, Y ω)) h0
  have := pa_pos hw (fun ω => (X ω, Y ω)) h0
  have := pa_pos hw (fun ω => (Z ω, Y ω)) h0
  have := pa_pos hw Y h0
  rw [e1, e2, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]; ring
/-- The law of (X, Z, Y) when X and Z are drawn independently given Y. -/
def apart (w : Ω → ℝ) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) : α × γ × β → ℝ := fun c =>
  mass w (fun ω => (X ω, Y ω)) (c.1, c.2.2) * mass w (fun ω => (Z ω, Y ω)) c.2 / mass w Y c.2.2
/-- **Information is divergence** from the law in which X is drawn again given Y. -/
theorem MI_eq_kl [Fintype α] [Fintype β] [Fintype γ] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    MI w X Z Y = kl (mass w fun ω => (X ω, Z ω, Y ω)) (apart w X Z Y) := by
  rw [MI_eq_sum hw, kl, ← sum_mul_comp w (fun ω => (X ω, Z ω, Y ω))
    fun c => log (mass w (fun ω => (X ω, Z ω, Y ω)) c / apart w X Z Y c)]; rfl
theorem ac_apart [Fintype α] [Fintype β] [Fintype γ] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    AC (mass w fun ω => (X ω, Z ω, Y ω)) (apart w X Z Y) := by
  intro c hc
  obtain ⟨ω, hω, h0⟩ := exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (g := w)
    (s := univ.filter fun ω => (X ω, Z ω, Y ω) = c) (by simpa [mass] using hc)
  obtain rfl := (mem_filter.1 hω).2
  exact div_pos (mul_pos (pa_pos hw (fun ω => (X ω, Y ω)) h0) (pa_pos hw (fun ω => (Z ω, Y ω)) h0)) (pa_pos hw Y h0)
theorem sum_mass_fst [Fintype α] (w : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (y : β) :
    ∑ u, mass w (fun ω => (X ω, Y ω)) (u, y) = mass w Y y := by
  simp only [mass, sum_filter, Prod.mk.injEq]; rw [sum_comm]
  exact sum_congr rfl fun ω _ => by by_cases h : Y ω = y <;> simp [h]
theorem isProb_apart [Fintype α] [Fintype β] [Fintype γ] (hw : IsProb w) (X : Ω → α) (Z : Ω → γ) (Y : Ω → β) :
    IsProb (apart w X Z Y) := by
  refine ⟨fun c => div_nonneg (mul_nonneg (mass_nonneg hw _ _) (mass_nonneg hw _ _)) (mass_nonneg hw _ _), ?_⟩
  rw [← (isProb_mass hw Y).sum_one]
  simp only [apart, Fintype.sum_prod_type]
  rw [sum_comm]; simp_rw [sum_comm (s := (univ : Finset α)) (t := (univ : Finset β))]; rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  simp only [← sum_div, ← sum_mul, ← mul_sum]
  rw [sum_mass_fst, sum_mass_fst]
  by_cases h : mass w Y y = 0 <;> simp [h]

end Vrf.Math.Info
