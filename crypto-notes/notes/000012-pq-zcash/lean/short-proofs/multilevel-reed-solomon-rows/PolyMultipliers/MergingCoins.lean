import PolyMultipliers.OracleProofDefinitions
import PolyMultipliers.OneRowTest
/-! Any merging coin, and a clear last table checked by rounds. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B F Ch O Q J : Type} [Field B] [Field F] [Algebra B F] [Fintype Ch] [Fintype Q] [Fintype J]
  {Dom : Finset B}

lemma sum_fibres {n : ℕ} (idx : J → Fin n → Bool) {A : Type} [AddCommMonoid A]
    (g : (Fin n → Bool) → J → A) : ∑ b, ∑ j with idx j = b, g b j = ∑ j, g (idx j) j := by
  rw [← sum_fiberwise univ idx]
  exact sum_congr rfl fun b _ => sum_congr rfl fun j hj => by rw [(mem_filter.1 hj).2]

lemma handDownBy_sound [Fintype F] {V A Γ : Type} [AddCommGroup V] [Module F V] [Fintype A] [Fintype Γ]
    {n : ℕ} {εq εm : ℝ≥0} {cf : Γ → A → F} (hm : Merges cf εm)
    (w : Q → A → (Fin n → Bool) → Dual F V) (v : Q → A → F) (f : (Fin n → Bool) → V)
    (h : Pr (fun q => ∀ a, ∑ b, w q a b (f b) = v q a) ≤ εq) :
    (handDownBy εq εm cf w v).RBR fun o => o.2.1 (∑ b, eqw o.1 b • f b) ≠ o.2.2 := by
  refine ⟨fun c => ∑ a, cf c.2 a * (∑ b, w c.1 a b (f b) - v c.1 a) = 0, ?_, fun c hc =>
    cube_sound _ _ _ _ fun e => hc ?_⟩
  · refine (Pr_prod_le (Bad := fun q => ∀ a, ∑ b, w q a b (f b) = v q a) (q := εm)
      zero_le_one εm.2 (fun _ _ => Pr_le_one _) fun q hq => ?_).trans ?_
    · exact hm (fun a => ∑ b, w q a b (f b) - v q a) fun h0 =>
        hq fun a => sub_eq_zero.1 (congrFun h0 a)
    · rw [mul_one, NNReal.coe_add]
      exact add_le_add h le_rfl
  · simp only [smul_eq_mul, mul_sub, sum_sub_distrib, ← e, mul_sum, LinearMap.sum_apply,
      LinearMap.smul_apply]
    rw [sum_comm, sub_self]

theorem next_valid_by [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {n H Θ : ℕ} {εq εm : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (v : Q → A → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      eqs f ∧ ∀ x ∈ pts q, pass f x) :
    S1 (fun f => eqs f ∧ Θ < #{x | pass f x}) (handDownBy εq εm cf w v) (fun o j => eqw o.1 (idx j))
      fun o => {h | o.2.1 h = o.2.2} := by
  intro f hf
  refine (handDownBy_sound hm w v (fun b => ∑ j with idx j = b, (f j : B[X]).map (algebraMap B F))
    ?_).mono fun o ho e => ho ?_
  · simp only [map_sum, sum_fibres]
    by_cases h0 : eqs f
    · refine le_trans ?_ (hq {x | pass f x} (not_lt.1 fun hc => hf ⟨h0, hc⟩))
      apply Pr_mono
      exact fun q hq x hx => mem_filter.2 ⟨mem_univ _, (h f q hq).2 x hx⟩
    · exact (Pr_false fun q hq => h0 (h f q hq).1).trans_le εq.2
  · simp only [smul_sum, sum_fibres]
    simpa only [fold, C_mul', Set.mem_ofPred_eq] using e

theorem next_complete_by [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {n H : ℕ} {εq εm : ℝ≥0}
    (cf : Γ → A → F) (idx : J → Fin n → Bool) (w : Q → A → (Fin n → Bool) → Dual F F[X])
    (v : Q → A → F) (f : Table B J H)
    (h : ∀ q a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) :
    (handDownBy εq εm cf w v).Complete fun o =>
      o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2 := by
  intro c
  have := cube_complete n (fun b => ∑ a, cf c.2 a • w c.1 a b)
    fun b => ∑ j with idx j = b, (f j : B[X]).map (algebraMap B F)
  simp only [map_sum, smul_sum, sum_fibres] at this
  convert this using 2
  · simp only [fold, C_mul', map_sum]
  · simp only [← h, mul_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact sum_comm

theorem powers_merge [Fintype F] (n : ℕ) :
    Merges (fun (γ : F) (a : Fin n) => γ ^ (a : ℕ)) ((n - 1 : ℕ) / Fintype.card F) ∧
    Merges (fun (γ : F) (a : Fin n) => γ ^ (a + 1 : ℕ)) (n / Fintype.card F) := by
  have h0 : ∀ e : Fin n → F, e ≠ 0 → poly e ≠ 0 := fun e he h => he (poly_inj (by simpa [poly] using h))
  refine ⟨fun e he => le_trans ?_ (Pr_zero (h0 e he) (natDegree_le_pred (poly_degree e))), fun e he =>
    le_trans ?_ (Pr_zero (mul_ne_zero (h0 e he) X_ne_zero) (d := n) ?_)⟩
  · apply Pr_mono
    intro γ h
    rw [← h, poly, eval_finsetSum]
    exact sum_congr rfl fun a _ => by simp; ring
  · apply Pr_mono
    intro γ h
    rw [← h, poly, sum_mul, eval_finsetSum]
    exact sum_congr rfl fun a _ => by simp; ring
  · rw [natDegree_mul_X (h0 e he)]
    exact ((deg_lt_iff _ _).1 (poly_degree e)).resolve_left (h0 e he)

theorem eq_merge [Fintype F] (l : ℕ) :
    Merges (fun (γ : Fin l → F) (a : Fin l → Bool) => eqw γ a) (l / Fintype.card F) :=
  fun e he => Pr_eqw l e he

theorem clear_rounds {H : ℕ} {ε : ℝ≥0} {next : Ch → Proto O} {Rel : Table B J H → Prop}
    {y : O → J → F} {Adm : O → Set F[X]} (s1 : S1 Rel (.coin ε Ch next) y Adm) :
    (Proto.send (Table B J H) fun f => (Proto.coin ε Ch next).bind fun o =>
      .done ⟨(), fold (y o) (fun j => (f j : B[X])) ∈ Adm o, some f⟩).Doomed fun _ => Rel := by
  intro f
  by_cases h : Rel f
  · refine Or.inl ⟨(), f, h, fun c => (Proto.all_bind _ _).2 (Proto.all_of_forall (fun o => ?_) _)⟩
    exact ⟨rfl, rfl⟩
  · exact Proto.doomed_of_rbr ((Proto.rbr_bind _ _).2 (s1 f h))

theorem clear_rounds_by [Fintype F] {A Γ : Type} [Fintype A] [Fintype Γ] {n H Θ : ℕ} {εq εm : ℝ≥0}
    {pts : Q → Set Dom} (hq : LastRound pts Θ εq) {cf : Γ → A → F} (hm : Merges cf εm)
    (eqs : Table B J H → Prop) (pass : Table B J H → Dom → Prop) (idx : J → Fin n → Bool)
    (w : Q → A → (Fin n → Bool) → Dual F F[X]) (v : Q → A → F)
    (h : ∀ f q, (∀ a, ∑ j, w q a (idx j) ((f j : B[X]).map (algebraMap B F)) = v q a) →
      eqs f ∧ ∀ x ∈ pts q, pass f x) :
    (Proto.send (Table B J H) fun f => (handDownBy εq εm cf w v).bind fun o =>
      .done ⟨(), o.2.1 (fold (fun j => eqw o.1 (idx j)) fun j => (f j : B[X])) = o.2.2, some f⟩).Doomed
      fun _ f => eqs f ∧ Θ < #{x | pass f x} :=
  clear_rounds (next_valid_by hq hm eqs pass idx w v h)
end PolyMultLevels
