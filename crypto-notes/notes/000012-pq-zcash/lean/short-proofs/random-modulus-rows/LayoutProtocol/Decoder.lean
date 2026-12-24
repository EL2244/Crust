import LayoutProtocol.UniformProbability
/-! The decoder. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

lemma div_of_cross {B : Type} [Field B] {D D' P P' : B[X]} (h : D ≠ 0) (h' : D' ≠ 0) (e : D * P' = D' * P) :
    P / D = P' / D' := by
  have h1 := EuclideanDomain.div_add_mod P D
  have h2 := EuclideanDomain.div_add_mod P' D'
  by_contra hn
  have hn' : P / D - P' / D' ≠ 0 := sub_ne_zero.2 hn
  have e2 : D * D' * (P / D - P' / D') = D * (P' % D') - D' * (P % D) := by
    linear_combination D' * h1 - D * h2 - e
  have a := degree_mod_lt P h
  have a' := degree_mod_lt P' h'
  have l : (D * D').degree ≤ (D * D' * (P / D - P' / D')).degree := degree_le_mul_left _ hn'
  have r : (D * (P' % D') - D' * (P % D)).degree < (D * D').degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.2 h) a'
    · rw [degree_mul, degree_mul, add_comm D.degree]
      exact WithBot.add_lt_add_left (degree_eq_bot.not.2 h') a
  rw [e2] at l
  exact absurd r (not_lt.2 l)

theorem decoder {B W : Type} [Field B] {k p e : ℕ} {φ : Vec B W} (h0 : φ.1 ≠ 0) (hD : φ.1.natDegree ≤ p)
    (hP : ∀ i, (φ.2 i).natDegree ≤ k + p) (U u : B → W → B) (T : Finset B)
    (he : #{a ∈ T | u a = U a ∧ ¬ Fitted φ a (U a)} < e)
    (hΔ : #{a ∈ T | u a ≠ U a} + Delta k p e ≤ #{a ∈ T | u a = U a}) :
    Decodes k p e T u fun i => φ.2 i / φ.1 := by
  intro i
  set Bad := {a ∈ T | ¬ Fitted φ a (u a)} with hB
  have hn : #{a ∈ T | u a = U a} + #{a ∈ T | u a ≠ U a} = #T := card_filter_add_card_filter_not _
  have hb : #Bad ≤ #{a ∈ T | u a = U a ∧ ¬ Fitted φ a (U a)} + #{a ∈ T | u a ≠ U a} := by
    refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
    simp only [hB, mem_union, mem_filter] at ha ⊢
    by_cases h : u a = U a
    · exact .inl ⟨ha.1, h, h ▸ ha.2⟩
    · exact .inr ⟨ha.1, h⟩
  have hg : #{a ∈ T | Fitted φ a (u a)} + #Bad = #T := card_filter_add_card_filter_not _
  unfold Delta at *
  have hz : (Lagrange.nodal Bad (id : B → B)).natDegree = #Bad := Lagrange.natDegree_nodal
  refine ⟨⟨φ.1 * Lagrange.nodal Bad id, φ.2 i * Lagrange.nodal Bad id,
    mul_ne_zero h0 Lagrange.nodal_ne_zero, natDegree_mul_le.trans (by omega),
    natDegree_mul_le.trans (by have := hP i; omega), fun a ha => ?_⟩, fun D P ⟨s0, s1, s2, s3⟩ => ?_⟩
  · by_cases h : Fitted φ a (u a)
    · rw [eval_mul, eval_mul, ← h i]; ring
    · have : (Lagrange.nodal Bad id).eval a = 0 :=
        Lagrange.eval_nodal_at_node (v := id) (mem_filter.2 ⟨ha, h⟩)
      simp [this]
  · refine div_of_cross s0 h0 (sub_eq_zero.1 ?_)
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ {a ∈ T | Fitted φ a (u a)} (fun a ha => ?_) ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 ha
      rw [eval_sub, eval_mul, eval_mul, ← h2 i, ← s3 a h1]; ring
    · have := natDegree_mul_le (p := D) (q := φ.2 i)
      have := natDegree_mul_le (p := φ.1) (q := P)
      have := natDegree_sub_le (D * φ.2 i) (φ.1 * P)
      have := hP i
      omega
end ClaimLayer.LayerProofs
