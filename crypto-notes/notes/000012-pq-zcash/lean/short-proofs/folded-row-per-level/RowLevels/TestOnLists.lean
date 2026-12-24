import RowLevels.FixedWordTest
import RowLevels.FoldedStepComplete
import LayoutProtocol.UniformProbability
/-! The next-table test on a list of tables, one of which a value names. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace FoldedRowStep
open PolyMultLevels
/-- All labels after the first coin multiplied by ℓ. -/
def timesAfter {O : Type} (ℓ : ℕ) : Proto O → Proto O
  | @Proto.coin _ ε Ch _ next => .coin ε Ch fun c => (next c).times ℓ
  | π => π

namespace FoldedRowProofs
theorem list_once {O Ch ι : Type} [Fintype Ch] (next : Ch → Proto O) {εq ε : ℝ≥0} {L : ℕ} (Λ : Finset ι)
    (hL : #Λ ≤ L) (named : ι → Prop) (one : ∀ i ∈ Λ, ∀ j ∈ Λ, named i → named j → i = j) (good : ι → O → Prop)
    (h : ∀ i ∈ Λ, (Proto.coin (εq + ε) Ch next).RBR (good i))
    (h' : ∀ i ∈ Λ, ¬ named i → (Proto.coin ε Ch next).RBR (good i)) :
    (timesAfter L (.coin (εq + L * ε) Ch next)).RBR fun o => ∀ i ∈ Λ, good i o := by
  have : ∀ i, ∃ b : Ch → Prop, i ∈ Λ → Pr b ≤ (if named i then (εq : ℝ) else 0) + ε ∧
      ∀ c, ¬ b c → (next c).RBR (good i) := fun i => by
    by_cases hi : i ∈ Λ
    swap
    · exact ⟨fun _ => False, fun h => absurd h hi⟩
    split_ifs with e
    · exact (h i hi).imp fun _ h _ => h
    · exact (h' i hi e).imp fun _ h _ => by simpa using h
  choose b hb using this
  refine ⟨fun c => ∃ i ∈ Λ, b i c, (ClaimLayer.union_le Λ b (fun i hi => (hb i hi).1) fun _ h => h).trans ?_,
    fun c hc => rbr_scale hL _ fun i hi => (hb i hi).2 c fun h => hc ⟨i, hi, h⟩⟩
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  refine add_le_add (mul_le_of_le_one_left εq.2 ?_) (by gcongr)
  exact_mod_cast card_le_one.2 fun i hi j hj =>
    one i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 (mem_filter.1 hi).2 (mem_filter.1 hj).2

section
variable {B F Rd : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F] [AddCommGroup Rd]
  [Module F Rd] {ν μ : ℕ} {Dom : Finset B} {σ : Split B B (Fin ν → Bool) μ} (θ : Basis (Fin 3) B F)
  (τ : F →ₗ[B] B) (Xs : Fin 4 → B[X]) (V : Dom → F) {p : (Fin ν → Bool) → Rd} {o : End F Rd ν} {n t N As : ℕ}
  {Rn : Type} [AddCommGroup Rn] [Module F Rn]

theorem stepFixedTable_list (x : Next σ p Rn o n) {Q : Type} [Fintype Q] (pts : Q → Fin t → Dom) {εq : ℝ≥0}
    (cov : ∀ S : Finset Dom, #S < As → Pr (fun q => ∀ s, pts q s ∈ S) ≤ εq) {L : ℕ}
    (Λ : Finset ((Fin n → Bool) → B[X])) (hL : #Λ ≤ L) (hT : ∀ T ∈ Λ, (∑ b, x.cell b (T b)).degree < N)
    (one : Set.InjOn (fun T : (Fin n → Bool) → B[X] => x.val ((∑ b, x.cell b (T b)).map (algebraMap B F))) Λ) :
    (timesAfter L (x.test θ τ Xs V pts (εq + L * ((t + 7 : ℕ) / Fintype.card F)))).RBR fun e => ∀ T ∈ Λ,
      e.2.1 (∑ b, eqw e.1 b • (T b).map (algebraMap B F), ∑ b, eqw e.1 b • x.rp b) = e.2.2 →
      o.Valid σ θ τ Xs V p N As (∑ b, x.cell b (T b)) :=
  list_once _ Λ hL (fun T => x.val ((∑ b, x.cell b (T b)).map (algebraMap B F)) = x.v)
    (fun _ hi _ hj a b => one hi hj (a.trans b.symm)) _
    (fun T h => (stepFixedWord θ τ Xs V x pts cov T (hT T h)).mono fun _ h e => (h e).1) fun T h hn => by
      have := stepFixedWord θ τ Xs V x pts (As := 0) (εq := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) T (hT T h)
      rw [zero_add] at this
      exact this.mono fun _ h e => absurd (h e).2 hn

theorem value_names {L : ℕ} (Λ : Finset F[X]) (hL : #Λ ≤ L) (hd : ∀ G ∈ Λ, G.degree < N) :
    Pr (fun ξ : F => ¬ Set.InjOn (eval ξ) Λ) ≤ L.choose 2 * (N / Fintype.card F) := by
  refine (ClaimLayer.union_le (powersetCard 2 Λ) (fun T ξ => ¬ Set.InjOn (eval ξ) T) (c := fun _ => N / Fintype.card F)
    (fun T hT => ?_) fun ξ h => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hT
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
    refine (Pr_mono fun ξ h => ?_).trans (Pr_zero (sub_ne_zero.2 hab) (natDegree_le_of_degree_le
      (deg_sub_lt (hd a (h1 (by simp))) (hd b (h1 (by simp)))).le))
    by_contra hn
    rw [eval_sub, sub_eq_zero] at hn
    exact h (by rw [coe_pair]; exact Set.injOn_pair.2 fun e => absurd e hn)
  · simp only [Set.InjOn, not_forall] at h
    obtain ⟨a, ha, b, hb, e, hn⟩ := h
    exact ⟨{a, b}, mem_powersetCard.2 ⟨insert_subset ha (singleton_subset_iff.2 hb), card_pair hn⟩,
      fun h => hn (h (by simp) (by simp) e)⟩
  · rw [sum_const, card_powersetCard, nsmul_eq_mul]
    gcongr
end

end FoldedRowProofs
end FoldedRowStep
