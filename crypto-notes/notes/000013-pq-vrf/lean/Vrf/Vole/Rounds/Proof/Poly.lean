import Vrf.Vole.Statement.Rounds
import Vrf.Vole.Proof.CompleteAlg
/-! # Constraints along a line are polynomials in Δ -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Polynomial

instance (G : Gadget) : CharP G.K 2 := charP_of_injective_algebraMap (algebraMap F2 G.K).injective 2

theorem homog_line' {K ι : Type} [Field K] [Fintype K] {d : ℕ} {φ : (ι → K) → K} (h : LineDeg d φ) (u v : ι → K) :
    ∃ p : K[X], p.natDegree ≤ d ∧ p.coeff d = φ u ∧ ∀ Δ, Δ ≠ 0 ∨ 2 * d < Fintype.card K → homog d φ (Δ • u + v) Δ = p.eval Δ := by
  refine ⟨∑ k ∈ Finset.range (d + 1), monomial k (along φ u v (d - k)), natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hk)), ?_, fun Δ n => ?_⟩
  · simp [finsetSum_coeff, coeff_monomial, along_zero h]
  · rw [add_comm, homog_along' h u v n]; simp [eval_finsetSum]
theorem homog_line {K ι : Type} [Field K] [Fintype K] {d : ℕ} {φ : (ι → K) → K} (h : LineDeg d φ) (u v : ι → K) :
    ∃ p : K[X], p.natDegree ≤ d ∧ p.coeff d = φ u ∧ ∀ Δ ≠ 0, homog d φ (Δ • u + v) Δ = p.eval Δ :=
  let ⟨p, a, b, c⟩ := homog_line' h u v; ⟨p, a, b, fun Δ n => c Δ (.inl n)⟩
theorem LineDeg.sum {K ι κ : Type} [Field K] [Fintype κ] {d : ℕ} {φ : κ → (ι → K) → K} (h : ∀ k, LineDeg d (φ k)) (χ : κ → K) :
    LineDeg d fun x => ∑ k, χ k * φ k x := fun w v => by
  choose p hp e using fun k => h k w v
  exact ⟨∑ k, C (χ k) * p k, natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le _ _).trans (hp k),
    fun t => by simp [eval_finsetSum, e]⟩

variable {S : Shape}
/-- Few challenges are roots. -/
theorem ncard_le_of_roots (inj : Function.Injective S.lift) {p : S.K[X]} {n : ℕ} (hn : p.natDegree ≤ n) (h0 : p.coeff n ≠ 0)
    {B : Set S.Chal} (hB : ∀ c ∈ B, p.eval (S.lift c) = 0) : B.ncard ≤ n := by
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  calc B.ncard ≤ (p.roots.toFinset : Set S.K).ncard :=
        Set.ncard_le_ncard_of_injOn S.lift (fun c hc => by simp [hp, hB c hc]) inj.injOn (Set.toFinite _)
    _ ≤ n := by rw [Set.ncard_coe_finset]; exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hn)
theorem slope_spec {A : Set (Point S)} (h : ∃ u v, OnLine A u v) : ∃ u v, OnLine A u v ∧ u.1 = slope A := by
  obtain ⟨v, hv⟩ := h.choose_spec
  exact ⟨_, v, hv, by rw [slope, dif_pos h]⟩
/-- On a line whose slope fails φ, at most dm + 1 challenges pass the degree check. -/
theorem passLast_le (inj : Function.Injective S.lift) {A : Set (Point S)} {u v} (hA : OnLine A u v) (h0 : ∀ p ∈ A, S.Wide p.1)
    {φ} (hφ : LineDeg (S.dm + 1) φ) (ne : φ u.1 ≠ 0) (a a0) : (passLast A φ a a0).ncard ≤ S.dm + 1 := by
  obtain ⟨p, hp, top, e⟩ := homog_line' hφ u.1 v.1
  let r : S.K[X] := ∑ k : Fin S.dm, (X ^ k.val * (X * C (u.2 (.inl k)) + C (v.2 (.inl k))) + C (a k) * X ^ (k.val + 1)) - C a0
  have hr : r.natDegree ≤ S.dm := by
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_) (by simp))
    have := k.2
    refine le_trans (?_ : _ ≤ k.val + 1) this
    compute_degree
  refine ncard_le_of_roots inj (p := p + r) ((natDegree_add_le _ _).trans (by omega)) ?_ ?_
  · rwa [coeff_add, top, coeff_eq_zero_of_natDegree_lt (p := r) (by omega), add_zero]
  · rintro c ⟨q, hq, pass⟩
    have n := (h0 _ hq).high
    obtain ⟨l1, l2⟩ := hA _ hq
    simp only at l1 l2
    rw [Rel.const, l1, e _ n] at pass
    simp only [r, eval_add, eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C, ← l2, ← pass]
    ring
/-- After the line check: no luck in χ or in the last challenge leaves no failed constraint. -/
theorem high_zero' (inj : Function.Injective S.lift) {R : Rel S.K S.Wit S.Pad} (gr : R.Graded (S.dm + 1)) {s m} {A : Set (Point S)}
    {l χ a a0 c} (hA : ∃ x y, OnLine A x y) (h0 : ∀ p ∈ A, S.Wide p.1) (hc : c ∈ passLast A (R.batch s m l χ) a a0)
    (n1 : ¬ R.LuckyChi s m A l χ) (n2 : ¬ LuckyLast A (R.batch s m l χ) a a0 c) (k) : R.high s m l k (slope A) = 0 := by
  by_contra ne
  obtain ⟨u, v, line, e⟩ := slope_spec hA
  refine n2 ⟨hc, (passLast_le inj line h0 (LineDeg.sum (gr.high s m l) χ) ?_ a a0).trans (le_max_right _ _)⟩
  rw [e]; exact fun z => n1 ⟨⟨k, ne⟩, z⟩
end Vrf.Vole
