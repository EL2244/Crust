import LubyRackoffSix.Indicators
import Shared.Probability.Part

/-!
# Random pairs of words rarely form a matching

This is the count in Proposition A.1. Draw `m` independent uniform pairs from `N` words. They lie in a matching if each has two
different words and any two of them share both words or neither. The paper sums over the ways in which pairs can coincide.
Here the pairs are drawn one at a time, which gives the same bound: each must repeat an earlier pair or consist of two unused
words.
-/

noncomputable section
namespace LubyRackoffSix
open Finset

variable {W κ : Type}

/-- One matching of the words contains the pairs in `old` and all the pairs `w k`. -/
def InOneMatching (old : Finset (W × W)) (w : κ → W × W) : Prop :=
  ∃ M : (SimpleGraph.completeGraph W).Subgraph, M.IsMatching ∧ (∀ p ∈ old, M.Adj p.1 p.2) ∧ ∀ k, M.Adj (w k).1 (w k).2

/-! ## The bound, as a product with one factor for each pair -/

section Factors
variable {N : ℝ} {m : ℕ}

/-- The probability that a pair consists of two different words, neither of them among `2d` used ones. -/
private def unused (N : ℝ) (d : ℕ) : ℝ := (N - 2 * d) * (N - 2 * d - 1) / N ^ 2

/-- The same, with an allowance for repeating an earlier pair. -/
private def factor (N : ℝ) (m d : ℕ) : ℝ := unused N d * (1 + 2 * d / (N - 2 * m) ^ 2)

private theorem le_unused (room : 2 * m < N) {d : ℕ} (hd : d < m) : (N - 2 * m) ^ 2 / N ^ 2 ≤ unused N d := by
  have : (d : ℝ) + 1 ≤ m := by exact_mod_cast hd
  rw [sq (N - _)]
  exact div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (sq_nonneg N)

private theorem factor_nonneg (room : 2 * m < N) {d : ℕ} (hd : d < m) : 0 ≤ factor N m d :=
  mul_nonneg (le_trans (by positivity) (le_unused room hd)) (by positivity)

private theorem prod_factor_nonneg (room : 2 * m < N) {d n : ℕ} (h : d + n ≤ m) : 0 ≤ ∏ k ∈ range n, factor N m (d + k) :=
  prod_nonneg fun k hk => factor_nonneg room (by have := mem_range.1 hk; omega)

/-- The allowance pays for the repeats. -/
private theorem prod_factor_step (room : 2 * m < N) {d n : ℕ} (h : d + n < m) :
    2 * d / N ^ 2 * ∏ k ∈ range n, factor N m (d + k) + unused N d * ∏ k ∈ range n, factor N m (d + 1 + k) ≤
      ∏ k ∈ range (n + 1), factor N m (d + k) := by
  have first : ∏ k ∈ range (n + 1), factor N m (d + k) = (∏ k ∈ range n, factor N m (d + 1 + k)) * factor N m d := by
    simp only [prod_range_succ', add_zero, add_assoc, add_comm 1]
  have last : (N - 2 * m) ^ 2 / N ^ 2 * (1 + 2 * d / (N - 2 * m) ^ 2) ≤ factor N m (d + n) :=
    mul_le_mul (le_unused room h) (by gcongr; omega) (by positivity) (le_trans (by positivity) (le_unused room h))
  have compare := (mul_le_mul_of_nonneg_left last (prod_factor_nonneg room h.le)).trans_eq
    ((prod_range_succ (fun k => factor N m (d + k)) n).symm.trans first)
  rw [first]
  generalize ∏ k ∈ range n, factor N m (d + k) = P at compare ⊢
  generalize ∏ k ∈ range n, factor N m (d + 1 + k) = P' at compare ⊢
  rw [factor, ← mul_assoc, ← mul_assoc] at compare
  have cancelled := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right compare (by positivity))
    (show 0 ≤ 2 * d / (N - 2 * m) ^ 2 by positivity)
  have : 2 * d / (N - 2 * m) ^ 2 * ((N - 2 * m) ^ 2 / N ^ 2) = 2 * d / N ^ 2 :=
    div_mul_div_cancel₀ (pow_ne_zero 2 (sub_pos.2 room).ne')
  rw [← this, factor]
  linarith

private theorem prod_factor_le_exp (room : 2 * m < N) {n : ℕ} (h : n ≤ m) :
    ∏ k ∈ range n, factor N m k ≤ Real.exp (-(n * (2 * n - 1) / N) + n ^ 2 / (N - 2 * m) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have pos : 0 < N := lt_of_le_of_lt (by positivity) room
    have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have word (c : ℝ) : (N - c) / N ≤ Real.exp (-(c / N)) := by
      rw [sub_div, div_self pos.ne']
      exact Real.one_sub_le_exp_neg _
    have repeats : 1 + 2 * n / (N - 2 * m) ^ 2 ≤ Real.exp ((2 * n + 1) / (N - 2 * m) ^ 2) := by
      have : 2 * n / (N - 2 * m) ^ 2 ≤ (2 * n + 1) / (N - 2 * m) ^ 2 := by gcongr; linarith
      linarith [Real.add_one_le_exp ((2 * n + 1) / (N - 2 * m) ^ 2)]
    have one : factor N m n ≤
        Real.exp (-(2 * n / N)) * Real.exp (-((2 * n + 1) / N)) * Real.exp ((2 * n + 1) / (N - 2 * m) ^ 2) := by
      rw [factor, unused, sq N, mul_div_mul_comm, sub_sub]
      exact mul_le_mul (mul_le_mul (word _) (word _) (div_nonneg (by linarith) pos.le) (by positivity)) repeats
        (by positivity) (by positivity)
    rw [prod_range_succ]
    refine (mul_le_mul (ih (by omega)) one (factor_nonneg room h) (by positivity)).trans_eq ?_
    simp only [← Real.exp_add]
    congr 1
    push_cast
    ring

end Factors

/-! ## Drawing the pairs one at a time -/

variable [Fintype W]

/-- The state after `d` different pairs have been drawn: `old` lists them in both orders, and `free` holds the unused words. -/
private structure Drawn (d : ℕ) (old : Finset (W × W)) (free : Finset W) : Prop where
  card_old : old.card ≤ 2 * d
  card_free : free.card + 2 * d = Fintype.card W
  partner : ∀ u ∉ free, ∃ v, (u, v) ∈ old ∧ (v, u) ∈ old

section
variable {d : ℕ} {old : Finset (W × W)} {free : Finset W} {p : W × W}

private theorem Drawn.old_or_free (h : Drawn d old free) {M : (SimpleGraph.completeGraph W).Subgraph} (hM : M.IsMatching)
    (contains : ∀ p ∈ old, M.Adj p.1 p.2) (hp : M.Adj p.1 p.2) (new : p ∉ old) : p ∈ free.offDiag := by
  obtain ⟨u, v⟩ := p
  refine mem_offDiag.2 ⟨by_contra fun used => new ?_, by_contra fun used => new ?_, hp.ne⟩
  · obtain ⟨v', hv', -⟩ := h.partner u used
    obtain rfl : v = v' := hM.eq_of_adj_left hp (contains _ hv')
    exact hv'
  · obtain ⟨u', hu', back⟩ := h.partner v used
    obtain rfl : u = u' := hM.eq_of_adj_left hp.symm (contains _ hu')
    exact back

private theorem Drawn.next [DecidableEq W] (h : Drawn d old free) (hp : p ∈ free.offDiag) :
    Drawn (d + 1) (insert p (insert p.swap old)) ((free.erase p.2).erase p.1) := by
  obtain ⟨h₁, h₂, ne⟩ := mem_offDiag.1 hp
  refine ⟨?_, ?_, fun u hu => ?_⟩
  · have := card_insert_le p (insert p.swap old)
    have := card_insert_le p.swap old
    have := h.card_old
    omega
  · have := card_erase_add_one h₂
    have := card_erase_add_one (mem_erase.2 ⟨ne, h₁⟩)
    have := h.card_free
    omega
  · obtain rfl | rfl | used : u = p.1 ∨ u = p.2 ∨ u ∉ free := by simp only [mem_erase] at hu; tauto
    · exact ⟨p.2, by simp, by simp [Prod.swap]⟩
    · exact ⟨p.1, by simp [Prod.swap], by simp⟩
    · exact (h.partner u used).imp fun v hv => by simp [hv]

private theorem Drawn.card_offDiag (h : Drawn d old free) :
    (free.offDiag.card : ℝ) = (Fintype.card W - 2 * d) * (Fintype.card W - 2 * d - 1) := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), ← h.card_free]
  push_cast
  ring

end

variable [Nonempty W]

private theorem pr_inOneMatching_le_prod {m : ℕ} (room : 2 * m < (Fintype.card W : ℝ)) (n : ℕ) {d : ℕ} {old : Finset (W × W)}
    {free : Finset W} (h : Drawn d old free) (total : d + n ≤ m) :
    (unif (Fin n → W × W)).pr (InOneMatching old) ≤ ∏ k ∈ range n, factor (Fintype.card W) m (d + k) := by
  classical
  induction n generalizing d old free with
  | zero => exact Law.pr_le_one _ _
  | succ n ih =>
    have nonneg := prod_factor_nonneg room (d := d) (n := n) (by omega)
    have nonneg' := prod_factor_nonneg room (d := d + 1) (n := n) (by omega)
    have given_first (p : W × W) : ((unif (Fin n → W × W)).pr fun w => InOneMatching old (Fin.cons p w)) ≤
        𝟙[p ∈ old] * ∏ k ∈ range n, factor (Fintype.card W) m (d + k) +
          𝟙[p ∈ free.offDiag] * ∏ k ∈ range n, factor (Fintype.card W) m (d + 1 + k) := by
      refine le_trans ?_ (add_le_add (ind_mul_le_ind_mul fun _ => ih h (by omega))
        (ind_mul_le_ind_mul fun hp => ih (h.next hp) (by omega)))
      rw [← pr_const_and, ← pr_const_and]
      refine Law.pr_le_add _ fun w ⟨M, hM, contains, hw⟩ => ?_
      have hp : M.Adj p.1 p.2 := hw 0
      have rest (k : Fin n) : M.Adj (w k).1 (w k).2 := by simpa using hw k.succ
      by_cases repeated : p ∈ old
      · exact .inl ⟨repeated, M, hM, contains, rest⟩
      · refine .inr ⟨h.old_or_free hM contains hp repeated, M, hM, ?_, rest⟩
        simp only [forall_mem_insert]
        exact ⟨hp, hp.symm, contains⟩
    refine (congrArg (Law.pr · (InOneMatching old)) (law_finCons (n := n) fun w => w)).trans_le
      (((unif (W × W)).ex_mono given_first).trans (le_trans ?_ (prod_factor_step room total)))
    rw [Law.ex_add, Law.ex_mul_const, Law.ex_mul_const, ex_ind, ex_ind, pr_unif_mem, pr_unif_mem, h.card_offDiag,
      Fintype.card_prod, Nat.cast_mul, ← sq, unused]
    gcongr
    exact_mod_cast h.card_old

/-- The probability that `m` independent uniform pairs of words lie in one matching. -/
theorem pr_inOneMatching_le [Fintype κ] {N m : ℝ} (hN : Fintype.card W = N) (hm : Fintype.card κ = m) (room : 2 * m < N) :
    (unif (κ → W × W)).pr (InOneMatching ∅) ≤ Real.exp (-(m * (2 * m - 1) / N) + m ^ 2 / (N - 2 * m) ^ 2) := by
  subst hN hm
  have numbered := pr_inOneMatching_le_prod room (Fintype.card κ) (d := 0) (old := ∅) (free := univ)
    ⟨by simp, by simp, by simp⟩ (by simp)
  rw [← pr_unif_comp (law_restrict (Fintype.equivFin κ).symm.injective)] at numbered
  simp only [zero_add] at numbered
  exact (Law.pr_mono _ fun w ⟨M, hM, contains, hw⟩ => ⟨M, hM, contains, fun _ => hw _⟩).trans
    (numbered.trans (prod_factor_le_exp room le_rfl))

end LubyRackoffSix
