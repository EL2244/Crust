import ConstantNoise.Decoding.Shuffle
import Shared.Algebra.Codes.Volume
import Shared.Probability.Birthday
import Shared.Probability.Fourier.Binary

/-!
# Cells and patterns

The inner rows are divided into cells. The solver reads only the *pattern*, which marks the cells that hold an odd
number of hidden rows. Two hidden rows in one cell do not show in it, but there are seldom more than three such pairs.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Finset Equiv Cube Complexity
variable {κ τ : Type} [Fintype κ] [DecidableEq κ] {w m : ℕ}

/-- One more row makes its cell odd or even. -/
theorem ones_marks_cons (c : κ) (cells : Fin w → κ) : ones (marks (Fin.cons c cells : Fin (w + 1) → κ)) =
    if c ∈ ones (marks cells) then (ones (marks cells)).erase c else insert c (ones (marks cells)) := by
  have sum : marks (Fin.cons c cells : Fin (w + 1) → κ) = Pi.single c 1 + marks cells := by
    simp [marks, Fin.sum_univ_succ]
  ext d
  by_cases h : d = c
  · subst h
    rcases F2.eq_zero_or_one (marks cells d) with e | e <;> simp [sum, mem_ones, e]
  · split <;> simp [sum, mem_ones, h]

/-- The number of ways to choose `l` disjoint pairs among `j` things. -/
def matchings : (j l : ℕ) → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, l + 1 => matchings j (l + 1) + (j - 2 * l) * matchings j l

/-- For independent cells, `l` pairs cancel with probability at most `q ^ l` for each choice of the pairs. -/
theorem pr_pairs_le (μ : Law κ) {q : ℝ} (q0 : 0 ≤ q) (small : ∀ c, μ.mass c ≤ q) (j l : ℕ) :
    ((μ.iid (Fin j)).pr fun cells => hammingNorm (marks cells) + 2 * l ≤ j) ≤ matchings j l * q ^ l := by
  induction j generalizing l with
  | zero =>
    rcases l with _ | l
    · exact (Law.pr_le_one _ _).trans (by simp [matchings])
    · rw [Law.pr_eq_zero _ fun _ => by omega]; positivity
  | succ j ih =>
    rcases l with _ | l
    · exact (Law.pr_le_one _ _).trans (by simp [matchings])
    have last (cells : Fin j → κ) :
        (μ.pr fun c => hammingNorm (marks (Fin.cons c cells : Fin (j + 1) → κ)) + 2 * (l + 1) ≤ j + 1) ≤
          (if hammingNorm (marks cells) + 2 * (l + 1) ≤ j then 1 else 0) +
            (j - 2 * l : ℕ) * q * if hammingNorm (marks cells) + 2 * l ≤ j then 1 else 0 := by
      simp only [← card_ones, ones_marks_cons]
      generalize ones (marks cells) = odd
      by_cases already : #odd + 2 * (l + 1) ≤ j
      · rw [ite_eq_left already]
        exact (Law.pr_le_one _ _).trans (le_add_of_nonneg_right (by split <;> positivity))
      have hit (c) (h : #(if c ∈ odd then odd.erase c else insert c odd) + 2 * (l + 1) ≤ j + 1) :
          c ∈ odd ∧ #odd + 2 * l ≤ j := by
        split_ifs at h with mem
        · rw [card_erase_of_mem mem] at h; exact ⟨mem, by omega⟩
        · rw [card_insert_of_notMem mem] at h; omega
      rw [ite_eq_right already, zero_add]
      split
      · refine (Law.pr_mono _ fun c h => (hit c h).1).trans ?_
        rw [Law.pr_mem, mul_one]
        refine (sum_le_sum fun c _ => small c).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) q0
      · rw [Law.pr_eq_zero _ fun c h => absurd (hit c h).2 ‹_›, mul_zero]
    rw [Law.iid, Law.pi_finCons]
    refine (Law.ex_comm _ _ _).le.trans (((μ.iid (Fin j)).ex_mono last).trans ?_)
    rw [Law.ex_add, Law.ex_const_mul, ← Law.pr_eq, ← Law.pr_eq, matchings, Nat.cast_add, Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left (ih l) (mul_nonneg (Nat.cast_nonneg (j - 2 * l)) q0)
    exact (add_le_add (ih (l + 1)) this).trans (le_of_eq (by ring))

/-- The same for distinct rows in a random order, where `place` gives the cell of a row and its position in the cell. -/
theorem pr_shuffled_pairs_le [Fintype τ] [NeZero m] (place : Fin m ↪ κ × τ) {hidden : Fin w → Fin m}
    (inj : hidden.Injective) (l : ℕ) :
    ((unif (Perm (Fin m))).pr fun π => hammingNorm (marks fun i => (place (π (hidden i))).1) + 2 * l ≤ w) ≤
      matchings w l * (Fintype.card τ / m : ℝ) ^ l + w.choose 2 / m := by
  have small (c : κ) : (law fun i => (place i).1).mass c ≤ (Fintype.card τ / m : ℝ) := by
    rw [Law.mass_def, pr_law, pr_unif, Fintype.card_fin]
    gcongr
    refine card_le_card_of_injOn (t := univ) (fun i => (place i).2) (fun _ _ => mem_univ _) fun i hi j hj h => ?_
    exact place.injective (Prod.ext ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm) h)
  have close := (close_perm_comp inj).pr_le fun rows => hammingNorm (marks fun i => (place (rows i)).1) + 2 * l ≤ w
  have independent := pr_pairs_le _ (by positivity) small w l
  rw [Law.iid, ← law_pi_eq_pi] at independent
  simp only [Fintype.card_fin, pr_law] at close independent
  linarith

/-- A pattern, together with the cells of at most `l` pairs, determines the cells of all hidden rows up to order. -/
theorem exists_unfolding (κ : Type) [Fintype κ] [DecidableEq κ] [Inhabited κ] (w l : ℕ) :
    ∃ unfold : (κ → F2) × (Fin l → κ) → Fin w → κ, ∀ cells : Fin w → κ, w < hammingNorm (marks cells) + 2 * (l + 1) →
      ∃ (pairs : Fin l → κ) (σ : Perm (Fin w)), ∀ i, cells (σ i) = unfold (marks cells, pairs) i := by
  let count (cells : Fin w → κ) (c : κ) := #{i | cells i = c}
  let pairs (cells : Fin w → κ) : List κ := (∑ c, Multiset.replicate (count cells c / 2) c).toList
  have count_eq (cells c) : count cells c = (marks cells c).val + 2 * (pairs cells).count c := by
    have : (pairs cells).count c = count cells c / 2 := by
      rw [← Multiset.coe_count, Multiset.coe_toList, Multiset.count_sum']
      simp [Multiset.count_replicate]
    rw [this, marks_apply, ZMod.val_natCast]
    exact (Nat.mod_add_div _ 2).symm
  have total (cells) : w = hammingNorm (marks cells) + 2 * (pairs cells).length := by
    have length : (pairs cells).length = ∑ c, count cells c / 2 := by simp [pairs]
    have odd : hammingNorm (marks cells) = ∑ c, count cells c % 2 := by
      simp only [hammingNorm_eq_sum, marks_apply, ZMod.natCast_eq_zero_iff, count]
      exact sum_congr rfl fun c _ => by split <;> omega
    rw [length, odd, mul_sum, ← sum_add_distrib]
    simp only [Nat.mod_add_div]
    exact (card_fin w).symm.trans (card_eq_sum_card_fiberwise (f := cells) fun _ _ => mem_univ _)
  let key (cells : Fin w → κ) := (marks cells, fun i : Fin l => (pairs cells).getD i default)
  refine ⟨Function.invFun key, fun cells few => ⟨(key cells).2, ?_⟩⟩
  have same : key (Function.invFun key (key cells)) = key cells := Function.invFun_eq ⟨cells, rfl⟩
  show ∃ σ : Perm (Fin w), ∀ i, cells (σ i) = Function.invFun key (key cells) i
  generalize Function.invFun key (key cells) = other at same ⊢
  obtain ⟨pattern, entries⟩ := Prod.mk.inj same
  have length : (pairs other).length = (pairs cells).length := by
    have := total other; have := total cells; rw [pattern] at *; omega
  have samePairs : pairs other = pairs cells := List.ext_getElem length fun i h h' => by
    simpa [h, h'] using congrFun entries ⟨i, by have := total cells; omega⟩
  have fibers (c) : {i // other i = c} ≃ {i // cells i = c} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (count_eq other c).trans (by rw [pattern, samePairs, ← count_eq]))
  exact ⟨ofFiberEquiv fibers, ofFiberEquiv_map fibers⟩

/-- The vectors that can be the pattern of `w` rows. -/
@[irreducible] def patterns (d w : ℕ) : Finset (Str d) := {z | hammingNorm z ≤ w}

theorem mem_patterns {d : ℕ} {z : Str d} : z ∈ patterns d w ↔ hammingNorm z ≤ w := by simp [patterns]

theorem marks_mem_patterns {d : ℕ} (cells : Fin w → Fin d) : marks cells ∈ patterns d w := by
  refine mem_patterns.2 ((hammingNorm_le_card (s := univ.image cells) fun c absent => ?_).trans
    (card_image_le.trans (card_fin w).le))
  rw [marks_apply, filter_false_of_mem (by simpa using absent), card_empty, Nat.cast_zero]

theorem card_patterns (d w : ℕ) : #(patterns d w) = Code.ballVolume 2 d w := by
  rw [patterns, Code.card_hammingNorm_le, ZMod.card, Fintype.card_fin]

end ConstantNoise.Decoding
