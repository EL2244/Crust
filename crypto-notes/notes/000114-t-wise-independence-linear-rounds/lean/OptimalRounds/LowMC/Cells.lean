import OptimalRounds.LowMC.OneSBox

/-!
# Every S-box gets a separate chance

A layer is made of cells, such as S-boxes, whose outputs depend only on their own inputs. With independent inputs, the
probabilities that a functional annihilates the outputs of the cells multiply.

A functional that does not annihilate all products of inputs is also unlikely to annihilate all products of outputs.
This is the count in Step 3 of the proof of Proposition 10.7.
-/

noncomputable section
namespace OptimalRounds.LowMC
open Finset

variable {Ω ι K : Type} {C : Space Ω} {W : Functional Ω} {S : (ι → ZMod 2) → ι → ZMod 2} {cell : ι → K}

/-- Each output bit of the layer `S` depends only on the input bits of the same cell. -/
def Cellwise (S : (ι → ZMod 2) → ι → ZMod 2) (cell : ι → K) : Prop := ∀ i, DependsOn (S · i) {j | cell j = cell i}

/-- Output `i` of the layer, when its inputs are the functions `a`. -/
abbrev output (S : (ι → ZMod 2) → ι → ZMod 2) (a : ι → Ω → ZMod 2) (i : ι) : Ω → ZMod 2 := pointwise (S · i) a

theorem Cellwise.output_congr (hS : Cellwise S cell) {a a' : ι → Ω → ZMod 2} {i : ι}
    (same : ∀ j, cell j = cell i → a j = a' j) : output S a i = output S a' i :=
  funext fun p => hS i fun j hj => congrFun (same j hj) p

variable [DecidableEq K]

/-- The inputs `a'` in cell `k`, and `a` elsewhere. -/
def splice {A : Type} (cell : ι → K) (k : K) (a' a : ι → A) (j : ι) : A := if cell j ≠ k then a j else a' j

theorem Cellwise.output_splice_self (hS : Cellwise S cell) (a' a : ι → C) {i : ι} {k : K} (hi : cell i = k) :
    output S (fun j => (splice cell k a' a j).1) i = output S (fun j => a' j) i :=
  hS.output_congr fun j hj => by simp [splice, hj, hi]

theorem Cellwise.output_splice_other (hS : Cellwise S cell) (a' a : ι → C) {i : ι} {k : K} (hi : cell i ≠ k) :
    output S (fun j => (splice cell k a' a j).1) i = output S (fun j => a j) i :=
  hS.output_congr fun j hj => by simp [splice, hj, hi]

variable [Finite Ω] [Finite ι]

/-- Draw the inputs of cell `k` first. If the event then has probability at most `x` or `y`, according as they satisfy
`first` or not, its probability is at most the corresponding mixture. -/
theorem pr_le_by_cell (cell : ι → K) (k : K) {event : (ι → C) → Prop} (first : (ι → C) → Prop) {x y : ℝ}
    (yes : ∀ a', first a' → ((unif (ι → C)).pr fun a => event (splice cell k a' a)) ≤ x)
    (no : ∀ a', ¬first a' → ((unif (ι → C)).pr fun a => event (splice cell k a' a)) ≤ y) :
    (unif (ι → C)).pr event ≤ (unif (ι → C)).pr first * x + (1 - (unif (ι → C)).pr first) * y := by
  classical
  have resample : ((unif (ι → C)).bind fun a' => (unif (ι → C)).map (splice cell k a')) = unif (ι → C) := by
    rw [unif_fun]
    exact Law.pi_resample _ (cell · ≠ k)
  conv_lhs => rw [← resample, Law.pr_bind]
  rw [← Law.ex_ite]
  refine Law.ex_mono _ fun a' => ?_
  split_ifs with h
  exacts [yes a' h, no a' h]

/-- The probabilities of the cells multiply. -/
theorem Cellwise.pr_outputs_le (hS : Cellwise S cell) {q : K → ℝ}
    (each : ∀ k, ((unif (ι → C)).pr fun a => ∀ i, cell i = k → W (output S (fun j => a j) i) = 0) ≤ q k)
    (s : Finset K) :
    ((unif (ι → C)).pr fun a => ∀ i, cell i ∈ s → W (output S (fun j => a j) i) = 0) ≤ ∏ k ∈ s, q k := by
  induction s using Finset.induction_on with
  | empty => exact Law.pr_le_one _ _
  | insert k s new ih =>
    refine (pr_le_by_cell cell k (x := ∏ k ∈ s, q k) (y := 0)
      (fun a => ∀ i, cell i = k → W (output S (fun j => a j) i) = 0) (fun a' _ => ?_) fun a' fails => ?_).trans ?_
    · refine le_trans (Law.pr_mono _ fun a all i hi => ?_) ih
      rw [← hS.output_splice_other a' a (ne_of_mem_of_not_mem hi new), all i (mem_insert_of_mem hi)]
    · refine (Law.pr_eq_zero _ fun a all => fails fun i hi => ?_).le
      rw [← hS.output_splice_self a' a hi, all i (hi ▸ mem_insert_self _ s)]
    · rw [prod_insert new, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (each k) ((Law.pr_nonneg _ _).trans ih)

/-- Let `W (b ·)` be non-zero on `C`, for some `b` in `C`. Go through the cells until an output `o` has `W (b o) ≠ 0`.
If `W` annihilates all products of outputs, then `W (o ·)`, which is not zero either, annihilates the outputs of all
later cells. So every cell but one has to pass a test. -/
theorem Cellwise.pr_products_le (hS : Cellwise S cell) {q : K → ℝ} (pos : ∀ k, 0 < q k)
    (each : ∀ W : Functional Ω, ¬Annihilates W C →
      ∀ k, ((unif (ι → C)).pr fun a => ∀ i, cell i = k → W (output S (fun j => a j) i) = 0) = q k)
    (quadratic : ¬Annihilates W (square C)) (s : Finset K) :
    ((unif (ι → C)).pr fun a =>
      ∀ i i', cell i ∈ s → cell i' ∈ s → W (output S (fun j => a j) i * output S (fun j => a j) i') = 0) ≤
      (1 + ∑ k ∈ s, (1 / q k - 1)) * ∏ k ∈ s, q k := by
  obtain ⟨b, hb, b', hb', pairing⟩ := exists_of_not_annihilates_square quadratic
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s new ih =>
    refine (pr_le_by_cell cell k (x := (1 + ∑ k ∈ s, (1 / q k - 1)) * ∏ k ∈ s, q k) (y := ∏ k ∈ s, q k)
      (fun a => ∀ i, cell i = k → weighted W b (output S (fun j => a j) i) = 0)
      (fun a' _ => ?_) fun a' found => ?_).trans_eq ?_
    · refine le_trans (Law.pr_mono _ fun a all i i' hi hi' => ?_) ih
      rw [← hS.output_splice_other a' a (ne_of_mem_of_not_mem hi new),
        ← hS.output_splice_other a' a (ne_of_mem_of_not_mem hi' new),
        all i i' (mem_insert_of_mem hi) (mem_insert_of_mem hi')]
    · push Not at found
      obtain ⟨i, hi, detected⟩ := found
      have nonzero : ¬Annihilates (weighted W (output S (fun j => a' j) i)) C := fun all =>
        detected ((congrArg W (mul_comm _ _)).trans (all.eq_zero hb))
      refine le_trans (Law.pr_mono _ fun a all i' hi' => ?_) (hS.pr_outputs_le (fun k => (each _ nonzero k).le) s)
      rw [← hS.output_splice_self a' a hi, ← hS.output_splice_other a' a (ne_of_mem_of_not_mem hi' new)]
      exact all i i' (hi ▸ mem_insert_self _ s) (mem_insert_of_mem hi')
    · have := pos k
      rw [each _ (not_annihilates_iff.2 ⟨b', hb', pairing⟩), prod_insert new, sum_insert new]
      field_simp
      ring

end OptimalRounds.LowMC
