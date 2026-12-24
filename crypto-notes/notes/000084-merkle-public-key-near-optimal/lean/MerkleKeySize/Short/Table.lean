import MerkleKeySize.Short.Graph
import MerkleKeySize.Background.Symmetry
import Shared.Probability.Concentration.LittlewoodOfford
import Shared.LinearAlgebra.Estimates

/-!
# Catching the lies

What the counts do and do not give away. Alice's row is hard to find from them (Event 3). Every other row needs about
`√n` lies in a segment to fit them (Event 4), and Bob's secret columns catch that many lies (Event 5).
-/

noncomputable section
namespace MerkleKeySize.Short
open Cryptography Finset Real

variable {P : Short}

/-! ## Alice's row is hard to find -/

theorem counts_symmetric : SymmetricIn (segment (P := P)) counts := by
  have as_sum (z : P.Column → Bool) k : (counts z k : ℕ) = ∑ i, if segment i = k then (z i).toNat else 0 := by
    simp [sum_column, counts_eq_sum]
  refine fun σ alike z => funext fun k => Fin.ext ?_
  rw [as_sum, as_sum, ← Equiv.sum_comp σ fun i => if segment i = k then (z i).toNat else 0]
  simp only [alike]

/-- How well `m` bits of a row tell its counts from those of another row. -/
def leak (P : Short) (m : ℕ) : ℝ := √(m / (P.n - m : ℕ) * log (Fintype.card P.Counts) / 2)

section
variable {Q R α : Type} {A : P.Counts → QueryAlg Q R α} {m : ℕ}

open Classical in
/-- An attacker that knows the counts of a row hardly picks that row, or reads more than `m` of its bits, more often than
she would with the counts of another. -/
theorem pr_suspects_le (hm : m < P.n) {place : P.Column → Q} (inj : place.Injective) {O : (P.Column → Bool) → Q → R}
    (consults : ∀ z z' x, (∀ i, x = place i → z i = z' i) → O z x = O z' x) (Picks : List Q → Prop) :
    let Suspects y z := Picks ((A y).asked (O z)) ∨ m < #{i | place i ∈ (A y).asked (O z)}
    ((unif _).pr fun z => Suspects (counts z) z) ≤
      ((unif _).ex fun other => (unif _).pr (Suspects (counts other))) + P.leak m := by
  intro Suspects
  choose B hB using fun y => exists_simulation (A y) inj consults
  have decided y z : Suspects y z ↔ ∀ l ∈ (truncate (B y) .empty m).run z, Picks l := by
    have reads : Record.empty.newQueries (B y) z = ({i | place i ∈ (A y).asked (O z)} : Finset _) := by ext; simp [hB]
    rw [(truncate_spec Record.fits_empty m).1, reads, (hB y z).1]
    grind
  rw [show Suspects = _ from funext₂ fun y z => propext (decided y z)]
  refine counts_symmetric.pr_le (fun y => atMost_truncate (B y) .empty m) (Nat.sub_pos_of_lt hm) (fun i => ?_)
    (∀ l ∈ ·, Picks l)
  refine ⟨univ.image fun t => P.column (segment i, t), ?_, by simp⟩
  rw [card_image_of_injective _ fun _ _ e => by simpa using e, card_univ, Fintype.card_fin, Nat.sub_add_cancel hm.le]

/-- **Event 3.** An attacker with `q` queries who names `r` rows is unlikely to name Alice's. -/
theorem pr_names_row_le {q r : ℕ} (hA : ∀ y, (A y).AtMost q) (hm : m < P.n) {place : P.Row → P.Column → Q}
    (inj : ∀ j i j' i', place j i = place j' i' → j = j' ∧ i = i') {O : P.Table → Q → R}
    (consults : ∀ M M' x, (∀ j i, x = place j i → M j i = M' j i) → O M x = O M' x) {named : List Q → Finset P.Row}
    (few : ∀ l, #(named l) ≤ r) :
    ((unif P.Row).ex fun j => (unif P.Table).pr fun M => j ∈ named ((A (counts (M j))).asked (O M))) ≤
      (r + q / (m + 1)) / P.N + P.leak m := by
  classical
  let Suspects y M j := j ∈ named ((A y).asked (O M)) ∨ m < #{i | place j i ∈ (A y).asked (O M)}
  -- The counts might as well come from a row outside the table.
  have outside j : ((unif P.Table).pr fun M => Suspects (counts (M j)) M j) ≤
      ((unif _).ex fun other => (unif P.Table).pr fun M => Suspects (counts other) M j) + P.leak m := by
    rw [pr_resample (isPart_update j), Law.ex_congr _ fun other => pr_resample (isPart_update j) (Suspects (counts other) · j),
      Law.ex_comm (unif (P.Column → Bool)), ← (unif P.Table).ex_const (P.leak m), ← Law.ex_add]
    refine Law.ex_mono _ fun M => ?_
    simpa only [Function.update_self] using pr_suspects_le (A := A) hm (place := place j) (fun _ _ e => (inj _ _ _ _ e).2)
      (O := fun z => O (Function.update M j z)) (fun z z' x h => consults _ _ x fun j' i => by
        by_cases e : j' = j <;> simp +contextual [e, h i]) (j ∈ named ·)
  -- Then Alice's row is independent of the run, and only a few rows are suspected.
  have rare y M : (unif P.Row).pr (Suspects y M) ≤ (r + q / (m + 1)) / P.N := by
    rw [add_div]
    refine (Law.pr_or_le ..).trans (add_le_add ?_ ?_)
    · rw [pr_unif_mem, Fintype.card_fin]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (few _)) P.N.cast_nonneg
    · refine le_trans (Law.pr_mono _ fun j h => by exact_mod_cast h) (((unif P.Row).pr_ge_le
        (φ := fun j => #{i | place j i ∈ (A y).asked (O M)}) (fun _ => Nat.cast_nonneg _) m.cast_add_one_pos).trans ?_)
      rw [ex_unif, Fintype.card_fin, div_right_comm]
      gcongr
      exact_mod_cast sum_card_asked_le (hA y) inj (O M)
  refine (Law.ex_mono _ fun j => (Law.pr_mono _ fun _ => Or.inl).trans (outside j)).trans ?_
  rw [Law.ex_add, Law.ex_const, Law.ex_comm]
  exact add_le_add (Law.ex_le_const _ fun other => (ex_pr_comm ..).trans_le (Law.ex_le_const _ fun M => rare _ M)) le_rfl

end

/-! ## Every other row needs many lies -/

/-- The number of lies that it takes to give a row the counts `y`. -/
def liesNeeded (y : P.Counts) (row : P.Column → Bool) : ℝ := ∑ k, |((counts row k : ℕ) - (y k : ℕ) : ℝ)|

/-- A count of `n` random bits is within `√n / 32` of a given number with probability at most `1 / 16`. -/
theorem pr_count_near_le (P : Short) (t : ℝ) :
    ((unif (Fin P.n → Bool)).pr fun z => |∑ i, ((z i).toNat : ℝ) - t| < P.u) ≤ 1 / 16 := by
  have u0 : (0 : ℝ) < P.u := Nat.cast_pos.2 (NeZero.pos _)
  have window (s : ℕ) := littlewood_offord_sqrt (ι := Fin P.n) (fun _ b => b.toNat) (d := 1) (by simp) (t - P.u + s)
  refine le_trans (le_trans (Law.pr_mono _ ?_) (Law.pr_exists_mem_le_card_mul _ (range (2 * P.u)) fun s _ => window s)) ?_
  · intro z near
    rw [abs_lt] at near
    have nonneg : 0 ≤ ∑ i, ((z i).toNat : ℝ) - t + P.u := by linarith
    exact ⟨_, mem_range.2 ((Nat.floor_lt nonneg).2 (by push_cast; linarith)), by linarith [Nat.floor_le nonneg],
      by linarith [Nat.lt_floor_add_one (∑ i, ((z i).toNat : ℝ) - t + P.u)]⟩
  · have : 32 * P.u ≤ √(P.n + 1) := le_sqrt_of_sq_le (by simp [n, root])
    rw [card_range, Fintype.card_fin, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast
    linarith

/-- **Event 4,** for one row. It needs more than `c √n / 64` lies, except with probability `2⁻ᶜ`. -/
theorem pr_few_lies_le (y : P.Counts) : (unif _).pr (liesNeeded y · ≤ P.c * P.u / 2) ≤ 1 / 2 ^ P.c := by
  have u0 : (0 : ℝ) < P.u := Nat.cast_pos.2 (NeZero.pos _)
  let Near k (z : Fin P.n → Bool) := |∑ i, ((z i).toNat : ℝ) - (y k : ℕ)| < P.u
  let split : (P.Column → Bool) ≃ (Fin P.c → Fin P.n → Bool) := (P.column.symm.arrowCongr (.refl _)).trans (.curry ..)
  calc _ ≤ (unif _).pr fun row => (4 : ℝ) ^ P.c ≤ ∏ k, if Near k (split row k) then 16 else 1 := by
        -- At least half of the segments have nearly the right count.
        refine Law.pr_mono _ fun row few => ?_
        have far : ∑ k, (P.u - if Near k (split row k) then (P.u : ℝ) else 0) ≤ liesNeeded y row := sum_le_sum fun k _ => by
          rw [counts_eq_sum, Nat.cast_sum]
          split_ifs with h
          exacts [(sub_self _).trans_le (abs_nonneg _), (sub_zero _).trans_le (not_lt.1 h)]
        simp only [sum_sub_distrib, ← sum_filter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at far
        have half : (P.c : ℝ) ≤ 2 * #{k | Near k (split row k)} := le_of_mul_le_mul_right (by linarith) u0
        rw [← prod_filter, prod_const, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by exact_mod_cast half)
    _ ≤ (∏ k, (unif _).ex fun z => if Near k z then 16 else 1) / 4 ^ P.c := by
        rw [← ex_unif_prod fun k z => if Near k z then 16 else 1, ← ex_unif_equiv split]
        exact Law.pr_ge_le _ (fun _ => prod_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
    _ ≤ (∏ _k : Fin P.c, 2) / 4 ^ P.c := by
        refine div_le_div_of_nonneg_right (prod_le_prod₀ (fun _ _ => Law.ex_nonneg _ _ fun _ => by split_ifs <;> norm_num)
          fun k _ => ?_) (by positivity)
        have : (unif _).pr (Near k) ≤ 1 / 16 := P.pr_count_near_le _
        rw [Law.ex_ite]
        linarith
    _ = 1 / 2 ^ P.c := by rw [prod_const, card_univ, Fintype.card_fin, ← div_pow, ← one_div_pow]; norm_num

/-! ## Bob catches the lies -/

theorem liesNeeded_le (row z : P.Column → Bool) : liesNeeded (counts z) row ≤ hammingDist z row := by
  simp only [liesNeeded, hammingDist, counts_eq_sum, card_filter, Nat.cast_sum, sum_column, ← sum_sub_distrib]
  refine sum_le_sum fun k _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ?_)
  cases row (P.column (k, t)) <;> cases z (P.column (k, t)) <;> simp

/-- **Event 5,** for one try. If the row needs many lies, then Bob's columns miss them with probability at most `e⁻ᶜ`. -/
theorem pr_passes_le {y : P.Counts} {row : P.Column → Bool} (many : P.c * P.u / 2 < liesNeeded y row) (z : P.Column → Bool) :
    ((unif (Fin P.samples → P.Column)).pr fun columns => Passes y (univ.image columns) row z) ≤ exp (-P.c) := by
  by_cases fits : counts z = y
  swap
  · exact (Law.pr_eq_zero _ fun _ h => fits h.1).trans_le (exp_pos _).le
  have often : P.c ≤ P.samples * (unif P.Column).pr fun i => ¬z i = row i := by
    rw [pr_unif, Fintype.card_fin, mul_div_assoc', le_div_iff₀ (Nat.cast_pos.2 (NeZero.pos _))]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (many.le.trans (fits ▸ liesNeeded_le row z)) (Nat.cast_nonneg _))
    simp only [a, n, samples, root]
    push_cast
    ring
  calc _ ≤ (unif (Fin P.samples → P.Column)).pr fun columns => ∀ t, z (columns t) = row (columns t) :=
        Law.pr_mono _ fun columns h t => h.2 _ (mem_image_of_mem _ (mem_univ t))
    _ = (1 - (unif P.Column).pr fun i => ¬z i = row i) ^ P.samples := by
        rw [pr_unif_forall fun i => z i = row i, Law.pr_not, sub_sub_cancel, Fintype.card_fin]
    _ ≤ _ := (one_sub_pow_le_exp_neg_mul (Law.pr_le_one ..) _).trans (exp_le_exp.2 (neg_le_neg often))

/-- **Event 5.** If the attacker has opened only rows that need many lies, then Bob is likely to catch every try. -/
theorem pr_not_caught_le {y : P.Counts} {M : P.Table} (g : P.Graph) {S : Finset P.Edge}
    (many : ∀ j, .start j ∈ S → P.c * P.u / 2 < liesNeeded y (M j)) :
    ((unif (Fin P.samples → P.Column)).pr fun columns => ¬Caught y (univ.image columns) M g S) ≤ P.width * exp (-P.c) := by
  simp only [Caught, not_forall (α := P.Position)]
  refine (Law.pr_exists_le_card_mul_const _ (p := exp (-P.c)) fun x => ?_).trans_eq (by rw [ZMod.card])
  by_cases reached : ∃ j z, Leads g S j z (Fin.last _, x)
  · obtain ⟨j, z, leads⟩ := reached
    exact le_trans (Law.pr_mono _ fun _ h => not_not.1 fun fails => h fun _ => ⟨j, z, leads, fails⟩)
      (pr_passes_le (many j (leads.2 _ (start_mem_asked_walk _))) z)
  · exact (Law.pr_eq_zero _ fun _ h => h (absurd · reached)).trans_le (exp_pos _).le

end MerkleKeySize.Short
