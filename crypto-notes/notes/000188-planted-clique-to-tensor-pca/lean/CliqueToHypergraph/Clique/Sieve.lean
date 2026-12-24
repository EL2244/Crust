import CliqueToHypergraph.Clique.Adjacency
import CliqueToHypergraph.Clique.Rich
import Shared.Probability.Concentration.Hoeffding

/-!
# One round of counting neighbors

A vertex of the clique has many more neighbors in a rich set than other vertices have. So if we sieve fresh vertices by
their number of neighbors in a rich set, we get a set that is far richer.
-/

noncomputable section

namespace CliqueToHypergraph

open Finset

variable {N : ℕ} {T : ℝ} {X U E : Finset (Fin N)}

/-- The sum of a row over `V` is at least half of what a vertex of the clique would expect, if `V` is rich. -/
def Passes (T : ℝ) (V : Finset (Fin N)) (row : Fin N → Bool) : Prop := √(T * V.card) / 2 ≤ ∑ v ∈ V, sgn (row v)

open Classical in
/-- The vertices of `E` whose rows pass. -/
def sieve (T : ℝ) (E : Finset (Fin N)) (G : Graph N) (V : Finset (Fin N)) : Finset (Fin N) :=
  E.filter fun u => Passes T V (adjacent G u)

theorem mem_sieve {G : Graph N} {V : Finset (Fin N)} {u : Fin N} :
    u ∈ sieve T E G V ↔ u ∈ E ∧ Passes T V (adjacent G u) := by
  classical
  exact mem_filter

theorem ChosenInside.round {V : Graph N → Finset (Fin N)} (h : ChosenInside U V) (T : ℝ) (E : Finset (Fin N)) :
    ChosenInside (U ∪ E) fun G => sieve T E G (V G) where
  subset _ _ hu := mem_union_right _ (mem_sieve.1 hu).1
  reads G G' agree := by
    ext u
    simp only [mem_sieve, Passes, ← h.reads fun e inside => agree e (Subset.trans inside subset_union_left)]
    refine and_congr_right fun hu => ?_
    rw [sum_congr rfl fun v hv => congrArg sgn <| adjacent_congr fun e pair => agree e <| pair.trans_subset <|
      insert_subset (mem_union_right _ hu) (singleton_subset_iff.2 (mem_union_left _ (h.subset G hv)))]

/-- By Hoeffding's bound, a fixed rich set rarely misjudges a vertex outside it. -/
theorem Rich.pr_misjudged_le {V : Finset (Fin N)} (rich : Rich T X V) (hT : 0 ≤ T) {u : Fin N} (fresh : u ∉ V) :
    ((withClique X).pr fun G => ¬ (Passes T V (adjacent G u) ↔ u ∈ X)) ≤ Real.exp (-(T / 8)) := by
  have law := withClique_map_adjacent X (fun _ : V => u) (·.1) (fun _ v e => fresh (e ▸ v.2)) fun _ _ _ => Subtype.ext
  simp only [Passes, ← sum_coe_sort V]
  refine (congrArg (Law.pr · fun y => ¬ (√(T * V.card) / 2 ≤ ∑ v, sgn (y v) ↔ u ∈ X)) law).trans_le ?_
  have size : (0 : ℝ) < V.card := Nat.cast_pos.2 rich.1.card_pos
  have nonneg : 0 ≤ √(T * V.card) / 2 := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  have exponent : T / 8 = 2 * (√(T * V.card) / 2) ^ 2 / ∑ _v : V, (1 - -1) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hT size.le), sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
    ring
  rw [exponent]
  by_cases inside : u ∈ X
  · refine (Law.pr_mono _ fun y wrong => ?_).trans
      (Law.hoeffding_lower _ univ (fun _ => sgn) (fun _ _ b _ => abs_le.1 (abs_sgn b).le) nonneg)
    have mean : ∑ v : V, (randomSign (if u ∈ X ∧ v.1 ∈ X then 1 else 0)).ex sgn = (V ∩ X).card := by
      rw [sum_coe_sort V fun v => (randomSign (if u ∈ X ∧ v ∈ X then 1 else 0)).ex sgn, ← filter_mem_eq_inter]
      simp only [inside, true_and, ex_randomSign_sgn, apply_ite clip, clip_zero, clip_of_abs_le abs_one.le, sum_boole]
    simp only [inside, iff_true, not_le] at wrong
    linarith [(Real.sqrt_le_sqrt rich.2).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))]
  · refine (Law.pr_mono _ fun y wrong => ?_).trans
      (Law.hoeffding_upper _ univ (fun _ => sgn) (fun _ _ b _ => abs_le.1 (abs_sgn b).le) nonneg)
    simpa [inside] using wrong

open Classical in
/-- The vertices of `E` about which the sieve is wrong. -/
def misjudged (T : ℝ) (X E : Finset (Fin N)) (G : Graph N) (V : Finset (Fin N)) : Finset (Fin N) :=
  E.filter fun u => ¬ (Passes T V (adjacent G u) ↔ u ∈ X)

variable {V : Graph N → Finset (Fin N)}

/-- By Markov's inequality, a rich set rarely misjudges many fresh vertices. -/
theorem ChosenInside.pr_misjudged_le (h : ChosenInside U V) (hT : 0 ≤ T) (fresh : Disjoint E U) {c : ℝ} (hc : 0 < c) :
    ((withClique X).pr fun G => Rich T X (V G) ∧ c ≤ (misjudged T X E G (V G)).card)
      ≤ E.card / c * Real.exp (-(T / 8)) := by
  classical
  rw [disjoint_left] at fresh
  have each (u) (hu : u ∈ E) := h.pr_row_le X (fresh hu) (fun V row => Rich T X V ∧ ¬ (Passes T V row ↔ u ∈ X))
    (δ := Real.exp (-(T / 8))) fun V inside => by
      by_cases rich : Rich T X V
      · exact (Law.pr_mono _ fun _ h => h.2).trans (rich.pr_misjudged_le hT fun mem => fresh hu (inside mem))
      · exact (Law.pr_eq_zero _ fun _ h => rich h.1).trans_le (Real.exp_pos _).le
  refine (Law.pr_mono _ fun G many => ?_).trans <| (Law.pr_ge_le _ (φ := fun G =>
    (E.filter fun u => Rich T X (V G) ∧ ¬ (Passes T (V G) (adjacent G u) ↔ u ∈ X)).card)
    (fun _ => Nat.cast_nonneg _) hc).trans ?_
  · simpa only [misjudged, many.1, true_and] using many.2
  · rw [Law.ex_card_filter, div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
    exact div_le_div_of_nonneg_right (sum_le_sum each) hc.le

/-- **One round.** If the fresh part `E` has `k` vertices of the clique, then sieving it raises the richness from `T` to
any `T' ≤ k / 4`, except with a probability that is exponentially small in `T`. -/
theorem ChosenInside.pr_sieve_not_rich_le (h : ChosenInside U V) (hT : 0 ≤ T) (fresh : Disjoint E U) {T' k : ℝ}
    (pos : 0 < T') (large : 4 * T' ≤ k) (dense : k ≤ (X ∩ E).card) :
    ((withClique X).pr fun G => Rich T X (V G) ∧ ¬ Rich T' X (sieve T E G (V G)))
      ≤ (2 + 8 * T' * N / k ^ 2) * Real.exp (-(T / 8)) := by
  have hk : 0 < k := by linarith
  have missed := h.pr_misjudged_le (X := X) (E := X ∩ E) hT (fresh.mono_left inter_subset_right)
    (half_pos (hk.trans_le dense))
  have admitted := h.pr_misjudged_le (X := X) hT fresh (c := k ^ 2 / (8 * T')) (by positivity)
  refine (Law.pr_le_add _ ?_).trans ((add_le_add missed admitted).trans ?_)
  · rintro G ⟨rich, poor⟩
    simp only [rich, true_and]
    by_contra! few
    refine poor (rich_of_few_outside pos large ?_ (le_trans (Nat.cast_le.2 (card_le_card fun u => ?_)) few.2.le))
    · have cover : X ∩ E ⊆ misjudged T X (X ∩ E) G (V G) ∪ sieve T E G (V G) ∩ X := fun u => by
        simp only [misjudged, mem_union, mem_filter, mem_inter, mem_sieve]; tauto
      have count := Nat.cast_le (α := ℝ).2 ((card_le_card cover).trans (card_union_le _ _))
      rw [Nat.cast_add] at count
      linarith [few.1]
    · simp only [misjudged, mem_filter, mem_sdiff, mem_sieve]; tauto
  · rw [← add_mul, div_div_cancel₀ (hk.trans_le dense).ne', div_div_eq_mul_div, mul_comm _ (8 * T')]
    have : (E.card : ℝ) ≤ N := by simpa using card_le_univ E
    gcongr

/-- A very rich set sieves out exactly the vertices of the clique. -/
theorem ChosenInside.pr_sieve_ne_le (h : ChosenInside U V) (hT : 0 ≤ T) (fresh : Disjoint E U) :
    ((withClique X).pr fun G => Rich T X (V G) ∧ sieve T E G (V G) ≠ X ∩ E)
      ≤ N * Real.exp (-(T / 8)) := by
  refine (Law.pr_mono _ ?_).trans ((h.pr_misjudged_le hT fresh one_pos).trans ?_)
  · rintro G ⟨rich, wrong⟩
    refine ⟨rich, Nat.one_le_cast.2 (card_pos.2 ?_)⟩
    contrapose! wrong
    ext u
    have right : u ∉ misjudged T X E G (V G) := by simp [wrong]
    simp only [misjudged, mem_filter, mem_sieve, mem_inter] at right ⊢
    tauto
  · exact mul_le_mul_of_nonneg_right (by simpa using card_le_univ E) (Real.exp_pos _).le

end CliqueToHypergraph
