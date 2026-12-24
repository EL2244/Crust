import Shared.Probability.Triangular
import LubyRackoffSix.Fewer.Strategy
import LubyRackoffSix.Outer.ForcedCollisions

/-!
# Uniform answers take the place of the sixth round

Against a random function the answers `(r i, b i)` are independent and uniform, but the queries depend on them. Each estimate here
looks at the later of two queries, whose answer is still uniform when both have been chosen.
-/

noncomputable section
namespace LubyRackoffSix
open Finset Function

variable {G H Q R : Type} {q : ℕ} {N : ℝ} {i i' j j' m : Fin q}

/-- The first halves `r` of the answers. -/
abbrev firstHalves (ω : Fin q → H × G) (i : Fin q) : H := (ω i).1

/-- The second halves `b` of the answers. -/
abbrev secondHalves (ω : Fin q → H × G) (i : Fin q) : G := (ω i).2

/-- A query does not depend on its own answer or on a later one. -/
theorem Strategy.query_update (s : Strategy Q R q) (le : i ≤ m) (ω : Fin q → R) (y : R) :
    s.query (update ω m y) i = s.query ω i :=
  s.adaptive i fun _ hk => update_of_ne (lt_of_lt_of_le hk le).ne _ _

variable [Group G] [Group H] [Fintype G] [Fintype H] (s : Strategy Q (H × G) q)

/-- Independent uniform words are what a round computes from distinct inputs, so Lemma 7.2 applies to them. -/
theorem ex_firstHalves (φ : (Fin q → H) → ℝ) :
    ((unif (Fin q → H × G)).ex fun ω => φ (firstHalves ω)) = (nextWords (fun _ => 1) (id : Fin q → Fin q)).ex φ := by
  simp only [nextWords, ex_law, one_mul, id]
  exact ex_unif_comp (law_pi_unif (X := fun _ : Fin q => (Prod.fst : H × G → H)) fun _ => law_fst id) φ

/-- The answer number `m` can be drawn last, one half after the other. -/
private theorem pr_resample (m : Fin q) (E : (Fin q → H × G) → Prop) :
    (unif _).pr E = (unif _).ex fun ω => (unif H).ex fun r => (unif G).pr fun b => E (update ω m (r, b)) := by
  rw [← pr_unif_comp (law_update m) E, pr_unif_prod]
  exact Law.ex_congr _ fun _ => pr_unif_prod _

/-! ## Relations between two words `r` -/

/-- The quotient of two words `r` rarely has a value that is prescribed by their two queries. -/
theorem pr_firstHalves_related (pos : 0 < N) (large : N ≤ Fintype.card H) (c : Q → Q → H) (ne : i ≠ j) :
    ((unif _).pr fun ω => firstHalves ω j = c (s.query ω i) (s.query ω j) * firstHalves ω i) ≤ 1 / N := by
  wlog lt : i < j generalizing i j c
  · exact (Law.pr_mono _ fun _ e => eq_inv_mul_of_mul_eq e.symm).trans
      (this (fun x y => (c y x)⁻¹) ne.symm (lt_of_le_of_ne (not_lt.1 lt) ne.symm))
  rw [pr_resample j]
  simp only [firstHalves, s.query_update lt.le, s.query_update le_rfl, update_self, update_of_ne ne, ← ex_ind, Law.ex_const]
  exact Law.ex_le_const _ fun ω => (pr_unif_eq _).trans_le (one_div_le_one_div_of_le pos large)

theorem ex_related_pairs_le (pos : 0 < N) (large : N ≤ Fintype.card H) (c : Q → Q → H) :
    ((unif _).ex fun ω => ∑ i, ∑ j, 𝟙[i ≠ j ∧ firstHalves ω j = c (s.query ω i) (s.query ω j) * firstHalves ω i]) ≤
      q ^ 2 / N := by
  simp only [Law.ex_sum, ex_ind, pr_const_and]
  calc _ ≤ ∑ _i : Fin q, ∑ _j : Fin q, 1 / N := sum_le_sum fun i _ => sum_le_sum fun j _ =>
          (ind_mul_le_ind_mul (pr_firstHalves_related s pos large c)).trans (mul_le_of_le_one_left (by positivity) (ind_le_one _))
    _ = q ^ 2 / N := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Few pairs agree in `w r`, where `w` is any function of the query. -/
theorem ex_agreements_mul_firstHalves_le (pos : 0 < N) (large : N ≤ Fintype.card H) (w : Q → H) :
    ((unif _).ex fun ω => agreements fun i => w (s.query ω i) * firstHalves ω i) ≤ q ^ 2 / N := by
  refine (Law.ex_mono _ fun ω => ?_).trans (ex_related_pairs_le s pos large fun x y => (w y)⁻¹ * w x)
  rw [agreements_eq_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => ind_mono <| And.imp_right fun e => by rw [mul_assoc, e, inv_mul_cancel_left]

/-! ## An equation between four words `b` -/

/-- An equation that prescribes one word `b` is rare, whatever the words `r` are. -/
private theorem pr_and_prescribed_le (pos : 0 < N) (large : N ≤ Fintype.card G) (F : (Fin q → H) → Prop)
    {E : (Fin q → H × G) → Prop} (m : Fin q) (unique : ∀ ω r b b', E (update ω m (r, b)) → E (update ω m (r, b')) → b = b') :
    ((unif _).pr fun ω => F (firstHalves ω) ∧ E ω) ≤ ((unif (Fin q → H × G)).pr fun ω => F (firstHalves ω)) * (1 / N) := by
  have halves (ω : Fin q → H × G) r b : firstHalves (update ω m (r, b)) = update (firstHalves ω) m r :=
    comp_update Prod.fst ω m (r, b)
  rw [pr_resample m, pr_resample m fun ω => F (firstHalves ω)]
  simp only [← Law.ex_mul_const, halves, pr_const_and]
  refine Law.ex_mono _ fun ω => Law.ex_mono _ fun r => ?_
  rw [← ex_ind _ fun _ => F _, Law.ex_const, ← ex_ind, ex_unif]
  exact ind_mul_le_ind_mul fun _ => div_le_div₀ zero_le_one (sum_ind_le_one (unique ω r)) pos large

/-- Two non-trivial `r`-collisions cost `1/N²`. If they have no query in common, equal values cost a further `1/N`. -/
theorem pr_equal_values_le (pos : 0 < N) (largeG : N ≤ Fintype.card G) (largeH : N ≤ Fintype.card H) (l : Q → G)
    (hi : i ≠ i') (hj : j ≠ j') (differ : s(i, i') ≠ s(j, j')) :
    ((unif _).pr fun ω => let r := firstHalves ω; let b := secondHalves ω
      (r i = r i' ∧ r j = r j') ∧ b i' * (b i)⁻¹ * l (s.query ω i) = b j' * (b j)⁻¹ * l (s.query ω j)) ≤
      1 / N ^ 2 * (1 / N + 𝟙[i = j ∨ i = j' ∨ i' = j ∨ i' = j']) := by
  have collide := (ex_firstHalves (G := G) fun r : Fin q → H => 𝟙[r i = r i' ∧ r j = r j']).trans_le
    (pr_two_collisions_le (distinct_id _) pos largeH hi hj differ)
  by_cases overlap : i = j ∨ i = j' ∨ i' = j ∨ i' = j'
  · rw [ind_pos overlap]
    exact ((Law.pr_mono _ fun _ => And.left).trans collide).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
  -- The equation prescribes the word `b` of the later one of `i` and `j`.
  obtain ⟨m, last, him, hjm⟩ : ∃ m, (m = i ∨ m = j) ∧ i ≤ m ∧ j ≤ m :=
    ⟨max i j, max_choice i j, le_max_left _ _, le_max_right _ _⟩
  rw [ind_neg overlap, add_zero]
  refine (pr_and_prescribed_le pos largeG (fun r => r i = r i' ∧ r j = r j') m fun ω r b b' e e' => ?_).trans
    (mul_le_mul_of_nonneg_right collide (by positivity))
  simp only [not_or, ← ne_eq] at overlap
  obtain ⟨hij, hij', hi'j, -⟩ := overlap
  simp only [secondHalves, s.query_update him, s.query_update hjm] at e e'
  rcases last with rfl | rfl
  · simp only [update_self, update_of_ne hi.symm, update_of_ne hij.symm, update_of_ne hij'.symm] at e e'
    simpa using e.trans e'.symm
  · simp only [update_self, update_of_ne hj.symm, update_of_ne hij, update_of_ne hi'j] at e e'
    simpa using e.symm.trans e'

/-- The part `C₂` of the number `C'`, for any first round function (Step 4 in the proof of Theorem 5.3). -/
theorem ex_forcedByTwo_answers_le (pos : 0 < N) (largeG : N ≤ Fintype.card G) (largeH : N ≤ Fintype.card H) (l : Q → G) :
    ((unif _).ex fun ω => forcedByTwo (secondHalves ω) (firstHalves ω) fun i => l (s.query ω i)) ≤
      ((q / N) ^ 2 + 4 * (q / N)) * (q ^ 2 / N) := by
  have total : ∑ i : Fin q, ∑ i' : Fin q, ∑ j, ∑ j', 1 / N ^ 2 * (1 / N + (𝟙[i = j] + 𝟙[i = j'] + 𝟙[i' = j] + 𝟙[i' = j'])) =
      ((q / N) ^ 2 + 4 * (q / N)) * (q ^ 2 / N) := by
    simp only [← mul_sum, sum_add_distrib, sum_ind_eq', sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [← total, forcedByTwo, Law.ex_sum, ← ind_and, ex_ind]
  refine sum_le_sum fun i _ => sum_le_sum fun i' _ => sum_le_sum fun j _ => sum_le_sum fun j' _ => ?_
  have union : 𝟙[i = j ∨ i = j' ∨ i' = j ∨ i' = j'] ≤ 𝟙[i = j] + 𝟙[i = j'] + 𝟙[i' = j] + 𝟙[i' = j'] := by
    linarith [ind_or_le (i = j) (i = j' ∨ i' = j ∨ i' = j'), ind_or_le (i = j') (i' = j ∨ i' = j'), ind_or_le (i' = j) (i' = j')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl union) (by positivity))
  by_cases proper : i ≠ i' ∧ j ≠ j' ∧ s(i, i') ≠ s(j, j')
  · exact (Law.pr_mono _ fun _ h => ⟨h.2.2, h.1⟩).trans (pr_equal_values_le s pos largeG largeH l proper.1 proper.2.1 proper.2.2)
  · refine (Law.pr_eq_zero _ fun ω ⟨_, ⟨hi, hj, differ⟩, _⟩ => proper ⟨hi, hj, ?_⟩).trans_le (by positivity)
    exact fun e => differ (congrArg (Sym2.map (secondHalves ω)) e)

end LubyRackoffSix
