import OneKey.ThreeRounds.Middle

/-!
# A fixed supply of predictions

A query is a hit if it reveals the second of the two inner entries of a chain with sampled ends. A key takes part only
while it has fewer than `θ` halves. A query toward the middle then makes one prediction for each new pair of halves, and a
query away from the middle makes one for each new triple and each sampled end. So the number of predictions is at most a
function of the tables.
-/

noncomputable section
namespace OneKey.ThreeRounds
open Cryptography Equiv Finset

/-- A bound on the pairs of halves that a key with `a` left and `b` right halves formed while it had at most `θ` in all. -/
def pairs (θ : ℝ) (a b : ℕ) : ℝ := min (a * b) (θ / 4 * (a + b))

theorem pairs_mono {θ : ℝ} (hθ : 0 ≤ θ) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : pairs θ a b ≤ pairs θ a' b' :=
  min_le_min (by gcongr) (by gcongr)

theorem pairs_succ {θ : ℝ} {a b : ℕ} (room : a + b + 1 ≤ θ) : pairs θ a b + b ≤ pairs θ (a + 1) b := by
  refine (add_le_add (min_le_left _ _) le_rfl).trans (le_min ?_ ?_) <;> push_cast
  · linarith
  · linarith [sq_nonneg (a + 1 - b : ℝ), mul_le_mul_of_nonneg_right room (by positivity : (0 : ℝ) ≤ a + b + 1)]

namespace Middle

variable {ι K X A : Type} [DecidableEq ι] [Fintype K] [DecidableEq X] (w : Middle ι K X) (θ : ℝ) (z : Finset X × Finset X)

/-- The step reveals an entry of `σ` that completes a chain with sampled ends, for a key that has few halves so far. -/
def CompletesLeft : Rule ι X := fun past s =>
  ∃ k, ∃ e ∈ table [s] w.σ, ∃ e' ∈ table past w.τ, (w.α k).symm e.1 ∈ z.1 ∧ (w.β k).symm e'.1 ∈ z.2 ∧ w.γ k e.2 = e'.2 ∧
    w.halves past z.1 k + w.flip.halves past z.2 k + 1 ≤ θ

/-- The step completes such a chain on either side. -/
def Completes : Rule ι X := fun past s => w.CompletesLeft θ z past s ∨ w.flip.CompletesLeft θ z.swap past s

/-- The supply of predictions: pairs of halves, and pairs of a triple and an end. -/
def supply (h : History ι X) : ℝ :=
  ∑ k, pairs θ (w.halves h z.1 k) (w.flip.halves h z.2 k) + #z.1 * w.flip.triples h z.2 + #z.2 * w.triples h z.1

theorem supply_flip (h : History ι X) : w.flip.supply θ z.swap h = w.supply θ z h := by
  rw [supply, supply, add_right_comm]
  congr 3
  exact funext fun k => by rw [pairs, pairs, mul_comm, add_comm]; rfl

variable {θ z} {past h : History ι X} {s : Step ι X} {ω : World ι X}

theorem triples_mono (sub : past ⊆ h) (V : Finset X) : w.triples past V ≤ w.triples h V :=
  sum_le_sum fun _ _ => card_le_card fun _ he => mem_filter.2 <|
    (mem_filter.1 he).imp (table_mono sub ·) (And.imp_right (image_subset_image (table_mono sub) ·))

variable [Fintype X]

/-- A query toward the middle gives some keys a new left half, and each predicts one answer for each of its right halves. -/
theorem predicted_inward (hθ : 0 ≤ θ) (c : Consistent ω past) (inward : s.letter = w.σ)
    (new : s.query ∉ inputs (table past w.σ)) :
    #(predicted (w.CompletesLeft θ z) past s) + ∑ k, pairs θ (w.halves past z.1 k) (w.flip.halves past z.2 k) ≤
      ∑ k, pairs θ (w.halves (s :: past) z.1 k) (w.flip.halves (s :: past) z.2 k) := by
  classical
  have sub := List.subset_cons_self s past
  let gains (k : K) : Prop := (w.α k).symm s.query ∈ z.1 ∧ w.halves past z.1 k + w.flip.halves past z.2 k + 1 ≤ θ
  have count : #(predicted (w.CompletesLeft θ z) past s) ≤ ∑ k with gains k, w.flip.halves past z.2 k := by
    refine le_trans (card_le_card fun y hy => ?_) (card_biUnion_le.trans (sum_le_sum fun k _ =>
      card_image_le (f := fun u => (w.γ k).symm (ω.perm w.τ (w.β k u)))))
    obtain ⟨k, e, he, e', he', first, last, join, room⟩ := mem_predicted.1 hy
    obtain rfl : e = (s.query, y) := by simpa [mem_table_single, inward, w.σ.inv_ne.symm] using he
    refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, first, room⟩, mem_image.2 ⟨_, mem_filter.2 ⟨last, ?_⟩, ?_⟩⟩
    · exact mem_image.2 ⟨e', he', ((w.β k).apply_symm_apply _).symm⟩
    · rw [apply_symm_apply, c.contains _ e' he', ← join, symm_apply_apply]
  refine (add_le_add (Nat.cast_le.2 count) le_rfl).trans ?_
  rw [Nat.cast_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  split_ifs with gain
  · have more : w.halves past z.1 k < w.halves (s :: past) z.1 k := by
      refine card_lt_card ⟨monotone_filter_right _ fun _ _ hx => image_subset_image (table_mono sub) hx, fun back => new ?_⟩
      have known : s.query ∈ inputs (table (s :: past) w.σ) :=
        mem_inputs.2 ⟨s.answer, mem_table_cons.2 (.inl (mem_table_single.2 (.inl ⟨inward, rfl⟩)))⟩
      simpa using (mem_filter.1 (back (mem_filter.2 ⟨gain.1, by rwa [apply_symm_apply]⟩))).2
    exact (add_comm _ _).trans_le ((pairs_succ gain.2).trans (pairs_mono hθ more (w.flip.halves_mono sub _ k)))
  · exact (zero_add _).trans_le (pairs_mono hθ (w.halves_mono sub _ k) (w.flip.halves_mono sub _ k))

/-- A query away from the middle gives some keys a new triple, and each predicts one answer for each sampled left end. -/
theorem predicted_outward (outward : s.letter = w.σ.inv) (new : s.query ∉ inputs (table past w.σ.inv)) :
    #(predicted (w.CompletesLeft θ z) past s) + #z.1 * w.flip.triples past z.2 ≤ #z.1 * w.flip.triples (s :: past) z.2 := by
  classical
  have sub := List.subset_cons_self s past
  let gains (k : K) : Prop := ∃ e' ∈ table past w.τ, (w.β k).symm e'.1 ∈ z.2 ∧ (w.γ k).symm e'.2 = s.query
  have count : #(predicted (w.CompletesLeft θ z) past s) ≤ ∑ k with gains k, #z.1 := by
    refine le_trans (card_le_card fun y hy => ?_) (card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le (f := w.α k)))
    obtain ⟨k, e, he, e', he', first, last, join, -⟩ := mem_predicted.1 hy
    obtain rfl : e = (y, s.query) := by simpa [mem_table_single, outward, w.σ.inv_ne] using he
    exact mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_univ _, e', he', last, (w.γ k).symm_apply_eq.2 join.symm⟩,
      mem_image.2 ⟨_, first, apply_symm_apply _ _⟩⟩
  refine (Nat.add_le_add_right count _).trans ?_
  rw [triples, triples, captured, captured, mul_sum, mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  let T (h : History ι X) := {e ∈ table h w.τ | (w.β k).symm e.1 ∈ z.2 ∧ (w.γ k).symm e.2 ∈ outputs (table h w.σ)}
  have grows : T past ⊆ T (s :: past) := fun _ he => mem_filter.2 <|
    (mem_filter.1 he).imp (table_mono sub ·) (And.imp_right (image_subset_image (table_mono sub) ·))
  change _ + #z.1 * #(T past) ≤ #z.1 * #(T (s :: past))
  split_ifs with gain
  · obtain ⟨e', he', last, join⟩ := gain
    have known : s.query ∈ outputs (table (s :: past) w.σ) :=
      mem_outputs.2 ⟨s.answer, mem_table_cons.2 (.inl (mem_table_single.2 (.inr ⟨outward, rfl⟩)))⟩
    rw [add_comm, ← Nat.mul_succ]
    refine Nat.mul_le_mul_left _ (card_lt_card ⟨grows, fun back => new ?_⟩)
    have old := (mem_filter.1 (back (mem_filter.2 ⟨table_mono sub he', last, join ▸ known⟩))).2.2
    rw [join] at old
    exact mem_inputs.2 ((mem_outputs.1 old).imp fun u hu => mem_table_inv.2 hu)
  · exact (Nat.zero_add _).trans_le (Nat.mul_le_mul_left _ (card_le_card grows))

/-- A query that is not to `τ` draws its predictions from the supply. -/
theorem predicted_add_supply_le (hθ : 0 ≤ θ) (c : Consistent ω past) (new : s.query ∉ inputs (table past s.letter))
    (side : s.letter.1 ≠ w.τ.1) :
    #(predicted (w.Completes θ z) past s) + w.supply θ z past ≤ w.supply θ z (s :: past) := by
  have sub := List.subset_cons_self s past
  have left : predicted (w.Completes θ z) past s = predicted (w.CompletesLeft θ z) past s := Finset.ext fun y => by
    rw [mem_predicted, mem_predicted]
    exact or_iff_left fun ⟨_, _, he, _⟩ => side (fst_eq_of_mem_table_single he :)
  have a := sum_le_sum fun k (_ : k ∈ univ) => pairs_mono hθ (w.halves_mono sub z.1 k) (w.flip.halves_mono sub z.2 k)
  have b := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 (w.flip.triples_mono sub z.2)) (#z.1).cast_nonneg
  have d := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).2 (w.triples_mono sub z.1)) (#z.2).cast_nonneg
  rw [left, supply, supply]
  obtain none | ⟨y, hy⟩ := (predicted (w.CompletesLeft θ z) past s).eq_empty_or_nonempty
  · rw [none, card_empty, Nat.cast_zero]
    linarith
  obtain ⟨-, e, he, -⟩ := mem_predicted.1 hy
  obtain ⟨inward : s.letter = w.σ, -⟩ | ⟨outward : s.letter = w.σ.inv, -⟩ := mem_table_single.1 he
  · linarith [w.predicted_inward (z := z) hθ c inward (inward ▸ new)]
  · have := (Nat.cast_le (α := ℝ)).2 (w.predicted_outward (θ := θ) (z := z) outward (outward ▸ new))
    push_cast at this
    linarith

theorem predictions_le_supply (hθ : 0 ≤ θ) (c : Consistent ω h) (new : Irredundant h) :
    predictions (w.Completes θ z) h ≤ w.supply θ z h := by
  induction h with
  | nil => simp [predictions, sumAlong, supply, pairs, halves, inputs, triples, captured]
  | cons s past ih =>
    have c' : Consistent ω past := fun s hs => c s (List.mem_cons_of_mem _ hs)
    refine (add_le_add le_rfl (ih c' new.2)).trans ?_
    by_cases side : s.letter.1 = w.τ.1
    · have same : w.Completes θ z = w.flip.Completes θ z.swap := funext₂ fun _ _ => propext or_comm
      rw [same, ← w.supply_flip, ← w.supply_flip]
      exact w.flip.predicted_add_supply_le hθ c' new.1 (side ▸ w.distinct.symm)
    · exact w.predicted_add_supply_le hθ c' new.1 side

/-- The mean number of predictions, when both ends are sampled at the rate `p`. -/
theorem ex_predictions_le {n q : ℕ} {D : QueryAlg (ι × Bool × X) X A} (S : Setting n q D) (hθ : 0 ≤ θ) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) {V U : Finset X} (hV : #V ≤ q) (hU : #U ≤ q) (ω : World ι X) :
    (((sample p V).prod (sample p U)).ex fun z => predictions (w.Completes θ z) (history D ω)) ≤
      θ * p * q ^ 2 / 2 + p ^ 2 * (q * w.flip.triples (history D ω) U + q * w.triples (history D ω) V) := by
  have each (z : Finset X × Finset X) : predictions (w.Completes θ z) (history D ω) ≤ θ / 4 * (#z.1 * q + #z.2 * q) +
      #z.1 * w.flip.triples (history D ω) z.2 + #z.2 * w.triples (history D ω) z.1 := by
    refine (w.predictions_le_supply hθ (consistent_history D ω) (irredundant_history D ω)).trans ?_
    refine add_le_add (add_le_add ((sum_le_sum fun k _ => min_le_right _ _).trans ?_) le_rfl) le_rfl
    rw [← mul_sum, sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (w.sum_halves_le S ω _) (w.flip.sum_halves_le S ω _)) (by positivity)
  refine (Law.ex_mono _ each).trans ?_
  simp only [Law.ex_prod, Law.ex_add, Law.ex_const_mul, Law.ex_mul_const, Law.ex_const, ex_card_sample h0 h1,
    ex_triples_sample _ h0 h1]
  calc _ ≤ θ / 4 * (p * q * q + p * q * q) + p * q * (p * w.flip.triples (history D ω) U) +
        p * q * (p * w.triples (history D ω) V) := by gcongr
    _ = _ := by ring

end Middle
end OneKey.ThreeRounds
