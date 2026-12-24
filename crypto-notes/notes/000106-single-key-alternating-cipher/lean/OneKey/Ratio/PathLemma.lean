import OneKey.Ratio.Paths

/-!
# Why the biases cancel

Follow a random path from `x` through layers in which some edges are known. The path first runs along known edges, up to a
layer `a`. From then on we track how far its distribution is from uniform. A known edge carries a deviation forward
unchanged. The vertices that no known edge enters are equally likely, and the deviations sum to zero. So their deviation is
the sum of those carried by the known edges, spread over at least `N / 2` vertices. That is the recursion which defines
`bias`.
-/

noncomputable section
namespace OneKey
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The probability that the path from `x` is at `v` in layer `t`, when the `G t` are extended independently to uniform
permutations. -/
def walk (G : ℕ → Finset (X × X)) (x : X) : ℕ → X → ℝ
  | 0, v => if v = x then 1 else 0
  | t + 1, v => ∑ u, walk G x t u * chance (G t) u v

theorem sum_walk {G : ℕ → Finset (X × X)} {x : X} {t : ℕ} (hG : ∀ s < t, IsPartialPerm (G s)) : ∑ v, walk G x t v = 1 := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    simp only [walk]
    rw [sum_comm]
    simpa only [← mul_sum, (hG t t.lt_succ_self).sum_chance, mul_one] using ih fun s lt => hG s (by omega)

/-- The partial permutations `G 0, …, G (r - 1)` consist of `m` complete paths, whose vertices in layer `t` form `D t`, and of
other edges, which lie in the partial permutations `A t`. -/
structure Deleted (G A : ℕ → Finset (X × X)) (D : ℕ → Finset X) (r m : ℕ) : Prop where
  whole : ∀ t < r, IsPartialPerm (G t)
  rest : ∀ t < r, IsPartialPerm (A t)
  half : ∀ t < r, 2 * #(G t) ≤ Fintype.card X
  card : ∀ t ≤ r, #(D t) = m
  closed : ∀ t < r, ∀ u ∈ D t, ∃ v ∈ D (t + 1), (u, v) ∈ G t
  other : ∀ t < r, ∀ e ∈ G t, e.1 ∉ D t → e ∈ A t

/-- What it costs to join `x` to `y`: the bias between a layer that `x` reaches and a layer from which `y` is reached. -/
def joinCost (A : ℕ → Finset (X × X)) (r : ℕ) (x y : X) : ℝ :=
  ∑ b ∈ range (r + 1), ∑ a ∈ range (b + 1),
    if x ∈ starts A 0 a ∧ y ∈ ends A b r then bias (fun i j => 2 * #(starts A i j) / Fintype.card X) a b else 0

theorem joinCost_nonneg (A : ℕ → Finset (X × X)) (r : ℕ) (x y : X) : 0 ≤ joinCost A r x y :=
  sum_nonneg fun b _ => sum_nonneg fun a _ => by split_ifs; exacts [bias_nonneg (fun _ _ => by positivity) a b, le_rfl]

/-- The deviations that arise in the layers `a, …, s - 1` and that known paths carry to the vertex `v` of layer `t`. -/
private def carried (A : ℕ → Finset (X × X)) (a s t : ℕ) (v : X) : ℝ :=
  ∑ i ∈ Ico a s, if v ∈ ends A i t then bias (fun i j => 2 * #(starts A i j) / Fintype.card X) a i else 0

private theorem carried_nonneg (A : ℕ → Finset (X × X)) (a s t : ℕ) (v : X) : 0 ≤ carried A a s t v :=
  sum_nonneg fun i _ => by split_ifs; exacts [bias_nonneg (fun _ _ => by positivity) a i, le_rfl]

namespace Deleted

variable {G A : ℕ → Finset (X × X)} {D : ℕ → Finset X} {r m t a : ℕ} {x u v : X} (h : Deleted G A D r m)
include h

private theorem closed_back (lt : t < r) (hv : v ∈ D (t + 1)) : ∃ u ∈ D t, (u, v) ∈ G t := by
  choose next mem edge using h.closed t lt
  obtain ⟨u, hu, rfl⟩ := surj_on_of_inj_on_of_card_le next mem
    (fun u u' hu hu' eq => (h.whole t lt).input_eq (edge u hu) (eq ▸ edge u' hu'))
    (by rw [h.card t lt.le, h.card (t + 1) lt]) v hv
  exact ⟨u, hu, edge u hu⟩

private theorem walk_edge (lt : t < r) (edge : (u, v) ∈ G t) : walk G x (t + 1) v = walk G x t u := by
  simp [walk, (h.whole t lt).chance_of_mem edge]

private theorem walk_deleted (hx : x ∉ D 0) (le : t ≤ r) (hv : v ∈ D t) : walk G x t v = 0 := by
  induction t generalizing v with
  | zero => exact ite_eq_right fun eq : v = x => hx (eq ▸ hv)
  | succ t ih =>
    obtain ⟨u, hu, edge⟩ := closed_back h le hv
    rw [walk_edge h le edge, ih (by omega) hu]

private theorem sum_deviation (hx : x ∉ D 0) (le : t ≤ r) :
    ∑ v ∈ (D t)ᶜ, ((Fintype.card X - m) * walk G x t v - 1) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, sum_subset (subset_univ _) fun v _ hv => walk_deleted h hx le (by simpa using hv),
    sum_walk fun s lt => h.whole s (by omega), sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _),
    h.card t le, sub_self]

/-- The deviations in one layer, from those at the tails of the known edges into it. -/
private theorem deviation_step (hx : x ∉ D 0) (le : a ≤ t) (lt : t < r)
    (before : ∀ u ∉ D t, u ∈ inputs (G t) → |(Fintype.card X - m) * walk G x t u - 1| ≤ carried A a (t + 1) t u)
    (hv : v ∉ D (t + 1)) : |(Fintype.card X - m) * walk G x (t + 1) v - 1| ≤ carried A a (t + 1 + 1) (t + 1) v := by
  let dev (v : X) : ℝ := (Fintype.card X - m) * walk G x (t + 1) v - 1
  let z (i j : ℕ) : ℝ := 2 * #(starts A i j) / Fintype.card X
  have nonneg := bias_nonneg (z := z) (fun _ _ => by positivity) a
  have covered (v : X) (hv : v ∉ D (t + 1)) (known : v ∈ outputs (G t)) : |dev v| ≤ carried A a (t + 1) (t + 1) v := by
    obtain ⟨u, edge⟩ := mem_outputs.1 known
    have hu : u ∉ D t := fun hu => (h.closed t lt u hu).elim fun v' e => hv ((h.whole t lt).output_eq e.2 edge ▸ e.1)
    simp only [dev, walk_edge h lt edge]
    refine (before u hu (mem_inputs.2 ⟨v, edge⟩)).trans (sum_le_sum fun i _ => ?_)
    split_ifs with old new new
    exacts [le_rfl, absurd (mem_ends_succ old (h.other t lt _ edge hu)) new, nonneg i, le_rfl]
  rw [carried, sum_Ico_succ_top (by omega), ite_eq_left mem_ends_self]
  by_cases known : v ∈ outputs (G t)
  · exact (covered v hv known).trans (le_add_of_nonneg_right (nonneg _))
  refine le_trans (b := bias z a (t + 1)) ?_ (le_add_of_nonneg_left (carried_nonneg A a (t + 1) (t + 1) v))
  have sub : (outputs (G t))ᶜ ⊆ (D (t + 1))ᶜ := compl_subset_compl.2 fun v hv =>
    mem_outputs.2 ((closed_back h lt hv).imp fun _ e => e.2)
  have equal : ∀ v' ∈ (outputs (G t))ᶜ, dev v' = dev v := fun v' hv' => by
    simp only [dev, walk, chance_of_notMem_outputs known, chance_of_notMem_outputs (mem_compl.1 hv')]
  have zero : ∑ v ∈ (D (t + 1))ᶜ, dev v = 0 := sum_deviation h hx lt
  rw [← sum_sdiff sub, sum_congr rfl equal, sum_const, nsmul_eq_mul] at zero
  have pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have half : 2 * (#(G t) : ℝ) ≤ Fintype.card X := by exact_mod_cast h.half t lt
  refine le_of_mul_le_mul_left ?_ (half_pos pos)
  calc _ ≤ #(outputs (G t))ᶜ * |dev v| :=
        mul_le_mul_of_nonneg_right (by rw [(h.whole t lt).card_compl_outputs]; linarith) (abs_nonneg _)
    _ = |∑ v ∈ (D (t + 1))ᶜ \ (outputs (G t))ᶜ, dev v| := by
        rw [eq_neg_of_add_eq_zero_left zero, abs_neg, abs_mul, Nat.abs_cast]
    _ ≤ ∑ v ∈ (D (t + 1))ᶜ \ (outputs (G t))ᶜ, carried A a (t + 1) (t + 1) v :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv =>
          covered v (mem_compl.1 (mem_sdiff.1 hv).1) (by simpa using (mem_sdiff.1 hv).2))
    _ ≤ ∑ v, carried A a (t + 1) (t + 1) v := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => carried_nonneg ..
    _ = ∑ i ∈ Ico a (t + 1), #(ends A i (t + 1)) * bias z a i := by
        simp only [carried]
        rw [sum_comm]
        simp only [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, z]
    _ ≤ ∑ i ∈ Ico a (t + 1), #(starts A i (t + 1)) * bias z a i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (card_ends_le (fun s _ hs => h.rest s (by omega)) (mem_Ico.1 hi).2.le)) (nonneg i)
    _ = _ := by
        rw [bias_of_lt (by omega : a < t + 1), mul_sum]
        refine sum_congr rfl fun i _ => ?_
        generalize bias z a i = b
        simp only [z]
        field_simp

/-- Either the path is still on known edges, or it left them at a layer `a` and is now nearly uniform. -/
private theorem known_or_mixed (hx : x ∉ D 0) (le : t ≤ r) :
    (∃ p, IsPath A 0 t p ∧ p 0 = x ∧ ∀ v, walk G x t v = if v = p t then 1 else 0) ∨
      ∃ a ≤ t, x ∈ starts A 0 a ∧ ∀ v ∉ D t, |(Fintype.card X - m) * walk G x t v - 1| ≤ carried A a (t + 1) t v := by
  induction t with
  | zero => exact .inl ⟨fun _ => x, fun t _ _ => by omega, rfl, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨p, path, start, here⟩ | ⟨a, ha, reach, mixed⟩ := ih (by omega)
    · by_cases known : p t ∈ inputs (G t)
      · obtain ⟨y, edge⟩ := mem_inputs.1 known
        have alive : p t ∉ D t := fun mem => by simpa [here] using walk_deleted h hx (by omega) mem
        exact .inl ⟨_, path.snoc (h.other t le _ edge alive), by simpa using start,
          fun v => by simp [walk, here, (h.whole t le).chance_of_mem' edge]⟩
      · refine .inr ⟨t, by omega, mem_starts.2 ⟨p, path, start⟩, fun v => deviation_step h hx le_rfl le fun u _ hu => ?_⟩
        have : u ≠ p t := fun eq => known (eq ▸ hu)
        simp [here, this, carried, mem_ends_self]
    · exact .inr ⟨a, by omega, reach, fun v => deviation_step h hx ha le fun u hu _ => mixed u hu⟩

end Deleted

private theorem carried_le_joinCost {A : ℕ → Finset (X × X)} {a r : ℕ} {x y : X} (reach : x ∈ starts A 0 a) :
    carried A a (r + 1) r y ≤ joinCost A r x y := by
  let term (a b : ℕ) : ℝ :=
    if x ∈ starts A 0 a ∧ y ∈ ends A b r then bias (fun i j => 2 * #(starts A i j) / Fintype.card X) a b else 0
  have nonneg (a b : ℕ) : 0 ≤ term a b := by
    simp only [term]
    split_ifs
    exacts [bias_nonneg (fun _ _ => by positivity) a b, le_rfl]
  calc _ = ∑ b ∈ Ico a (r + 1), term a b := by simp only [carried, term, reach, true_and]
    _ ≤ ∑ b ∈ Ico a (r + 1), ∑ a ∈ range (b + 1), term a b := sum_le_sum fun b hb =>
        single_le_sum (f := (term · b)) (fun a _ => nonneg a b) (mem_range.2 (Nat.lt_succ_of_le (mem_Ico.1 hb).1))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun b hb => mem_range.2 (mem_Ico.1 hb).2)
        fun b _ _ => sum_nonneg fun a _ => nonneg a b

/-- **The path lemma** of Chen and Steinberger (Lemma 7.11). Off the deleted paths, `x` reaches `y` nearly as often as by pure
chance. -/
theorem path_lemma {G A : ℕ → Finset (X × X)} {D : ℕ → Finset X} {r m : ℕ} (h : Deleted G A D r m) {x y : X}
    (hx : x ∉ D 0) (hy : y ∉ D r) : 1 - joinCost A r x y ≤ (Fintype.card X - m) * walk G x r y := by
  obtain ⟨p, path, start, here⟩ | ⟨a, -, reach, mixed⟩ := Deleted.known_or_mixed h hx le_rfl
  · have full : 1 ≤ joinCost A r x y := by
      simpa [carried, mem_ends_self] using carried_le_joinCost (r := r) (y := y) (mem_starts.2 ⟨p, path, start⟩)
    refine (sub_nonpos.2 full).trans (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (h.card r le_rfl ▸ card_le_univ _))) ?_)
    rw [here]
    split_ifs <;> norm_num
  · linarith [(abs_le.1 (mixed y hy)).1, carried_le_joinCost (r := r) (y := y) reach]

end OneKey
