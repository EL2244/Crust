import SumOfPermutations.Graph

/-!
# Placing the hidden edges (Section 10.2)

Let `U` be any set of vertices, and `R` a set of inputs with prescribed colors. Choose edges of these colors, uniformly
among the choices that are disjoint from each other and from `U`. Forbidding a vertex, or fixing the edge of one input,
leaves a law of the same kind. This is what makes an induction on `R` possible.
-/

noncomputable section
namespace SumOfPermutations.Placement
open Finset
open scoped BigOperators
variable {Γ : Graph}

/-- The indicator that the vertex `v` is outside `C`. -/
def outside (v : Γ.V) (C : Finset Γ.V) : ℝ := if v ∈ C then 0 else 1

theorem outside_nonneg (v : Γ.V) (C : Finset Γ.V) : 0 ≤ outside v C := by unfold outside; split_ifs <;> norm_num
theorem outside_le_one (v : Γ.V) (C : Finset Γ.V) : outside v C ≤ 1 := by unfold outside; split_ifs <;> norm_num

theorem sum_outside (C : Finset Γ.V) : ∑ v, outside v C = 2 * Γ.L - C.card := by
  have (v : Γ.V) : outside v C = 1 - if v ∈ C then 1 else 0 := by unfold outside; split_ifs <;> norm_num
  simp [this, sum_sub_distrib, Γ.card_V, Graph.L]

/-- The indicator that the edge of color `z` at `v` is disjoint from `C`. -/
def vacant (v : Γ.V) (z : Γ.Z) (C : Finset Γ.V) : ℝ := outside v C * outside (Γ.mate v z) C

theorem vacant_le_outside (v : Γ.V) (z : Γ.Z) (C : Finset Γ.V) : vacant v z C ≤ outside v C :=
  mul_le_of_le_one_right (outside_nonneg _ _) (outside_le_one _ _)

theorem vacant_eq (v : Γ.V) (z : Γ.Z) (C : Finset Γ.V) : vacant v z C = if ∀ y ∈ Γ.edge v z, y ∉ C then 1 else 0 := by
  by_cases h : v ∈ C <;> by_cases h' : Γ.mate v z ∈ C <;> simp [vacant, outside, h, h']

@[simp] theorem vacant_mate (v : Γ.V) (z : Γ.Z) : vacant (Γ.mate v z) z = vacant v z :=
  funext fun C => by rw [vacant, vacant, Γ.mate_mate, mul_comm]

/-- The number of edges of color `z` with both ends in `C`. -/
def edgesInside (z : Γ.Z) (C : Finset Γ.V) : ℝ := (∑ v, (1 - outside v C) * (1 - outside (Γ.mate v z) C)) / 2

theorem edgesInside_nonneg (z : Γ.Z) (C : Finset Γ.V) : 0 ≤ edgesInside z C :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sub_nonneg.2 (outside_le_one _ _)) (sub_nonneg.2 (outside_le_one _ _)))
    two_pos.le

/-- Inclusion and exclusion counts the oriented edges of one color that are disjoint from `C`. -/
theorem sum_vacant (z : Γ.Z) (C : Finset Γ.V) : ∑ v, vacant v z C = 2 * (Γ.L - C.card + edgesInside z C) := by
  simp only [edgesInside, vacant, mul_sub, sub_mul, one_mul, mul_one, sum_sub_distrib,
    (Γ.mate_involutive z).bijective.sum_comp (outside · C), sum_outside]
  rw [Γ.sum_V fun _ => 1, Fintype.expect_const]
  ring

/-! ## Placements -/

variable (U : Finset Γ.V) (R : Finset (Γ.X × Γ.Z))

/-- A placement `f` gives each `p ∈ R` the edge of its color at the vertex `f p`. It is legal if these edges are disjoint
from `U` and from each other. -/
def Legal (f : Γ.X × Γ.Z → Γ.V) : Prop :=
  ∀ p ∈ R, ∀ y ∈ Γ.edge (f p) p.2, y ∉ U ∧ ∀ p' ∈ R, y ∈ Γ.edge (f p') p'.2 → p' = p

/-- The set `C` of (10.1). -/
def covered (f : Γ.X × Γ.Z → Γ.V) : Finset Γ.V := U ∪ R.biUnion fun p => Γ.edge (f p) p.2

/-- The fraction of the placements that are legal. -/
def room : ℝ := (unif _).pr (Legal U R)

/-- A uniform legal placement. -/
def uniform : Law (Γ.X × Γ.Z → Γ.V) := (unif _).cond (Legal U R)

/-- `Φ[U, R]`: the mean of `Φ(C)`. -/
def mean (Φ : Finset Γ.V → ℝ) : ℝ := (uniform U R).ex fun f => Φ (covered U R f)

/-- The probability that the edge of `p` contains `v`. -/
def hit (p : Γ.X × Γ.Z) (v : Γ.V) : ℝ := (uniform U R).pr fun f => v ∈ Γ.edge (f p) p.2

instance : DecidablePred (Legal U R) := fun _ => Classical.propDecidable _

theorem room_mul_mean (Φ : Finset Γ.V → ℝ) :
    room U R * mean U R Φ = (unif _).ex fun f => if Legal U R f then Φ (covered U R f) else 0 := Law.pr_mul_ex_cond _ _ _

theorem card_covered_le (f : Γ.X × Γ.Z → Γ.V) : (covered U R f).card ≤ U.card + 2 * R.card :=
  (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans (by simp [Γ.card_edge, mul_comm])) _)

@[simp] theorem room_empty : room U (∅ : Finset (Γ.X × Γ.Z)) = 1 := Law.pr_eq_one _ fun _ => by simp [Legal]

variable {U R} {p : Γ.X × Γ.Z} {f : Γ.X × Γ.Z → Γ.V} {v : Γ.V}

theorem mem_covered : v ∈ covered U R f ↔ v ∈ U ∨ ∃ p ∈ R, v ∈ Γ.edge (f p) p.2 := by rw [covered, mem_union, mem_biUnion]

theorem outside_covered (hv : v ∈ U) : outside v (covered U R f) = 0 := ite_eq_left (mem_union_left _ hv)

/-! ## Forbidding a vertex -/

theorem room_mul_mean_insert (v : Γ.V) (Φ : Finset Γ.V → ℝ) :
    room U R * mean U R (fun C => outside v C * Φ (insert v C)) =
      outside v U * (room (insert v U) R * mean (insert v U) R Φ) := by
  rw [room_mul_mean, room_mul_mean, ← Law.ex_const_mul]
  refine Law.ex_congr _ fun f => ?_
  have legal : v ∉ U ∧ Legal (insert v U) R f ↔ Legal U R f ∧ v ∉ covered U R f := by
    simp only [Legal, mem_covered, mem_insert]
    grind
  rw [show covered (insert v U) R f = insert v (covered U R f) from insert_union _ _ _, outside, outside]
  grind

/-- Conditioning on `v ∉ C` is the same as adding `v` to `U`. -/
theorem mean_outside_mul (pos : 0 < room U R) (v : Γ.V) (Φ : Finset Γ.V → ℝ) :
    mean U R (fun C => outside v C * Φ (insert v C)) = mean U R (outside v) * mean (insert v U) R Φ := by
  have one := room_mul_mean_insert (U := U) (R := R) v fun _ => 1
  rw [mean.eq_1 (insert v U), Law.ex_const] at one
  simp only [mul_one] at one
  apply mul_left_cancel₀ pos.ne'
  rw [room_mul_mean_insert, ← mul_assoc, ← mul_assoc, ← one]

theorem vacant_eq_insert (v : Γ.V) (z : Γ.Z) : vacant v z = fun C => outside v C * outside (Γ.mate v z) (insert v C) :=
  funext fun C => by simp only [vacant, outside, mem_insert, Γ.mate_ne, false_or]

theorem edge_union (v : Γ.V) (z : Γ.Z) (U : Finset Γ.V) : Γ.edge v z ∪ U = insert (Γ.mate v z) (insert v U) := by
  ext y
  simp only [mem_union, Graph.mem_edge, mem_insert]
  tauto

/-- Forbidding an edge multiplies the room by the probability that the edge was vacant. -/
theorem vacant_mul_room (v : Γ.V) (z : Γ.Z) : vacant v z U * room (Γ.edge v z ∪ U) R = room U R * mean U R (vacant v z) := by
  have one := room_mul_mean_insert (U := insert v U) (R := R) (Γ.mate v z) fun _ => 1
  rw [mean.eq_1 (insert _ (insert v U)), Law.ex_const] at one
  simp only [mul_one] at one
  rw [vacant_eq_insert, room_mul_mean_insert, one, edge_union, mul_assoc]

/-! ## Fixing the edge of one input -/

theorem legal_update (hp : p ∈ R) (u : Γ.V) :
    Legal U R (Function.update f p u) ↔ (∀ y ∈ Γ.edge u p.2, y ∉ U) ∧ Legal (Γ.edge u p.2 ∪ U) (R.erase p) f := by
  simp only [Legal, mem_erase, mem_union]
  constructor
  · intro h
    refine ⟨fun y hy => (h p hp y (by rwa [Function.update_self])).1, fun p' hp' y hy => ?_⟩
    obtain ⟨out, only⟩ := h p' hp'.2 y (by rwa [Function.update_of_ne hp'.1])
    exact ⟨not_or.2 ⟨fun hy => hp'.1 (only p hp (by rwa [Function.update_self])).symm, out⟩,
      fun p'' hp'' hy => only p'' hp''.2 (by rwa [Function.update_of_ne hp''.1])⟩
  · rintro ⟨vacant, legal⟩ p' hp' y hy
    have others (p'' : Γ.X × Γ.Z) (ne : p'' ≠ p) (mem : p'' ∈ R) (h : y ∈ Γ.edge (Function.update f p u p'') p''.2) :=
      legal p'' ⟨ne, mem⟩ y (by rwa [Function.update_of_ne ne] at h)
    by_cases same : p' = p
    · rw [same, Function.update_self] at hy
      exact ⟨vacant y hy, fun p'' mem h => by_contra fun ne => (others p'' (same ▸ ne) mem h).1 (.inl hy)⟩
    · obtain ⟨out, only⟩ := others p' same hp' hy
      refine ⟨fun h => out (.inr h), fun p'' mem h => ?_⟩
      have ne : p'' ≠ p := fun e => out (.inl (by rwa [e, Function.update_self] at h))
      exact only p'' ⟨ne, mem⟩ (by rwa [Function.update_of_ne ne] at h)

theorem covered_update (hp : p ∈ R) (u : Γ.V) :
    covered U R (Function.update f p u) = covered (Γ.edge u p.2 ∪ U) (R.erase p) f := by
  ext y
  simp only [mem_covered, mem_erase, mem_union, Function.update_apply]
  grind

theorem room_mul_ex (hp : p ∈ R) (Ψ : Γ.V → Finset Γ.V → ℝ) :
    room U R * (uniform U R).ex (fun f => Ψ (f p) (covered U R f)) =
      𝔼 u, vacant u p.2 U * room (Γ.edge u p.2 ∪ U) (R.erase p) * mean (Γ.edge u p.2 ∪ U) (R.erase p) (Ψ u) := by
  simp only [mul_assoc, room_mul_mean]
  rw [room, uniform, Law.pr_mul_ex_cond, unif_fun, Law.ex_pi_update _ p, Law.ex_comm, ex_unif_eq_expect]
  refine expect_congr rfl fun u _ => ?_
  rw [← Law.ex_const_mul]
  refine Law.ex_congr _ fun f => ?_
  simp only [legal_update hp, covered_update hp, Function.update_self, vacant_eq, ite_and, ite_mul, one_mul, zero_mul]

/-- (10.4): given the edge of `p`, the other edges are a uniform placement that avoids it. -/
theorem ex_eq_ex_mean (pos : 0 < room U R) (hp : p ∈ R) (Ψ : Γ.V → Finset Γ.V → ℝ) :
    ((uniform U R).ex fun f => Ψ (f p) (covered U R f)) =
      (uniform U R).ex fun f => mean (Γ.edge (f p) p.2 ∪ U) (R.erase p) (Ψ (f p)) := by
  apply mul_left_cancel₀ pos.ne'
  rw [room_mul_ex hp, room_mul_ex hp fun u _ => mean (Γ.edge u p.2 ∪ U) (R.erase p) (Ψ u)]
  simp only [mean, Law.ex_const]

theorem room_eq_expect (hp : p ∈ R) : room U R = 𝔼 u, vacant u p.2 U * room (Γ.edge u p.2 ∪ U) (R.erase p) := by
  simpa only [mean, Law.ex_const, mul_one] using room_mul_ex (U := U) hp fun _ _ => 1

/-! ## Few edges -/

variable {P : Params Γ}

/-- Whatever the other edges are, at least `L - 2 q` of the `L` edges of its color are left for `p`. -/
theorem room_erase_le (few : U.card + 2 * R.card ≤ 2 * P.q) (hp : p ∈ R) : room U (R.erase p) ≤ 1.016 * room U R := by
  have vacancies : 63 / 64 ≤ 𝔼 u, mean U (R.erase p) (vacant u p.2) := by
    simp only [mean, ← ex_expect]
    refine Law.const_le_ex _ fun f => le_of_mul_le_mul_left ?_ (mul_pos two_pos Γ.L_pos)
    have small : (covered U (R.erase p) f).card ≤ 2 * P.q := by
      have := card_covered_le U (R.erase p) f
      have := card_erase_add_one hp
      omega
    have small : ((covered U (R.erase p) f).card : ℝ) ≤ 2 * P.q := by exact_mod_cast small
    rw [← Γ.sum_V, sum_vacant]
    linarith [edgesInside_nonneg p.2 (covered U (R.erase p) f), P.q_le]
  have nonneg : 0 ≤ room U (R.erase p) := Law.pr_nonneg _ _
  simp only [room_eq_expect hp, vacant_mul_room, ← mul_expect]
  linarith [mul_le_mul_of_nonneg_left vacancies nonneg]

theorem room_pos (few : U.card + 2 * R.card ≤ 2 * P.q) : 0 < room U R := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p R new ih =>
    have le := room_erase_le few (mem_insert_self p R)
    rw [erase_insert new] at le
    rw [card_insert_of_notMem new] at few
    linarith [ih (by omega)]

theorem hit_nonneg (p : Γ.X × Γ.Z) (v : Γ.V) : 0 ≤ hit U R p v := Law.pr_nonneg _ _

/-- (10.3), for one input. -/
theorem hit_le (few : U.card + 2 * R.card ≤ 2 * P.q) (hp : p ∈ R) (v : Γ.V) : hit U R p v ≤ 1.016 / Γ.L := by
  refine le_of_mul_le_mul_left ?_ (room_pos few)
  have nonneg : 0 ≤ room U (R.erase p) := Law.pr_nonneg _ _
  calc room U R * hit U R p v
      = 𝔼 u, room U (R.erase p) * mean U (R.erase p) (vacant u p.2) * if v ∈ Γ.edge u p.2 then 1 else 0 := by
        rw [hit, Law.pr_eq, room_mul_ex hp fun u _ => if v ∈ Γ.edge u p.2 then 1 else 0]
        exact expect_congr rfl fun u _ => by rw [vacant_mul_room, mean.eq_1 (_ ∪ U), Law.ex_const]
    _ ≤ 𝔼 u, room U (R.erase p) * if v ∈ Γ.edge u p.2 then 1 else 0 :=
        expect_le_expect fun u _ => mul_le_mul_of_nonneg_right (mul_le_of_le_one_right nonneg
          (Law.ex_le_const _ fun _ => (vacant_le_outside _ _ _).trans (outside_le_one _ _))) (by split_ifs <;> norm_num)
    _ = room U (R.erase p) / Γ.L := by
        rw [← mul_expect, ← pr_unif_eq_expect, Law.pr_congr _ fun _ => Graph.mem_edge_comm, pr_unif_mem, Γ.card_edge,
          Γ.card_V, Graph.L]
        push_cast
        ring
    _ ≤ 1.016 * room U R / Γ.L := div_le_div_of_nonneg_right (room_erase_le few hp) Γ.L_pos.le
    _ = _ := by ring

/-- (10.3), for all inputs together. -/
theorem sum_hit_le (few : U.card + 2 * R.card ≤ 2 * P.q) (v : Γ.V) : ∑ p ∈ R, hit U R p v ≤ 1.016 * P.σ := by
  have := Γ.L_pos
  calc ∑ p ∈ R, hit U R p v ≤ ∑ _p ∈ R, 1.016 / Γ.L := sum_le_sum fun p hp => hit_le few hp v
    _ ≤ P.q * (1.016 / Γ.L) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity)
    _ = _ := by rw [Params.σ]; ring

/-- If `v` is covered then some input holds it, and that input's color tells the other end of its edge. -/
theorem mean_covers_mul (pos : 0 < room U R) (hv : v ∉ U) (Φ : Finset Γ.V → ℝ) :
    mean U R (fun C => (1 - outside v C) * Φ C) = ∑ p ∈ R, hit U R p v * mean (Γ.edge v p.2 ∪ U) (R.erase p) Φ := by
  have holder (f) (hf : f ∈ (uniform U R).support) :
      1 - outside v (covered U R f) = ∑ p ∈ R, if v ∈ Γ.edge (f p) p.2 then 1 else 0 := by
    have legal := ((Law.mem_support_cond pos).1 hf).2
    by_cases h : v ∈ covered U R f
    · obtain ⟨p, hp, holds⟩ := (mem_covered.1 h).resolve_left hv
      rw [sum_eq_single_of_mem p hp fun p' hp' other => ite_eq_right fun h => other ((legal p hp v holds).2 p' hp' h),
        ite_eq_left holds, outside, ite_eq_left h, sub_zero]
    · rw [sum_eq_zero fun p hp => ite_eq_right fun holds => h (mem_covered.2 (.inr ⟨p, hp, holds⟩)), outside, ite_eq_right h, sub_self]
  rw [mean, Law.ex_congr_support _ fun f hf => by rw [holder f hf, sum_mul], Law.ex_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [ex_eq_ex_mean pos hp fun u C => (if v ∈ Γ.edge u p.2 then 1 else 0) * Φ C, hit, Law.pr_eq, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun f => ?_
  rw [mean, Law.ex_const_mul]
  split_ifs with holds
  · rcases Graph.mem_edge.1 holds with rfl | rfl
    · rfl
    · rw [Γ.edge_mate]; rfl
  · rw [zero_mul, zero_mul]

theorem mean_outside (pos : 0 < room U R) (hv : v ∉ U) : mean U R (outside v) = 1 - ∑ p ∈ R, hit U R p v := by
  have := mean_covers_mul pos hv fun _ => 1
  simp only [mean, Law.ex_const, mul_one, Law.ex_sub] at this ⊢
  linarith

end SumOfPermutations.Placement
