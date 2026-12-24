import ThresholdCircuits.Linear.ShortensPlane
import ThresholdCircuits.Linear.OneRound
import ThresholdCircuits.Reductions.Gadget
import ThresholdCircuits.Geometry.Main

/-!
# A counterexample would uncross two wires

A counterexample shortens the plane with linear precision, so by the dichotomy two wires can be uncrossed with linear
precision. We fix one large width. The heights of the networks grow with the precision, so we replace the networks by
their binary digits. The result is a gadget whose good terms have a weight that does not depend on the precision.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared

/-- An uncrossed load is about as long as two sides of the square. -/
theorem short_of_uncrossed {ε : ℝ} {r : ℕ} {β} (h : β ∈ uncrossed ε r) :
    β.card ≤ (2 + ε) * r ∧ len taxicab β ≤ (2 + 2 * ε) * r := by
  obtain ⟨j, hj, extra, few, rfl⟩ := h
  have horizontal : len taxicab {(0, 1), (2, 3)} = 2 := by simp [taxicab]; norm_num
  have vertical : len taxicab {(0, 3), (1, 2)} = 2 := by simp [taxicab]; norm_num
  simp only [Multiset.card_add, Multiset.card_nsmul, len_add, len_nsmul, horizontal, vertical]
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  push_cast [Nat.cast_sub hj]
  constructor <;> linarith only [few, len_taxicab_le extra]

/-- `G` has a network on the square with entries `0` and `±1`, which is nearly as short as two sides. -/
def IsUncrossed (η : ℝ) (q : ℕ) (G : (Fin 4 × Fin q → Bool) → ℤ) : Prop :=
  ∃ y, Drawing univ Prod.fst y 0 G ∧ y.card ≤ 3 * q ∧ len taxicab y ≤ (2 + η) * q

/-- The two diagonals are near the span of few such networks. -/
theorem System.Uncrosses.near_diagonals {identity} (h : (linear identity).Uncrosses) {η : ℝ} (η0 : 0 < η) (K : ℕ) :
    ∃ r ≥ 1, ∃ c, ∀ᶠ N in atTop, Near (2 ^ (K * (N * r)))⁻¹ (diagonals (N * r)) (quasi c N) (IsUncrossed η _) := by
  obtain ⟨r, r1, S, B, sub, h⟩ := h (min 1 (η / 2)) (by positivity)
  obtain ⟨c₀, h⟩ := h (K * r)
  obtain ⟨c, -, few⟩ := exists_quasi (f := fun N => quasi c₀ N * (c₀ * N + 1) ^ 4) (by unfold quasi; fun_prop) 0
  refine ⟨r, r1, c, h.mono fun N h => ?_⟩
  let ends := twoBundles (N * r) (N * r) (0 : Fin 4) 1 2 3
  let leg (e : _ ⊕ _) : Fin 4 × Fin (N * r) := (endLoc ends e, (e.elim id id).elim id id)
  have bare : diagonals (N * r) = fun x => wireTensor _ fun e => x (leg e) :=
    funext fun x => if_congr (by simp [leg, ends, endLoc, twoBundles, forall_and]) rfl rfl
  have load : loadOf ends = N • r • {(0, 2), (1, 3)} := by
    simp only [ends, twoBundles, loadOf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      Fintype.card_fin, Multiset.insert_eq_cons, ← Multiset.singleton_add, nsmul_add, smul_smul]
  have near : Near (2 ^ (K * r * N))⁻¹ (diagonals (N * r)) (quasi c₀ N)
      fun G => ∃ β ∈ B, Drawing univ Prod.fst (N • β) (c₀ * N) G := by
    rw [bare]
    exact (h _ ends load).comp _ fun G ⟨β, hβ, drawn⟩ =>
      ⟨β, hβ, (drawn.rename leg fun _ => rfl).mono (subset_univ _) le_rfl le_rfl⟩
  refine (near.trans (c' := (c₀ * N + 1) ^ 4) ?_ le_rfl).mono (by rw [mul_zero, add_zero, mul_assoc, mul_comm r])
    (few N) fun _ => id
  rintro G ⟨β, hβ, drawn⟩
  obtain ⟨digit, flat, sum⟩ := drawn.flatten
  obtain ⟨wires, short⟩ := short_of_uncrossed (sub β hβ)
  refine (Near.of_eq (Q := IsUncrossed η _) _ sum fun e => ⟨_, flat e, ?_, ?_⟩).mono le_rfl (by simp) fun _ => id
  · have : (β.card : ℝ) ≤ 3 * r := wires.trans (by gcongr; linarith only [min_le_left 1 (η / 2)])
    rw [Multiset.card_nsmul, mul_left_comm]
    exact Nat.mul_le_mul_left N (mod_cast this)
  · have : len taxicab β ≤ (2 + η) * r := short.trans (by gcongr; linarith only [min_le_right 1 (η / 2)])
    rw [len_nsmul, Nat.cast_mul, mul_left_comm]
    gcongr

/-- **Uncrossing with linear precision gives gadgets.** -/
theorem System.Uncrosses.gadgets {identity} (h : (linear identity).Uncrosses) : UncrossingGadgetsExist := by
  refine fun η η0 => ⟨4, fun K => ?_⟩
  obtain ⟨r, r1, c, near⟩ := h.near_diagonals η0 (4 + K)
  obtain ⟨N₀, near⟩ := eventually_atTop.1 near
  -- The width is a large multiple of `ρ`, and everything that is quasi-polynomial in it is below `2 ^ ρ`.
  obtain ⟨a, ha⟩ := exists_nat_gt η⁻¹
  have a0 : 0 < a := Nat.cast_pos.1 ((inv_pos.2 η0).trans ha)
  obtain ⟨ρ, large, few⟩ := ((eventually_gt_atTop N₀).and (eventually_le_pow_self
    (f := fun ρ => (4 + K) * (a * ρ * r) * (5 * quasi c (a * ρ) + 3)) (by unfold quasi; fun_prop))).exists
  have aρ := Nat.le_mul_of_pos_left ρ a0
  have wide := Nat.le_mul_of_pos_right (a * ρ) r1
  replace near := near (a * ρ) (by omega)
  generalize a * ρ * r = q at near few wide
  generalize quasi c (a * ρ) = count at near few
  rw [add_mul 4] at near few
  have room : (4 * q + K * q) * (5 * (count * 2 ^ (3 * q)) + 3) ≤ 2 ^ (4 * q) :=
    calc _ ≤ (4 * q + K * q) * (5 * count + 3) * 2 ^ (3 * q) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by linarith only [Nat.one_le_two_pow (n := 3 * q)])
      _ ≤ 2 ^ ρ * 2 ^ (3 * q) := Nat.mul_le_mul_right _ few
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have expansion := near.expandsInto (by omega) (fun x => by unfold diagonals; split_ifs <;> simp)
    (fun G ⟨y, drawn, wires, _⟩ x => (drawn.abs_le x).trans (pow_le_pow_right₀ one_le_two (by omega))) room
  refine ⟨q, ρ, by omega, ?_, le_trans (le_self_add.trans (Nat.le_mul_of_pos_right _ (by omega))) few,
    expansion.mono le_rfl ((Nat.mul_le_mul_left _ (by omega)).trans few) ?_⟩
  · rw [← inv_mul_le_iff₀ η0]
    exact (mul_le_mul_of_nonneg_right ha.le ρ.cast_nonneg).trans (mod_cast wide)
  rintro κ F ⟨bounded, term⟩
  refine ⟨bounded.mono ((Nat.le_mul_of_pos_right _ (by omega)).trans few), by omega, ?_⟩
  obtain heavy | ⟨-, G, b, ⟨y, ⟨_, net, -⟩, wires, short⟩, rfl⟩ := term
  · obtain ⟨_, node⟩ := Affordable.exists_cost F
    obtain ⟨_, star, -⟩ := Drawing.star (loc := Prod.fst) (mem_univ 0) (fun _ => mem_univ _) node.abs_le
    exact ⟨_, _, star, by simp, .inr (by simp [heavy])⟩
  · obtain ⟨_, node⟩ := Affordable.exists_cost fun _ : Fin 4 × Fin q → Bool => b
    exact ⟨y, _, zero_add y ▸ (Net.single (mem_univ 0) node fun _ _ _ => rfl).mul net, by omega, .inl short⟩

/-- **A counterexample to the theorem on crossings would uncross two wires.** -/
theorem uncrossingGadgets_of_counterexample (identity : CrossingIdentity) (counterexample : ¬CrossingTheorem) :
    UncrossingGadgetsExist :=
  (shortensPlane_of_counterexample (linear identity).removesInnerNodes counterexample).uncrosses.gadgets

end ThresholdCircuits
