import LossyFunctions.Search.Planting
import LossyFunctions.Counts.Close

/-!
# Circuits with uniform outputs

A two-to-one circuit that loses one output bit has a uniform output, and so does a permutation. By Theorem 8.3, the
input permutation alone hides which circuit with a uniform output was planted. This is why lines (b) and (c) of
Theorem 11.1 need no output permutation.
-/

noncomputable section
namespace LossyFunctions.Search
open Complexity Cryptography Filter Function Regime

/-- A regular function that has as many values as it could has a uniform output. -/
theorem law_of_regular {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y} {d : ℕ}
    (h : Regular d f) (full : Fintype.card Y * d = Fintype.card X) : law f = unif Y := by
  have pos : 0 < d := Nat.pos_of_mul_pos_left (full ▸ Fintype.card_pos)
  have onto : Set.range f = Set.univ := (Set.toFinite _).eq_of_subset_of_card_le (Set.subset_univ _) (by
    rw [Nat.eq_of_mul_eq_mul_right pos (h.card_range_mul.trans full.symm)]
    simp)
  refine Law.ext_pr fun y => ?_
  obtain ⟨x, rfl⟩ : y ∈ Set.range f := onto ▸ trivial
  rw [pr_unif_eq, pr_law, pr_unif', h x, Nat.card_eq_fintype_card, ← full, Nat.cast_mul, mul_comm, ← div_div,
    div_self (Nat.cast_ne_zero.2 pos.ne')]

/-- The first `m` bits of `y`, followed by the other bits of `w`. -/
def splice {v : ℕ} (m : ℕ) (y w : Str v) : Str v := fun j => if j.val < m then y j else w j

theorem splice_eq_iff {v m : ℕ} (le : m ≤ v) {y y' : Str m} {w w' : Str v} :
    splice m (fit v y) w = splice m (fit v y') w' ↔ y = y' ∧ ∀ j : Fin v, m ≤ j.val → w j = w' j := by
  refine ⟨fun h => ⟨funext fun j => ?_, fun j ge => ?_⟩, fun ⟨front, rest⟩ => funext fun j => ?_⟩
  · simpa [splice, fit] using congrFun h ⟨j, j.2.trans_le le⟩
  · simpa [splice, ge.not_gt] using congrFun h j
  · by_cases lt : j.val < m
    · simp [splice, lt, front]
    · simp [splice, lt, rest j (not_lt.1 lt)]

variable [Regime] [Attackers] [HasGenerator] {u ℓ n : Scale}

/-- Repeated in many rows, a circuit shows only its output distribution to an observer that is blind to swaps. -/
theorem near_of_same_law {v m N : Index → ℕ} {F : ∀ i, (Str (n i) → Str (N i)) → ℝ} (hF : Observer n F)
    (swaps : BlindToSwaps n F) (uℓ : u ≪ ℓ) (ℓn : ℓ ≪ n) (hN : Poly n N) (f f' : ∀ i, Str (v i) → Str (m i))
    (hf : Small n f) (hf' : Small n f') (same : ∀* i, n i = ℓ i + v i ∧ law (f i) = law (f' i)) :
    (fun i => F i (hat (n i) (ℓ i) (N i) (f i))) ~[u] fun i => F i (hat (n i) (ℓ i) (N i) (f' i)) := by
  obtain ⟨t, ℓt, tn⟩ := ℓn.exists_between
  have room : ∀* i, ℓ i + t i ≤ n i := Poly.le (by small) tn
  have hcut : Small n fun i (x : Str (n i)) => cut (ℓ i) (v i) x := by small
  have hid : Small n fun i (y : Str (N i)) => y := by small
  exact near_of_same_rows (Observer.recode hF hcut hid) (swaps.recode hcut hid (same.mono fun _ h => cut_bijective h.1))
    uℓ ℓt tn.le ((room.and same).mono fun _ _ => by omega) (g := fun i x => fit (N i) (Fin.append x.1 (f i x.2)))
    (g' := fun i x => fit (N i) (Fin.append x.1 (f' i x.2))) (by small) (by small)
    (same.mono fun i h z => congrArg (Law.map · fun y => fit (N i) (Fin.append z y)) h.2)

end LossyFunctions.Search
