import SubgroupMembership.Definitions
import Shared.Complexity.Computability.Minsky

/-!
# Maps like that of Collatz (Section 6.1)

The shared library turns counter machines into maps of the natural numbers that are affine on residue classes, and proves
that the iteration of one such map is undecidable. Here that map is extended to the integers.
-/

namespace SubgroupMembership

open Complexity Function

/-- A map `g` of the form (6.2), with a target to which the iteration returns. The paper's `mⱼ` is `speed j`, and its
modulus `m` is `speed 0`. -/
structure CollatzMap where
  g : ℤ → ℤ
  speed : ℕ → ℕ
  target : ℤ
  speed_pos : ∀ j, 0 < speed j
  affine : ∀ i, 1 ≤ i → i ≤ speed 0 → ∀ k : ℤ, g (i + speed 0 * k) = g i + speed i * k
  returns : ∃ k, g^[k] (g target) = target

namespace CollatzMap

variable (M : CollatzMap)

/-- The number of cases in the definition of the map. -/
abbrev m : ℕ := M.speed 0

/-- The iteration takes `N` to the target. The paper writes `N ∈ D`. -/
def Leads (N : ℤ) : Prop := ∃ k, M.g^[k] N = M.target

/-- Equation (6.3). -/
theorem leads_step (N : ℤ) : M.Leads (M.g N) ↔ M.Leads N := by
  refine ⟨fun ⟨k, h⟩ => ⟨k + 1, h⟩, ?_⟩
  rintro ⟨_ | k, h⟩
  · exact (show N = M.target from h) ▸ M.returns
  · exact ⟨k, h⟩

/-- Every integer falls under one of the cases. -/
theorem exists_case (N : ℤ) : ∃ (i : ℕ) (k : ℤ), 1 ≤ i ∧ i ≤ M.m ∧ N = i + M.m * k := by
  have pos : (0 : ℤ) < M.m := by exact_mod_cast M.speed_pos 0
  have := Int.emod_nonneg (N - 1) pos.ne'
  have := Int.emod_lt_of_pos (N - 1) pos
  have := Int.emod_add_mul_ediv (N - 1) M.m
  exact ⟨((N - 1) % M.m).toNat + 1, (N - 1) / M.m, by omega, by omega, by omega⟩

/-- It falls under only one. -/
theorem case_unique {i j : ℕ} {k l : ℤ} (hi : 1 ≤ i ∧ i ≤ M.m) (hj : 1 ≤ j ∧ j ≤ M.m)
    (h : i + M.m * k = j + M.m * l) : i = j ∧ k = l := by
  have apart {k l : ℤ} (h : k < l) : M.m * k + M.m ≤ M.m * l := by
    simpa [mul_add] using Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h) (Int.natCast_nonneg M.m)
  obtain lt | rfl | lt := lt_trichotomy k l
  · have := apart lt; omega
  · omega
  · have := apart lt; omega

/-- **Minsky and Conway.** For some map it is undecidable which numbers lead to the target. -/
theorem exists_undecidable : ∃ M : CollatzMap, ¬IsDecidable {N : ℕ | M.Leads N} := by
  obtain ⟨f, ⟨m, pos, like⟩, zero, hard⟩ := exists_undecidable_collatz
  choose slope slope_pos affine using like
  let g (N : ℤ) : ℤ := slope (N % m).toNat * (N / m) + f (N % m).toNat
  have extends_f : Semiconj (Nat.cast : ℕ → ℤ) f g := fun N => by
    have := affine (N % m) (N / m)
    rw [Nat.div_add_mod] at this
    rw [this]
    rfl
  have m_ne : (m : ℤ) ≠ 0 := by omega
  refine ⟨⟨g, fun j => if j = 0 then m else slope ((j : ℤ) % m).toNat, 0, fun j => ?_, fun i hi _ k => ?_, 0, ?_⟩,
    fun easy => hard (easy.congr fun N => exists_congr fun k => ?_)⟩
  · split_ifs
    exacts [pos, slope_pos _]
  · simp only [g, ite_true, ite_eq_right (Nat.ne_of_gt hi), Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ m_ne]
    ring
  · simpa [zero] using (extends_f 0).symm
  · simp [← extends_f.iterate_right k N]

/-- The Collatz map itself, with the target 1. -/
def standard : CollatzMap where
  g N := if N % 2 = 1 then (3 * N + 1) / 2 else N / 2
  speed | 0 => 2 | 1 => 3 | _ => 1
  target := 1
  speed_pos j := by split <;> decide
  affine i lower upper k := by
    obtain rfl | rfl : i = 1 ∨ i = 2 := by simp at upper; omega
    all_goals simp; omega
  returns := ⟨1, rfl⟩

theorem standard_leads (N : ℕ) : standard.Leads N ↔ ∃ k, collatz^[k] N = 1 := by
  have : Semiconj (Nat.cast : ℕ → ℤ) collatz standard.g := fun N => by
    simp only [collatz, standard]
    split_ifs <;> omega
  exact exists_congr fun k => by rw [← this.iterate_right k N]; exact Int.natCast_inj (n := 1)

end CollatzMap

end SubgroupMembership
