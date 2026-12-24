import ThresholdCircuits.Simulation.Speedup
import ThresholdCircuits.Diagonal.Universal

/-!
# A program that computes its own value plus one half

The universal tiling runs every short and fast program that is written into its input, and it loses a factor
`2 ^ (64 t)` in doing so. If formulas shrink, then some short program defeats the universal tiling, and saves a factor
`2 ^ (66 t)`. So the universal tiling can run that program too, which is absurd. This is the paper's diagonal argument.
-/

namespace ThresholdCircuits

open Filter Shared Magnitude

namespace Simulation

theorem isTemplate_of_vertexCells {I Gen : Type} {N s m : ℕ} {T : (I → Bool) → Bits N → (Gen → Bits N) → ℤ}
    (bounded : ∀ y z nb, |T y z nb| ≤ 2 ^ (2 * N)) (cheap : Cheap vertexCells s m fun p => T p.1 p.2.1 p.2.2) :
    IsTemplate (bitCode N) (fun y i => (y i).toNat) s m T := by
  refine ⟨bounded, cheap.comp (fun x : _ × (Option _ → _) => (x.1, x.2 none, fun g => x.2 (some g))) ?_⟩
  rintro (i | j | ⟨g, j⟩)
  · exact .inl ⟨.inl i, fun _ => rfl⟩
  · exact .inl ⟨.inr (none, j), fun _ => (bitCode_apply _ j).symm⟩
  · exact .inl ⟨.inr (some g, j), fun _ => (bitCode_apply _ j).symm⟩

/-- The graph is large enough for the tables, and a word is long enough for an address. -/
theorem eventually_roomy (𝒯 : Tower) (a : ℕ) : ∀ᶠ t in atTop, ∀ p ≤ a * t,
    Universal.Roomy (2 ^ (𝒯.growth * 2 ^ (6 * t))) (2 ^ (7 * t)) (2 ^ (5 * t)) (2 ^ p) (2 ^ (a * t)) := by
  filter_upwards [eventually_le_two_pow (P := fun t => a * t + 7 * t) (by fun_prop),
    eventually_ge_atTop (𝒯.growth + 48)] with t large ht p hp
  have graph : mag (6 * t) ≤ 2 ^ (𝒯.growth * 2 ^ (6 * t)) := le_two_pow le_rfl (Nat.le_mul_of_pos_left _ 𝒯.growth_pos)
  have tables : 11 * 2 ^ (5 * t) + 11 ≤ 2 ^ (6 * t) :=
    add_le_two_pow (y := 4) (mul_le_two_pow (x := 4) (by norm_num) le_rfl le_rfl) (by norm_num)
  exact
    { one_le_D := Nat.two_pow_pos _
      one_le_P := Nat.two_pow_pos _
      P_le_T := le_two_pow le_rfl hp
      tables := (two_pow_le_mag tables le_rfl).trans graph
      words := le_trans (mul_le_mag (x := t) le_mag_of_le (two_pow_le_mag (le_add_self.trans large) le_rfl)) graph
      long := mul_le_mag (x := t) (y := 𝒯.growth + 6 * t + 1) le_mag_of_le (mul_le_mag
        (two_pow_le_mag (mul_le_two_pow Nat.lt_two_pow_self.le le_rfl le_rfl) le_rfl)
        (two_pow_le_mag (le_self_add.trans large) le_rfl)) }

end Simulation

open Simulation in
/-- **Formulas do not shrink,** if some tower divides into regions. -/
theorem Tower.DividesIntoRegions.not_formulasShrink {𝒯 : Tower} (regions : 𝒯.DividesIntoRegions) : ¬FormulasShrink := by
  intro shrink
  obtain ⟨k, speedup⟩ := speedup regions shrink
  obtain ⟨C, universal⟩ := 𝒯.exists_universal
  obtain ⟨a, ha⟩ : ∃ a, ∀ t, a * t = 2 * (k * t) + 8 * t * 182 := ⟨2 * k + 8 * 182, fun _ => by ring⟩
  obtain ⟨t, speedup, roomy, ht⟩ := ((speedup (a + 64)).and ((eventually_roomy 𝒯 a).and
    (eventually_gt_atTop (C + 20 * Fintype.card (𝒯.V 0) + 4)))).exists
  specialize ha t
  -- The universal tiling, with `2 ^ (k t + t)` words of the program and `2 ^ (a t)` steps for each vertex.
  obtain ⟨Own, _, N, e, T, own, wide, narrow, -, bounded, cheap, runs⟩ :=
    universal _ _ _ _ _ (Fin (2 ^ (7 * t))) (roomy (k * t + t) (by omega)) (by simp)
  have word (d : ℕ) : (C * 2 ^ (7 * t)) ^ d ≤ 2 ^ (8 * t * d) :=
    (Nat.pow_le_pow_left (mul_le_two_pow (z := 8 * t) C.lt_two_pow_self.le le_rfl) d).trans (pow_mul ..).ge
  replace narrow : N ≤ 2 ^ (a * t + 64 * t) := narrow.trans (mul_le_two_pow le_rfl (word 8))
  have size := (Nat.mul_le_mul wide ((le_two_pow (word 182)).trans wide)).trans (sq N).ge
  have input : Fintype.card Own + 1 ≤ 2 ^ (k * t + 9 * t) := add_le_two_pow (y := 0)
    (own.trans (mul_le_two_pow (x := 4) (by norm_num) (mul_le_two_pow le_rfl le_rfl le_rfl) le_rfl)) le_rfl
  -- The program that defeats it is short enough, and fast enough, to run on it.
  obtain ⟨prog, time, defeats, small, short, fast, saves⟩ := speedup e
    (isTemplate_of_vertexCells bounded (cheap.mono size size)) (by rwa [add_mul])
    (le_trans (mul_le_two_pow le_rfl input) wide)
  rw [𝒯.card_vertex] at short saves
  generalize 2 ^ (𝒯.growth * 2 ^ (6 * t)) = K at short saves runs
  have spare : 20 * Fintype.card (𝒯.V 0) ≤ 2 ^ t := le_two_pow_of_le
  refine (runs prog time small fast ?_ (Nat.le_of_mul_le_mul_left ?_ (66 * t).two_pow_pos)).elim defeats
  · rw [pow_add]
    linarith only [short, Nat.mul_le_mul_right (2 ^ (k * t) * K) spare]
  · have width : N * (20 * Fintype.card (𝒯.V 0)) ≤ 2 ^ (66 * t + a * t) := mul_le_two_pow narrow spare
    rw [pow_add] at width
    generalize 2 ^ (66 * t) = saved at saves width ⊢
    linarith only [saves, Nat.mul_le_mul_right K width, Nat.zero_le (saved * time),
      Nat.zero_le (N * (Fintype.card (𝒯.V 0) * K))]

end ThresholdCircuits
