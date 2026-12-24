import Mathlib
import ThreeXors.PostQuantum.AgainstGates
import ThreeXors.PublicKeys.CircuitFamilies.ObfuscatorsWithSecurityMargin
import ThreeXors.Background.Translation.WeakeningBounds
import Foundations.Math.Diagonal

/-! # One obfuscator for each length

The construction gives an obfuscator for each level of security and all large lengths. For each length we keep the most
secure one, and for the small lengths we take the identity. -/

open scoped Classical

namespace ThreeXors.AgainstGates
open Filter CircuitObfuscation InFull
variable {G : ExtraGates.Gates}

/-- Some perfectly correct obfuscator of size T, for l inputs and t gates, is S-secure against G. -/
def HasObfuscator (G : ExtraGates.Gates) (l t T S : Nat) : Prop :=
  ∃ O : Obfuscator l t, ComputedByCircuits O T ∧ O.Keeps ∧ Hides G O S

/-- Security at S implies security at every smaller positive bound. -/
theorem Hides.weaken {l t S S' : Nat} {O : Obfuscator l t} (h : Hides G O S) (pos : 0 < S') (le : S' ≤ S) :
    Hides G O S' :=
  fun c c' same A ⟨s, cost, small, circuit⟩ =>
    Quantum.close_mono (h c c' same A ⟨s, cost, Nat.le_trans small le, circuit⟩) pos le

theorem computedByCircuits_mono {l t T T' : Nat} {O : Obfuscator l t} (h : ComputedByCircuits O T) (le : T ≤ T') :
    ComputedByCircuits O T' :=
  ⟨⟨Nat.le_trans h.1.1 le, Nat.le_trans h.1.2.1 le, Quantum.working_hasCircuit_mono h.1.2.2 le⟩,
    Nat.le_trans h.2.1 le, Nat.le_trans h.2.2.1 le, Quantum.working_hasCircuit_mono h.2.2.2 le⟩

/-- If each polynomial has an obfuscator that resists it, then by diagonalization one family resists them all. -/
theorem shortInputObfuscators_of_each_polynomial {a : Nat}
    (h : ∀ A j, ∃ N, ∀ t ≥ N, HasObfuscator G (A * t.log2) t (t ^ a) (t ^ j)) :
    ShortInputObfuscatorsExist (Hides G) := by
  obtain ⟨_, identity⟩ := GateRows.exists_identity_obfuscator
  refine ⟨a, fun A => ?_⟩
  obtain ⟨O, keeps, secure⟩ := Pke.exists_diagonal (α := fun t => Obfuscator (A * t.log2) t) (fun _ O => O.Keeps)
    (fun t j O => ComputedByCircuits O (t ^ a) ∧ Hides G O (t ^ j))
    (fun t => (identity _ t).imp fun _ => And.right) fun j => by
      filter_upwards [eventually_atTop.2 (h A j), eventually_gt_atTop 0] with t ⟨O, small, keeps, hides⟩ pos
      exact ⟨O, keeps, fun i le => ⟨small, hides.weaken (Nat.pow_pos pos) (Nat.pow_le_pow_right pos le)⟩⟩
  exact ⟨O, keeps, fun j => eventually_atTop.1 (secure j)⟩

/-- Obfuscators for all large lengths extend to a family for all lengths. -/
theorem perfectObfuscators_of_large_lengths {a N : Nat} (h : ∀ t ≥ N, HasObfuscator G t t (t ^ a) (2 ^ (4 * t))) :
    PerfectObfuscatorsExist fun O S => Hides G O (S ^ 4) := by
  obtain ⟨u, identity⟩ := GateRows.exists_identity_obfuscator
  -- The polynomial t^b + b also covers the size of the identity for the lengths below N.
  obtain ⟨b, hb⟩ : ∃ b, b = a + (N + N + N + 2) ^ u + 1 := ⟨_, rfl⟩
  have each (t : Nat) : ∃ O : Obfuscator t t, ComputedByCircuits O (t ^ b + b) ∧ O.Keeps ∧
      (t ≥ N → Hides G O ((2 ^ t) ^ 4)) := by
    by_cases large : t ≥ N
    · obtain ⟨O, small, keeps, hides⟩ := h t large
      refine ⟨O, computedByCircuits_mono small ?_, keeps, fun _ => by rwa [← Nat.pow_mul, Nat.mul_comm]⟩
      rcases t.eq_zero_or_pos with rfl | pos
      · have : 0 ^ a ≤ 1 := (Nat.pow_le_pow_left (Nat.zero_le 1) a).trans (Nat.one_pow a).le
        exact Nat.le_trans (Nat.le_trans this (hb ▸ Nat.succ_pos _)) (Nat.le_add_left b _)
      · exact Nat.le_add_right_of_le (Nat.pow_le_pow_right pos (by omega))
    · obtain ⟨O, small, keeps⟩ := identity t t
      have : (t + t + t + 2) ^ u ≤ (N + N + N + 2) ^ u := Nat.pow_le_pow_left (by omega) u
      exact ⟨O, computedByCircuits_mono small (by omega), keeps, fun h => absurd h large⟩
  choose O small keeps hides using each
  exact ⟨O, b, N, small, keeps, hides⟩

end ThreeXors.AgainstGates
