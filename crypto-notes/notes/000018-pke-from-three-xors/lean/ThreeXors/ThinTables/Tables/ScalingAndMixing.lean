import ThreeXors.ThinTables.Tables.RestrictionToPublicSet
import ThreeXors.ThinTables.Tables.SubspacesAndPublicSeeds
import Foundations.Circuit.Degree

/-! # Small facts on tables

Identities in the algebra of tables (Definition 12.44), the size of a circuit for a map of bounded degree
(`hasCirc_of_degLE`), and the rule that coins independent of the seed of a public set may be fixed (`onSet_bind`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

section Scale
variable {X : Type} {m f : Table X} {V : Sub X}

theorem mul_mem_scale (m : Table X) (h : f ∈ V) : m * f ∈ scale m V := Submodule.mem_map_of_mem h

theorem mem_scale : f ∈ scale m V ↔ ∃ g ∈ V, m * g = f := Submodule.mem_map

theorem Table.mul_self (f : Table X) : f * f = f := funext fun x => by
  rcases F2.eq_zero_or_one (f x) with h | h <;> simp [h]

theorem Table.add_self (f : Table X) : f + f = 0 := funext fun _ => CharTwo.add_self_eq_zero _

/-- A table that is blind to all coordinates is a constant, so multiplying by it preserves every space. -/
theorem mul_mem_of_Bl_univ [Fintype X] {a : Table X} (ha : a ∈ Bl Finset.univ) (hf : f ∈ V) : a * f ∈ V := by
  have : a * f = a 0 • f := funext fun x => congrArg (· * f x) (ha x 0 (by simp))
  exact this ▸ V.smul_mem _ hf

end Scale

/-- A map of degree at most d has a circuit that sums the monomials of each output bit. A form of Lemma 12.2(e). -/
theorem hasCirc_of_degLE {α M : Type} [Bits α] [AddCommGroup M] [Module F2 M] [Bits M] [LinearBits M] {f : α → M}
    {d : ℕ} (h : DegLE f d) : HasCirc f (len M * ((len α + 1) ^ d * (d + 2))) :=
  .of_bits fun j => (h.linearMap ⟨⟨bit j, LinearBits.bit_add j⟩, bit_smul j⟩).hasCirc

section OnSet
variable {X K M Ω : Type} [Finite K] [Nonempty K] [Bits K] {A : K → Table X}
  [AddCommGroup M] [Module (Table X) M] [Bits M] {s : ℕ} {ε : ℝ}

/-- To prove indistinguishability on a public set, one may fix coins that are independent of the seed (Lemma
12.47(a)). -/
theorem onSet_bind (ρ : Law Ω) {f g : Ω → Law M} (h : ∀ ω, onSet A (f ω) ≈[s, ε] onSet A (g ω)) :
    onSet A (ρ.bind f) ≈[s, ε] onSet A (ρ.bind g) := by
  have swap (f : Ω → Law M) : onSet A (ρ.bind f) = ρ.bind fun ω => onSet A (f ω) :=
    (unif K).bind_comm ρ fun k ω => (f ω).map fun v => (k, A k • v)
  rw [swap, swap]
  exact Indist.bind ρ h

end OnSet

end Pke.Keys
