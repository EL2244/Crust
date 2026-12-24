import Seal.LevelPlacement
import Seal.WirePlan
/-! Sites, the first entry that holds them, and the bits of a Wired, depth by depth. -/
open Finset Module
open scoped Classical NNReal
namespace Seal
open PolyMultLevels BlockRowFolds

/-- Up to 2^21 sites there is a first entry that holds them. -/
theorem first_entry {n : ℕ} (h : n ≤ 2 ^ 21) : ∃ x, ents.find? (n ≤ ·.J) = some x ∧ x.Holds ∧ n ≤ x.J := by
  obtain ⟨y, hy, e⟩ := List.mem_map.1 (List.mem_of_getLast? ents_rise.2.2)
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, hy, decide_eq_true (e ▸ h : n ≤ y.J)⟩ :
    (ents.find? (n ≤ ·.J)).isSome)
  exact ⟨x, hx, ents_hold x (List.mem_of_find?_eq_some hx), by simpa using List.find?_some hx⟩

variable {B F F' St Mid J : Type} [Field B] [Fintype B] [Field F] [Fintype F] [Algebra F2 F] [Algebra B F] [Field F'] [Fintype F']
  [Algebra F2 F'] [Fintype St] [Fintype J] {l j e' nd : ℕ} (Z : Wired F (St ⊕ St) l)
/-- The bits, from the depths that have products. -/
noncomputable def Wired.bits (cd : ∀ u, Z.Cv u → ℕ) (X : ℕ) : ℕ → List ℕ
  | 0 => []
  | d + 1 => ((Z.us.flatMap fun u => if Nonempty {z // cd u z = d} then List.replicate (Sum.elim (Z.n ∘ .inl) 0 u) (X + 1) else []) ++
      if Nonempty (Σ u, {z // cd u z = d}) then List.replicate (Z.kc d) (X + 2) ++ [X + 1] else []) ++ bits cd X d
end Seal
