import ThreeXors.Background.Translation.FoolingWithPublicString
import ThreeXors.ThreeObjects.InvertingToDistinguishing.PositionsAndKeyBits
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SelectingSamples

/-! # Reading a hypergraph from a string

In the working definitions, the hypergraph of Goldreich's function is one string of M blocks, and each block lists the
positions of one output in binary. Reading a position from the string is a projection, and so costs no gates. -/

open scoped Classical

namespace CellTable
open Pke ThreeXors.Split ThreeXors.Bridge

/-- Reading bit number j of a string, or 0 if it is too short, is a projection. -/
theorem isProj_working_nth {α : Type} [Bits α] {k : ℕ} {z : α → V k} (hz : IsProj z) (j : ℕ) :
    IsProj (β := F2) fun x => ThreeXors.nth (z x) j := by
  unfold ThreeXors.nth
  by_cases h : j < k
  · have e : (fun x => if h : j < k then z x ⟨j, h⟩ else (0 : F2)) = fun x => z x ⟨j, h⟩ := funext fun _ => dite_eq_left h
    exact e ▸ (IsProj.apply _).comp hz
  · have e : (fun x => if h : j < k then z x ⟨j, h⟩ else (0 : F2)) = fun _ => 0 := funext fun _ => dite_eq_right h
    exact e ▸ IsProj.const _

end CellTable

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.LocalGenerators
open Filter CellTable ThreeXors.Bridge ThreeXors.Split

/-- A number with μ binary digits is less than 2^μ. -/
theorem binaryValue_lt_two_pow : ∀ {μ : ℕ} (b : V μ), ThreeXors.binaryValue b < 2 ^ μ
  | 0, b => by simp [ThreeXors.binaryValue, Fin.foldl_zero]
  | μ + 1, b => by
    have ih := binaryValue_lt_two_pow fun i : Fin μ => b i.castSucc
    have two : (b (Fin.last μ) : Fin 2).val < 2 := Fin.is_lt _
    unfold ThreeXors.binaryValue at ih ⊢
    rw [Fin.foldl_succ_last, pow_succ]
    refine lt_of_lt_of_le (Nat.add_lt_add_left two _) ?_
    exact (Nat.mul_succ 2 _).ge.trans ((Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt ih)).trans (mul_comm _ _).le)

/-- The M output bits of the keyed function F under the key K, one for each block of the string z. -/
def valuesOnBlocks {p n M : ℕ} (F : ThreeXors.KeyedBit p n) (z : V (M * p)) (K : V n) : V M :=
  fun c => F (chunkAt z c) K

/-- Reading position number j of the block c is a projection. -/
theorem isProj_position_in_block {M p μ : ℕ} (c : Fin M) (j : ℕ) :
    IsProj fun w : V (M * p) => positionAt μ (chunkAt w c) j := by
  have a : IsProj fun w : V (M * p) => chunkAt w c := IsProj.pi fun i => isProj_working_nth IsProj.id _
  exact IsProj.pi fun t => isProj_working_nth a _

end Pke.LocalGenerators
