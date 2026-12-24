import ThreeXors.ThreeObjects.InvertingToDistinguishing.PositionsAndKeyBits
import ThreeXors.ThreeObjects.InvertingToDistinguishing.SelectingSamples

/-! # Binary digits, and a circuit that selects a sample

Three small tools for Section 15. Every number below 2^u has u binary digits (`binaryDigits`), which identifies the
positions of a key with strings. The search for a sample with a given tag, in the proof of Lemma 15.10, has a circuit of
linear size (`hasCirc_select_by_tag`). And coins can be fixed without loss (`exists_ge_mean`). -/

open scoped Classical

namespace LocalSamples
open Pke CellTable
open ThreeXors (binaryValue)

/-! ## Binary digits -/

/-- Every number below 2^u is the binary value of a string of u bits. -/
theorem exists_binary_digits : ∀ (u j : ℕ), j < 2 ^ u → ∃ b : V u, binaryValue b = j
  | 0, j, small => ⟨Fin.elim0, (Fin.foldl_zero ..).trans (by omega)⟩
  | u + 1, j, small => by
    -- Append the parity of j to the digits of ⌊j/2⌋.
    obtain ⟨b, half⟩ : ∃ b : Fin u → Fin 2, binaryValue b = j / 2 := exists_binary_digits u (j / 2) (by omega)
    have append (r : Fin 2) : binaryValue (Fin.snoc b r) = 2 * binaryValue b + r := by
      simp [binaryValue, Fin.foldl_succ_last]
    exact ⟨_, (append ⟨j % 2, by omega⟩).trans (half ▸ Nat.div_add_mod j 2)⟩

/-- The u binary digits of the position j, highest first. -/
noncomputable def binaryDigits {u : ℕ} (j : Fin (2 ^ u)) : V u := (exists_binary_digits u j.1 j.2).choose

theorem binaryValue_binaryDigits {u : ℕ} (j : Fin (2 ^ u)) : binaryValue (binaryDigits j) = j :=
  (exists_binary_digits u j.1 j.2).choose_spec

/-- Looking up the binary digits of j in a key gives bit number j. -/
theorem bitAtBinary_binaryDigits {u : ℕ} (K : V (2 ^ u)) (j : Fin (2 ^ u)) : bitAtBinary K (binaryDigits j) = K j :=
  (congrArg (ThreeXors.nth K) (binaryValue_binaryDigits j)).trans (dite_eq_left j.2)

/-! ## Selecting a sample -/

/-- A circuit returns the value y of the last of the first i samples whose tag is q, or the default d if there is none.
Each sample costs one comparison of tags and one choice between two values. -/
theorem hasCirc_select_by_tag {α Q β : Type} {M : ℕ} [Bits α] [Bits Q] [Faithful Q] [Bits β]
    {tags : α → Fin M → Q} {y : α → Fin M → β} (htags : IsProj tags) (hy : IsProj y) (q : Q) (d : β) (i : ℕ) :
    HasCirc (fun x => (sel (tags x) q i).elim d (y x)) (i * (2 * len Q + 3 * len β)) := by
  induction i with
  | zero => exact (IsProj.const d).hasCirc
  | succ i earlier =>
    by_cases inRange : i < M
    · have tag : HasCirc (fun x => tags x ⟨i, inRange⟩) 0 := IsProj.hasCirc (by fun_prop)
      have value : HasCirc (fun x => y x ⟨i, inRange⟩) 0 := IsProj.hasCirc (by fun_prop)
      have choice := (tag.eqTest (t := 0) (IsProj.const q).hasCirc).ite value earlier
      refine (choice.congr fun x => ?_).mono (le_of_eq (by ring))
      by_cases hasTag : tags x ⟨i, inRange⟩ = q <;> simp [sel, inRange, hasTag]
    · exact (earlier.congr fun x => by simp [sel, inRange]).mono (by gcongr; omega)

/-! ## Fixing coins -/

/-- Some outcome is at least as good as the average, so a reduction can fix its coins. -/
theorem exists_ge_mean {α : Type} [Finite α] (μ : Law α) (φ : α → ℝ) : ∃ a, μ.ex φ ≤ φ a := by
  have := μ.nonempty
  obtain ⟨a, best⟩ := Finite.exists_max φ
  exact ⟨a, μ.ex_le_const best⟩

end LocalSamples
