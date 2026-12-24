import ThreeXors.Background.Library
import ThreeXors.Definitions
import Foundations.Circuit.OnBits
import Foundations.Prob.Pairwise

/-! # Finding a sample with a given tag

To sort its samples (Lemma 15.10), an inverter searches a group of them for one with a given tag. This file defines the
search (`sel`) and bounds the chance that Q uniform tags all miss a given one of Q values (`half_pow`). It also cuts a
string into the pieces that belong to the single samples (`chunkAt`). -/

open scoped Classical

namespace CellTable
open Pke

variable {M p : ℕ}

/-- Piece number c of a string that consists of M pieces of p bits, such as one hyperedge of a hypergraph. -/
def chunkAt (z : V (M * p)) (c : Fin M) : V p := fun i => ThreeXors.nth z (c.1 * p + i.1)

/-- The last of the first i samples that has the tag q, if there is one. Sample c has the tag `L c`. -/
noncomputable def sel {Q : Type} (L : Fin M → Q) (q : Q) : ℕ → Option (Fin M)
  | 0 => none
  | i + 1 => by classical exact if h : i < M then (if L ⟨i, h⟩ = q then some ⟨i, h⟩ else sel L q i) else sel L q i

/-- A sample that the search finds has the tag that was asked for. -/
theorem sel_some {Q : Type} {L : Fin M → Q} {q : Q} : ∀ {i c}, sel L q i = some c → L c = q
  | 0, _, found => nomatch found
  | i + 1, c, found => by
    unfold sel at found
    split_ifs at found with _ hasTag
    exacts [Option.some.inj found ▸ hasTag, sel_some found, sel_some found]

/-- The search fails only if none of the first i samples has the tag. -/
theorem sel_none {Q : Type} {L : Fin M → Q} {q : Q} : ∀ {i}, sel L q i = none → ∀ c : Fin M, c.1 < i → L c ≠ q
  | 0, _, c, early => by omega
  | i + 1, failed, c, early => by
    unfold sel at failed
    obtain rfl | earlier : c.1 = i ∨ c.1 < i := by omega
    · exact fun hasTag => by simp [hasTag] at failed
    · exact sel_none (by split_ifs at failed <;> exact failed) c earlier

/-- Q uniform draws from Q values miss a given value with probability at most 1/2. This is a case of Lemma 15.7(c). -/
theorem half_pow {Q : ℕ} (h : 0 < Q) : (1 - 1 / (Q : ℝ)) ^ Q ≤ 1 / 2 :=
  (Real.one_sub_div_pow_le_exp_neg (Nat.one_le_cast.2 h)).trans Real.exp_neg_one_lt_half.le

end CellTable
