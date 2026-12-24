import MainLines.Statements
/-! The toy node over a leaf, with injective hashes, at fixed sizes: the field of 2^128 elements, links of 256 bits, work factors 2^128. -/
open Classical
namespace TapeTheorems.CompiledLine.NodeOverLeaf
open MainStatementsModel
abbrev K := GaloisField 2 128
noncomputable instance : Fintype K := Fintype.ofFinite _
abbrev Lk := Fin 256 → Bool
noncomputable abbrev S : Sys := Toy.sys K Lk (2 ^ 128)
noncomputable abbrev M : Main S := Toy.M (2 ^ 128) 1 default
theorem two : (2 : K) = 0 := CharP.cast_eq_zero K 2
theorem ok : S.OK := Toy.ok two (by positivity)
theorem work : M.Work (5 : ℕ) 5 := Toy.work _ _ _ (by positivity)
/-- All hypotheses of the main theorem hold together. An object is always shown, a run without a clash needs a node and a leaf,
and the theorem's bound on failure is at most 2^-115. -/
theorem main_met : S.OK ∧ S.Weights 0 ∧ Hyp M 5 5 0 5 ∧ M.law.P (fun H => M.tops H ≠ []) = 1 ∧
    (∀ H, M.tops H ≠ [] → M.Open H → ∀ id, ∃ a ∈ M.Need H, a.rc.id = id) ∧ ∃ m, S.Max (S.Λ (5 : ℕ) (1 + 0) (S.F + 0)) m ∧
    0 + 1.5 * 5 * 5 / Fintype.card S.Link + 5 / S.W' + 5 * S.wb * 5 * (1 / S.W' + 1 / S.W) + 5 * m ≤ 1 / 2 ^ 115 := by
  obtain ⟨a, b, c, d, e, -⟩ := toy (K := K) (Lk := Lk) (W := 2 ^ 128) two (by positivity) 1 default
  refine ⟨a, b, c, d, e, _, Toy.max _ (by positivity), ?_⟩
  have k : Fintype.card K = 2 ^ 128 := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 128 (by norm_num))
  have l : Fintype.card Lk = 2 ^ 256 := by simp
  rw [k, show Fintype.card S.Link = 2 ^ 256 from l]; norm_num
end TapeTheorems.CompiledLine.NodeOverLeaf
#print axioms TapeTheorems.CompiledLine.NodeOverLeaf.main_met
