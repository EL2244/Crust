import Radix
/-! A leaf at the first size, with a toy inner protocol of no rounds: knowledge soundness holds for a linear claim and fails for the empty relation. -/
open Polynomial Finset Module PolyMultLevels
open scoped Classical NNReal
namespace TowerLevels

/-- At 644 rows, `H = 81`, `r = 176` and 25 strata of 2048 points, one leaf meets the hypotheses of `leaf_built` and of
`leaf_not_free`, and so of `Leaf.honest` and `Leaf.View.last_sound`. -/
theorem leaf_first_size :
    ∃ (B K F : Type) (_ : Field B) (_ : Field K) (_ : Field F) (_ : Algebra B K) (_ : Algebra K F)
      (_ : Algebra B F) (_ : IsScalarTower B K F) (_ : Algebra (ZMod 2) K) (_ : Fintype B) (_ : Fintype K)
      (_ : Fintype F) (_ : CharP F 2) (Dom : Finset B)
      (Λ : Leaf B K F (Fin (176 + 1) × Bool × Fin 64) Dom 644 81 176 25)
      (node wt : Fin 4 → F) (num : (Fin 5 → Fin 4) ≃ Fin 1024) (A : Solver (2 ^ 4 * 81) 176 Dom (Fin 644) Unit)
      (pr : Projection B 81),
      Fintype.card B = 2 ^ 16 ∧ Fintype.card K = 2 ^ 64 ∧ finrank B F = 8 ∧ #Dom = 25 * 2048 ∧
      (∀ q, #(Λ.str q) = 2048) ∧ node.Injective ∧ ∑ j, wt j = 1 ∧ (∀ j, wt j ≠ 0) ∧
      (Λ.proto (Col := K × (Fin 644 → B)) (fun _ => Prod.fst) (fun _ => Prod.snd) .done id
        (1 / 2 ^ 133) (1 / 2 ^ 120) (1 / 2 ^ 119) (fun _ p => p.last node wt num p.o) A pr).Knowledge
        (fun st f => fold (fun j => st.y j.1.1 * st.y' j.2) (fun j => (f j : B[X])) ∈ st.adm) ∧
      ∀ (y : Fin 644 → F) (y' : (Fin 4 → Bool) → F) (f : Fin 644 → B[X]), (∀ i, (f i).degree < (2 ^ 4 * 81 : ℕ)) →
        let c : End F 644 :=
          ⟨y, y', {fold (fun j : (Fin 644 × Unit) × _ => y j.1.1 * y' j.2) fun j => Λ.σ.cmp (f j.1.1) j.2}⟩
        ¬ (Λ.proto (Col := K × (Fin 644 → B)) (fun _ : Unit => Prod.fst) (fun _ => Prod.snd) .done (fun _ => c)
          (1 / 2 ^ 133) (1 / 2 ^ 120) (1 / 2 ^ 119) (fun _ p => p.last node wt num c) A pr).Knowledge
          fun _ _ => False := by
  obtain ⟨B, K, F, _, _, _, _, _, _, _, _, _, _, _, _, Dom, Λ, node, wt, num, A, pr, hB, hK, h8, hn, hm, hi, h1, h0, -, kn⟩ :=
    leaf_built_closed (w := 644) (H := 81) (r := 176) (t := 25) (As := 1878) (a := 133) (b := 120) (c := 119) (.head _)
  refine ⟨B, K, F, _, _, _, _, _, _, ‹_›, _, _, _, _, ‹_›, Dom, Λ, node, wt, num, A, pr, hB, hK, h8, hn, hm, hi, h1, h0, kn,
    fun y y' f hf => leaf_not_free hB h8 (fun q => card_pos.1 (by rw [hm]; norm_num)) (by norm_num) (by norm_num)
      (by norm_num) ⟨?_, ?_, ?_⟩ hi h1 h0 num y y' A pr f hf 0 (WithBot.bot_lt_coe _)⟩
  all_goals norm_num
end TowerLevels
#print axioms TowerLevels.leaf_first_size
