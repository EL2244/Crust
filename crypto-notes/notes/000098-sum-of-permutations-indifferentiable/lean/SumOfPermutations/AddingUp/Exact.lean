import SumOfPermutations.Game
import SumOfPermutations.Weights

/-! # The exact simulator keeps its table valid, and its chances are probabilities -/

noncomputable section
namespace SumOfPermutations
open Finset Cryptography
variable {Γ : Graph}

namespace Table.Valid
variable {T : Table Γ} (hT : T.Valid) (F : Γ.X → Γ.Z) (a : Ask Γ)
include hT

theorem score_nonneg (sparse : T.θ ≤ 1 / 128) (e : Entry Γ) : 0 ≤ T.score F a e := by
  have weights := hT.weights sparse
  have α (v : Γ.V) : 0 ≤ T.α v := by
    by_cases hv : v ∈ T.used
    · exact (weights.α_used v hv).ge
    · linarith [(abs_le.1 (weights.α_near v hv)).1]
  rw [score]
  split_ifs
  exacts [mul_nonneg (mul_nonneg (α _) (α _)) (by linarith [(abs_le.1 (weights.h_near e.color)).1]), le_rfl]

theorem chance_nonneg (sparse : T.θ ≤ 1 / 128) (e : Entry Γ) : 0 ≤ T.chance F a e := by
  rw [chance]
  split_ifs
  exacts [zero_le_one, le_rfl, div_nonneg (hT.score_nonneg F a sparse e) (sum_nonneg fun e _ => hT.score_nonneg F a sparse e)]

theorem sum_chance_le_one : ∑ e, T.chance F a e ≤ 1 := by
  by_cases old : ∃ e ∈ T, e.Answers a
  · simp only [chance, ite_eq_left old]
    obtain ⟨e, he, answers⟩ := old
    rw [sum_eq_single e (fun e' _ ne => ite_eq_right fun h => ne (hT e' h.1 e he a h.2 answers)) (by simp), ite_eq_left ⟨he, answers⟩]
  · simp only [chance, ite_eq_right old, ← sum_div]
    exact div_self_le_one _

variable {F a} in
theorem insert_of_chance (sparse : T.θ ≤ 1 / 128) {e : Entry Γ} (possible : T.chance F a e ≠ 0) :
    Table.Valid (insert e T) := by
  by_cases old : e ∈ T
  · rwa [insert_eq_of_mem old]
  have score : T.score F a e ≠ 0 := fun zero => possible (by simp [chance, old, zero])
  have apart (e' : Entry Γ) (he' : e' ∈ T) (b : Ask Γ) (h : e.Answers b) (h' : e'.Answers b) : False := score <| by
    obtain x | y := b
    · exact ite_eq_right fun new => new.2.1 (mem_inputs.2 ⟨e', he', h'.trans h.symm⟩)
    · have zero := (hT.weights sparse).α_used y (mem_used.2 ⟨e', he', h'⟩)
      obtain rfl | rfl := Graph.mem_edge.1 h <;> simp [Table.score, zero]
  intro e₁ mem₁ e₂ mem₂ b b₁ b₂
  obtain rfl | h₁ := mem_insert.1 mem₁ <;> obtain rfl | h₂ := mem_insert.1 mem₂
  exacts [rfl, (apart _ h₂ b b₁ b₂).elim, (apart _ h₁ b b₂ b₁).elim, hT _ h₁ _ h₂ b b₁ b₂]

end Table.Valid

/-- The tables are valid, and stay sparse for `j` more queries. -/
def RoomFor {K : Type} (j : ℕ) (T : K → Table Γ) : Prop := ∀ k, (T k).Valid ∧ (T k).card + j ≤ Γ.L / 128

namespace RoomFor
variable {K : Type} {j : ℕ} {T : K → Table Γ}

theorem sparse (h : RoomFor j T) (k : K) : (T k).θ ≤ 1 / 128 :=
  (div_le_iff₀ Γ.L_pos).2 (by linarith [(h k).2, j.cast_nonneg (α := ℝ)])

variable [DecidableEq K]

theorem update (h : RoomFor (j + 1) T) {k : K} {e : Entry Γ} (valid : Table.Valid (insert e (T k))) :
    RoomFor j (Function.update T k (insert e (T k))) := fun k' => by
  have room := (h k').2
  push_cast at room
  obtain rfl | ne := eq_or_ne k' k
  · have : ((insert e (T k')).card : ℝ) ≤ (T k').card + 1 := by exact_mod_cast card_insert_le _ _
    rw [Function.update_self]
    exact ⟨valid, by linarith⟩
  · rw [Function.update_of_ne ne]
    exact ⟨(h k').1, by linarith⟩

theorem exactAccept_mem (h : RoomFor j T) (F : K → Γ.X → Γ.Z) {D : Distinguisher Γ K} (hD : D.AtMost j) :
    0 ≤ exactAccept F D T ∧ exactAccept F D T ≤ 1 := by
  induction D generalizing j T with
  | ret b => cases b <;> simp [exactAccept]
  | ask query next ih =>
    obtain _ | j := j
    · exact hD.elim
    obtain ⟨k, x⟩ | ⟨k, a⟩ := query
    · exact ih _ (fun k => ⟨(h k).1, le_trans (by simp) (h k).2⟩) (hD _)
    have term (e : Entry Γ) : let p := (T k).chance (F k) a e
        0 ≤ p * exactAccept F (next (.inr e)) (Function.update T k (insert e (T k))) ∧
          p * exactAccept F (next (.inr e)) (Function.update T k (insert e (T k))) ≤ p := by
      by_cases possible : (T k).chance (F k) a e = 0
      · simp [possible]
      have nonneg := (h k).1.chance_nonneg (F k) a (h.sparse k) e
      have rest := ih (.inr e) (h.update ((h k).1.insert_of_chance (h.sparse k) possible)) (hD _)
      exact ⟨mul_nonneg nonneg rest.1, mul_le_of_le_one_right nonneg rest.2⟩
    exact ⟨sum_nonneg fun e _ => (term e).1, (sum_le_sum fun e _ => (term e).2).trans ((h k).1.sum_chance_le_one _ _)⟩

end RoomFor
end SumOfPermutations
