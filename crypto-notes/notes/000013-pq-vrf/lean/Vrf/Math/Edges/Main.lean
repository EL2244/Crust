import Vrf.Math.Edges.Numbers
import Vrf.Math.Edges.Precision
import Vrf.Math.Edges.Walk
/-! # Edges of a line, and the walk: the theorems

The statements are in `Edges/Statement.lean`. `line`, `parity`, `numbers`, `cut`, `reach`, `close` and `coins` are in the imports. -/
noncomputable section
namespace Vrf.Math.Edges
open Classical Finset Common

theorem precision : Precision := precision_of line
theorem given : Given := given_of line
theorem ends : Ends := ends_of line

/-- A short key at category 1 and in the set of section 9. -/
theorem room7 {S N : ℝ} (hN : 0 < N) (h : 1.4167164944 * N ≤ S) (I : ℝ) : away S N I + back S N I ≤ 1 + 1 / 2 ^ 7 := by
  linarith [(abs_le.1 (parity S N I _ (by linarith) hN (by norm_num) h)).2, numbers.1]
/-- A short key at categories 3 and 5. -/
theorem room8 {S N : ℝ} (hN : 0 < N) (h : 1.5603791612 * N ≤ S) (I : ℝ) : away S N I + back S N I ≤ 1 + 1 / 2 ^ 8 := by
  linarith [(abs_le.1 (parity S N I _ (by linarith) hN (by norm_num) h)).2, numbers.2]

/-- A walk on uniform coins by precise rules is close to the exact walk. -/
theorem walkOn_close {G : Type} [AddCommGroup G] {T M : ℕ} [NeZero M] (X : Space G T) {v N μ} (h : X.Moves v N μ) {η : ℝ}
    {r : Fin T → G → Fin M → SignType} (pre : ∀ j y, Precise X.S N μ (X.ip y (v j)) η M (r j y)) (bits y) :
    statDist ((unif (Fin T → Fin M)).map (walkOn v r bits y)) (X.exactWalk v N μ bits y) ≤
      #{j | bits j = true} * (5 * η + 2 / M + 3 * Real.exp (-(575 * N) / (2 * X.S))) := by
  have one : 1 ≤ μ := by have := h.room N; rwa [back, if_neg (by simp), add_sub_cancel] at this
  rw [coins]
  exact close G T v _ _ _ bits y fun j y => precision _ _ _ _ _ _ _ X.pos h.pos one (h.room _) (pre j y)

/-- Witness: the integers with `S = 2`, and the move 1. -/
def toy : Space ℤ 1 where
  S := 2
  ip x y := x * y
  c _ := .id ℤ
  pos := two_pos
  add x y z := by push_cast; ring
  symm x y := mul_comm _ _
  summable := (summable_wt two_pos one_pos 0).congr fun n => by rw [wt]; congr 2; ring
theorem toy_moves : toy.Moves (fun _ => 1) 1 (1 + 1 / 2 ^ 8) :=
  ⟨one_pos, fun _ => by simp [toy], fun i j => by simp [toy, Subsingleton.elim i j], room8 one_pos (by norm_num [toy])⟩
end Vrf.Math.Edges
