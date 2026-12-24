import DeterminantPCP.Definitions
import Shared.Complexity.Classes.Amplification
import Shared.Complexity.Classes.Witness
import Shared.Complexity.PolyTime.Calculus.Matrix

/-!
# PCP(log n, 1) ⊆ NP

The verifier can reach only polynomially many places, and its coins have polynomially many outcomes. So that part of the
proof is a witness, which is checked by trying all the outcomes.
-/

namespace DeterminantPCP

open Complexity

theorem PCP_subset_NP : PCP ⊆ NP := by
  rintro L ⟨places, accepts, c, places_time, accepts_time, -, spec⟩
  let m (x : List Bool) := c * x.length.log2 + c
  have m_time : PTime enc m := by unfold m; polytime
  have outcomes : Listed enc fun x => Fin (m x) → Bool := .words m_time <|
    ((PBound.two_pow_of_le_log (n := List.length) (PTime.pbound (by polytime)) c fun _ => le_rfl).mul
      (.const (2 ^ c))).of_le fun x => (pow_add ..).le
  let length (x : List Bool) := ∑ r : Fin (m x) → Bool, (places (x, List.ofFn r)).sum + 1
  have reach (x) (r : Fin (m x) → Bool) (p) (hp : p ∈ places (x, List.ofFn r)) : p < length x :=
    Nat.lt_succ_of_le <| (List.single_le_sum (by simp) p hp).trans <|
      Finset.single_le_sum (f := fun r : Fin (m x) → Bool => (places (x, List.ofFn r)).sum) (by simp) (Finset.mem_univ r)
  let Passes (x : List Bool) (π : ℕ → Bool) :=
    ∀ r : Fin (m x) → Bool, accepts (x, List.ofFn r, (places (x, List.ofFn r)).map π)
  have member (x) : x ∈ L ↔ ∃ π, Passes x π := by
    obtain ⟨complete, sound⟩ := spec x
    simp only [coinProb_eq_pr] at complete sound
    refine ⟨fun yes => (complete yes).imp fun π one r => Law.pr_eq_one_iff.1 one r (mem_support_unif r), ?_⟩
    rintro ⟨π, passes⟩
    by_contra no
    exact absurd ((Law.pr_eq_one _ passes).symm.trans_le (sound no π)) (by norm_num)
  have witnessed : PIn enc (fun x => ∃ w : List Bool, w.length ≤ length x ∧ Passes x (w.getD · false)) NP :=
    PIn.exists_length_le (C := P) (q := fun x w => Passes x (w.getD · false)) (by unfold length; polytime)
      (PDec.pIn (by unfold Passes; polytime))
  refine mem_iff_pIn.2 (witnessed.congr fun x =>
    (member x).trans ⟨fun ⟨π, passes⟩ => ?_, fun ⟨_, _, passes⟩ => ⟨_, passes⟩⟩)
  refine ⟨(List.range (length x)).map π, by simp, fun r => ?_⟩
  rw [List.map_congr_left (g := π) fun p hp => by simp [reach x r p hp]]
  exact passes r

end DeterminantPCP
