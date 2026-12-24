import HiddenChildCommitment.ChildOracleProof
import ServiceChild.ChildOracleValues
/-! The child's oracle proof at the built field and shape, safe given MCA. -/
namespace CompiledCircuits.IndexedVerifierText
open TowerField TowerProofs Classical Finset IP AgreeCount OracleLayers
open TowerProofs.CellExtract
variable (R : RlS FF (List K)) (l : List Sh) (s : Sh) (n jm mi : ℕ)
noncomputable def VS : IOP (List K) Cell (List K) (List K) := R.V dE chE fun x => top ptE dE chE (l.map fun u => AgreeCount.lv u (dec3 u.nr) (rpM jm (x.getD mi 0) u)) (L0 s n jm mi x) 0 TF
/-- a table near the first tree meets the rows -/
def NearS (U : List (Tab (List K))) (x : List K) : Prop := ∃ u ∈ U[0]?, ∃ f, (L0 s n jm mi x).Cand ptE s.R ((L0 s n jm mi x).orc [u] 0) f ∧ R.Rows x (R.W f)
variable {R l s} (h : R.Num) (k : R.cd = cd ∧ s.m + s.R = 10 + R.o ∧ R.o ≤ 20) (c : cert l s) (m : ∀ u ∈ s :: l, MCA ptE (u.t * 2 ^ u.d) u.k u.a u.B)
include h k c m
/-- safety given MCA -/
theorem VS_safe : (VS R l s n jm mi).Safe (1 / 2 ^ 140) (NearS R s n jm mi) [] := by
  have o : ∀ x u, ∃ P : Finset (ℕ → FF), #P ≤ s.L ∧ ∀ f, f ∈ P ↔ (L0 s n jm mi x).Cand ptE s.R ((L0 s n jm mi x).orc [u] 0) f := fun x u => by
    have := chain_ok (rpM jm (x.getD mi 0)) l s (dec0 n) c m; cases l <;> exact AgreeCount.Lv.list this.2.1 this.1 _ _
  choose P p1 p2 using o
  have j : s.L ≤ 2 ^ 20 := by cases l <;> exact c.1.1.trans (by norm_num)
  refine IOP.Safe.mono le_rfl (fun _ x _ ⟨u, a, f, b, r⟩ => ⟨u, a, f, (p2 x u f).1 b, r⟩) (RlS.V_safe dE h (δ := 1 / 2 ^ 160) (L := 2 ^ 20) (ch_le ?_)
    (by norm_num) (by positivity) P (fun x u => (p1 x u).trans j) fun x u ez wt v y => pcs_safe _ dE c m rfl fun f b => by rw [k.2.1, ← k.1]; exact y f ((p2 x u f).2 b))
  rw [card_FF, div_le_iff₀ (by positivity)]
  exact (Nat.cast_le.2 (Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right two_pos (show R.o + 9 ≤ 29 by omega)))).trans (by norm_num)
end CompiledCircuits.IndexedVerifierText
