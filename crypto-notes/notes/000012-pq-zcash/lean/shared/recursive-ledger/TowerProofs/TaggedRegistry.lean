import TowerProofs.ModelParameters
import TowerProofs.TaggedNodeWeights
/-! The constructed family of formats is tagged. -/
namespace TowerProofs.SlotProgramsModel.ModelParams
open TowerProofs.BlakeCipher
theorem nf_tagged {n} (fd : Fin (n + 1) → Q × Q) (h) {X} (ix : X → Fin (n + 1)) (hx ro tbl) (one : ∀ x l r, tbl x l = .inr r → l = 1) : (nf fd h ix hx ro tbl).Tagged rdOf where
  tg _ _ _ := id
  tk _ _ _ _ _ _ _ _ a b := by
    have := Tag.ky_inj (by obtain ⟨_, _, _, -⟩ := a; obtain ⟨_, _, _, -⟩ := b; omega) (add_left_cancel (d2_inj (a.2.2.2.symm.trans b.2.2.2)).2)
    obtain ⟨_, _, _, -⟩ := a; obtain ⟨_, _, _, -⟩ := b; omega
  one _ _ _ _ a b := (one _ _ _ a).trans (one _ _ _ b).symm
/-- a table of kinds in which only number 1 is a digest chain -/
def tb1 (rk : ℕ) (dp : ℕ → ℕ) (l : ℕ) : ℕ ⊕ ℕ := if l = 1 then .inr rk else .inl (dp l)
theorem tb1_one {rk dp l r} (h : tb1 rk dp l = .inr r) : l = 1 := by_contra fun n => by rw [tb1, if_neg n] at h; cases h
#print axioms nf_tagged
end TowerProofs.SlotProgramsModel.ModelParams
