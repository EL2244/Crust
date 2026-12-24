import Validator.OuterCodes
/-! The four shapes, by the kernel. -/
namespace ReadStatement
open RecursiveVerifier RecursiveGate
def Fit (w : Shw) (c : ℕ) : Prop := let s := w.s; (w.okU ∧ SzU w) ∧ (0 < s.k0 ∧ s.R ≤ 2 ^ s.k0 ∧ s.R + s.ns ≤ 118 ∧ w.l0.k = 2 ^ (8 - s.k0) * (c + s.zb)) ∧ (segAt w w.ls.length < 256 ∧ 3 * qU w < 2048) ∧
  ∀ l ≤ w.ls.length, let n := lv w l; n.t * 2 ^ n.d ≤ 2 ^ 24 ∧ n.L ≤ 2 ^ 30 ∧ rw w l * n.k ≤ 2 ^ 30 ∧ rw w l ≤ 2 ^ 12
instance (w c) : Decidable (Fit w c) := by unfold Fit; dsimp only; infer_instance
theorem fitStd : ∀ i ∈ [65, 16, 18, 5], Fit (shw i) (capR i) ∧ (Sx.un (shOf (shapeE i))).isSome ∧ (shOf (shapeE i)).isRight = decide ((shw i).s.k0 = 7) := by decide +kernel
theorem fit (i) : Fit (shw i) (capR i) ∧ Sx.un (shOf (shapeE i)) = some (shw i) ∧ (shOf (shapeE i)).isRight = decide ((shw i).s.k0 = 7) := by
  obtain ⟨j, m, e⟩ : ∃ j ∈ [65, 16, 18, 5], shapeE i = shapeE j := by unfold shapeE; split_ifs; exacts [⟨65, by decide, rfl⟩, ⟨16, by decide, rfl⟩, ⟨18, by decide, rfl⟩, ⟨5, by decide, rfl⟩]
  have := fitStd j m; unfold shw capR at *; rw [e]; exact ⟨this.1, by obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 this.2.1; rw [h]; rfl, this.2.2⟩
end ReadStatement
