import Vrf.Vole.Proof.Quantum.Anew
import Vrf.Vole.Proof.Quantum.LeanPaths
/-! # Correlated trees with derived coins: the simulator answers all hidden entries -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype Function Late
attribute [local implicit_reducible] hashed hashedFaker
theorem derivedPaths : DerivedPaths := fun F _ ζ fine r _ hc => by
  obtain ⟨path, e⟩ : ∃ path, F.fakerAt ζ = ζ.fakerOn (S := F.S) id rfl F.paths.short F.paths.opening path := by cases ζ <;> exact ⟨_, rfl⟩
  have tr {K K'} (e : K = K') : (e ▸ F.tells (ζ.chain (S := F.S) F.R) K) = F.tells _ K' := by subst e; rfl
  refine ⟨F.paths, _, e, LeanForm.paths_ok leanOpens, ?_⟩
  erw [tr e]
  refine ⟨fun m z δ h => ?_, fun m w y _ u o => funext fun z => ?_⟩
  · cases z with
    | node σ p s => exact .inl (Option.ite_none_right_eq_some.1 h).1.1
    | leaf σ i j s => exact .inl (Option.ite_none_right_eq_some.1 h).1.1
    | coins s σ δ' => exact .inr ⟨s, δ', by rw [(Option.ite_none_right_eq_some.1 h).1.1]⟩
    | _ => cases h
  have o : m.o = LeanForm.moved (w ∘ .inl) y := o
  have flip (s i k) : F.S.cut w = s + above F.G m.o i (k + 1) ↔ s = above F.G y i (k + 1) := by
    have (δ s a : Bits F.Head) : δ = s + a ↔ s = δ + a := by
      constructor <;> rintro rfl <;> rw [add_assoc, bits_add_self, add_zero]
    rw [o, ← LeanForm.above_moved (w ∘ .inl) y]; exact this ..
  have hm : (leanHidden F.G (w ∘ .inl) m.c m.o).2 = (leanHidden F.G 0 m.c y).2 := by rw [o]; exact funext (LeanForm.hidden_moved _ _ _)
  cases z with
  | node σ p s =>
    obtain ⟨i, t, p⟩ := p
    simp only [Paths.hid, Ov.or, LeanForm.paths, LeanForm.nodesAt, leafOv, told, LeanForm.tells, coinsOv, Option.or_none]
    rw [hm]; exact (LeanForm.told_ite (flip ..)).symm
  | leaf σ i j s =>
    simp only [Paths.hid, Ov.or, LeanForm.paths, LeanForm.nodesAt, leafOv, told, LeanForm.tells, coinsOv, Option.none_or, Option.or_none]
    exact (LeanForm.told_ite (flip ..)).symm
  | coins s σ δ =>
    have t : (leanHidden F.G (w ∘ .inl) m.c m.o).1 = F.paths.shift (w ∘ .inl) m.c (F.paths.base m.c y u) := by rw [o]; exact LeanForm.top_moved ..
    simp only [Paths.hid, Ov.or, told, LeanForm.tells, coinsOv, coinsAt, leafOv, Pt.coins.injEq, t]
    by_cases a : σ = m.σ ∧ s = (if F.z.binds then some m.x.1 else none)
    · rw [if_pos ⟨a.1, a.2, by rw [hc]⟩, Option.bind_some]
      exact if_congr ⟨fun e => ⟨a.2, a.1, e.symm⟩, fun e => e.2.2.symm⟩ rfl rfl
    · rw [if_neg fun e => a ⟨e.1, e.2.1⟩, if_neg fun e => a ⟨e.2.1, e.1⟩]; rfl
  | _ => rfl
end Vrf.Vole
