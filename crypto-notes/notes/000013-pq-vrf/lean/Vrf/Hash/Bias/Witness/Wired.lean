import Vrf.Hash.Bias.Witness.Main
/-! # Pin: the bounds on bias hold all their parts -/
noncomputable section
namespace Vrf.Hash.Bias.Witness
open Classical Common Quantum Vrf.Core
/-- `Bounds` holds both halves of the three bounds, which `Broken` tests one by one. -/
def Joint : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (S : Verifier X fun _ => Y) [Fintype S.In] [Fintype S.Out] [Nonempty S.Out] v c,
  Bounds S v c ↔ ∀ b, Lists S v c (half b) ∧ Accounts S v c (half b) ∧ Unbiased S v c (half b)
theorem wired : Joint := fun _ _ _ _ S _ _ _ v c => ⟨fun h b => by
    cases b
    · exact ⟨fun k W ε a b => (h.1 k W ε a b).1, fun A _ x y t k W ε a b => (h.2.1 A x y t k W ε a b).1,
        fun m N χ w μ a b => (h.2.2 m N χ w μ a b).1⟩
    · exact ⟨fun k W ε a b => (h.1 k W ε a b).2, fun A _ x y t k W ε a b => (h.2.1 A x y t k W ε a b).2,
        fun m N χ w μ a b => (h.2.2 m N χ w μ a b).2⟩,
  fun h => ⟨fun k W ε a b => ⟨(h false).1 k W ε a b, (h true).1 k W ε a b⟩,
    fun A _ x y t k W ε a b => ⟨(h false).2.1 A x y t k W ε a b, (h true).2.1 A x y t k W ε a b⟩,
    fun m N χ w μ a b => ⟨(h false).2.2 m N χ w μ a b, (h true).2.2 m N χ w μ a b⟩⟩⟩
end Vrf.Hash.Bias.Witness
