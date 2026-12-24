import Vrf.Ring.Proof.SharedTwins
import Vrf.Ring.Proof.Paths.Listed
/-! # Witnesses and controls for the Ascon ring VRF in the shared games -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Vole
variable (X M : Type) [Fintype X] (W₀ : Ideal.World)
/-- The lists, the true output and the default forgery of the headline exist. -/
theorem coded_listed (S : Setup) [NeZero S.N] (ℓ : S.Lanes) : let R := S.coded ℓ X M W₀
    (∃ L : R.Listed, L.ring = (table _ Block S.N).spelled ∧ ∀ o l v, (L.path l v).prog.Calls o 0) ∧ (∀ k a, NoDraw (R.F k a).prog) ∧
    (Nonempty X → Nonempty M → 0 < S.z.counters → ∀ U, Nonempty (R.Forgery U)) := by
  intro R
  haveI : Nonempty R.T.Path := ⟨(0 : Fin S.N)⟩
  refine ⟨⟨Scheme.listed R (named _ Block S.N), rfl, fun o l v => ?_⟩, fun _ _ _ => trivial, fun ⟨x⟩ ⟨m⟩ h U =>
    ⟨.ring (0 : Fin S.N → Block) x m 0 ⟨Classical.arbitrary S.z.Sent, 0, 0, ([] : List S.Seed), fun _ => default,
      (), 0, (), fun _ => (), 0, 0, ⟨0, h⟩⟩⟩⟩
  simp only [Scheme.listed]; cases (table _ Block S.N).spelled l <;> trivial
/-- A rule that forgets the order gives a ring two names, and then two lists have one root for sure. -/
theorem two_names : let ring : List Bool → Option (Fin 1 → Bool) := fun _ => some fun _ => true
    ¬ OneName ring ∧ (table .none Bool 1).twins ring (pure ([true], [[true, true]])) = 1 := by
  intro ring
  refine ⟨fun h => List.cons_ne_nil _ _ (h [true] [] _ rfl rfl), ?_⟩
  refine (twins_mean (table .none Bool 1) ring _).trans ?_
  rw [mean_pure]
  erw [mean_pure]
  rw [ind_pos ⟨_, .head _, nofun, _, rfl, _, rfl, rfl⟩]; rfl
/-- The simulator does call the outer hash. -/
theorem not_still_zero {W : Ideal.World} {K V Y : Type} [Fintype K] [Nonempty K] [Fintype V] [Nonempty V] [Fintype Y] [Nonempty Y]
    (S : Scheme W K X M V) (L : S.Listed) (U : ℕ) (x : X) : ¬ (L.blind Y U).Still (unif Y) 0 := fun h => by
  obtain ⟨f, p, e⟩ := h (.inl (.inr (x, Classical.arbitrary V))) (fun _ => Classical.arbitrary V, S.Γ.start, []) rfl
  cases f
  · cases e
  · exact p
  · exact lt_irrefl _ p.2.1
end Vrf.Ring.Witness
