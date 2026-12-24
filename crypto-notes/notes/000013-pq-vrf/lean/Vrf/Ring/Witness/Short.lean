import Vrf.Ring.Statement.Point
import Vrf.Ring.Proof.ComColl
import Vrf.Ring.Proof.Prf
/-! # Too short a value loses the committing game -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal

/-- Makes one call and names two keys at the label `a`. -/
def pigeon {W : Ideal.World} {K A : Type} (z : W.Z) (a : A) (p : W.R z → K × K) : Prog W.Z W.R (Option (A × K × K)) :=
  .ask z fun h => .ret (some (a, p h))
theorem pigeon_wins {W : Ideal.World} {K A V : Type} {F : Fn W K A V} (L : Labeller F) (z : W.Z) (a : A) (p : W.R z → K × K)
    (h : ∀ ω, (p (W.g ω z)).1 ≠ (p (W.g ω z)).2 ∧ (F (p (W.g ω z)).1 a).val ω = (F (p (W.g ω z)).2 a).val ω) :
    com L (collToCom F (pigeon z a p)) = 1 := by
  refine le_antisymm (W.pr_le_one _) (le_trans (le_of_eq ?_) (collLeCom _ _ _ _ F L _))
  rw [coll, World.pr_eq, mean_congr _ (g' := fun _ => 1) fun ω _ => ?_, mean_const, ENNReal.toReal_one]
  exact (mean_pure _ _).trans (ind_pos ⟨a, _, _, rfl, h ω⟩)

/-- With fewer values than keys, three calls beat every labeller. -/
theorem short_loses (W₀ : Ideal.World) {A D K V : Type} [Fintype A] [Fintype D] [Nonempty D] [Fintype K] [Fintype V]
    (f : A → K → D → V) (h : Fintype.card V < Fintype.card K) (a : A) :
    ∃ B : ComAdv (hashed W₀ A D) K A V, B.Calls firstOr 3 ∧ ∀ L : Labeller (atPoint f), com L B = 1 := by
  choose k k' ne e using fun d => Fintype.exists_ne_map_eq_of_card_lt (f a · d) h
  exact ⟨collToCom (atPoint f) (pigeon (W := hashed W₀ A D) (.inl a) a fun d => (k d, k' d)),
    ⟨show 1 ≤ 3 by decide, fun _ => ⟨show 1 ≤ 2 by decide, fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩,
    fun L => pigeon_wins L _ _ _ fun _ => ⟨ne _, e _⟩⟩
end Vrf.Ring.Witness
