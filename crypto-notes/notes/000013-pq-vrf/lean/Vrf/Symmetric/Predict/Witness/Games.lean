import Vrf.Symmetric.Predict.Statement
import Vrf.Symmetric.Ideal.Witness.Games
import Vrf.Math.Tables
/-! # The game of prediction can be won, and a requested value does not count -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Predict
open Common hiding right
open Classical Vrf.Core Qrom Function Vole
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K)

/-- A test that gives the key away. -/
def leak (o : Option (M.Key × Unit)) (_ : Unit) : Option M.Key := o.map (·.1)
def told (x : M.In) : (M.probed (leak M)).Player (List (M.In × M.X)) := fun pk =>
  .ask (.inr (.peek (.inl ()))) fun k => .ask (.inl (.inl (.inl (M.inputAt pk x)))) fun v =>
    .ask (.inl (.inr (true, M.block _ v + M.inn (k.getD 0)))) fun y : M.X => .ret [(x, y + M.out (k.getD 0))]
def asked (x : M.In) : (M.probed (leak M)).Player (List (M.In × M.X)) := fun _ =>
  .ask (.inr (.output x)) fun y => .ret [(x, y.getD 0)]
/-- Without the bound on shares the claim fails, with two calls. A value that was requested is no prediction. -/
def Pins : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) ν (E : Env G RG) x, Whole E →
  let S := M.probed (leak M)
  S.chance (M.world ν E) (S.predicts 1) (told M x) = 1 ∧ (∀ pk, Counted S.mark Mode.onP 1 0 0 2 (told M x pk)) ∧
    S.chance (M.world ν E) (S.predicts 1) (asked M x) = 0
theorem pins : Pins := fun Z G K V RG M ν E x hE => by
  refine ⟨(Witness.world_pr M hE _ (.pure True) fun g P => ?_).trans (by simp),
    fun pk => (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, (Witness.world_pr M hE _ (.pure False) fun g P => ?_).trans (by simp)⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, mean_pure, ind_true]
    rw [mean_fixed]
    refine (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_pos (Or.inl ⟨⟨fun ⟨_, _, h⟩ => h, by simp⟩, rfl⟩))).trans (mean_const _ _)
  · exact ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, mean_pure, ind_false]
    rw [mean_fixed]
    exact (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_neg fun h => h.elim (fun h => h.1.2 _ (.head _)) id)).trans (mean_const _ _)
end Vrf.Symmetric.Ideal.Predict
