import Vrf.Symmetric.ManyPredict.Statement
import Vrf.Symmetric.Ideal.Witness.Games
import Vrf.Math.Tables
/-! # The game of prediction can be won, and a guess counts for its own owner alone -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many.Predict
open Common hiding right
open Classical Vrf.Core Qrom Function Vole
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K)

/-- A test that gives the key of the second owner away. -/
def leak (o : Option ((Fin 2 → M.Key) × Unit)) (_ : Unit) : Option M.Key := o.map (·.1 1)
abbrev pair := probedBy (M.keyed.crowd 2) (leak M)
def told (x : M.In) : (pair M).Player (List ((Fin 2 × M.In) × M.X)) := fun pk =>
  .ask (.inr (.peek (.inl ()))) fun k => .ask (.inl (.inl (.inl (M.inputAt (pk 1) x)))) fun v =>
    .ask (.inl (.inr (true, M.block _ v + M.inn (k.getD 0)))) fun y : M.X => .ret [((1, x), y + M.out (k.getD 0))]
def asked (x : M.In) : (pair M).Player (List ((Fin 2 × M.In) × M.X)) := fun _ => .ask (.inr (.output (1, x))) fun y => .ret [((1, x), y.getD 0)]
/-- Without the bound on shares the claim fails, with two calls. A value that was requested is no prediction, and a request to
one owner leaves the other's value fresh. -/
def Pins : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) ν (E : Env G RG) x, Whole E → let S := pair M
  S.chance (M.world ν E) (S.predicts 1) (told M x) = 1 ∧ (∀ pk, Law.Calls Mode.onP (told M x pk) 2) ∧
    S.chance (M.world ν E) (S.predicts 1) (asked M x) = 0 ∧ ∀ y, System.Fresh (S := S) [⟨.output (1, x), y⟩] (0, x)
theorem pins : Pins := fun Z G K V RG M ν E x hE => by
  refine ⟨(Witness.world_pr M hE _ (.pure True) fun g P => ?_).trans (by simp), fun pk => ?_,
    (Witness.world_pr M hE _ (.pure False) fun g P => ?_).trans (by simp), fun y => ⟨fun ⟨_, _, h⟩ => h, by simp⟩⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, mean_pure, ind_true]
    rw [mean_fixed]
    refine (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_pos (Or.inl ⟨⟨fun ⟨_, _, h⟩ => h, by simp⟩, rfl⟩))).trans (mean_const _ _)
  · exact ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, mean_pure, ind_false]
    rw [mean_fixed]
    exact (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_neg fun h => h.elim (fun h => h.1.2 _ (.head _)) id)).trans (mean_const _ _)
end Vrf.Symmetric.Ideal.Many.Predict
