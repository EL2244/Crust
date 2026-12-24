import Vrf.Symmetric.ManyIdeal.Proof.Ascon
import Vrf.Symmetric.Ideal.Witness.Games
import Common.Tools.GaussTail
/-! # The games for many owners can be won, and the premises hold together -/
noncomputable section
namespace Vrf.Symmetric.Ideal.Many.Witness
open Common hiding right
open Classical Vrf.Core Qrom Function Vole
variable {Z G K : Type} {V : Z → Type} {RG : G → Type} (M : Mode V RG K) (m : ℕ)

/-- Asks owner i for one value, inverts P on it, and lists the offset that the input shows under the name j. -/
def invert (i j : Fin m) (x : M.In) : (M.keyed.crowd m).values.guessing.Player (List (Fin m × K)) := fun pk =>
  .ask (.inr (.output (i, x))) fun y => .ask (.inl (.inr (false, y.getD 0))) fun a : M.X =>
    .ask (.inl (.inl (.inl (M.inputAt (pk i) x)))) fun v => .ret [(j, M.offset (invFun M.inn (a - M.block _ v)))]
/-- With no key added at the end, one value and one inverse call give the offset of any owner. -/
def Unmasked : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) ν (E : Env G RG) m i x, M.Ok ν → Whole E →
  M.out = 0 → M.keyed.listingAny m (M.world ν E) (invert M m i i x) = 1 ∧ Mode.BudgetAny (invert M m i i x) 0 0 1 0 0 2 1
/-- One test of a guess at an owner's offset tells the games apart with the chance that the guess is right, for each m. -/
def Probed : Prop := ∀ (Z G K : Type) (V : Z → Type) (RG : G → Type) (M : Mode V RG K) ν (E : Env G RG) m i g, Whole E →
  M.keyed.tellingAny m (M.world ν E) (unif _) (unif _) (fun _ => .ask (.inr (.peek (i, g))) fun r => .ret r.isSome) =
    mass (unif M.Key) {k | M.offset k = g}
/-- The Ascon mode meets the premises. -/
def Meets : Prop := ∀ (In Z : Type) (V : Z → Type), let M := AsconVrf.mode (V := V) AsconVrf.direct In (·.elim)
  M.Ok (AsconVrf.law _ In) ∧ M.Apart ∧ M.LoadAny 3 2 3 2 AsconVrf.loadAny ∧ M.Guess (1 / 2 ^ 128)
/-- A turn acts on the output of the permutation, before lam is added, and the load on outputs undoes it. -/
def Turned : Prop := ∀ (X S : Type) [Fintype X] [AddCommGroup X] (c : Keyed.Req (fun _ : Unit => X) S) P s,
  Keyed.host (T := Empty) (U := fun _ => Unit) (RG := fun _ : Empty => Unit) (fun _ _ => ()) true P s (.keyed 1 fun _ => c) [] =
    pure (fun _ => c.turn s (P () (c.z s)) + c.lam s, [⟨c, c.turn s (P () (c.z s)) + c.lam s⟩]) ∧
  ∀ ν y b, Keyed.loadOut ν [⟨c, y⟩] b = (ν.map (fun s => ⟨(), (c.turn s).symm (y - c.lam s)⟩) b).toReal

theorem unmasked : Unmasked := fun Z G K V RG M ν E m i x ok hE h => by
  refine ⟨(Ideal.Witness.world_pr M hE _ (.pure True) fun g P => ?_).trans (by simp), (plays _ _ _ _ _ _ _ _ _ _).2.2.1 _ fun pk => ?_,
    fun pk => (Counted.classical ?_).mono zero_le_one le_rfl le_rfl le_rfl, fun pk => ?_⟩
  · simp only [System.game, Quantum.Code.run, bind_map_left, mean_pure, ind_true]
    rw [mean_fixed]
    refine (mean_congr _ fun y _ => (mean_pure _ _).trans (ind_pos (Or.inl ⟨i, ?_⟩))).trans (mean_const _ _)
    simp [h, both, join, leftInverse_invFun ok.inn _]
  · exact ⟨le_rfl.trans (Nat.zero_le _), fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  · exact ⟨one_le_two, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Bool.toNat_le _, fun _ => trivial⟩⟩⟩
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem probed : Probed := fun Z G K V RG M ν E m i g hE => by
  let B : (M.keyed.testedAny m).Player Prop := fun _ => .ask (.inr (.peek (i, g))) fun r => .ret r.isSome
  have r : (M.keyed.testedAny m).real (M.world ν E) B = ((unif M.Key).map (M.offset · = g) True).toReal :=
    Ideal.Witness.world_pr M hE _ _ fun t P => by
      simp only [System.bare, Quantum.Code.run, bind_map_left, mean_map]
      rw [← Ideal.Witness.keygen_mean M t P, mean_fixed, Math.fixed_each, ← Gauss.mean_each_coord (fun _ => fixed _ M.keyed.keygen) i]
      refine congrArg _ (funext fun y => (mean_pure _ _).trans (ind_congr ?_))
      show (if g = M.offset (y i).2 then some (y i).2 else none).isSome = true ↔ M.offset (y i).2 = g
      by_cases c : g = M.offset (y i).2
      · rw [if_pos c]; exact iff_of_true rfl c.symm
      · rw [if_neg c]; exact iff_of_false (by simp) (Ne.symm c)
  have i : (M.world ν E).Pr (((M.keyed.blankAny m (unif _)).game fun _ => unif M.X).run B ()) = (PMF.pure False True).toReal :=
    Ideal.Witness.world_pr M hE _ _ fun t P => by
      rw [mean_pure, ind_false]
      exact le_zero_iff.1 ((mean_bind _ _ _).le.trans (mean_le _ fun pk _ => (mean_pure _ _).le.trans (ind_neg (by simp)).le))
  rw [Keyed.tellingAny, System.Sim.delta, r, i, ← mean_ind_true, mean_map, mean_ind]
  simp [mass]
theorem meets : Meets := fun In _ _ =>
  ⟨AsconVrf.mode_ok In (·.elim) (fun _ => trivial) fun _ => trivial, AsconVrf.mode_apart In, AsconVrf.loadsAny In, (AsconVrf.loads In).2⟩
theorem turned : Turned := fun _ _ _ _ _ _ _ => ⟨rfl, fun _ _ _ => add_zero _⟩
end Vrf.Symmetric.Ideal.Many.Witness
