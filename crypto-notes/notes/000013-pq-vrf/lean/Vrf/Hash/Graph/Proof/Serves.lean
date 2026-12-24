import Vrf.Core.Statement.Laws
import Vrf.Hash.Secrecy.Statement
import Vrf.Hash.Delay.Main
import Vrf.Hash.Graph.Proof.Layouts
/-! # Theorem 1 on a layout -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Vrf.Core Finset

theorem unpredictable_of (h1 : Laws.HiddenIsUnpredictable) (h2 : Laws.Plays) {X : Type} {S : System X fun _ => Node}
    [Fintype S.Out] [Nonempty S.Out] (c : Nat.card S.Out = 2 ^ 256) {M : S.Sim} {δ ε} (h : Secrecy.Secret M δ ε) :
    Unpredictable S δ ε := fun a => by
  obtain ⟨k1, k2, k3⟩ := h1 _ _ S a
  have k (B) := k1 (fun _ => unif S.Out) (1 / 2 ^ 256) (rom X) B (by positivity) fun _ y => by
    rw [PMF.uniformOfFintype_apply, ← Nat.card_eq_fintype_card, c, ENNReal.toReal_inv, one_div]; norm_num
  refine ⟨fun B n hB => (k B).trans ?_, fun B q d n hB => (k _).trans ?_⟩
  · have := h.tested _ 0 0 (n + a) (Delay.simulates.1 _ _ _ _ _ |>.1 _ _
      (k2 Sum.isLeft B n (fun _ _ => rfl) fun i => by convert hB i using 1; funext x; cases x <;> rfl))
    have := (abs_le.1 this).2
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add, Nat.cast_add] at this
    linarith [mul_one_div (a : ℝ) (2 ^ 256)]
  · obtain ⟨-, l⟩ := (h2 _ _ _ _ _ _ _ _ _).2.2.1 _ _ _ B q d n (k3 B).2 hB
    have := (abs_le.1 (h.tested _ q d n ⟨_, by simpa using (l True).1, (l True).2⟩)).2
    linarith [mul_one_div (a : ℝ) (2 ^ 256)]
theorem card_node : Nat.card Node = 2 ^ 256 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
theorem serves_of (h1 : Laws.HiddenIsUnpredictable) (h2 : Laws.Plays) (h3 : Secrecy.Chain) (h4 : Secrecy.Merkle) : Serves :=
  fun X Msg n => by
  refine ⟨fun ι e s may f l a => ?_, fun e h a b => unpredictable_of h1 h2 card_node (h4 X Msg e h n false a b)⟩
  have u := unpredictable_of h1 h2 card_node (h3 X Msg e s n false _ le_rfl) a
  refine ⟨fun B q hB => (laidOut.2 _ _ _ e s n may f l _ a B).trans (u.1 B q hB), fun B q d c hB => ?_⟩
  exact (laidOut.2 _ _ _ e s n may f l _ a B.shadow).trans (u.2 B q d c hB)
end Vrf.Hash.Graph
