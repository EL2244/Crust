import SymmetricActions.Protocol.Run
import SymmetricActions.Protocol.Hybrid

/-! # The first gadget (Lemma 8.13)

Take a sharing of 1 for the premise. A request made from its deck is real. Turning its cards one at a time into those of the
zero sharing gives an empty request, which hides Alice's secret. So whoever predicts Bob's guess tells apart the two sides of a
claim at which the sharing is not zero. Thanks to the property (relay), nothing else about the first gadget matters. -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity

variable {n m : ℕ} {I X : Type} [MulAction (Perm (Fin n)) X] [Fintype I] [DecidableEq I] [Coded I]

/-- The coins of one run: Alice's secret, Bob's strategy, and their coins for the gadgets. -/
abbrev RunCoins (n : ℕ) (I : Type) (m : ℕ) : Type := F2 × Strategy m × GadgetCoins n I m

namespace Program
variable (P : Program n I m) (x : X)

/-- The run that stops after gadget 0, whose request is made from a deck that shows the given sides, with a challenge at the
place `k`. -/
def challenged (sides : Leaf n I × F2 → F2) (k : Leaf n I × F2) (a : F2) (challenge : Card n X) :
    GadgetCoins n I m → Transcript n I m X :=
  P.relayed x a 0 0 (Function.update (fun k => face x (P.premise.claim k.1) (sides k)) k challenge)

/-- The sides for the sharing `c` at the places `T`, and for the zero sharing elsewhere. -/
def _root_.SymmetricActions.Cards.mixedSides (c : Leaf n I → F2) (T : Finset (Leaf n I × F2)) (k : Leaf n I × F2) : F2 :=
  (if k ∈ T then c k.1 else 0) + k.2

/-- If `f` cannot tell the two sides of any challenge apart, it has little correlation with Bob's guess. -/
theorem Valid.correlation_le {P : Program n I m} (valid : P.Valid) (x : X) {c : Leaf n I → F2} (hc : P.premise.IsSharing 1 c)
    (f : Transcript n I m X → ℝ) {γ : ℝ}
    (blind : ∀ k a,
      let accepts (b : F2) := (unif (Perm (Fin n))).ex fun g => (unif _).ex fun ω =>
        f (P.challenged x (mixedSides c (earlier k)) k a (shuffle g (face x (P.premise.claim k.1) b)) ω)
      |accepts (c k.1 + k.2) - accepts k.2| ≤ γ) :
    |(unif (RunCoins n I m)).ex fun o => bitSign (guess o.2.1 o.1) * f (P.run x o.1 o.2.1 o.2.2)| ≤
      Fintype.card (Leaf n I × F2) * γ := by
  let deck (T : Finset (Leaf n I × F2)) : Deck n I X := fun k => face x (P.premise.claim k.1) (mixedSides c T k)
  let F (a : F2) (deck : Deck n I X) := (unif _).ex fun ω => f (P.relayed x a 0 0 deck ω)
  have alike (a) {deck deck' : Deck n I X} (h : ∀ k, Alike (deck k) (deck' k)) : F a deck = F a deck' :=
    P.ex_relayed_congr x a (deck := fun _ => deck) (fun _ _ => rfl) (fun _ => (P.gadget 0).ex_relay_alike x h) f
  have close (a) : |((unif _).ex fun ω => f (P.dealt x a (upTo 0) ω)) - (unif _).ex fun ω => f (P.dealt x 0 0 ω)| ≤
      Fintype.card (Leaf n I × F2) * γ := by
    have real : F a (deck .univ) = _ := valid.ex_relayed x a (deck := fun _ => deck _) (fun _ _ => rfl)
      (fun _ => ⟨c, hc, fun k => by simpa [deck, mixedSides] using .refl _⟩) f
    have empty : F a (deck ∅) = _ := valid.ex_relayed x a (deck := fun _ => deck _) (fun _ _ => rfl)
      (fun _ => ⟨0, Line.isSharing_zero _, fun k => by simpa [deck, mixedSides, Line.deal] using .refl _⟩) f
    rw [show Function.update (0 : Fin (m + 1) → F2) 0 1 = upTo 0 from funext fun i => by
      simp [Function.update_apply, upTo, Fin.ext_iff, -Fin.val_eq_zero_iff]] at real
    rw [show Function.update (0 : Fin (m + 1) → F2) 0 0 = 0 from Function.update_eq_self .., valid.ex_dealt_zero] at empty
    rw [← real, ← empty]
    refine hybrid (fun T => F a (deck T)) fun k => le_of_eq_of_le (congrArg₂ (|· - ·|) ?_ ?_) (blind k a) <;>
      refine (Law.ex_const _ _).symm.trans (Law.ex_congr _ fun g => alike a fun k' => ?_) <;>
      by_cases h : k' = k <;> simp [deck, mixedSides, h, (alike_shuffle _ _).symm, Alike.refl]
  rw [ex_unif_pair]
  simp only [ex_unif_pair (Ξ := Strategy m), Law.ex_const_mul, valid.cancellation]
  rw [Law.ex_div_const, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * m + 1)]
  refine (div_le_self (abs_nonneg _) (le_add_of_nonneg_left (by positivity))).trans ?_
  simp only [ex_unif_F2, bitSign_zero, bitSign_one, abs_le] at close ⊢
  constructor <;> linarith [(close 0).1, (close 0).2, (close 1).1, (close 1).2]

end Program
end SymmetricActions.Cards
