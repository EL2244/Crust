import Vrf.Symmetric.Secret.Proof.Ascon
import Vrf.Symmetric.Ascon.Witness.Constraints
/-! # The games can be won, and the premises hold together -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Function Fintype
open Common hiding right
open scoped ENNReal
variable {G Z W P K Y : Type} {RG : G → Type} {V : Z → Type}

/-- Asks for a challenge at x, hashes the guess y, and compares. -/
def Frame.compare (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (x : F.In) (y : F.Val) : (F.user Γ Y).Tester :=
  fun pk => .ask (.inr (.inr (0, x))) fun a => .ask (.inl (.inr ((pk 0, x), y))) fun b : Y => .ret (a = some b)
/-- If all keys give the value y, one call of H′ tells the output from a draw, and the spy wins with it. -/
def Exposed : Prop := Each fun F _ Γ E => ∀ (Y : Type) (μ : PMF Y) (ε : ℝ≥0∞) x y, (∀ k h, F.fn k h = y) → (∀ b, μ b ≤ ε) → ε ≠ ⊤ →
  1 - ε.toReal ≤ (F.user Γ Y).pseudorandom (beside E (.random fun _ => μ)) (fun _ => μ) (F.compare Γ x y) ∧
    1 - ε.toReal ≤ F.early Γ E ((F.spy Γ μ).run (F.compare Γ x y))
theorem exposed : Exposed := fun G Z W P K RG V F rel Γ E hE Y μ ε x y hy hμ hε => by
  refine (and_iff_left_of_imp fun h => h.trans (outer _ _ _ _ _ _ _ F _ Γ E hE Y μ _)).2 ?_
  have pt (g pk k) : F.pt g pk k x = ((pk, x), y) := by rw [Frame.pt, F.v_eq, hy]
  rw [System.pseudorandom, Qrom.Normal.beside_pr, Qrom.Normal.beside_pr]
  refine sub_le_sub (hE.pr_le (p := pure True) (fun g => ?_) |>.trans' (by rw [Math.pr_pure, if_pos trivial])) (hE.one fun g => ?_)
  · rw [F.test_eq]
    refine le_trans (by simp) (one_le_mean fun k _ => ?_)
    simp only [Frame.compare, lawWith, mean_bind, F.test_true, F.test_hash, pt, Frame.look, update_self, Option.elim_some, mean_pure]
    exact one_le_mean fun b _ => (ind_pos ⟨trivial, by
      rintro e (rfl | ⟨⟨⟩⟩); exact ⟨fun ⟨_, a, o⟩ => by obtain rfl := List.suffix_nil.1 a; simp at o, by simp⟩⟩).ge
  · rw [Math.fixed_pr, F.test_eq]
    refine ENNReal.toReal_mono hε (mean_le _ fun k _ => ?_)
    simp only [Frame.compare, lawWith, mean_bind, F.test_false, F.test_hash, pt, Frame.look, update_self, Option.elim_some, Option.elim_none, mean_pure]
    exact mean_le _ fun b _ => (mean_mono _ fun a _ => ind_mono fun h => Option.some.inj h.1).trans ((mean_ind_eq μ b).trans_le (hμ b))
/-- A guess counts if it came before the proof, and not if it came after. -/
def EarlyPins : Prop := EachFrame fun F _ Γ => ∀ x y π,
  F.Early Γ [] [⟨.act (.inl x), (y, π)⟩, ⟨.act (.inr (x, y)), ()⟩] ∧ ¬ F.Early Γ [(x, y)] [⟨.act (.inr (x, y)), ()⟩, ⟨.act (.inl x), (y, π)⟩] ∧
    ¬ F.Early Γ [] [⟨.act (.inr (x, y)), ()⟩]
theorem earlyPins : EarlyPins := fun _ _ _ _ _ _ _ F _ Γ x y π => by
  refine ⟨⟨x, y, [], List.suffix_cons .., by simp, .inr ⟨π, List.mem_cons_self⟩⟩, fun ⟨_, _, l, a, b, _⟩ => ?_, fun ⟨_, _, l, _, _, c⟩ => by simp at c⟩
  rcases List.suffix_cons_iff.1 a with e | e
  · cases e; exact b _ List.mem_cons_self
  · rcases List.suffix_cons_iff.1 e with e | e
    · cases e
    · simp at e

namespace AsconVrf
/-- The premises hold at each of the crate's sets, and at the recommended set with hashed trees. -/
def SecretPremises : Prop :=
  (∀ s ∈ [(9, 112, 136), (14, 117, 152), (7, 109, 136)], ∃ u : Setting, u.b = s.2.1 ∧ u.Crate ∧ u.Wired ∧ Finite u.Lane) ∧
  ∃ s : Vole.Sizes, Nonempty s.Sent ∧ (Vole.Crt.even 9 112).Exact ∧ card s.Salt = 2 ^ 256 ∧ card s.D = 2 ^ 256 ∧
    card (Vole.Crt.even 9 112).Chal = 2 ^ 112 ∧ s.counters = 2 ^ 32 ∧ s.num = 2 ^ (112 - 64) / 9 ∧ s.den = 2 ^ 64
theorem secretPremises : SecretPremises := by
  let z : Vole.Sizes :=
    { Salt := Vole.Bits (Fin 256), Sent := Unit, Key := Unit, D := Vole.Bits (Fin 256),
      binds := false, covers := true, counters := 2 ^ 32, num := 2 ^ (112 - 64) / 9, den := 2 ^ 64 }
  refine ⟨fun s hs => ?_, z, ⟨()⟩, (Vole.Crt.exact_sets (9, 112) (by decide)).1,
    by simp [z], by simp [z], Nat.card_eq_fintype_card.symm.trans (Vole.Crt.exact_sets (9, 112) (by decide)).2.2.1, rfl, rfl, rfl⟩
  obtain ⟨u, a, b, c⟩ := wired_exists s hs
  exact ⟨{ u with Lane := Set.range (uncurry u.lane), lane := fun f r => ⟨_, (f, r), rfl⟩ }, a, b,
    ⟨c.eno, c.few, c.sno, fun f f' e => c.lane (funext fun r => congrArg Subtype.val (congrFun e r))⟩, inferInstance⟩
end AsconVrf
end Vrf.Symmetric
