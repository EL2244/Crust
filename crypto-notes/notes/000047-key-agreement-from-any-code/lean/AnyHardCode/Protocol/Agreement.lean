import AnyHardCode.Calculus.Time
import AnyHardCode.Protocol.FromDerivation
import AnyHardCode.Protocol.RunningTime
import Shared.Cryptography.OneWay.Losses

/-! # A refutation and an attempt give a bit agreement -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

namespace Stairs
variable {α : Type} {e : α → Tree} {F : α → Type} [∀ a, Field (F a)] [∀ a, Fintype (F a)] [∀ a, Coded (F a)]
  {A B : ∀ a, Line (F a)}

theorem ptime_transfer {h : ∀ a, A a = B a} {y : ∀ a, (A a).Data} (hy : PTime e y) : PTime e fun a => transfer (h a) (y a) :=
  PTree.congr hy fun _ => enc_transfer ..

variable {d : ∀ a, A a ⊢ Line.clear (F a)}

theorem efficient_staircase (hF : PRing e F) (hd : Derivation.Efficient e d) :
    Staircase.Efficient e fun a => staircase (d a) := by
  have := hd.source
  have untagged : PTime (sub (ext e fun a => Memo (d a) × Reply (d a)) fun p => p.2.2.1 = p.2.1.1) fun p => untag p.1.2.2 p.2 :=
    PTree.congr PTree.self.snd.snd.snd fun p => enc_untag p.1.2.2 p.2
  cases hF
  constructor <;> (try dsimp only [staircase]) <;> polytime [ptime_transfer]

end Stairs

variable {I : Type} [Coded I] {F : I → Type} [∀ x, Field (F x)] [∀ x, Fintype (F x)] [∀ x, Coded (F x)]
  {A : ∀ x, Line (F x)} {d : ∀ x, A x ⊢ Line.clear (F x)}

/-- How much more often Eve wins the simulated game when the challenge is a writing of `1` than when it is one of `0`. -/
abbrev Eve.gapOn {F : Type} [Field F] [Fintype F] [Coded F] (E : Eve) (A : Line F)
    (sim : A.Data → Law (List Word × F2)) : ℝ :=
  E.success ((A.write 1).bind sim) - E.success ((A.write 0).bind sim)

open Stairs in
/-- Let the parties make `K` attempts on the staircase of a refutation of `A`, with fair coins. If an attempt hides Bob's
bit, then an eavesdropper gives a distinguisher for the writings of `A`. -/
theorem Attempt.exists_bitAgreement (hF : PRing enc F) (hd : Derivation.Efficient enc d) {ι : Type} [Finite ι]
    [DecidableEq ι] [Coded ι] {PA PB : I → Type} [∀ x, Coded (PA x)] [∀ x, Coded (PB x)]
    {T : ∀ x, Attempt (d x).length ι (PA x) (PB x)} (hT : Attempt.Efficient enc T) (hides : ∀ x, (T x).Hides)
    (lead : ∀ x, 0 ≤ (T x).correlation) {K t W : I → ℕ} (hK : PTime enc K) (ht : PTime enc t) (hW : PTime enc W)
    (fits : ∀ x, (Run.conversation (K x) (staircase (d x)) (T x)).Fits (W x)) :
    ∃ (P : I → BitAgreement) (sim : ∀ x, (A x).Data → Law (List Word × F2)), IsUniform P ∧
      PApprox (ext enc fun x => (A x).Data) (fun p => sim p.1 p.2) ∧ ∀ x, (P x).messages = 2 * ((d x).length + 2) ∧
        SendsAtMost (P x) (4 * W x + 2 * (2 * ((d x).length + 2)) + 1 : ℕ) ∧
        (P x).error ≤ Real.exp (-(K x * (T x).correlation ^ 2 / 2)) + 1 / 2 ^ t x ∧
        ∀ E : Eve, E.advantage (P x) ≤ 1 / 2 ^ t x + (K x * Nat.card ι + 1 : ℕ) * E.gapOn (A x) (sim x) := by
  have hS := efficient_staircase hF hd
  obtain ⟨P, uniform, hP⟩ := (Run.efficient_conversation hS hT hK).exists_bitAgreement ht hW fits
  refine ⟨P, fun x y => Run.simulate (K x) (staircase (d x)) (T x) (enter (d x) y), uniform, ?_, fun x => ?_⟩
  · have := Run.efficient_simulate hS hT hK
    polytime [ptime_transfer]
  obtain ⟨messages, bits, close⟩ := hP x
  rw [Run.sessions_conversation] at close
  have fails := Run.pr_fails (K := K x) (staircase (d x)) (T x) (lead x) fun v => Law.pi fun s => (staircase (d x)).top (v s)
  refine ⟨messages, bits, (error_le_of_close close).trans (add_le_add fails le_rfl), fun E => ?_⟩
  have gap := Run.advantage_eq (K := K x) (staircase (d x)) (T x) E (hides x)
  simp only [Nat.card_prod, Nat.card_fin, top_eq, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero] at gap
  exact (E.advantage_le_of_close close).trans_eq ((add_comm ..).trans (congrArg (1 / 2 ^ t x + ·) gap))

end AnyHardCode
