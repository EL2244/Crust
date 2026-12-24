import AnyHardCode.Protocol.Agreement
import AnyHardCode.Protocol.Cancellation.Attempt
import AnyHardCode.Protocol.Communication

/-! # The protocol of Part II

The idea is `Cancellation.hides`, in `Cancellation/Attempt.lean`: one run down the staircase correlates the two parties, and
shows Eve nothing below the top. `Run.lean` writes down a conversation of many such runs, and `Secrecy.lean` turns an
eavesdropper into a reader of the top. Here we choose the number of runs. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

variable {I : Type} [Coded I]

namespace Cancellation

theorem efficient_attempt {m : I → ℕ} (hm : PTime enc m) : Attempt.Efficient enc fun x => attempt (m x) := by
  constructor <;> (try dsimp only [attempt]) <;> polytime

/-- With `m` rounds, so many runs bring the error down to `2^(-t)`. -/
@[efficient] def runs (m t : ℕ) : ℕ := 2 * (t + 1) * (4 * m + 1) ^ 2

/-- The bits of all these runs, if one run sends `W`. The second term is for numbering the rounds and the runs in unary. -/
@[efficient] def traffic (m t W : ℕ) : ℕ := (runs m t + 1) * (W + (m + 1) * (m + runs m t + 1))

/-- The protocol sends that much, up to a constant factor, in two messages for each round and four more. -/
def Sends (P : I → BitAgreement) (m t W : I → ℕ) : Prop :=
  ∃ C, ∀ x, (P x).messages = 2 * (m x + 2) ∧ SendsAtMost (P x) (C * traffic (m x) (t x) (W x) : ℕ)

theorem exists_fits : ∃ C, ∀ {F : Type} [Field F] [Fintype F] [Coded F] {A : Line F} (d : A ⊢ Line.clear F) (t : ℕ),
    ∀ W ≥ width A.Data + d.work,
      (Run.conversation (runs d.length t) (Stairs.staircase d) (attempt d.length)).Fits (C * traffic d.length t W) := by
  obtain ⟨C, fits⟩ := Run.exists_fits Unit
  refine ⟨5 * C, fun d t W work o possible => ?_⟩
  grw [fits _ _ (Stairs.fits d) o possible, traffic, work]
  simp only [Derivation.work, Finset.sum_range, Finset.sum_add_distrib, Fin.sum_const, smul_eq_mul]
  ring_nf
  omega

end Cancellation

variable {F : I → Type} [∀ x, Field (F x)] [∀ x, Fintype (F x)] [∀ x, Coded (F x)]

/-- One run of an efficient derivation sends polynomially many bits. -/
theorem Derivation.Efficient.pbound_work {A B : ∀ x, Line (F x)} {d : ∀ x, A x ⊢ B x} (hd : Derivation.Efficient enc d) :
    PBound enc fun x => width (A x).Data + (d x).work := by
  have short {α : Type} {e : α → Tree} {D : α → Type} [∀ a, Finite (D a)] [∀ a, Coded (D a)] :
      Bounded e D → PBound e fun a => width (D a)
    | ⟨_, hb, le⟩ => hb.of_le fun a => width_le fun y => (codeLength_eq y).trans_le (le a y)
  have round := hd.round.pull (e' := ext enc fun x => Fin (d x).length) (fun p => ⟨p.1, p.2⟩) .self
  obtain ⟨b, hb, le⟩ := ((short round.request).add (short round.answer)).exists_forall_le (Listed.fin hd.length).bounded
  refine (short hd.source.bounded).add ((hd.length.pbound.mul hb).of_le fun x => ?_)
  exact (Finset.sum_le_card_nsmul _ _ (b x) fun j mem => le ⟨x, j, Finset.mem_range.1 mem⟩).trans (by simp)

open Cancellation in
/-- **Construction 9.1 and Lemma 9.2: a refutation is a protocol.** From an efficient derivation of the false line from `A`,
with work at most `W`, we get a uniform bit agreement. An eavesdropper who breaks it tells the writings of `1` for `A` from
those of `0`, when she is run on one simulated session. -/
theorem exists_protocol_of_refutation (hF : PRing enc F) {A : ∀ x, Line (F x)} {d : ∀ x, A x ⊢ Line.clear (F x)}
    (hd : Derivation.Efficient enc d) {t W : I → ℕ} (work : ∀ x, width (A x).Data + (d x).work ≤ W x) (hW : PTime enc W)
    (ht : PTime enc t) :
    ∃ (P : I → BitAgreement) (sim : ∀ x, (A x).Data → Law (List Word × F2)) (N : I → ℕ), IsUniform P ∧
      Sends P (fun x => (d x).length) t W ∧ (∀ x, (P x).error ≤ 1 / 2 ^ t x) ∧
      PApprox (ext enc fun x => (A x).Data) (fun p => sim p.1 p.2) ∧ PTime enc N ∧
      ∀ x (E : Eve), E.advantage (P x) ≤ 1 / 2 ^ t x + N x * E.gapOn (A x) (sim x) := by
  obtain ⟨C, fits⟩ := exists_fits
  obtain ⟨P, sim, uniform, simulates, hP⟩ := Attempt.exists_bitAgreement hF hd (efficient_attempt hd.length) (fun _ => hides)
    (fun _ => by rw [correlation_eq]; positivity) (by polytime) (ht.addNat (.const 1)) (by polytime)
    fun x => fits (d x) (t x) (W x) (work x)
  choose messages bits error advantage using hP
  refine ⟨P, sim, fun x => runs (d x).length (t x) + 1, uniform, ⟨4 * C + 9, fun x => ⟨messages x, ?_⟩⟩, fun x => ?_, simulates,
    by polytime, fun x E => ?_⟩
  · have : (d x).length + 1 ≤ traffic (d x).length (t x) (W x) :=
      le_mul_of_one_le_of_le le_add_self (le_add_left (le_mul_of_one_le_right' le_add_self))
    exact (bits x).mono (Nat.cast_le.2 (by linarith))
  · have enough : (t x + 1 : ℕ) = runs (d x).length (t x) * (attempt (d x).length).correlation ^ 2 / 2 := by
      rw [runs, correlation_eq]
      push_cast
      field
    grw [error x, exp_neg_le_one_div_two_pow enough.le]
    exact le_of_eq (by field)
  · grw [advantage x E, Nat.card_unique, mul_one]
    gcongr
    exacts [one_le_two, le_self_add]

end AnyHardCode
