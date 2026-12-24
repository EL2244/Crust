import AnyHardCode.Definitions
import Shared.Probability.Basic

/-! # Sessions

The error of a protocol and the advantage of an eavesdropper depend only on the distribution of its sessions. -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography

/-- One execution of a protocol: the messages, Alice's bit and Bob's bit. -/
abbrev Session (M : Type) : Type := List M × F2 × F2

variable {A B M : Type}

/-- The distribution of the sessions of a protocol. -/
def sessions (P : Protocol A B M F2) : Law (Session M) :=
  P.secretA.bind fun a => P.secretB.map fun b =>
    (P.transcript a b, P.keyA a (P.transcript a b), P.keyB b (P.transcript a b))

/-- The session with each message written as a bit string. -/
def Session.written [Coded M] (o : Session M) : Session Word := (o.1.map encode, o.2)

/-- The two bits differ. -/
def Session.Fails (o : Session M) : Prop := o.2.1 ≠ o.2.2

/-- What Eve sees, and the bit that she is to guess. -/
def Session.target (o : Session M) : List M × F2 := (o.1, o.2.2)

/-- The probability that `E` guesses the bit from the transcript. -/
def Eve.success (E : Eve) (μ : Law (List Word × F2)) : ℝ := μ.ex fun o => (E o.1).pr (· = o.2)

theorem Eve.advantage_eq (E : Eve) (P : BitAgreement) :
    E.advantage P = E.success ((sessions P).map Session.target) - 1 / 2 := rfl

theorem Eve.advantage_le (E : Eve) (P : BitAgreement) : E.advantage P ≤ 1 := by
  have : E.success ((sessions P).map Session.target) ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one ..
  rw [E.advantage_eq]
  linarith

variable {P : BitAgreement} {μ : Law (Session Word)} {ε : ℝ}

theorem error_le_of_close (h : Close ε (sessions P) μ) : P.error ≤ μ.pr Session.Fails + ε := h.pr_le Session.Fails

theorem Eve.success_sub_le_of_close (E : Eve) {μ ν : Law (List Word × F2)} (h : Close ε μ ν) : E.success μ - E.success ν ≤ ε :=
  le_of_abs_le (h.abs_ex_sub_le (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..)

theorem Eve.advantage_le_of_close (E : Eve) (h : Close ε (sessions P) μ) :
    E.advantage P ≤ E.success (μ.map Session.target) - 1 / 2 + ε := by
  linarith [E.advantage_eq P, E.success_sub_le_of_close (h.map Session.target)]

end AnyHardCode
