import NoAdvice.Method.XorLemma
import Foundations.Prob.Majority

/-! # From predicting a parity to finding the key

The key consists of a few blocks of n bits. A sample names one position in each block and shows the parity of the key
there, with noise. A *predictor* sees a batch of samples and guesses the parity at one more tuple of positions.

The problem has enough symmetry to make all keys and tuples alike: add a random string to the key, and rotate each block
by a random amount. So a predictor that is slightly good on average is slightly good everywhere, and a majority over
many batches is right everywhere. This is why a predictor that was chosen on practice problems works on the real one. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Finset

variable {R N I Z : Type} [Fintype R] [Finite N] [Nonempty N] [Finite I] [Finite Z] [AddCommGroup Z]

/-- The parity of the key at one position in each block. -/
def parity (x : R → Z → F2) (S : R → Z) : F2 := ∑ h, x h (S h)

theorem ptime_parity {α R : Type} {e : α → Unif.Tree} [Coded R] [Fintype R] {Z : α → Type} [∀ a, Coded (Z a)]
    [∀ a, Finite (Z a)] {x : ∀ a, R → Z a → F2} {S : ∀ a, R → Z a} (hx : PTime e x) (hS : PTime e S) :
    PTime e fun a => parity (x a) (S a) := by
  unfold parity
  ptime

@[ptime] theorem Coins.zmod {α : Type} {e : α → Unif.Tree} {n : α → ℕ} [∀ a, NeZero (n a)] (hn : PTime e n) :
    Coins e fun a => ZMod (n a) := .of_listed (by ptime)

/-- A sample, whose noise is a function ν of a hidden coin. -/
def noisyParity (ν : N → F2) (x : R → Z → F2) (s : (R → Z) × N) : (R → Z) × F2 := (s.1, parity x s.1 + ν s.2)

/-- A practice problem: a key, the coins of a batch of samples, and one more tuple. -/
abbrev Practice (R N I Z : Type) : Type := (R → Z → F2) × (I → (R → Z) × N) × (R → Z)

/-- What the predictor sees. -/
def question (ν : N → F2) (ω : Practice R N I Z) : (I → (R → Z) × F2) × (R → Z) :=
  (fun i => noisyParity ν ω.1 (ω.2.1 i), ω.2.2)

/-- What it has to guess. -/
def answer (ω : Practice R N I Z) : F2 := parity ω.1 ω.2.2

/-- A string to add to the key, and a rotation of each block. -/
abbrev Disguise (R Z : Type) : Type := (R → Z → F2) × (R → Z)

/-- The guess of C at the tuple S, when the batch y is shown to it in the disguise d. -/
def disguised (C : (I → (R → Z) × F2) × (R → Z) → F2) (d : Disguise R Z) (y : I → (R → Z) × F2) (S : R → Z) : F2 :=
  C (fun i => (fun h => (y i).1 h + d.2 h, (y i).2 + parity d.1 fun h => (y i).1 h + d.2 h), fun h => S h + d.2 h) +
    parity d.1 fun h => S h + d.2 h

/-- In a random disguise, every key and tuple is a random practice problem. -/
theorem pr_disguised (ν : N → F2) (C : (I → (R → Z) × F2) × (R → Z) → F2) (x : R → Z → F2) (S : R → Z) :
    ((unif (Disguise R Z × (I → (R → Z) × N))).pr fun ω => disguised C ω.1 (fun i => noisyParity ν x (ω.2 i)) S =
      parity x S) = (unif (Practice R N I Z)).pr fun ω => C (question ν ω) = answer ω := by
  let σ : Disguise R Z × (I → (R → Z) × N) ≃ Practice R N I Z :=
    { toFun := fun ω => (fun h v => x h (v - ω.1.2 h) + ω.1.1 h v,
        fun i => (fun h => (ω.2 i).1 h + ω.1.2 h, (ω.2 i).2), fun h => S h + ω.1.2 h)
      invFun := fun ω => ((fun h v => ω.1 h v - x h (v - (ω.2.2 h - S h)), fun h => ω.2.2 h - S h),
        fun i => (fun h => (ω.2.1 i).1 h - (ω.2.2 h - S h), (ω.2.1 i).2))
      left_inv := fun ω => by simp only [add_sub_cancel_left, add_sub_cancel_right]
      right_inv := fun ω => by simp only [add_sub_cancel, sub_add_cancel] }
  have moved (ω) (T : R → Z) :
      (parity (σ ω).1 fun h => T h + ω.1.2 h) = parity x T + parity ω.1.1 fun h => T h + ω.1.2 h :=
    (sum_congr rfl fun h _ => congrArg (x h · + _) (add_sub_cancel_right ..)).trans sum_add_distrib
  rw [← law_bijective σ.bijective, pr_law]
  refine congrArg _ (funext fun ω => propext ?_)
  have shown : question ν (σ ω) = (fun i => (fun h => (ω.2 i).1 h + ω.1.2 h,
      parity x (ω.2 i).1 + ν (ω.2 i).2 + parity ω.1.1 fun h => (ω.2 i).1 h + ω.1.2 h), fun h => S h + ω.1.2 h) :=
    Prod.ext (funext fun i => Prod.ext rfl ((congrArg (· + _) (moved ω (ω.2 i).1)).trans (add_right_comm ..))) rfl
  rw [shown, show answer (σ ω) = _ from moved ω S]
  exact (by decide : ∀ a b c : F2, a + c = b ↔ a = b + c) _ _ _

/-- The majority of the guesses over many batches. -/
def voted {B : ℕ} (C : (I → (R → Z) × F2) × (R → Z) → F2) (d : Fin B → Disguise R Z) (y : Fin B × I → (R → Z) × F2)
    (S : R → Z) : F2 := majority fun b => disguised C (d b) (fun i => y (b, i)) S

/-- The vote is rarely wrong, whatever the key and the parity that is asked for. -/
theorem pr_voted_ne {ν : N → F2} {C : (I → (R → Z) × F2) × (R → Z) → F2} {η : ℝ} (pos : 0 ≤ η)
    (good : 1 / 2 + η ≤ (unif (Practice R N I Z)).pr fun ω => C (question ν ω) = answer ω) (B : ℕ) (x : R → Z → F2)
    (S : R → Z) : ((unif ((Fin B → Disguise R Z) × (Fin B × I → (R → Z) × N))).pr
      fun ω => voted C ω.1 (fun i => noisyParity ν x (ω.2 i)) S ≠ parity x S) ≤ (1 - η ^ 2) ^ B := by
  let σ : (Fin B → Disguise R Z × (I → (R → Z) × N)) ≃ (Fin B → Disguise R Z) × (Fin B × I → (R → Z) × N) :=
    ⟨fun ω => (fun b => (ω b).1, fun p => (ω p.1).2 p.2), fun ω b => (ω.1 b, fun i => ω.2 (b, i)), fun _ => rfl,
      fun _ => rfl⟩
  have := pr_majority_ne_le (ι := Fin B) pos fun _ => good.trans_eq (pr_disguised ν C x S).symm
  rw [Fintype.card_fin] at this
  rwa [← law_bijective σ.bijective]

end NoAdvice
