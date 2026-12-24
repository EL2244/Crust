import Garbling.Common.Conversation

/-!
# An eavesdropper who can overwrite the table

Eve will overwrite her copy of the table with the answers of decoys, but a circuit that the oracle runs for her bypasses
this copy. This is the one difficulty of Appendix A.6, and we keep it apart from the rest of the proof.

We first let Eve pretend that it does not exist. She may *request* the value that an evaluation would have on her copy,
as long as she has left alone a set `K` of `n` entries, which she does not know. (These are the paper's admissible sets,
of Definition A.13.) `BrokenByRequests` says that such an eavesdropper succeeds. The files in `Eve/` show that the real
oracle can serve her requests, and all the other files construct her.
-/

noncomputable section
namespace Garbling.Blind
open Cryptography Classical

/-- Finitely many queries with answers. In a union the left side has priority. -/
abbrev Entries : Type := Finmap fun _ : Query => Answer

/-- The table `H`, overwritten with the entries. -/
def Entries.overlay (P : Entries) (H : Table) : Table := fun q => (P.lookup q).getD (H q)

/-- What the pretending eavesdropper may ask for. -/
inductive Request
  /-- A hash or a garbling. -/
  | ask (q : Query)
  /-- The evaluation of `e`, if its circuit were run on the table overwritten with `P`. -/
  | value (e : GarbledPair) (P : Entries)
  /-- The same as a `Reveal` query. -/
  | reveal (e e' : GarbledPair)

namespace Request

/-- The answer to a request, when the real table is `H`. -/
def answer (F : Format) (H : Table) : Request → Answer
  | ask q => H q
  | value e P => (first (e.ValidFor H)).elim (H (.eval e)) fun z => .word ((F.start z e).run (P.overlay H))
  | reveal e e' => eveOracle F H (.reveal e e')

/-- The request is short, and does not change the table on `K`. -/
def Harmless (n : ℕ) (H : Table) (K : Finset Query) : Request → Prop
  | ask q => q.IsPlain ∧ q.length ≤ n
  | value e P => (Query.eval e).length ≤ n ∧ ∀ q ∈ K, q.IsPlain → P.overlay H q = H q
  | reveal e e' => (Query.eval e).length ≤ n ∧ (Query.eval e').length ≤ n

/-- Values are dearer than the other requests, because the real Eve will try `Reveal` on every two of them. -/
def price (Λ : ℕ) : Request → ℕ
  | value _ _ => Λ
  | _ => 1

end Request

/-- What stays fixed during the attack. -/
structure Setting where
  /-- The number of rounds, and the budget of each party. -/
  n : ℕ
  C : Conversation n
  F : Format
  free : F.EvaluationFree
  /-- A shape is large if `2 ^ u > x ^ 6`. A given garbled pair of large shape is valid with probability at most
  `1 / x ^ 18`. -/
  x : ℕ
  x_pos : 0 < x
  /-- The table is random on the queries of length at most `L`. -/
  L : ℕ
  /-- The price of a value. -/
  Λ : ℕ

namespace Setting
variable (σ : Setting)

/-- The law of the table of the blind oracle. -/
abbrev table : Law Table := tableOn .blind (queriesUpTo σ.L)

/-- The event (Guess) for the garbled pair `e`, if `H` is the table of the entries that nobody has drawn yet. -/
abbrev IsGuess (H : Table) (e : GarbledPair) : Prop := e.shape.Large σ.x ∧ ∃ z, e.ValidFor H z

/-- The mean of the penalty `ψ` at the algorithm's output. A run that makes a harmful request, or exceeds its budget,
gets the largest penalty, which is 1. -/
def regret {α : Type} (H : Table) (K : Finset Query) (ψ : α → ℝ) : RandAlg Request Answer α → ℕ → ℝ
  | .ret a, _ => ψ a
  | .ask r k, b =>
    if r.Harmless σ.n H K ∧ r.price σ.Λ ≤ b then regret H K ψ (k (r.answer σ.F H)) (b - r.price σ.Λ) else 1
  | .sample μ k, b => μ.ex fun i => regret H K ψ (k i) b

/-- Eve's penalty for the key `k`: by how much the test `T` prefers the real outcome to the one with `k` in the place of
Alice's key. The loss of an attack is the largest mean of this, over all tests. -/
def gap (T : σ.C.Outcome → Prop) (o : σ.C.Outcome) (k : σ.C.Key) : ℝ :=
  (if T o then 1 else 0) - if T (o.1, k, o.2.2) then 1 else 0

theorem gap_le_one (T o k) : σ.gap T o k ≤ 1 := by unfold gap; split_ifs <;> norm_num

theorem neg_one_le_gap (T o k) : -1 ≤ σ.gap T o k := by unfold gap; split_ifs <;> norm_num

/-- Requests of total price `budget` break the conversation with loss `δ`, whichever `n` entries have to be left
alone. -/
def BrokenByRequests (budget : ℕ) (δ : ℝ) : Prop :=
  ∃ A : List σ.C.Msg → RandAlg Request Answer σ.C.Key, ∀ (T : σ.C.Outcome → Prop)
    (K : Table → (Party → σ.C.Mem) → Finset Query), (∀ H m, (K H m).card ≤ σ.n) →
      (σ.table.ex fun H => (Law.pi σ.C.start).ex fun m =>
        let o := (σ.C.rest σ.n [] m).run (oracle σ.F H)
        σ.regret H (K H m) (σ.gap T o) (A o.1) budget) ≤ δ

end Setting
end Garbling.Blind
