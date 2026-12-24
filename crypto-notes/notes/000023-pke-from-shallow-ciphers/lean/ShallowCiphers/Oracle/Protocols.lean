import Shared.Cryptography.Ideal.Protocols
import Shared.Cryptography.Ideal.Simulation
import Shared.Cryptography.OneWay.Transcripts

/-! # Protocols that make few queries

Throughout, the secrets of the two parties are uniform coins. `HasQueries f n` says that f is computed with n adaptive
queries to its argument, an oracle. -/

noncomputable section
namespace ShallowCiphers
open Cryptography

variable {Q R A B M K : Type}

/-- At the coins s, a guess that is made from Bob's coins and the messages is Alice's key. -/
def FindsKey (P : Protocol A B M K) (guess : B → List M → K) (s : A × B) : Prop :=
  guess s.2 (P.transcript s.1 s.2) = P.keyA s.1 (P.transcript s.1 s.2)

/-! ## The advantage -/

section
variable [Finite A] [Nonempty A] [Finite B] [Nonempty B] {P P' : Protocol A B M K}

/-- The probability that Bob finds Alice's key, minus the probability that Eve does (Definition 12.2). -/
def advantageOver (P : Protocol A B M K) (eve : List M → K) : ℝ :=
  (unif (A × B)).pr (FindsKey P P.keyB) - (unif (A × B)).pr (FindsKey P fun _ => eve)

theorem advantageOver_eq (uniform : P.secretA = unif A ∧ P.secretB = unif B) (eve : List M → K) :
    advantageOver P eve = P.session.pr (fun (seen, key) => eve (List.ofFn seen) ≠ key) - P.error := by
  simp only [advantageOver, FindsKey, Protocol.session, Protocol.error, uniform, pr_unif_prod, Law.pr_bind, Law.pr_map,
    Protocol.transcript_eq_ofFn_view, ne_eq, eq_comm (b := P.keyB _ _), Law.pr_not, Law.ex_sub, Law.ex_const]
  ring

/-- It does not matter what the parties would do after more messages than there are. -/
theorem advantageOver_congr (messages : P'.messages = P.messages)
    (steps : ∀ a b seen, seen.length ≤ P.messages →
      P'.next a b seen = P.next a b seen ∧ P'.keyA a seen = P.keyA a seen ∧ P'.keyB b seen = P.keyB b seen)
    (eve : List M → K) : advantageOver P' eve = advantageOver P eve := by
  have history (a b) : ∀ i ≤ P.messages, P'.history a b i = P.history a b i := fun i le => by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Protocol.history, ih (by omega), (steps a b (P.history a b i) (by simp; omega)).1]
  have same (a b) := (steps a b (P.history a b P.messages) (by simp)).2
  refine congrArg₂ (· - ·) (Law.pr_congr _ fun (a, b) => ?_) (Law.pr_congr _ fun (a, b) => ?_) <;>
    simp only [FindsKey, Protocol.transcript, messages, history a b _ le_rfl, same a b]

end

/-! ## Counting queries -/

/-- A protocol of n messages that depends on an oracle, and asks it at most q queries for each message and each key. -/
structure MakesFewQueries (P : (Q → R) → Protocol A B M K) (n q : ℕ) : Prop where
  messages : ∀ ω, (P ω).messages = n
  sayA : ∀ a seen, HasQueries (fun ω => (P ω).sayA a seen) q
  sayB : ∀ b seen, HasQueries (fun ω => (P ω).sayB b seen) q
  keyA : ∀ a seen, HasQueries (fun ω => (P ω).keyA a seen) q
  keyB : ∀ b seen, HasQueries (fun ω => (P ω).keyB b seen) q

namespace MakesFewQueries
variable {P : (Q → R) → Protocol A B M K} {n q T : ℕ} (few : MakesFewQueries P n q)
include few

theorem next (a : A) (b : B) (seen : List M) : HasQueries (fun ω => (P ω).next a b seen) q := by
  unfold Protocol.next
  split_ifs
  exacts [few.sayA a seen, few.sayB b seen]

theorem history (a : A) (b : B) (i : ℕ) : HasQueries (fun ω => (P ω).history a b i) (i * q) := by
  induction i with
  | zero => exact .const []
  | succ i ih => exact (ih.bind fun seen => (few.next a b seen).map (seen ++ [·])).mono (Nat.succ_mul ..).ge

/-- To test a guess, run the protocol, the guess and Alice's last step. -/
theorem findsKey {guess : (Q → R) → B → List M → K} (queries : ∀ b seen, HasQueries (guess · b seen) T) (s : A × B) :
    HasQueries (fun ω => FindsKey (P ω) (guess ω) s) (n * q + (T + q)) := by
  simp only [FindsKey, Protocol.transcript, few.messages]
  exact (few.history s.1 s.2 n).bind fun seen => ((queries s.2 seen).pair (few.keyA s.1 seen)).map fun p => p.1 = p.2

end MakesFewQueries
end ShallowCiphers
