import OTCombiners.RandomOracle.Mean
import OTCombiners.Candidates.Oracle
import Shared.Complexity.Classes.Oracle
import Shared.LinearAlgebra.Growth
/-!
# The adversary, one query to `H` at a time (Remark 7.2)

The adversaries of Theorem 6.1 query both the ideal OTs and `H`. For fixed ideal OTs each becomes an algorithm that
queries only `H`, and each step of this algorithm takes few queries to the ideal OTs, however `H` has been answered.
-/
noncomputable section
namespace OTCombiners
open Complexity Cryptography Shared

variable {Q K : Type}

/-- Given the answers of `H` so far, find the next query to `H` or the output. -/
def resume : QueryAlg (Q ⊕ K) Bitstring Bool → List Bool → QueryAlg Q Bitstring (K ⊕ Bool)
  | .ret b, _ => .ret (.inr b)
  | .ask (.inl q) k, answers => .ask q fun r => resume (k r) answers
  | .ask (.inr v) _, [] => .ret (.inl v)
  | .ask (.inr _) k, b :: answers => resume (k [b]) answers

theorem atMost_resume {A : QueryAlg (Q ⊕ K) Bitstring Bool} {n : ℕ} (few : A.AtMost n) (answers : List Bool) :
    (resume A answers).AtMost n := by
  induction A generalizing n answers with
  | ret b => exact QueryAlg.atMost_ret _
  | ask q k ih =>
    obtain _ | n := n
    · exact few.elim
    match q, answers with
    | .inl q, answers => exact fun r => ih r (few r) answers
    | .inr v, [] => exact QueryAlg.atMost_ret _
    | .inr v, b :: answers => exact (ih _ (few _) answers).mono n.le_succ

/-- After enough true answers comes the true output. -/
theorem run_resume {A : QueryAlg (Q ⊕ K) Bitstring Bool} {O : Q → Bitstring} {H : K → Bool} {answers : List Bool}
    (few : A.AtMost answers.length) (honest : ∀ l b v, l ++ [b] <+: answers → (resume A l).run O = .inl v → b = H v) :
    (resume A answers).run O = .inr (A.run (Sum.elim O fun v => [H v])) := by
  induction A generalizing answers with
  | ret b => rfl
  | ask q k ih =>
    obtain _ | ⟨b, answers⟩ := answers
    · exact few.elim
    obtain q | v := q
    · exact ih (O q) ((few _).mono (Nat.le_succ _)) honest
    · obtain rfl : b = H v := honest [] b v (by simp) rfl
      exact ih [H v] (few _) fun l b v' earlier => honest (H v :: l) b v' (by simpa using earlier)

theorem eq_of_prefix_answers {X R Y : Type} (M : OracleAlgorithm X Q R Y) (O : Q → R) (x : X) (n : ℕ) :
    ∀ l r, l ++ [r] <+: M.answers O x n → r = O (M.query x l) := by
  induction n with
  | zero => simp [OracleAlgorithm.answers]
  | succ n ih =>
    intro l r h
    refine (List.prefix_concat_iff.1 h).elim (fun e => ?_) (ih l r)
    obtain ⟨rfl, last⟩ := List.append_inj' e rfl
    exact List.singleton_injective last

/-- An adversary with polynomially many queries is, for each choice of the ideal OTs, an adversary in the random oracle
model whose steps take polynomially many queries. -/
theorem exists_hashAdversary {ι : Type} {len : ι → ℕ} {mayInvert : ι → Prop} {L q : ℕ → ℕ} (hL : PolyBounded L)
    (hq : PolyBounded q) {f : ∀ v : View, World len × (Short (L v.κ) → Bool) → Bool}
    (few : ∀ v, Computes (withHash mayInvert) (f v) (q v.κ)) :
    ∃ Z : World len → HashAdversary, (∀ π H v, (Z π).run H v = f v (π, fun x => H x)) ∧
      ∀ x, Computes (oracle mayInvert) (fun π => (Z π).step x) (q x.1.κ) := by
  choose A most run using few
  let question {n : ℕ} : Short n ⊕ Bool → Bitstring := Sum.elim Subtype.val fun _ => []
  let guess {n : ℕ} : Short n ⊕ Bool → Bool := Sum.elim (fun _ => false) id
  have short {n : ℕ} (x : Short n ⊕ Bool) : (question x).length ≤ n := x.rec (·.2) fun _ => Nat.zero_le n
  let M (π : World len) : OracleAlgorithm View Bitstring Bool Bool :=
    { rounds v := q v.κ
      query v answers := question ((resume (A v) answers).run (oracle mayInvert π))
      output v answers := guess ((resume (A v) answers).run (oracle mayInvert π)) }
  refine ⟨fun π => ⟨M π, _, hq.add hL, fun v => ⟨Nat.le_add_right _ _, fun _ => (short _).trans (Nat.le_add_left _ _)⟩⟩,
    fun π H v => ?_, fun (v, answers) => ?_⟩
  · have length := (M π).length_answers H v (q v.κ)
    have honest := eq_of_prefix_answers (M π) H v (q v.κ)
    have done := run_resume (O := oracle mayInvert π) (H := fun x : Short (L v.κ) => H x) ((most v).mono length.ge)
      fun l b x earlier asks => (honest l b earlier).trans (congrArg (fun x => H (question x)) asks)
    exact (congrArg guess done).trans (run v (π, fun x => H x))
  · exact Computes.map ⟨_, atMost_resume (most v) answers, fun _ => rfl⟩
      fun x => if answers.length < q v.κ then true :: question x else [false, guess x]

end OTCombiners
