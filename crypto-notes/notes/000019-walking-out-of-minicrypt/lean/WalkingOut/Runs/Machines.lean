import WalkingOut.Runs.Messages
import WalkingOut.Runs.PolynomialTime
import WalkingOut.Runs.Sampling
import Shared.Cryptography.Writing

/-!
# Two Turing machines carry out a walk

Suppose that each step of a run takes polynomial time, and that its coins can be drawn to any precision. Then the same
holds for the protocol of `Runs/Messages`, and two machines that toss fair coins and send strings can simulate it.
-/

noncomputable section
namespace WalkingOut
open Complexity Cryptography Function

/-- Two polynomial-time machines carry out the session `P n` in `k n` messages, up to statistical distance `2⁻ⁿ`. -/
def RunsOnMachines {V : ℕ → Type} [∀ n, Bits (V n)] (P : ∀ n, Law (Outcome (V n))) (k : ℕ → ℕ) : Prop :=
  ∃ (b a m : ℕ → ℕ) (machines : ∀ n, Protocol (Str (b n)) (Str (a n)) (Str (m n)) F2), Protocol.IsEfficient machines ∧
    ∀ n, (machines n).messages = k n ∧ Implements (execution (machines n)) (P n) (1 / 2 ^ n)

variable {A B : ℕ → Type} [∀ n, Coded (A n)] [∀ n, Coded (B n)]

/-- **Simulation by machines.** Each draws its secret with error `2^(-n-1)`. An algorithm on messages extends to all
strings by running it with a clock (`Readable.extend`). -/
theorem runsOnMachines_execution {M : ℕ → Type} [∀ n, Bits (M n)] [∀ n, Coded (M n)] [∀ n, Coded (Idx (M n))]
    (P : ∀ n, Protocol (A n) (B n) (M n) F2) (written : PSpace enc M) (messages : PolyTime fun n => (P n).messages)
    (secretA : PApprox enc fun n => (P n).secretA) (secretB : PApprox enc fun n => (P n).secretB)
    (sayA : Efficient fun n => uncurry (P n).sayA) (sayB : Efficient fun n => uncurry (P n).sayB)
    (keyA : Efficient fun n => uncurry (P n).keyA) (keyB : Efficient fun n => uncurry (P n).keyB) :
    RunsOnMachines (fun n => execution (P n)) fun n => (P n).messages := by
  obtain ⟨_, ⟨a, f, coinsA, time_f, law_f⟩, close_f⟩ := secretA.exists_sample (k := (· + 1)) (by ptime)
  obtain ⟨_, ⟨b, g, coinsB, time_g, law_g⟩, close_g⟩ := secretB.exists_sample (k := (· + 1)) (by ptime)
  obtain ⟨W⟩ := exists_writing written
  have layout (n : ℕ) : IsLayout (W.write n) :=
    ⟨W.isProj n, fun i => ⟨⟨(W.position n).symm i, ()⟩, fun x => (W.write_eq n x _).trans (by simp)⟩⟩
  -- The four steps, on strings.
  have write := W.ptime_write
  have length := W.ptime_length
  have read (c : ℕ → ℕ) := (Readable.id (X := fun n => Str (c n))).prod W.readable.list
  obtain ⟨sayA', time_sayA, same_sayA⟩ :=
    (read a).extend length (f := fun n x => W.write n ((P n).sayA (f n x.1) x.2)) (by efficient [sayA.call₂])
  obtain ⟨sayB', time_sayB, same_sayB⟩ :=
    (read b).extend length (f := fun n x => W.write n ((P n).sayB (g n x.1) x.2)) (by efficient [sayB.call₂])
  obtain ⟨keyA', time_keyA, same_keyA⟩ :=
    (read a).extend_bit (f := fun n x => (P n).keyA (f n x.1) x.2) (by efficient [keyA.call₂])
  obtain ⟨keyB', time_keyB, same_keyB⟩ :=
    (read b).extend_bit (f := fun n x => (P n).keyB (g n x.1) x.2) (by efficient [keyB.call₂])
  let machines (n : ℕ) : Protocol (Str (a n)) (Str (b n)) (Str (W.length n)) F2 :=
    ⟨unif _, unif _, (P n).messages, curry (sayA' n), curry (sayB' n), curry (keyA' n), curry (keyB' n)⟩
  have simulates (n : ℕ) : Simulates (machines n) (P n) (f n) (g n) (W.write n) :=
    ⟨rfl, fun x t _ => same_sayA n (x, t), fun x t _ => same_sayB n (x, t), fun x t _ => same_keyA n (x, t),
      fun x t _ => same_keyB n (x, t)⟩
  have short : ∃ c, ∀ n (m : Str (W.length n)), codeLength m ≤ n ^ c + c := by
    obtain ⟨bound, polynomial, le⟩ : Bounded enc fun n => Str (W.length n) := by ptime
    obtain ⟨c, small⟩ := polyBounded_of_pbound polynomial
    exact ⟨c, fun n m => (codeLength_eq m).trans_le ((le n m).trans (small n))⟩
  refine ⟨a, b, W.length, machines, ⟨?_, ?_, messages, short, time_sayA, time_sayB, time_keyA, time_keyB⟩, fun n =>
    ⟨rfl, ((simulates n).implements (layout n) (law_f n ▸ close_f n) (law_g n ▸ close_g n)).mono (le_of_eq (by ring))⟩⟩
  all_goals dsimp only [machines]; efficient

variable {r N : ℕ → ℕ} {I Q R : ℕ → Type} [∀ n, Finite (A n)] [∀ n, Nonempty (A n)] [∀ n, Finite (B n)]
  [∀ n, Nonempty (B n)] [∀ n, Coded (I n)] [∀ n, Coded (Q n)] [∀ n, Coded (R n)] [∀ n, Bits (I n)] [∀ n, Bits (Q n)]
  [∀ n, Bits (R n)] [∀ n, Coded (Idx (I n))] [∀ n, Coded (Idx (Q n))] [∀ n, Coded (Idx (R n))]
  {C : ∀ n, Conversation (r n) (A n) (B n) (I n) (Q n) (R n)}

/-- **A walk whose steps take polynomial time runs on machines.** -/
theorem PConversation.runsOnMachines (steps : PConversation enc C) (rounds : ∀ n, 1 ≤ r n) (hr : PTime enc r)
    (hN : PTime enc N) (hA : PUniform enc A) (hB : PUniform enc B) (hI : PSpace enc I) (hQ : PSpace enc Q)
    (hR : PSpace enc R) : RunsOnMachines (fun n => majorityVote (C n).run (N n)) fun n => 2 * r n + 1 := by
  obtain ⟨opening, request, answer, guess⟩ := steps
  have runs := Listed.fin hN
  obtain ⟨b, a, m, machines, efficient, simulate⟩ := runsOnMachines_execution (fun n => (C n).protocol (N n))
    (written := .arrow runs ((pspace_option (hI.prod hQ)).prod ((pspace_option hR).prod (.const Bool))))
    (messages := by dsimp only [Conversation.protocol]; efficient)
    (secretA := .unif ((puniform_const Bool).prod (.arrow runs hB)))
    (secretB := .unif (.arrow runs ((puniform_const Bool).prod hA)))
    (sayA := by dsimp only [Conversation.protocol, Conversation.bobSends, lastPacket]; efficient)
    (sayB := by dsimp only [Conversation.protocol, Conversation.aliceSends, lastPacket]; efficient)
    (keyA := by dsimp only [Conversation.protocol, F2.ofBool]; efficient)
    (keyB := by dsimp only [Conversation.protocol, F2.ofBool, lastPacket]; efficient)
  exact ⟨b, a, m, machines, efficient, fun n =>
    ⟨(simulate n).1, ((simulate n).2.trans ((C n).protocol_implements (rounds n) (N n))).mono (by simp)⟩⟩

end WalkingOut
