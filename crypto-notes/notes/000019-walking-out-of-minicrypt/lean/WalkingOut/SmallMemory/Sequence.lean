import WalkingOut.Runs.Conversation
import WalkingOut.Runs.MajorityVote
import WalkingOut.SmallMemory.Coins

/-!
# The parties carry out the walk

Fix the fresh coins of all turns, and consider the session of the walk with the coins that are used. We write down where
things should stand after each round, in terms of that session, and check that every round leads from one such position
to the next.
-/

noncomputable section
namespace WalkingOut.InSequence
open Complexity Cryptography Finset
variable {F : Type} [Field F] {n k N : ℕ}

/-! ## The messages -/

/-- Bob's message and Alice's in each round of a run, in terms of its transcript and its last bit `b`. -/
def messagesOf : CodeTranscript F n k × Bool → Fin (k + 2) → Message F n k × Message F n k :=
  fun ((x₀, rounds), b) => Fin.snoc
    (fun t => let (y, answers) := rounds t; ((x₀, y, fun _ => x₀, false), (x₀, y, answers, false)))
    ((x₀, x₀, fun _ => x₀, b), (x₀, x₀, fun _ => x₀, b))

/-- The messages of all runs, one run after another. -/
def inSequence (runs : Fin N → CodeTranscript F n k × Bool) (r : Fin (N * (k + 2))) : Message F n k × Message F n k :=
  let (j, t) := finProdFinEquiv.symm r
  messagesOf (runs j) t

@[simp] theorem inSequence_apply (runs : Fin N → CodeTranscript F n k × Bool) (j : Fin N) (t : Fin (k + 2)) :
    inSequence runs (finProdFinEquiv (j, t)) = messagesOf (runs j) t := by
  rw [inSequence, Equiv.symm_apply_apply]

/-- This is the transcript of the walk in another fixed order. -/
theorem isLayout_inSequence [Finite F] [Bits F] : IsLayout (inSequence (F := F) (n := n) (k := k) (N := N)) where
  wires := .pi fun r => by
    obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective r
    simp only [inSequence_apply, messagesOf]
    cases t using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop
  places := by
    -- Each part of run `j` has its place in Alice's message of some round `t`.
    rintro ⟨j, part⟩
    suffices ∃ t place, ∀ run : CodeTranscript F n k × Bool, bit place (messagesOf run t).2 = bit part run from
      let ⟨t, place, same⟩ := this
      ⟨⟨finProdFinEquiv (j, t), .inr place⟩, fun runs =>
        (congrArg (bit place ·.2) (inSequence_apply runs j t)).trans (same _)⟩
    obtain (base | ⟨t, request | answers⟩) | last := part
    · exact ⟨.last _, .inl base, fun _ => congrArg (bit base) (by simp [messagesOf])⟩
    · exact ⟨t.castSucc, .inr (.inl request), fun _ => congrArg (bit request) (by simp [messagesOf])⟩
    · exact ⟨t.castSucc, .inr (.inr (.inl answers)), fun _ => congrArg (bit answers) (by simp [messagesOf])⟩
    · exact ⟨.last _, .inr (.inr (.inr last)), fun _ => congrArg (bit last) (by simp [messagesOf])⟩

/-! ## Where things should stand -/

variable [Fact (k ≤ n)] (ω : ℕ → Fresh F n k) (j : ℕ)

/-- The transcript, Alice's bit and Bob's guess in run `j` of the walk. -/
def runOf : Outcome (CodeTranscript F n k) := (onCodes F n k).play (alicesCoins ω j) (bobsCoins ω j)

/-- Its last bit `κ ⊕ s`. -/
def lastBit : Bool := keyBit ω ^^ (runOf ω j).bob

/-- The number of votes for 1 among the first `j` runs. -/
def votes : ℕ := Nat.count (fun i => lastBit ω i ^^ (alicesCoins ω i).1) j

/-- Alice's counter never overflows. -/
theorem final_count (N : ℕ) :
    (Fin.ofNat (N + 1) (votes ω N)).val = #{j : Fin N | lastBit ω j ^^ (alicesCoins ω j).1} := by
  rw [Fin.val_ofNat, votes, Nat.mod_eq_of_lt (Nat.lt_succ_of_le (Nat.count_le _)), Nat.count_eq_card_filter_range,
    card_filter, card_filter, sum_range]

/-- What Bob keeps after round `t` of a run. -/
def bobKeeps (κ : Bool) : BobCoins F n k → Fin (k + 1) → BobMemory F n k :=
  fun (A, plan, g, _) t => (κ, plan, correctIndex A t (g t))

variable (N) in
/-- The position after round `t ≤ L` of run `j`. -/
def duringRun (t : Fin (k + 1)) : Position (Message F n k) (BobMemory F n k) (AliceMemory N) where
  messages := messagesOf ((runOf ω j).view, lastBit ω j) t.castSucc
  bob := bobKeeps (keyBit ω) (bobsCoins ω j) t
  alice := ((alicesCoins ω j).1, .ofNat _ (votes ω j))

variable (N) in
/-- The position at the end of run `j`. -/
def afterRun : Position (Message F n k) (BobMemory F n k) (AliceMemory N) where
  messages := messagesOf ((runOf ω j).view, lastBit ω j) (.last _)
  bob := bobKeeps (keyBit ω) (bobsCoins ω j) (.last k)
  alice := ((alicesCoins ω j).1, .ofNat _ (votes ω (j + 1)))

/-! ## The three kinds of round -/

/-- To open a run, Bob needs only his key bit and Alice only her count. -/
theorem opening_round {now : Position (Message F n k) (BobMemory F n k) (AliceMemory N)}
    (key : j ≠ 0 → now.bob.1 = keyBit ω) (count : now.alice.2 = .ofNat _ (votes ω j)) :
    (parties F n k N).next ω (roundNumber k j 0) now = duringRun N ω j 0 := by
  have has_key : (if decide (roundNumber k j 0 = 0) then (ω (2 * roundNumber k j 0)).1 else now.bob.1) = keyBit ω := by
    obtain rfl | later := eq_or_ne j 0
    · rfl
    · simp [roundNumber, later, key]
  simp only [Parties.next, parties, roundNumber_mod j (Nat.succ_pos _), bobTurn, aliceTurn, has_key, count, duringRun,
    messagesOf, Fin.snoc_castSucc]
  rfl

/-- In a later round, Bob reads `A` from the base code, and the index that he has kept picks the answer to relay. -/
theorem later_round (t : Fin k) :
    (parties F n k N).next ω (roundNumber k j (t + 1)) (duringRun N ω j t.castSucc) = duringRun N ω j t.succ := by
  have request : ((runOf ω j).view.2 t.succ).1 =
      (onCodes F n k).request t.succ (bobsCoins ω j, some ((runOf ω j).view.2 t.castSucc).2) :=
    congrArg (fun heard => (onCodes F n k).request t.succ (bobsCoins ω j, heard))
      ((onCodes F n k).lastAnswer_succ (alicesCoins ω j) (bobsCoins ω j) t.castSucc)
  have answers : ((runOf ω j).view.2 t.succ).2 =
      (onCodes F n k).answer t.succ (alicesCoins ω j, (runOf ω j).view.1, ((runOf ω j).view.2 t.succ).1) := rfl
  have base : (runOf ω j).view.1.rightPart = (bobsCoins ω j).1 := rightPart_baseCode _
  simp only [Parties.next, parties, roundNumber_mod j (show t + 1 < k + 2 by omega), bobTurn, aliceTurn, duringRun,
    messagesOf, Fin.snoc_castSucc, dite_eq_left (show t + 1 < k + 1 by omega), base, answers, request]
  rfl

/-- In the last round, Bob forms his guess from Alice's last list, and she counts the vote. -/
theorem closing_round :
    (parties F n k N).next ω (roundNumber k j (k + 1)) (duringRun N ω j (.last k)) = afterRun N ω j := by
  have guess : lastBit ω j =
      (keyBit ω ^^ (onCodes F n k).guess (bobsCoins ω j, some ((runOf ω j).view.2 (.last k)).2)) :=
    congrArg (keyBit ω ^^ ·) (Conversation.guess_eq _ _ _ (.last k) rfl)
  have count : Fin.ofNat (N + 1) (votes ω (j + 1)) =
      .ofNat _ (Fin.ofNat (N + 1) (votes ω j) + if lastBit ω j ^^ (alicesCoins ω j).1 then 1 else 0) := by
    rw [votes, Nat.count_succ]
    exact Fin.ext (Nat.mod_add_mod ..).symm
  simp only [Parties.next, parties, roundNumber_mod j (Nat.lt_succ_self _), bobTurn, aliceTurn, duringRun, afterRun,
    messagesOf, Fin.snoc_castSucc, Fin.snoc_last, dite_eq_right (lt_irrefl _), count, guess]
  rfl

/-! ## The whole session -/

/-- Once a run has been opened, it goes as it should. -/
theorem after_round_of_opened (opened : (parties F n k N).after ω (roundNumber k j 0 + 1) = duringRun N ω j 0)
    (t : Fin (k + 1)) : (parties F n k N).after ω (roundNumber k j t + 1) = duringRun N ω j t := by
  induction t using Fin.induction with
  | zero => exact opened
  | succ t ih => exact (congrArg _ ih).trans (later_round ω j t)

/-- **Every round ends where it should,** since the end of one run has all that is needed to open the next. -/
theorem after_round (t : Fin (k + 1)) : (parties F n k N).after ω (roundNumber k j t + 1) = duringRun N ω j t := by
  induction j generalizing t with
  | zero => exact after_round_of_opened ω 0 (opening_round ω 0 (absurd rfl) rfl) t
  | succ j ih =>
    have closed : (parties F n k N).after ω (roundNumber k (j + 1) 0) = afterRun N ω j :=
      (congrArg _ (ih (.last k))).trans (closing_round ω j)
    exact after_round_of_opened ω _ ((congrArg _ closed).trans (opening_round ω _ (fun _ => rfl) rfl)) t

/-- So does every run. -/
theorem after_run : (parties F n k N).after ω (roundNumber k j (k + 1) + 1) = afterRun N ω j :=
  (congrArg _ (after_round ω j (.last k))).trans (closing_round ω j)

/-- The parties send the messages of the walk and end with its keys. There are `N + 1` runs. -/
theorem outcome_parties (N : ℕ) :
    let session := tally (keyBit ω) fun j : Fin (N + 1) => runOf ω j
    (parties F n k (N + 1)).outcome ((N + 1) * (k + 2)) ω = ⟨inSequence session.view, session.alice, session.bob⟩ := by
  have at_end : (parties F n k (N + 1)).after ω ((N + 1) * (k + 2)) = afterRun (N + 1) ω N :=
    Nat.mul_comm .. ▸ after_run ω N
  refine Outcome.ext (funext fun r => ?messages) ?alices_key (congrArg (·.bob.1) at_end)
  case messages =>
    obtain ⟨⟨j, t⟩, rfl⟩ := finProdFinEquiv.surjective r
    simp only [Parties.outcome, inSequence_apply, ← roundNumber_eq]
    cases t using Fin.lastCases with
    | last => exact congrArg Position.messages (after_run ω j)
    | cast t => exact congrArg Position.messages (after_round ω j t)
  case alices_key =>
    simp only [Parties.outcome, at_end]
    exact congrArg (fun count => decide (N + 1 < 2 * count)) (final_count ω (N + 1))

/-- **The parties carry out the walk.** -/
theorem parties_implement [Finite F] [Bits F] (some_runs : N ≠ 0) :
    Implements ((parties F n k N).run (N * (k + 2))) (majorityVote (onCodes F n k).run N) 0 := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_runs
  have session : majorityVote (onCodes F n k).run (N + 1) =
      (unif (Bool × (Fin (N + 1) → (Bool × AliceMasks F n k) × BobCoins F n k))).map fun (κ, coins) =>
        tally κ fun j => (onCodes F n k).play (coins j).1 (coins j).2 := by
    rw [Conversation.run, majorityVote_law, unif_map, law_prod]
  refine isLayout_inSequence.implements (.of_eq ?_ le_rfl)
  rw [session, ← coins_are_uniform]
  exact Law.map_congr _ fun ω => outcome_parties ω N

end WalkingOut.InSequence
