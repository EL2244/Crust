import SemiHonest.NoOracle.Rules
import SemiHonest.Decomposable.Perfect

/-!
# The auction without cryptography

The bidders count up through the prices and take turns saying whether they accept. After the first yes, every message is a
yes. The transcript is then a function of the result, so it reveals nothing else.

No perfectly private protocol is faster, as Maji, Prabhakaran and Rosulek observed. All the bids that lose to the lowest one lose
in the same way, so a safe cut can take off only that one.
-/

noncomputable section
namespace SemiHonest
namespace Auction
variable {N : ℕ}

/-! ## Counting -/

/-- A bidder says yes if somebody has already done so, or if the count has reached the bidder's own turn. -/
def say (turn : ℕ) (t : List Bool) : Law Bool := .pure (t.count false < t.length ∨ t.length = turn)

/-- The first `n` messages, if the first yes has the position `a`. -/
def messages (a n : ℕ) : List Bool := (List.range n).map (a ≤ ·)

theorem messages_succ (a n : ℕ) : messages a (n + 1) = messages a n ++ [decide (a ≤ n)] := by
  simp [messages, List.range_succ]

theorem count_messages (a n : ℕ) : (messages a n).count false = min a n := by
  induction n with
  | zero => simp [messages]
  | succ n ih => rw [messages_succ]; grind

theorem talk_eq (x y : Fin N) (n : ℕ) :
    talk (say (2 * x.val)) (say (2 * y.val + 1)) n = .pure (messages (auction x y) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have length : (messages (auction x y) n).length = n := by simp [messages]
    simp only [talk, ih, Law.pure_bind, say, count_messages, length, messages_succ]
    split_ifs <;> rw [Law.map_pure] <;> congr 3 <;> grind [auction]

theorem exists_perfect (pos : 1 ≤ N) : ∃ P : Protocol (Fin N) (Fin N) ℕ ℕ, P.Perfect auction ∧ P.SendsAtMost (2 * N) := by
  let P : Protocol (Fin N) (Fin N) ℕ ℕ := .ofRules (2 * N) (by omega) (fun x => say (2 * x.val)) (fun y => say (2 * y.val + 1))
    (fun _ t => .pure (t.count false)) (fun _ t => .pure (t.count false))
  have no : P.NoOracle := Protocol.noOracle_ofRules ..
  have run (x y) : ((P.execute x y).map fun e => (e.transcript, e.outputs)) =
      .pure (messages (auction x y) (2 * N), auction x y, auction x y) := by
    have : min (auction x y) (2 * N) = auction x y := by grind [auction]
    rw [Protocol.execute_ofRules, talk_eq, Law.pure_bind, count_messages, this]
    rfl
  exact ⟨P, ⟨no, no.secure_of_transcript (fun _ a => .pure (messages a (2 * N))) (fun _ a => .pure (messages a (2 * N)))
    (fun x y => .of_eq (run x y) le_rfl) fun x y => .of_eq (run x y) le_rfl⟩, by simp [P], by simp [P]⟩

/-! ## The bidders cannot avoid it -/

/-- The first `n` messages say nothing about the bids whose turn has not come by then. -/
theorem le_messages {P : Protocol (Fin N) (Fin N) ℕ ℕ} (h : P.Perfect auction) : 2 * (N - 1) ≤ P.messages := by
  let I (n : ℕ) : Set (Fin N) := {x | n ≤ 2 * x.val}
  let J (n : ℕ) : Set (Fin N) := {y | n ≤ 2 * y.val + 1}
  have rows (n : ℕ) : Linked auction (I n) (J n) (I (n + 1)) := by
    refine ⟨fun _ => Nat.le_of_succ_le, fun S safe x hx x' hx' => ?_⟩
    simp only [I, J, Set.mem_ofPred_eq, auction] at safe hx hx'
    exact safe x (by omega) x' (by omega) ⟨n / 2, by omega⟩ (by simp only; omega) (by simp only; omega)
  have columns (n : ℕ) : Linked (flip auction) (J n) (I n) (J (n + 1)) := by
    refine ⟨fun _ => Nat.le_of_succ_le, fun S safe y hy y' hy' => ?_⟩
    simp only [I, J, Set.mem_ofPred_eq, flip, auction] at safe hy hy'
    exact safe y (by omega) y' (by omega) ⟨(n + 1) / 2, by omega⟩ (by simp only; omega) (by simp only; omega)
  by_contra few
  have same := h.eq_of_linked rows columns
  simp only [I, J, Set.mem_ofPred_eq, auction] at same
  have := same ⟨N - 1, by omega⟩ (by simp only; omega) ⟨N - 2, by omega⟩ (by simp only; omega) ⟨N - 1, by omega⟩ (by simp only; omega)
  simp only at this
  omega

end Auction

theorem auction_by_counting : AuctionByCounting := fun N pos => by
  have : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  obtain ⟨P, perfect, sends⟩ := Auction.exists_perfect pos
  exact ⟨perfect.decomposableOn _ _, ⟨P, perfect, sends⟩, fun _ => Auction.le_messages⟩

end SemiHonest
