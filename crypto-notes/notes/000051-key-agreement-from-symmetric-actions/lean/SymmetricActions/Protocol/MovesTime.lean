import SymmetricActions.Protocol.SessionTime

/-! # The black-box parties take polynomial time -/

noncomputable section
namespace SymmetricActions.Cards
open Equiv Complexity Cryptography
set_option synthInstance.maxSize 2000

variable {α : Type} {e : α → Tree} {n m N d : α → ℕ} {I J X : α → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)] [∀ a, Coded (J a)] [∀ a, Coded (X a)]
  [∀ a, MulAction (Perm (Fin (n a))) (X a)] {x : ∀ a, X a} {P : ∀ a, J a → Program (n a) (I a) (m a)}
  {alice : ∀ a, AliceCoins (n a) (I a) (m a) (J a × Fin (N a + 1))}
  {bob : ∀ a, (J a → F2) × BobCoins (n a) (I a) (m a) (J a × Fin (N a + 1))}
  {cards : ∀ a, (J a × Fin (N a + 1)) × Commitment (n a) (I a) × F2 → Card (n a) (X a)} {i : ∀ a, Fin (m a + 1)}
  {truth seen : ∀ a, J a × Fin (N a + 1) → Bool} {answers : α → List Bool}
  {t : ∀ a, List (Str (allOf (Position (n a) ((J a × Fin (N a + 1)) × Commitment (n a) (I a) × F2) (J a × Fin (N a + 1)))).length)}

/-! ## On cards -/

variable (hJ : Listed e J) (hN : PTime e N)
include hJ hN

@[ptime] theorem ptime_announce (hb : PTime e bob) (ht : PTime e truth) (hs : PTime e seen) :
    PTime e fun a => (parties (P a) (N a)).announce (bob a) (truth a) (seen a) := by
  simp only [parties]; polytime

@[ptime] theorem ptime_keyA {bits : ∀ a, J a × Fin (N a + 1) → F2} (ha : PTime e alice) (ht : PTime e truth) (hb : PTime e bits) :
    PTime e fun a => (parties (P a) (N a)).keyA (alice a) (truth a) (bits a) := by
  simp only [parties, sumOfKeys, majority]; polytime

@[ptime] theorem ptime_keyB (hb : PTime e bob) (ht : PTime e truth) :
    PTime e fun a => (parties (P a) (N a)).keyB (bob a) (truth a) := by
  simp only [parties, sumOfKeys]; polytime

variable (hn : PTime e n) (hm : PTime e m) (hI : Listed e I) (hP : PTime e P)
include hn hm hI hP

@[ptime] theorem ptime_requests (hX : Relabels e n X) (hx : PTime e x) (hb : PTime e bob) (hi : PTime e i) (hc : PTime e cards) :
    PTime e fun a => (parties (P a) (N a)).request (x a) (bob a) (i a) (cards a) := by
  simp only [parties]; polytime

omit hm in
@[ptime] theorem ptime_replies (hX : Relabels e n X) (ha : PTime e alice) (hi : PTime e i) (hc : PTime e cards) :
    PTime e fun a => (parties (P a) (N a)).reply (alice a) (i a) (cards a) := by
  simp only [parties]; polytime

@[ptime] theorem ptime_question {q : ∀ a, Bool × J a × Fin (N a + 1)} (hx : PTime e x) (hb : PTime e bob) (hc : PTime e cards)
    (hq : PTime e q) : PTime e fun a => (parties (P a) (N a)).question (x a) (bob a) (cards a) (q a) := by
  simp only [CardParties.question, parties]; polytime

@[ptime] theorem ptime_move {coins : ∀ a, AliceCoins (n a) (I a) (m a) (J a × Fin (N a + 1)) × (J a → F2) ×
    BobCoins (n a) (I a) (m a) (J a × Fin (N a + 1))} {verdict : ∀ a, Bool → J a × Fin (N a + 1) → Bool} {turn : α → ℕ}
    (hX : Relabels e n X) (hx : PTime e x) (hcoins : PTime e coins) (hc : PTime e cards) (hv : PTime e verdict) (ht : PTime e turn) :
    PTime e fun a => (parties (P a) (N a)).move (x a) (coins a) (cards a) (verdict a) (turn a) := by
  unfold CardParties.move; polytime

/-! ## On recipes -/

@[ptime] theorem ptime_attempt {k : ∀ a, (Bool × J a × Fin (N a + 1)) × (Fin (d a) → Fin (n a))} (hb : PTime e bob)
    (ht : PTime e t) (hk : PTime e k) : PTime e fun a => (parties (P a) (N a)).attempt (bob a) (t a) (k a) := by
  have claims : PTime e fun a => (parties (P a) (N a)).claim (k a).1.2 := by simp only [parties]; polytime
  unfold CardParties.attempt; polytime

variable (hd : Listed e fun a => Fin (d a) → Fin (n a))
include hd

@[ptime] theorem ptime_verdict (hb : PTime e bob) (ht : PTime e t) (ha : PTime e answers) :
    PTime e fun a => (parties (P a) (N a)).verdict (d a) (bob a) (t a) (answers a) := by
  have claim (a τ) : (parties (P a) (N a)).claim τ = (P a τ.1).conclusion := rfl
  unfold CardParties.verdict unpack
  simp only [claim]
  polytime

theorem ptime_blackBox {r : α → ℕ} {ρ : ∀ a, Str (r a)}
    {draw : ∀ a, Str (r a) → AliceCoins (n a) (I a) (m a) (J a × Fin (N a + 1)) × (J a → F2) ×
      BobCoins (n a) (I a) (m a) (J a × Fin (N a + 1))}
    (hdraw : PTime e fun a => draw a (ρ a)) (ht : PTime e t) (ha : PTime e answers) :
    PTime e fun a => let B := (parties (P a) (N a)).blackBox (d a) (draw a)
      (B.ask (ρ a) (t a), B.say (ρ a) (t a) (answers a), B.keyA (ρ a) (t a) (answers a), B.keyB (ρ a) (t a) (answers a)) := by
  obtain ⟨verdict, hverdict, eq⟩ : ∃ verdict, PTime e verdict ∧
      ∀ a, (parties (P a) (N a)).verdict (d a) (draw a (ρ a)).2 (t a) (answers a) = verdict a :=
    ⟨_, ptime_verdict hJ hN hn hm hI hP hd hdraw.snd ht ha, fun _ => rfl⟩
  simp only [eq]
  polytime

end SymmetricActions.Cards
