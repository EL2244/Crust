import BackdooredHashes.Games.Negligible

/-!
# Games with one challenge

One-wayness, pseudorandomness and collision resistance have the same shape: the game poses a challenge, the attacker
replies, and the game judges the reply. This file writes such a game as a `SingleStageGame`, and specializes
Corollary 9.2 to it.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography QueryAlg Shared

/-- A challenge, with the coins of the game fixed. It takes at most one evaluation of the hash function to pose it, and
at most two to judge a reply. -/
structure Challenge (N m : ℕ) (Message Reply : Type) where
  pose : QueryAlg (Fin N) (Word m) Message
  judge : Reply → QueryAlg (Fin N) (Word m) Bool
  pose_cheap : pose.AtMost 1 := by simp
  judge_cheap : ∀ reply, (judge reply).AtMost 2 := by simp

namespace Challenge

section OneLength
variable {N m : ℕ} {Message Reply Q R α : Type}

/-- The game that poses the challenge and judges the reply. -/
def game (c : Challenge N m Message Reply) : QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool :=
  c.pose.onLeft.bind fun message =>
    .ask (.inr message) (Sum.elim (fun _ => .ret false) fun reply => (c.judge reply).onLeft.bind .ret)

private theorem costs_onLeft {V : QueryAlg (Fin N) (Word m) α} {t : ℕ} (h : V.AtMost t) :
    (V.onLeft : QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) α).CostsAtMost (fun x => if x.isLeft then 1 else 0) t := by
  rw [atMost_iff_costsAtMost] at h
  induction V generalizing t with
  | ret _ => trivial
  | ask a k ih => exact ⟨h.1, fun _ => ih _ (h.2 _)⟩

/-- The game evaluates the hash function at most three times. -/
theorem game_cheap (c : Challenge N m Message Reply) : c.game.CostsAtMost (fun x => if x.isLeft then 1 else 0) 3 := by
  refine (costs_onLeft c.pose_cheap).bind (n := 2) fun _ => ⟨Nat.zero_le _, ?_⟩
  rintro (_ | reply)
  · trivial
  · exact (costs_onLeft (c.judge_cheap reply)).map id

/-- The attacker takes no part in the game's own evaluations of the hash function. -/
theorem play_onLeft (hash : Table N m) (O : Q → R) (A : Attacker Message Reply Q R)
    (V : QueryAlg (Fin N) (Word m) α) (k : α → QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool) (s : A.State) :
    (play hash O A (V.onLeft.bind k) s).won = (play hash O A (k (V.run hash)) s).won ∧
      (play hash O A (V.onLeft.bind k) s).queries = (play hash O A (k (V.run hash)) s).queries := by
  induction V with
  | ret _ => exact ⟨rfl, rfl⟩
  | ask a _ ih => exact ih (hash a)

/-- The attacker takes one turn, and wins if its reply is accepted. -/
theorem play_game (c : Challenge N m Message Reply) (hash : Table N m) (O : Q → R) (A : Attacker Message Reply Q R)
    (s : A.State) :
    (play hash O A c.game s).won = (c.judge ((A.step s (c.pose.run hash)).run O).1).run hash ∧
      (play hash O A c.game s).queries = (A.step s (c.pose.run hash)).asked O := by
  simp only [game, play_onLeft, play, Sum.elim_inr, List.append_nil, and_self]

variable (C : Law (Challenge N m Message Reply))

/-- The probability that `A`, which has both backdoors, meets a random challenge about the XOR. -/
def success (A : Message → Attack N m Reply) : ℝ :=
  (unif (Fin 2 → Table N m)).ex fun H => C.ex fun c =>
    ((A (c.pose.run (xorCombiner H))).output H).pr fun reply => (c.judge reply).run (xorCombiner H) = true

/-- With `t` queries, a random challenge about a random oracle is met with probability at most `p`. -/
def Hard (t : ℕ) (p : ℝ) : Prop :=
  ∀ B : Message → QueryAlg (Fin N) (Word m) Reply, (∀ message, (B message).AtMost t) →
    (C.ex fun c => (unif (Table N m)).pr fun RO => (c.judge ((B (c.pose.run RO)).run RO)).run RO = true) ≤ p

/-- An attack, as an attacker whose state is just its coins. -/
abbrev attacker [Finite Message] (A : Message → Attack N m Reply) : Attacker Message Reply (Query N m) (List Bit) where
  State := Message → QueryAlg (Query N m) (List Bit) Reply
  init := Law.pi A
  step s message := (s message).map (·, s)

theorem winning_attacker [Finite Message] (A : Message → Attack N m Reply) :
    winning (playBackdoored (C.map game) (attacker A)) = success C A :=
  (unif _).ex_congr fun H => C.ex_congr fun c =>
    ((Law.pi A).pr_congr fun s => by simp only [play_game, run_map]).trans <|
      Law.pr_pi_apply A (c.pose.run (xorCombiner H)) fun a => (c.judge (a.run (oracles H))).run (xorCombiner H) = true

/-- The bound for a random oracle also holds against attackers with coins and a state. -/
theorem Hard.winning_le {C : Law (Challenge N m Message Reply)} {t : ℕ} {p : ℝ} (hard : Hard C t p)
    {B : Attacker Message Reply (Fin N) (Word m)}
    (few : ∀ e ∈ (playRandomOracle (C.map game) B).support, e.queries.length ≤ t) :
    winning (playRandomOracle (C.map game) B) ≤ p := by
  -- Fix the attacker's coins `s`, and cut it off after `t` queries.
  refine (((unif (Table N m)).prod C).ex_comm B.init fun (RO, c) s =>
    winning (.pure (play RO RO B c.game s))).trans_le (B.init.ex_le_const_support fun s hs => ?_)
  refine le_of_eq_of_le ((Law.ex_prod' _ _ _).trans (C.ex_congr_support fun c hc => (unif _).pr_congr fun RO => ?_))
    (hard _ fun message => ((B.step s message).map Prod.fst).atMost_cutOff ((B.step s message).run 0).1 t)
  have short := few _ (Games.mem_support_playRandomOracle.2 ⟨RO, _, Law.mem_support_map.2 ⟨c, hc, rfl⟩, s, hs, rfl⟩)
  simp only [play_game] at short ⊢
  rw [(cutOff_of_le _ (by simpa using short)).1, run_map]

end OneLength

variable {N m q : ℕ → ℕ} {Message Reply : ℕ → Type} [∀ κ, Finite (Message κ)]
  {C : ∀ κ, Law (Challenge (N κ) (m κ) (Message κ) (Reply κ))} {A : ∀ κ, Message κ → Attack (N κ) (m κ) (Reply κ)}

/-- **Corollary 9.2 for challenges.** If polynomially many queries to a random oracle give a negligible advantage, then
so do polynomially many bits from the backdoors of the XOR. -/
theorem negligible_advantage {baseline : ℝ} (hm : PolyBounded m) (hq : PolyBounded q)
    (receives : ∀ κ y, (A κ y).ReceivesAtMost (q κ))
    (hard : ∀ t, PolyBounded t → ∃ δ, Negligible δ ∧ ∀ κ, Hard (C κ) (t κ) (baseline + δ κ)) :
    Negligible fun κ => max 0 (success (C κ) (A κ) - baseline) := by
  have secure : SecureWithRandomOracle (fun κ => (C κ).map game) fun _ => baseline := fun B t ht few => by
    obtain ⟨δ, small, bound⟩ := hard t ht
    refine small.trans_abs_le fun κ => ?_
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) (by linarith [(bound κ).winning_le (few κ), le_abs_self (δ κ)])
  simp only [← winning_attacker]
  refine security_transfers N m _ hm (.const 3) Message Reply _ _ (fun κ g hg => ?_) secure
    (fun κ => attacker (A κ)) q hq fun κ e he => ?_
  · obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 hg
    exact c.game_cheap
  · obtain ⟨H, g, hg, s, hs, rfl⟩ := Games.mem_support_playBackdoored.1 he
    obtain ⟨c, -, rfl⟩ := Law.mem_support_map.1 hg
    simp only [play_game, asked_map]
    exact (receives κ _ _ (Law.mem_support_pi.1 hs _)).sum_le _

/-- The same for a search problem, where the advantage is the probability of success. -/
theorem negligible_success (hm : PolyBounded m) (hq : PolyBounded q) (receives : ∀ κ y, (A κ y).ReceivesAtMost (q κ))
    (hard : ∀ t, PolyBounded t → ∃ δ, Negligible δ ∧ ∀ κ, Hard (C κ) (t κ) (δ κ)) :
    Negligible fun κ => success (C κ) (A κ) := by
  have nonneg (κ) : 0 ≤ success (C κ) (A κ) := Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _
  simpa only [sub_zero, max_eq_right (nonneg _)] using
    negligible_advantage (C := C) (baseline := 0) hm hq receives (by simpa only [zero_add] using hard)

end Challenge
end BackdooredHashes
