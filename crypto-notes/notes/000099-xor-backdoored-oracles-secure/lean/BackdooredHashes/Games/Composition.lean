import BackdooredHashes.Main
import Shared.Cryptography.Ideal.Indifferentiability

/-!
# The composition theorem

Corollary 9.1. A game and an attacker with backdoors together form a distinguisher. In the ideal world the same three
parties can be grouped differently: the attacker and the simulator together form an attacker without backdoors.
-/

noncomputable section
namespace BackdooredHashes
open Cryptography QueryAlg

variable {N m : ℕ} {Message Reply : Type}

namespace Games

/-! ## Only the bits received in the real world matter -/

/-- Cutting a distinguisher off, with the verdict `b`, can only change its verdict to `b`. -/
theorem run_cutOff_eq (S : BackdoorSimulator N m) {RO : Table N m} {d : Test N m} {coins : S.State} {b : Bool}
    (cost : Fin N ⊕ Query N m → ℕ) (q : ℕ) (h : S.run RO d coins = b) : S.run RO (d.cutOff cost b q) coins = b := by
  induction d generalizing coins q with
  | ret _ => exact h
  | ask x k ih =>
    rw [cutOff]
    split_ifs
    · cases x <;> exact ih _ _ h
    · rfl

/-- A simulator that fools the distinguishers that never receive more than `q` bits also fools those that keep to this
bound in the real world. Such a distinguisher can be cut off after `q` bits, with whichever verdict helps it. -/
theorem advantage_le_of_real_bits {S : BackdoorSimulator N m} {q : ℕ} {δ : ℝ}
    (fools : ∀ D, ReceivesAtMost D q → advantage S D ≤ δ) {D : Distinguisher N m}
    (few : ∀ d ∈ D.support, ∀ H,
      ((d.asked (Sum.map (xorCombiner H) (oracles H))).map (Sum.elim (fun _ => m) Query.bits)).sum ≤ q) :
    advantage S D ≤ δ := by
  let cut (b : Bool) : Distinguisher N m := D.map (·.cutOff (Sum.elim (fun _ => m) Query.bits) b q)
  have same (b : Bool) : realWorld (cut b) = realWorld D :=
    D.ex_congr_support fun d hd => Law.pr_congr _ fun H => by rw [(cutOff_of_le b (few d hd H)).1]
  have close (b : Bool) : |realWorld D - idealWorld S (cut b)| ≤ δ := by
    refine same b ▸ fools (cut b) fun d hd => ?_
    obtain ⟨d, -, rfl⟩ := Law.mem_support_map.1 hd
    exact costsAtMost_cutOff _ _ _ _
  have more : idealWorld S D ≤ idealWorld S (cut true) :=
    D.ex_mono fun d => Law.ex_mono _ fun RO => Law.pr_mono _ fun coins => run_cutOff_eq S _ q
  have less : idealWorld S (cut false) ≤ idealWorld S D :=
    D.ex_mono fun d => Law.ex_mono _ fun RO => Law.pr_mono _ fun coins => by
      simpa using mt (run_cutOff_eq S (RO := RO) (d := d) (coins := coins) (b := false) _ q)
  exact abs_le.2 ⟨by linarith [(abs_le.1 (close true)).1], by linarith [(abs_le.1 (close false)).2]⟩

/-! ## Two ways to group the game, the attacker and the simulator -/

variable (A : Attacker Message Reply (Query N m) (List Bit)) (S : BackdoorSimulator N m)

/-- The game and the attacker together, as a distinguisher that accepts when the attacker wins. -/
def together : QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool → A.State → Test N m
  | .ret won, _ => .ret won
  | .ask (.inl a) k, s => (query a).onLeft.bind fun y => together (k (.inl y)) s
  | .ask (.inr message) k, s => (A.step s message).onRight.bind fun turn => together (k (.inr turn.1)) turn.2

/-- The attacker that runs `A`, and answers its queries with the simulator. -/
abbrev simulated : Attacker Message Reply (Fin N) (Word m) where
  State := A.State × S.State
  init := A.init.prod S.init
  step s message := (S.wrap (A.step s.1 message) s.2).map fun turn => (turn.1.1, turn.1.2, turn.2)

variable (g : QueryAlg (Fin N ⊕ Message) (Word m ⊕ Reply) Bool) (s : A.State)

/-- In the real world, the distinguisher plays the game against `A`. -/
theorem run_together (hash : Table N m) (O : Query N m → List Bit) :
    (together A g s).run (Sum.map hash O) = (play hash O A g s).won := by
  induction g generalizing s with
  | ret won => rfl
  | ask x k ih => cases x <;> simp [together, play, ih]

/-- It receives the bits that the game and the attacker receive. -/
theorem bits_together (hash : Table N m) (O : Query N m → List Bit) :
    (((together A g s).asked (Sum.map hash O)).map (Sum.elim (fun _ => m) Query.bits)).sum =
      (play hash O A g s).evaluations * m + ((play hash O A g s).queries.map Query.bits).sum := by
  induction g generalizing s with
  | ret won => simp [together, play]
  | ask x k ih => cases x <;> simp [together, play, ih] <;> ring

/-- In the ideal world, the distinguisher plays the game against the simulated attacker. -/
theorem run_simulated (RO : Table N m) (coins : S.State) :
    S.run RO (together A g s) coins = (play RO RO (simulated A S) g (s, coins)).won := by
  induction g generalizing s coins with
  | ret won => rfl
  | ask x k ih => cases x <;> simp [together, play, S.run_onLeft_bind, S.run_onRight_bind, ih]

/-- The queries of the simulated attacker are those of the simulator. -/
theorem queries_simulated (RO : Table N m) (coins : S.State) :
    S.queries RO (together A g s) coins = (play RO RO (simulated A S) g (s, coins)).queries.length := by
  induction g generalizing s coins with
  | ret won => rfl
  | ask x k ih => cases x <;> simp [together, play, S.queries_onLeft_bind, S.queries_onRight_bind, ih]

variable {A} {G : SingleStageGame N m Message Reply}

/-- The possible executions in the backdoored model. -/
theorem mem_support_playBackdoored {e : Execution (Query N m)} : e ∈ (playBackdoored G A).support ↔
    ∃ H, ∃ g ∈ G.support, ∃ s ∈ A.init.support, e = play (xorCombiner H) (oracles H) A g s := by
  simp [playBackdoored]

/-- The possible executions in the random-oracle model. -/
theorem mem_support_playRandomOracle {B : Attacker Message Reply (Fin N) (Word m)} {e : Execution (Fin N)} :
    e ∈ (playRandomOracle G B).support ↔ ∃ RO, ∃ g ∈ G.support, ∃ s ∈ B.init.support, e = play RO RO B g s := by
  simp [playRandomOracle]

end Games

open Games in
/-- **Corollary 9.1.** -/
theorem games_transfer : GamesTransfer := by
  intro N m q ε pos small Message Reply G A few
  obtain ⟨S, hS⟩ := xor_is_indifferentiable N m q ε pos small
  let D : Distinguisher N m := G.bind fun g => A.init.map (together A g)
  have mem {d} : d ∈ D.support ↔ ∃ g ∈ G.support, ∃ s ∈ A.init.support, together A g s = d := by simp [D]
  have real : realWorld D = winning (playBackdoored G A) :=
    (D.ex_comm _ _).trans <| Law.ex_congr _ fun H => G.ex_congr fun g => A.init.pr_congr fun s => by
      simp only [run_together]
  have ideal : idealWorld S D = winning (playRandomOracle G (simulated A S)) :=
    (D.ex_comm _ _).trans <| Law.ex_congr _ fun RO => G.ex_congr fun g => A.init.ex_congr fun s =>
      S.init.pr_congr fun coins => by rw [run_simulated]
  refine ⟨simulated A S, fun e he => ?_, ?_⟩
  · obtain ⟨RO, g, hg, ⟨s, coins⟩, hs, rfl⟩ := mem_support_playRandomOracle.1 he
    obtain ⟨hs, hcoins⟩ := Law.mem_support_prod.1 hs
    rw [← queries_simulated]
    exact (hS D).1 _ (mem.2 ⟨g, hg, s, hs, rfl⟩) RO coins hcoins
  · rw [← real, ← ideal, abs_sub_comm]
    refine advantage_le_of_real_bits (fun D => (hS D).2) fun d hd H => ?_
    obtain ⟨g, hg, s, hs, rfl⟩ := mem.1 hd
    rw [bits_together]
    exact few _ (mem_support_playBackdoored.2 ⟨H, g, hg, s, hs, rfl⟩)

end BackdooredHashes
