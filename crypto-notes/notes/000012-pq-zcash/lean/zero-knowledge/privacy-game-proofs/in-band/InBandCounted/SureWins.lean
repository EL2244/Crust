import InBandCounted.StrongerClauses
import InBandCounted.FigurePremises
/-! # Plays that win on every oracle, within the sizes of the figures -/
namespace PrivacyGame
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
namespace Logged
/-- some attacker on three wallets, within the other sizes of `figure`, has advantage 1 -/
def Loses (P : Par) (c : List Nat) : Prop := ∃ A : Adv (sig 3),
  Makes 4096 P.M (scheme P) (Xs P c 4096) (Wc (2 ^ 12)) (Wq P (2 ^ 12)) A (2 ^ 64) (2 ^ 30) ∧
  ∀ l, advantage 4096 P.M (scheme P) (Xs P c 4096) (2 ^ 256) l A = 1
/-- a deposit of d with one sealed output of value v and text x -/
def deposit (t v x : Nat) (d := 100000) : Side (sig 3) := ⟨0, -(d : Nat), [d], [1], [.sealed (.inr t) v], fun _ => x⟩
def pair (v x v' x' : Nat) (d := 100000) (f := 25000) : Adv (sig 3) := inTurn failed [.unseen false (.addr 0), .unseen true (.addr 0),
  .seen (cond · (.pay 1 (deposit 1 v' x' d) 0 f) (.pay 1 (deposit 0 v x d) 0 f)) fun _ => id] .fail
/-- on a deposit of 10^8 + 1 with one output of 1 or 10^8, every minimum fee from 2 to 10^8 gives one verdict -/
theorem pay_floor {low node} (h : 2 ≤ low 2 [10 ^ 8 + 1] [1]) (g : low 2 [10 ^ 8 + 1] [1] ≤ 10 ^ 8) : scheme (U := 3) { fullSize with low, node } =
    { scheme { fullSize with low, node } with pay := fun y p => (scheme (if p.ins.isEmpty ∧ p.outs.map (·.2) ∈ [[1], [10 ^ 8]] ∧ p.v = -(10 ^ 8 + 1) ∧
      p.info = [10 ^ 8 + 1] ∧ p.memo = [1] then fullSize else { fullSize with low, node })).pay y p } := by
  refine congrArg (fun f => { scheme (U := 3) { fullSize with low, node } with pay := f }) (funext fun y => funext fun ⟨i, o, v, n, m, x⟩ => ?_)
  split; swap; rfl
  obtain ⟨a, b, rfl, rfl, rfl⟩ := ‹_ ∧ _›
  cases List.isEmpty_iff.1 a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b
  have l : o.length = 1 := by rw [← List.length_map (·.2)]; rcases b with b | b <;> rw [b] <;> rfl
  funext ω t L ws B
  refine congrArg (Option.elim _ _) (funext fun w => if_congr (and_congr_left' (and_congr_right' (and_congr_left' (and_congr_left' ?_)))) rfl rfl)
  rcases b with b | b <;> simp [fullSize, Run.P, b, l] at h g ⊢ <;> omega
/-- for every minimum fee from 2 to 10^8 on a deposit of 10^8 + 1 with two actions, and every test of nodes; at fee 1, change 10^8 - 1 | 0 -/
theorem floor_needed (low node) (h : 2 ≤ low 2 [10 ^ 8 + 1] [1]) (g : low 2 [10 ^ 8 + 1] [1] ≤ 10 ^ 8) : Loses { fullSize with low, node } [0, 4, 5, 6, 7, 8, 9] := by
  refine ⟨_, cut_makes (pair 1 0 (10 ^ 8) 0 (10 ^ 8 + 1) 1) _ _, advantage_one (by decide) false ?_⟩
  rw [pay_floor h g]; clear h g; revert low node
  exact all_of_worst (all_of_worst (all_of_worst (by decide +kernel)))
theorem floor_at_size : Loses fullSize [0, 4, 5, 6, 7, 8, 9] := floor_needed _ _ (by decide) (by decide)
/-- a text that the screen shows | one that it does not -/
theorem text_needed : Loses fullSize [0, 1, 4, 5, 6, 7, 9] :=
  ⟨_, cut_makes (pair 50000 0 50000 1000) _ _, advantage_one (by decide) false (all_of_worst (by decide +kernel))⟩
/-- the event of served_counted is sure for a wallet that never pays -/
theorem idle_caught (s l) : Ex (2 ^ 256) l (fun ω => if play 4096 fullSize.M (idle (scheme fullSize)) (Xs fullSize [0, 1, 4, 5, 6, 7, 8, 9] 4096) ω s
    (watch 4096 (unserved fullSize 4096 s) (pair 50000 0 50000 0) .init) then 1 else 0) = 1 :=
  Ex_one (by decide) (all_of_worst (by revert s; decide +kernel)) l
/-- a wallet that sends a request with each Pay, as to a hired prover; one that resends when woken with a plan kept -/
def hires : Scheme (sig 3) := { scheme fullSize with pay := fun y p ω t L ws B =>
  let r := (scheme fullSize).pay y p ω t L ws B; (r.1.map ({ · with reqs := [()] }), r.2) }
def resends : Scheme (sig 3) := { scheme fullSize with wake := fun _ _ _ ws B =>
  (some ⟨if ws.all (·.1.plans.isEmpty) then [] else [()], none⟩, [], B) }
def silent : Ans (sig 3) → Bool | .sent [] .. => true | _ => false
theorem traffic_loses (l) : let X := Xs fullSize [0, 1, 4, 5, 6, 7, 8, 9] 4096
    advantage 4096 fullSize.M hires X (2 ^ 256) l (inTurn silent [.unseen false (.addr 0), .unseen false (.pay 1 (deposit 0 50000 0) 0 25000)] .fail) = 1 ∧
    advantage 4096 fullSize.M resends X (2 ^ 256) l (inTurn silent [.unseen false (.addr 0), .unseen true (.addr 0),
      .seen (cond · (.pay 1 { deposit 1 50000 0 with w := 1 } 0 25000) (.pay 1 (deposit 0 50000 0) 0 25000)) fun _ => id, .seen (fun _ => .wake 0) fun _ => id] .fail) = 1 :=
  ⟨advantage_one (by decide) false (all_of_worst (by decide +kernel)) l, advantage_one (by decide) false (all_of_worst (by decide +kernel)) l⟩
/-- every query and every call has some width -/
theorem wide {U} (P : Par) : (∀ q : Query (sig U), ∀ᶠ w in Filter.atTop, Wq P w q) ∧ ∀ c, ∀ᶠ w in Filter.atTop, Wc w c := by
  have i : ∀ i : Ins (sig U), ∀ᶠ w in Filter.atTop, Wi P w i := fun i => by cases i <;> simp only [Wi, SO] <;> large
  exact ⟨fun q => by cases q <;> simp only [Wq] <;> large, fun c => by cases c <;> simp only [Wc] <;> large⟩
end Logged
namespace Recursive
/-- the event of served_counted is sure for a wallet that never pays -/
theorem idle_caught (s l) : Ex (2 ^ 256) l (fun ω => if play fullSize.E fullSize.M (idle (padded (U := 3) fullSize ToySizeRuns.S Run.R)) (XW fullSize) ω s
    (watch fullSize.E (unservedW fullSize Run.R s)
      (inTurn failed [.seen (fun _ => .pay 1 ⟨0, -10, (77, []), [1], [.opn 5 5], fun _ => 0⟩ 0 1) fun _ => id] .fail) .init)
      then 1 else 0) = 1 := Ex_one (by decide) (all_of_worst (by revert s; decide +kernel)) l
/-- every query and every call has some width -/
theorem wide {U} (P : Params) : (∀ q : Query (sig U), ∀ᶠ w in Filter.atTop, WqW P w q) ∧ ∀ c, ∀ᶠ w in Filter.atTop, Wc w c := by
  have i : ∀ i : Ins (sig U), ∀ᶠ w in Filter.atTop, Wi w i := fun i => by cases i <;> simp only [Wi, SO] <;> large
  exact ⟨fun q => by cases q <;> simp only [WqW, Wq, BO, FO] <;> large, fun c => by cases c <;> simp only [Wc] <;> large⟩
end Recursive
#print axioms Logged.floor_needed
#print axioms Logged.floor_at_size
#print axioms Logged.text_needed
#print axioms Logged.idle_caught
#print axioms Logged.traffic_loses
#print axioms Logged.wide
#print axioms Recursive.wide
#print axioms Recursive.idle_caught
end PrivacyGame
