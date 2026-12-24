import Counted.StrongerClauses
import Counted.Figures
import Counters.FinderBound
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
def deposit (t v : Nat) (d := 100000) : Side (sig 3) := ⟨0, -(d : Nat), [d], [], [.sealed (.inr t) v]⟩
def addrs : List (Query (sig 3)) := [.unseen false (.addr 0), .unseen true (.addr 0)]
/-- a deposit of 10^8 + 1 at fee 1 that leaves change 10^8 - 1 | 0 -/
def floorPlay : Adv (sig 3) := inTurn failed (addrs ++ [.seen (cond · (.pay 1 (deposit 1 (10 ^ 8) (10 ^ 8 + 1)) 0 1) (.pay 1 (deposit 0 1 (10 ^ 8 + 1)) 0 1)) fun _ => id]) .fail
/-- on a deposit of 10^8 + 1 with one output of 1 or 10^8, every minimum fee from 2 to 10^8 gives one verdict -/
theorem pay_floor {low node} (h : 2 ≤ low 2 [10 ^ 8 + 1] []) (g : low 2 [10 ^ 8 + 1] [] ≤ 10 ^ 8) : scheme (U := 3) { fullSize with low, node } =
    { scheme { fullSize with low, node } with pay := fun y p => (scheme (if p.ins.isEmpty ∧ p.outs.map (·.2) ∈ [[1], [10 ^ 8]] ∧ p.v = -(10 ^ 8 + 1) ∧
      p.info = [10 ^ 8 + 1] ∧ p.memo = [] then fullSize else { fullSize with low, node })).pay y p } := by
  refine congrArg (fun f => { scheme (U := 3) { fullSize with low, node } with pay := f }) (funext fun y => funext fun ⟨i, o, v, n, m⟩ => ?_)
  split; swap; rfl
  obtain ⟨a, b, rfl, rfl, rfl⟩ := ‹_ ∧ _›
  cases List.isEmpty_iff.1 a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b
  have l : o.length = 1 := by rw [← List.length_map (·.2)]; rcases b with b | b <;> rw [b] <;> rfl
  funext ω t L ws B
  refine congrArg (Option.elim _ _) (funext fun w => if_congr (and_congr_left' (and_congr_right' (and_congr_left' (and_congr_left' ?_)))) rfl rfl)
  rcases b with b | b <;> simp [fullSize, Run.P, b, l] at h g ⊢ <;> omega
/-- for every minimum fee from 2 to 10^8 on that deposit, a bundle of two actions, and every test of nodes -/
theorem floor_needed (low node) (h : 2 ≤ low 2 [10 ^ 8 + 1] []) (g : low 2 [10 ^ 8 + 1] [] ≤ 10 ^ 8) : ∀ c ∈ [[0, 4, 5, 6], []], Loses { fullSize with low, node } c := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  constructor <;> refine ⟨_, cut_makes floorPlay _ _, advantage_one (by decide) false ?_⟩ <;> rw [pay_floor h g] <;> clear h g <;> revert low node <;>
    exact all_of_worst (all_of_worst (all_of_worst (by decide +kernel)))
theorem floor_at_size : Loses fullSize [0, 4, 5, 6] := floor_needed _ _ (by decide) (by decide) _ (.head _)
/-- proof types that end at height 1; an unseen Pay before | after -/
def shortTypes : Par := { fullSize with typ := (· < 1) }
def yearPlay : Adv (sig 3) := inTurn failed (addrs ++ [.block [], .unseen false (.pay 1 (deposit 0 50000) 0 25000),
  .unseen true (.pay 1 (deposit 1 50000) 1 25000), .build .none (cond · [.inr 4] [.inr 3]) fun _ => id]) .fail
theorem year_needed : shortTypes.Plain ∧ Loses shortTypes [0, 1, 4, 5] :=
  ⟨⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun r _ h => by simp [shortTypes, fullSize] at h ⊢; omega⟩,
    _, cut_makes yearPlay _ _, advantage_one (by decide) false (all_of_worst (by decide +kernel))⟩
/-- the event of served_counted is sure for a wallet that never pays -/
theorem idle_caught (s l) : Ex (2 ^ 256) l (fun ω => if play 4096 fullSize.M (idle (scheme fullSize)) (Xs fullSize [0, 1, 4, 5, 6] 4096) ω s
    (watch 4096 (unserved fullSize 4096 s) (inTurn failed (addrs ++ [.seen (cond · (.pay 1 (deposit 1 50000) 0 25000) (.pay 1 (deposit 0 50000) 0 25000))
      fun _ => id]) .fail) .init) then 1 else 0) = 1 := Ex_one (by decide) (all_of_worst (by revert s; decide +kernel)) l
/-- a wallet that sends a request with each Pay, as to a hired prover; one that resends when woken with a plan kept -/
def hires : Scheme (sig 3) := { scheme fullSize with pay := fun y p ω t L ws B =>
  let r := (scheme fullSize).pay y p ω t L ws B; (r.1.map ({ · with reqs := [()] }), r.2) }
def resends : Scheme (sig 3) := { scheme fullSize with wake := fun _ _ _ ws B =>
  (some ⟨if ws.all (·.1.plans.isEmpty) then [] else [()], none⟩, [], B) }
def silent : Ans (sig 3) → Bool | .sent [] .. => true | _ => false
theorem traffic_loses (l) : let X := Xs fullSize [0, 1, 4, 5, 6] 4096
    advantage 4096 fullSize.M hires X (2 ^ 256) l (inTurn silent [.unseen false (.addr 0), .unseen false (.pay 1 (deposit 0 50000) 0 25000)] .fail) = 1 ∧
    advantage 4096 fullSize.M resends X (2 ^ 256) l (inTurn silent [.unseen false (.addr 0), .unseen true (.addr 0),
      .seen (cond · (.pay 1 { deposit 1 50000 with w := 1 } 0 25000) (.pay 1 (deposit 0 50000) 0 25000)) fun _ => id, .seen (fun _ => .wake 0) fun _ => id] .fail) = 1 :=
  ⟨advantage_one (by decide) false (all_of_worst (by decide +kernel)) l, advantage_one (by decide) false (all_of_worst (by decide +kernel)) l⟩
/-- every query and every call has some width -/
theorem wide {U} (P : Par) : (∀ q : Query (sig U), ∀ᶠ w in Filter.atTop, Wq P w q) ∧ ∀ c, ∀ᶠ w in Filter.atTop, Wc w c := by
  have i : ∀ i : Ins (sig U), ∀ᶠ w in Filter.atTop, Wi P w i := fun i => by cases i <;> simp only [Wi, SO] <;> large
  exact ⟨fun q => by cases q <;> simp only [Wq] <;> large, fun c => by cases c <;> simp only [Wc] <;> large⟩
end Logged
namespace Recursive
def deposit : Side (sig 3) := ⟨0, -10, (77, []), [], [.opn 5 5]⟩
/-- the event of served_counted is sure for a wallet that never pays -/
theorem idle_caught (s l) : Ex (2 ^ 256) l (fun ω => if play fullSize.E fullSize.M (idle (scheme fullSize ToySizeRuns.S Run.R)) (X fullSize Run.R) ω s
    (watch fullSize.E (unserved fullSize Run.R s) (inTurn failed [.seen (fun _ => .pay 1 deposit 0 1) fun _ => id] .fail) .init)
      then 1 else 0) = 1 := Ex_one (by decide) (all_of_worst (by revert s; decide +kernel)) l
/-- **The wallet with the specified tests**: the bound of counted, and the collision term -/
theorem lit_counted {U N c n w q held P S} {R : Pubr} (hP : P.Ok) (hS : S.Correct) (hL : P.L + 1 < 2 ^ P.d') (hN : 0 < N)
    (A : Adv (sig U)) (hA : Sound A) (h1 : R.last = fun _ => none) (h2 : R.grid = none) (g : Within (Wc w) (Wq w) A c n)
    (hq : ∀ b ω, (∀ c, ω c < N) → (reads P S R b (Xs P [0, 1, 2]) ω A).dedup.length ≤ q) :
    let Z := 19 * U + n * ((w + 1) * (2 * cplan P w + 4 * (n / P.E + 2) + 85))
    let Q := (P.L + 2) * can P 0 w + 1 + c * (w * (w + 1) + 9) + n * pq P n w + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → advantage P.E P.M (lit P S R held) (Xs P [0, 1, 2]) N l A ≤ (4 * Q * Z + 2 * q ^ 2) / N := by
  intro Z Q
  obtain ⟨l₀, g⟩ := counted (R := R) hP hS hL hN A g.makes
  rw [X_plain h1 h2] at g
  choose l₁ f using fun b => wins_reads (S := S) (R := R) (X := Xs P [0, 1, 2]) (b := b) hP hN A
  refine ⟨l₀ ++ l₁ false ++ l₁ true, fun l hl => (lit_le hP hL (owner_of (.head _)) A hA l).trans ?_⟩
  have w : ∀ b, wins P S R (Xs P [0, 1, 2]) N l A b ≤ q ^ 2 / N := fun b =>
    (f b l fun c m => hl (by cases b <;> simp [m])).trans (div_le_div_of_nonneg_right ((Ex_mono' (g := fun _ => (q : ℚ) ^ 2) hN l
      fun ω o => pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (hq b ω o)) 2).trans (Ex_const hN l _).le) (by positivity))
  have := g l fun c m => hl (by simp [m]); have := w false; have := w true
  rw [add_div, mul_div_assoc 2]; linarith
/-- every query and every call has some width -/
theorem wide {U} : (∀ q : Query (sig U), ∀ᶠ w in Filter.atTop, Wq w q) ∧ ∀ c, ∀ᶠ w in Filter.atTop, Wc w c := by
  have i : ∀ i : Ins (sig U), ∀ᶠ w in Filter.atTop, Wi w i := fun i => by cases i <;> simp only [Wi, SO] <;> large
  exact ⟨fun q => by cases q <;> simp only [Wq, BO, FO] <;> large, fun c => by cases c <;> simp only [Wc] <;> large⟩
end Recursive
#print axioms Logged.floor_needed
#print axioms Logged.floor_at_size
#print axioms Logged.year_needed
#print axioms Logged.idle_caught
#print axioms Logged.traffic_loses
#print axioms Logged.wide
#print axioms Recursive.wide
#print axioms Recursive.idle_caught
#print axioms Recursive.lit_counted
end PrivacyGame
