import InBandCounted.StrongerClauses
import InBand.CheckedQueryCount
import InBand.CheckedQueriesServed
import InBand.CheckedToyHashRuns
/-! # Needless failures, the clauses by name, and plays at the sizes of the figure -/
namespace PrivacyGame.PrimeChecked
open PrunedLedger Hide
set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000
theorem watch_eq {G : Sig} {E bad} (A : Adv G) : ∀ C, watch E bad A C = Logged.watch E bad A C := by
  induction A <;> intro C <;> simp only [watch, Logged.watch, *]
section
variable [Dial] {U : Nat} {P : Par}
open Classical in
/-- **A seen Addr, Wake, Ask, Pay or Redo whose plan has a served shape is seldom shown fail.** -/
theorem served_counted {N c n w} (hE : 0 < P.E) (hd : P.d = 0) (hN : 0 < N) (A : Adv (sig U)) (s : Bool)
    (g : Makes P.E P.M (scheme P) (X P) (Wc w) (Wq w) A c n) :
    let Z := 19 * U + n * (2 * (w * w) + 204 * w + 451 + 2 * w * (P.be n + 3) + (w + 17) * n); let Q := c * ((w + 1) * (w + 2) + 9) + n * (4 * (w * w) + 11 * w + 30) + Z + 1
    ∃ l₀, ∀ l, l₀ ⊆ l → Ex N l (fun ω => if play P.E P.M (scheme P) (X P) ω s
      (watch P.E (unserved P s) A .init) then 1 else 0) ≤ 8 * Q * Z / N := by
  intro Z Q
  simp only [watch_eq, Logged.watch_cut g, show (8 * Q * Z / N : ℚ) = 4 * Q * (Z + Z) / N by ring]
  exact seldom (Z := fun _ => Z) hN (playT P · · _) (play P.E P.M (scheme P) (X P) · · _) (fun _ _ _ => real_play hE hd _)
    (fun _ _ => one_weight hE _) (met _ (Logged.within_watch _ (cut_fit A c n))) s fun _ => by rw [playT, ← watch_eq, never]
/-- every query and every call has some width -/
theorem wide : (∀ q : Query (sig U), ∀ᶠ w in Filter.atTop, Wq w q) ∧ ∀ c, ∀ᶠ w in Filter.atTop, Wc w c := by
  have i : ∀ i : Ins (sig U), ∀ᶠ w in Filter.atTop, Wi w i := fun i => by cases i <;> simp only [Wi, SO] <;> large
  exact ⟨fun q => by cases q <;> simp only [Wq] <;> large, fun c => by cases c <;> simp only [Wc] <;> large⟩
instance {w} : DecidablePred (Wi (U := U) w) := fun i => by cases i <;> unfold Wi SO <;> infer_instance
instance {w} : DecidablePred (Wq (U := U) w) := fun i => by cases i <;> unfold Wq <;> infer_instance
end
instance {w} : DecidablePred (Wc w) := fun i => by cases i <;> unfold Wc <;> infer_instance
namespace Run
/-- the design's epoch, largest value and most actions, on the clock shifted by a lag of 10 -/
def fullSize : Par := { P with E := 4096, off := 10, M := 21 * 10 ^ 14, nmax := 4095, cap := 2 ^ 16 }
/-- under the clauses X, some attacker on three wallets, within the other sizes of `figure`, has advantage 1 -/
def Loses (D : Dial) (X : Pub G → Query G → Bool) : Prop := ∃ A : Adv G,
  Makes 4096 fullSize.M (@scheme D fullSize 3) X (Wc (2 ^ 12)) (@Wq D 3 (2 ^ 12)) A (2 ^ 64) (2 ^ 30) ∧
  ∀ l, advantage 4096 fullSize.M (@scheme D fullSize 3) X (2 ^ 256) l A = 1
/-- the six clauses of needed are those of counted -/
theorem six : @X (D true) PL 3 = fun C q => inBand q && cl.all (· C q) := by
  funext C q
  have k : ∀ (K : Book G) i, oneFee K i = true ↔ (match i with | .pay _ p .. => decide (∀ o ∈ p.outs, 0 < o.2.2.2) | _ => true) = true ∧
      (match i with | .pay _ p .. => decide (p.outs.length + 4 ≤ p.memo.length) | _ => true) = true ∧
      (match i with | .pay .. => true | _ => oneFee K i) = true := fun K i => by cases i <;> simp [oneFee]
  have d : PL.d = 0 := rfl
  rw [Bool.eq_iff_iff]
  cases q <;> simp only [X, Fee, cl, one, List.all_cons, List.all_nil, d, decide_true, Bool.true_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.true_and]
  · rw [forall_congr' fun d => k _ _, forall_and, forall_and]; tauto
  · rw [k]; tauto
  all_goals tauto
/-- cut A meets Makes (cut_makes); on the toy oracle a long play is not cut -/
theorem uncut : ∀ b, play 2 100 (@scheme (D true) PL 3) (@X (D true) PL 3) ω b (PrivacyGame.cut (Wc 30) (@Wq (D true) 3 30) long.adv 999 99) := by
  decide +kernel
/-- a sealed note lands and its payee spends it | another payer spends its rest -/
def spend : Scr Unit := do
  let a ← addr 1 0
  block [(← sent (pay 1 (side 0 [.sealed (.inl a) 7] (-12)) (side 2 [.sealed (.inl a) 5] (-12)) 0 1)).1] [(1, 1)]
  block [(← sent (pay 2 (side 1 [.inp (.slot 1 0)]) (side 2 [.inp (.rest 1)]) 1 1)).1] [(2, 1)]
theorem spend_run : ∀ b, play 4096 fullSize.M (@scheme (D true) fullSize 3) (@X (D true) fullSize 3) ω b
    (PrivacyGame.cut (Wc (2 ^ 12)) (@Wq (D true) 3 (2 ^ 12)) spend.adv (2 ^ 64) (2 ^ 30)) := by decide +kernel
/-- first fee 1 | 3, and a Redo at fee 3 -/
theorem fee_wins : Loses (D true) fun C q => inBand q && (cl.eraseIdx 4).all (· C q) :=
  ⟨_, cut_makes (inTurn failed [.unseen false (.pay 1 (side 0 [] (-10)) 0 1), .unseen true (.pay 1 (side 0 [] (-10)) 0 3), redo 1 0 3] .fail) _ _, advantage_one (by decide) true (all_of_worst (by decide +kernel))⟩
/-- the event of served_counted is sure for a wallet that never pays -/
theorem idle_caught (s l) : Ex (2 ^ 256) l (fun ω => if play 4096 fullSize.M (idle (@scheme (D true) fullSize 3)) (@X (D true) fullSize 3) ω s
    (watch 4096 (@unserved (D true) 3 fullSize s) (inTurn failed [pay 1 (side 0 [] (-10)) (side 1 [] (-10)) 0 1] .fail) .init) then 1 else 0) = 1 :=
  Ex_one (by decide) (all_of_worst (by revert s; decide +kernel)) l
end Run
#print axioms served_counted
#print axioms wide
#print axioms Run.six
#print axioms Run.uncut
#print axioms Run.spend_run
#print axioms Run.fee_wins
#print axioms Run.idle_caught
end PrivacyGame.PrimeChecked
