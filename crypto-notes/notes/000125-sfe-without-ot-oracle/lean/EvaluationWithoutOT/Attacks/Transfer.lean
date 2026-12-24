import EvaluationWithoutOT.Attacks.Scores
import EvaluationWithoutOT.Definitions.Tasks

/-!
# An insider's record breaks OT (Section 9.5)

Each party makes a record of its own. Alice guesses the likelier choice given hers, and Bob the likelier value of the
other bit given his. The two records may differ, but the success of each party depends only on its own.
-/

noncomputable section
namespace EvaluationWithoutOT

/-- The first two bits of a party's input. -/
def View.inputBit (v : View) (i : Bool) : Bool := v.input.getD i.toNat false

/-- Two uniform bits and a tape. -/
def senderSecret (n : ℕ) : Law Secret := (unif (Bool → Bool)).bind fun s => secret [s false, s true] n

/-- A uniform choice and a tape. -/
def receiverSecret (n : ℕ) : Law Secret := (unif Bool).bind fun c => secret [c] n

namespace Protocol
variable {P P' : Protocol Bool} {A B : View → Bool}

variable (P) in
/-- The execution with the secrets `r`. -/
def transferWith (r : Secret × Secret) : Transfer :=
  let view (p : Party) := P.view r p P.rounds
  ⟨(view alice).inputBit, (view bob).inputBit false, view alice, view bob⟩

theorem transfer_eq : P.transfer = ((senderSecret P.length).prod (receiverSecret P.length)).map P.transferWith := by
  refine Law.ext' fun φ => ?_
  simp only [transfer, views_eq, senderSecret, receiverSecret, secret, Law.ex_bind, Law.ex_map, Law.ex_prod]
  refine Law.ex_congr _ fun s => (Law.ex_comm ..).trans <| Law.ex_congr _ fun _ => Law.ex_congr _ fun c =>
    Law.ex_congr _ fun _ => congrArg (fun s => φ ⟨s, c, _, _⟩) (funext fun i => ?_)
  cases i <;> rfl

theorem Agrees.transferFailure_eq (h : P.Agrees P') (A B : Law (View → Bool)) :
    P.transferFailure A B = P'.transferFailure A B := by
  have same : P.transfer = P'.transfer :=
    Law.bind_congr _ fun s => Law.bind_congr _ fun c => by rw [h.views_eq (by simp) (by simp)]
  rw [transferFailure, transferFailure, ← same]
  refine congrArg (max · _) (Law.pr_congr_support _ fun x hx => ?_)
  simp only [transfer, Law.mem_support_bind, Law.mem_support_map] at hx
  obtain ⟨s, -, c, -, v, hv, rfl⟩ := hx
  rw [h.output _ _ (fits_of_mem_views (by simp) (by simp) hv).2]

variable (P A B) in
/-- An execution scores one point if Bob's output is wrong, one if `A` guesses his choice from Alice's view, and one if
`B` guesses the other bit from his view. -/
def transferScore (x : Transfer) : ℝ :=
  (if P.output bob x.bobView ≠ x.s x.c then 1 else 0) + (if A x.aliceView = x.c then 1 else 0) +
    if B x.bobView = x.s !x.c then 1 else 0

theorem transferFailure_of_score (high : 5 / 4 ≤ P.transfer.ex fun x => P.transferScore A B x) :
    1 / 12 ≤ P.transferFailure (.pure A) (.pure B) := by
  have either {e a b : ℝ} (h : 5 / 4 ≤ e + a + b) : 1 / 12 ≤ max e (max (a - 1 / 2) (b - 1 / 2)) := by grind
  simp only [transferScore, Law.ex_add, ← Law.pr_eq] at high
  exact either high

end Protocol

/-- Bob often gets the wrong bit, or one of the parties often guesses what it should not know. -/
def breakTransfer : Goal where
  Met P A := 1 / 12 ≤ P.transferFailure (.pure fun v => A (0, v)) (.pure fun v => A (1, v))
  congr h met := met.trans_eq (h.transferFailure_eq _ _)

variable {Q R : Type} {μ : Law (Q → R)} {ok ok' all : Set Q} {t q : ℕ} {π : QueryProtocol Q R Bool}

/-- On average over the oracle, two curious parties score almost 3/2. Against a secure OT they would score 1. -/
theorem HasInsiderRecord.exists_curious (h : HasInsiderRecord μ ok (moves t) ok' q) (hπ : π.Within ok t)
    (ne : ok.Nonempty) (sub : ok ⊆ all) (sub' : ok' ⊆ all) : ∃ A B : View → (Q → R) → Bool,
      (∀ v, Queryable all (moves t + q) (A v)) ∧ (∀ v, Queryable all (moves t + q) (B v)) ∧
      7 / 5 ≤ (μ.prod ((senderSecret π.length).prod (receiverSecret π.length))).ex fun ω =>
        (π.run ω.1).transferScore (A · ω.1) (B · ω.1) ((π.run ω.1).transferWith ω.2) := by
  -- Given the ideal record, Alice's input and output are independent of Bob's, so Lemma 5.1 applies.
  let f (p : Party) (v : View) (O : Q → R) := (v.inputBit, (π.run O).output p v)
  obtain ⟨Z, ideal, indep, insiders⟩ := h.protocol hπ ne (senderSecret π.length) (receiverSecret π.length) (f := f)
    (fun p v => ((Queryable.run (hπ.output p v)).map (v.inputBit, ·)).of_le (by omega)) sub sub'
  obtain ⟨choice, bit, ideally⟩ := indep.break_transfer (s := Prod.fst) (c := (·.1 false)) (out := Prod.snd)
  let Event := Z × ((Bool → Bool) × Bool) × (Bool → Bool) × Bool → Prop
  let right : Event := fun (_, (s, _), c, out) => out = s (c false)
  let aliceWins : Event := fun (z, _, c, _) => choice z = c false
  let bobWins : Event := fun (z, (s, _), c, _) => bit z (!c false) = s (!c false)
  change ideal.pr right + 1 / 2 ≤ ideal.pr aliceWins + ideal.pr bobWins at ideally
  -- Each party can make a record that is nearly ideal. Fix its best coins.
  let real := π.outcome (Z := Z) μ (senderSecret π.length) (receiverSecret π.length) f π.rounds
  obtain ⟨A, cheapA, closeA⟩ := insiders alice
  obtain ⟨B, cheapB, closeB⟩ := insiders bob
  obtain ⟨a, ha, bestA⟩ := A.exists_mem_ex_le fun a => (real alice a).pr aliceWins - (real alice a).pr right
  obtain ⟨b, hb, bestB⟩ := B.exists_mem_ex_le fun b => (real bob b).pr bobWins
  refine ⟨fun v O => choice (a v O), fun v O => bit (b v O) (!v.inputBit false), fun v => (cheapA a ha v).map choice,
    fun v => (cheapB b hb v).map (bit · (!v.inputBit false)), ?_⟩
  have nearRight : (A.ex fun a => (real alice a).pr right) ≤ ideal.pr right + _ := closeA.pr_le right
  have nearAlice : ideal.pr aliceWins ≤ (A.ex fun a => (real alice a).pr aliceWins) + _ := closeA.symm.pr_le aliceWins
  have nearBob : ideal.pr bobWins ≤ (B.ex fun b => (real bob b).pr bobWins) + _ := closeB.symm.pr_le bobWins
  simp only [Protocol.transferScore, Law.ex_add, ← Law.pr_eq]
  change 7 / 5 ≤ (real alice a).pr (¬right ·) + (real alice a).pr aliceWins + (real bob b).pr bobWins
  rw [Law.pr_not]
  rw [Law.ex_sub] at bestA
  linarith [(record_error_le t.zero_le).trans (by norm_num : _ ≤ (1 / 30 : ℝ))]

theorem QueryProtocol.Within.transferScore (hπ : π.Within ok t) (sub : ok ⊆ all) {A B : View → (Q → R) → Bool}
    (cheapA : ∀ v, Queryable all (moves t + q) (A v)) (cheapB : ∀ v, Queryable all (moves t + q) (B v))
    (r : Secret × Secret) :
    Queryable all (attackCost t q) fun O => (π.run O).transferScore (A · O) (B · O) ((π.run O).transferWith r) :=
  ((hπ.view sub r alice le_rfl).bind fun u => (hπ.view sub r bob le_rfl).bind fun v =>
    ((Queryable.run (hπ.output bob v)).mono sub le_rfl).bind fun out => (cheapA u).bind fun a => (cheapB v).map fun b =>
      (if out ≠ u.inputBit (v.inputBit false) then 1 else 0) + (if a = v.inputBit false then 1 else 0) +
        if b = u.inputBit !v.inputBit false then 1 else (0 : ℝ)).of_le (le_trans (by omega) (le_attackCost t q))

/-- **An insider's record breaks OT,** on average over the oracle. -/
theorem HasInsiderRecord.attack (h : HasInsiderRecord μ ok (moves t) ok' q) (hπ : π.Within ok t) (ne : ok.Nonempty)
    (sub : ok ⊆ all) (sub' : ok' ⊆ all) : breakTransfer.OnAverage μ π all (attackCost t q) := by
  obtain ⟨A, B, cheapA, cheapB, mean⟩ := h.exists_curious hπ ne sub sub'
  refine breakTransfer.onAverage_of_score (fun x => if x.1 = 0 then A x.2 else B x.2)
    (fun r O => (π.run O).transferScore (A · O) (B · O) ((π.run O).transferWith r)) mean (fun x => ?_)
    (hπ.transferScore sub cheapA cheapB) (fun r O => ?_) fun O high => Protocol.transferFailure_of_score ?_
  · have cost : moves t + q ≤ attackCost t q := le_trans (by omega) (le_attackCost t q)
    split_ifs
    exacts [(cheapA _).of_le cost, (cheapB _).of_le cost]
  · unfold Protocol.transferScore
    split_ifs <;> norm_num
  · rw [Protocol.transfer_eq]
    exact le_trans (by linarith [(score_error_le t.zero_le q).trans (by norm_num : _ ≤ (1 / 10 : ℝ))]) high

end EvaluationWithoutOT
