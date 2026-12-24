import Ledger.LedgerHopWalk
/-! The ledger hop of privacy, and the walk. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open PrunedLedger Hide KeyedHops
variable {U N Z : ℕ} {P : Params} {S : Scheme ℕ}

/-- the ledger hop with verdicts by plans and the walk, for any program A, any digest tx; o flips outputs -/
theorem ledger_hop (hP : P.Ok) (hS : S.Correct) (hN : 0 < N) (H : Hash ℕ) (A : AdvBox U) (tx o) {Q e e'} (h0 : 0 ≤ e)
    (k : ∀ s, A.Keeps Past.Admitted s ⟨[], [], [], false⟩) (c : ∀ s, One P S N H (A.side P tx o s) (!s) Q Z e e') :
    realFixed P S N H (tbl Z).atom (A.side P tx o false) - realFixed P S N H (tbl Z).atom (A.side P tx o true)
      ≤ 2 * Z * (e + e' + 3 * Q / N) := by
  have := ledger_walk hP hS hN H A tx o h0 k c; linarith

/-- the walk reads no key: the key table is met, and each reduction asks only the tags of its key -/
theorem walk_keys (hP : P.Ok) (H : Hash ℕ) (A : AdvBox U) (tx o s b) (k : A.Keeps Past.Admitted s ⟨[], [], [], false⟩) :
    (gameOne H (play' P S (A.side P tx o s)) .init [] []).Disc [] [] [] ∧ ∀ K T ρ, K :: T <:+ keyList Z →
      (((gameG P S H Z (A.side P tx o s)).pg b).red H keyPos T K ρ (vacant K.1)).Only (·.1 ∈ tagsOf K.1) :=
  have d := db_disc H _ fun _ F => UnstoppedGame.early_db hP _ (side_keeps A _ _ k) F
  ⟨d, fun _ _ ρ t => gameG_only _ d t ρ⟩

/-- the terms tested, and the end, when tests are answered by n (known terms are words under n) -/
def tests (n : T → T) : Play Tag → List T × Option Bool
  | .test x y k => let r := tests n (k (decide (n x = n y))); (x :: r.1, r.2)
  | .ret b => ([], some b) | _ => ([], none)
/-- one more honest value: in the first game all terms that a walk tests are known, but for the last before a halt -/
theorem walk_one {n : T → T} (w : ∀ v, n (.w v) = .w v) (rs) (h : Hon U T) (B l) :
    let r := tests n (gameT' P S rs (walks (.out false) (.out true) l) h B)
    (r.2 = some true ∧ ∀ x ∈ r.1, (n x).IsW) ∨ r.2 = some false ∧ ∀ x ∈ r.1.dropLast, (n x).IsW := by
  let G := fun p => ((tests n p).2 = some true ∧ ∀ x ∈ (tests n p).1, (n x).IsW) ∨
    (tests n p).2 = some false ∧ ∀ x ∈ (tests n p).1.dropLast, (n x).IsW
  have z : G (.ret false) := .inr ⟨rfl, nofun⟩
  have a : ∀ (k : Bool → Play Tag), G (k true) → k false = .ret false → ∀ l l', G (allEq l l' k) := fun k t f l => by
    induction l with
    | nil => intro l'; cases l'; exacts [t, (f ▸ z : G (k false))]
    | cons x l ih =>
      intro l'; cases l' with
      | nil => exact (f ▸ z : G (k false))
      | cons v l' =>
        show G (.test x (.w v) fun b => (if b = true then allEq l l' else pure false) k)
        simp only [G, tests, w]
        by_cases e : n x = .w v
        · have xw : (n x).IsW := e ▸ trivial
          simp only [e, decide_true, if_true]
          refine (ih l').imp (.imp_right fun c => List.forall_mem_cons.2 ⟨xw, c⟩) (.imp_right fun c y m => ?_)
          generalize (tests n (allEq l l' k)).1 = q at *
          cases q with
          | nil => cases m
          | cons => exact (List.mem_cons.1 m).elim (· ▸ xw) (c y)
        · simp only [e, decide_false, Bool.false_eq_true, if_false, show (pure false : M Bool) k = k false from rfl, f]
          exact .inr ⟨rfl, nofun⟩
  induction l with
  | nil => exact .inl ⟨rfl, nofun⟩
  | cons r l ih =>
    show G (walkT P (envT S rs) h r.1 r.2 fun b => gameT' P S rs (match Reply.words [b.toNat] with
      | .words [1] => walks (.out false) (.out true) l | _ => .out false) h B)
    unfold walkT
    rcases h.plans[r.1]? with _ | e
    · exact z
    dsimp only
    by_cases le : r.2.fee ≤ e.q.w
    · rw [if_pos le]; refine a _ ?_ ?_ _ _; exacts [ih, rfl]
    · rw [if_neg le]; exact z
end WalkPrivacy.WalkResults
