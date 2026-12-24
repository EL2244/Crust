import Ledger.ForgeryBound
/-! The forgery bound for the event ¬ NoForgery -/
namespace PrunedLedger.Forge
set_option synthInstance.maxSize 4000
variable (P : Params) (H : Hash Nat) (S : Scheme Nat) {U n : Nat}
/-- the adversary of the forgery game; at the end it names an account and a witnessed form -/
inductive AdvY (U : Nat) | out (a : Fin U) (Y : WForm)
  | ask (a : Fin U) (R : Run Nat) (k : Option Nat → AdvY U) | corrupt (a : Fin U) (k : Nat → AdvY U)
/-- a is uncorrupted and Y holds a forgery under its key, given the log of runs -/
def forgesY (sk : Fin U → Fin n) : AdvY U → List (Run Nat) → List (Fin U) → Bool
  | .out a Y, runs, cor => a ∉ cor ∧ ¬ NoForgery H S runs (S.pub (sigKey H (sk a))) Y
  | .ask a R k, runs, cor => match toSign P H (S.pub (sigKey H (sk a))) R with
    | some m => forgesY sk (k (some (S.sign (sigKey H (sk a)) m))) (R :: runs) cor
    | none => forgesY sk (k none) runs cor
  | .corrupt a k, runs, cor => forgesY sk (k (sk a)) runs (a :: cor)
/-- keep the log, and name the first witness of S that verifies on a message not in it -/
def AdvY.names (avk : Fin U → Nat) : AdvY U → List (Run Nat) → Adv U
  | .out a Y, runs => let m := fun j => msg H (Y.eff.tx H) (Y.s j).lo (Y.s j).hi
    let j := ((List.range Y.eff.c).find? fun j => S.ver (avk a) (m j) (Y.s j).sig ∧
      ¬ ∃ R ∈ runs, R.avk = avk a ∧ R.msg H = m j).getD 0
    .out a (m j) (Y.s j).sig
  | .ask a R k, runs => .ask a R fun s => (k s).names avk (if s.isSome then R :: runs else runs)
  | .corrupt a k, runs => .corrupt a fun x => (k x).names avk runs
theorem names_win (sk : Fin U → Fin n) (B : AdvY U) : ∀ runs cor log,
    (∀ x ∈ log, ∃ R ∈ runs, R.avk = S.pub (sigKey H (sk x.1)) ∧ R.msg H = x.2) → forgesY P H S sk B runs cor →
    forges P H S sk (B.names H S (fun a => S.pub (sigKey H (sk a))) runs) log cor := by
  induction B with
  | out a Y =>
    intro runs cor log l h
    simp only [forgesY, decide_eq_true_eq, NoForgery, not_forall] at h
    obtain ⟨c, j, hj, -, v, no⟩ := h
    simp only [AdvY.names]
    generalize e : List.find? _ _ = o
    cases o with
    | none => exact absurd (decide_eq_true ⟨v, no⟩) (List.find?_eq_none.1 e j (List.mem_range.2 hj))
    | some i =>
      have := List.find?_some e
      rw [decide_eq_true_eq] at this
      simp only [forges, Option.getD_some, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨c, fun m => this.2 (l _ m)⟩, this.1⟩
  | ask a R k ih =>
    intro runs cor log l h
    simp only [forgesY, AdvY.names, forges] at h ⊢
    cases e : toSign P H (S.pub (sigKey H (sk a))) R <;> rw [e] at h
    · exact ih _ _ _ _ l h
    · simp only [toSign, Option.ite_none_right_eq_some, Option.some.injEq] at e
      exact ih _ _ _ _ (List.forall_mem_cons.2 ⟨⟨R, .head _, e.1.1, e.2⟩,
        fun x m => let ⟨R, a, b⟩ := l x m; ⟨R, .tail _ a, b⟩⟩) h
  | corrupt a k ih => exact fun runs cor log l h => ih _ _ _ _ l h
theorem forgeryY_bound [NeZero n] (A : (Fin U → Nat × Nat) → AdvY U) {ε1 ε2 : ℚ}
    (h1 : ∀ i, advEuf P H S (fun k => (A k).names H S (fun a => (k a).1) []) n i ≤ ε1)
    (h2 : ∀ i, advPrf P H S (fun k => (A k).names H S (fun a => (k a).1) []) n i ≤ ε2) :
    (pr fun sk : Fin U → Fin n => forgesY P H S sk (A fun a => hostKeys H S (sk a)) [] []) ≤ U * (ε1 + ε2) := by
  refine le_trans (Finset.expect_le_expect fun sk _ => ?_) (forgery_bound P H S _ h1 h2)
  split
  · exact (if_pos (names_win P H S sk _ [] [] [] nofun ‹_›)).ge
  · split <;> simp
end PrunedLedger.Forge
