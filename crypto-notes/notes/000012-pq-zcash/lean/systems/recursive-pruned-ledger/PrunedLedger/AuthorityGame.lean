import PrunedLedger.TokenTheft
/-! Authority as one game. -/
namespace PrunedLedger.LedgerResults
open M M.ForgeryGame
open scoped BigOperators
variable {T : Table} (hT : T.Ok) (H : Hash Nat) (S : Scheme Nat) (G : Tokens) (Q : Kem) (dc : Nat)
include hT
open Classical in
/-- Authority as one game: enrolment, MACs, the device's checks, one-time keys, stripping, corruption, a derived chain.
The claims of owners_derived_chain and owners_enrol_place and 'vr is enrolled' fail without a break with at most the probability of the forgery bound. -/
theorem authority_game (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) {U n : Nat} [NeZero n] {X Y : Type} [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] (enc : X ⊕ Y → List Nat) (un) (B : AdvW U X Y) {ε1 ε1' ε2 : ℚ} {L q : Nat} :
    let A := B.raw T H S G Q dc enc un [] [] []
    A.Lim L (fun _ => []) q → (∀ a i, advEuf H S G n enc a A i false ≤ ε1) → (∀ a i, advEuf H S G n enc a A i true ≤ ε1') →
    (∀ a, (∀ γ, adv1 H S G n enc a A γ ≤ ε2 ∧ adv2 H S G n enc a A γ ≤ ε2) ∧ ∀ i, adv3 H S G n enc a A i ≤ ε2) →
    𝔼 sd : Fin U → Fin n, (let z := playW T H S G Q enc un sd B ⟨[], [], [], [], []⟩
      ind (¬ z.1.Sound T H S G dc enc sd z.2.1 ∨ z.1.Theft T H S G dc enc sd z.2.1 z.2.2.1 z.2.2.2)) ≤
      U * (L * (ε1 + ε1' + 5 * ε2) + (2 * ε2 + q / n)) := by
  intro A lim h1 h1' h2
  refine le_trans (Finset.expect_le_expect fun sd _ => ?_) (bound lim h1 h1' h2)
  simp only []
  rw [ind]; split <;> rename_i h
  exacts [(congrArg ind (rawW B ⟨[], [], [], [], []⟩ [] [] [] ⟨rfl, nofun, nofun, nofun, nofun⟩
    ((of_decide_eq_true h).elim id (theft hT hl (play_ok B ⟨[], [], [], [], []⟩ ⟨nofun, nofun⟩))))).ge, ind_nn _]
open Classical in
/-- **Theft.** Its probability is at most the forgery bound plus the probability that the finder names a break among the calls
of the chain, the devices' runs and enrolments, and the note. -/
theorem theft_bound (hl : ∀ r ∈ T.rows, 1 ≤ r.lam) {U n : Nat} [NeZero n] {X Y : Type} [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] (enc : X ⊕ Y → List Nat) (un) (B : AdvW U X Y) {ε1 ε1' ε2 : ℚ} {L q : Nat} :
    let A := B.raw T H S G Q dc enc un [] [] []; let z := fun sd : Fin U → Fin n => playW T H S G Q enc un sd B ⟨[], [], [], [], []⟩
    A.Lim L (fun _ => []) q → (∀ a i, advEuf H S G n enc a A i false ≤ ε1) → (∀ a i, advEuf H S G n enc a A i true ≤ ε1') →
    (∀ a, (∀ γ, adv1 H S G n enc a A γ ≤ ε2 ∧ adv2 H S G n enc a A γ ≤ ε2) ∧ ∀ i, adv3 H S G n enc a A i ≤ ε2) →
    𝔼 sd, ind ((z sd).1.Steals T H S G dc enc sd (z sd).2.1 (z sd).2.2.1 (z sd).2.2.2) ≤
      U * (L * (ε1 + ε1' + 5 * ε2) + (2 * ε2 + q / n)) + 𝔼 sd, ind (∃ b, finder H ((z sd).2.1.all T H dc ++ (z sd).1.calls T H ++
        (z sd).2.2.1.calls H [(z sd).2.2.2]) = some b ∧ Break H b) := by
  intro A z lim h1 h1' h2
  refine le_trans ?_ (add_le_add_left (authority_game hT H S G Q dc hl enc un B lim h1 h1' h2) _)
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun sd _ => ?_
  rw [ind]; split <;> rename_i h
  swap; · exact add_nonneg (ind_nn _) (ind_nn _)
  rcases upTo_iff.2 fun c : Clean H _ => (⟨c, of_decide_eq_true h⟩ : (z sd).1.Theft T H S G dc enc sd _ _ _) with t | t
  · exact le_add_of_le_of_nonneg (congrArg ind (decide_eq_true (.inr t))).ge (ind_nn _)
  · exact le_add_of_nonneg_of_le (ind_nn _) (congrArg ind (decide_eq_true t)).ge
omit hT in
/-- every logged request passed the device's checks, and every card the test of enrolment -/
theorem authority_game_log {U n : Nat} {X Y : Type} [DecidableEq X] [DecidableEq Y] (enc : X ⊕ Y → List Nat) (un) (B : AdvW U X Y)
    (sd : Fin U → Fin n) : let s := (playW T H S G Q enc un sd B ⟨[], [], [], [], []⟩).1
    (∀ r ∈ s.log, r.R.Seen T H ∧ D5 H Q (r.R.acct H) (T.rowOf r.R.eff) r.R.toRun r.ps) ∧
    ∀ c ∈ s.cards, c.A.thr = 1 ∧ c.π = 0 ∨ Enrols T H S (sd c.a) c.A c.π :=
  have k := play_ok B ⟨[], [], [], [], []⟩ ⟨nofun, nofun⟩; ⟨fun r m => ⟨(k.2 r m).2.1, (k.2 r m).2.2.1.1⟩, fun c m => (k.1 c m).enrols⟩
end PrunedLedger.LedgerResults
