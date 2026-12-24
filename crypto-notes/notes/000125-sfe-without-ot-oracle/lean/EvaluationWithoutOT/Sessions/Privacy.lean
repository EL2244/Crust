import EvaluationWithoutOT.Sessions.Hiding
import Shared.Cryptography.Ideal.Simulation

/-!
# An adversary faces one session

Since the honest key stays hidden, the oracle may as well refuse every query that names it. The adversary then has only
one role in each session of that key, and these sessions are fresh. So privacy against a semi-honest party can be proved
in a single session.
-/

noncomputable section
namespace EvaluationWithoutOT
open Cryptography (QueryAlg HasQueries)
variable {Addr Req Ans X α : Type} (S : ℕ → Service Addr Req Ans)

/-- The session `x` as an oracle for somebody who has the key of the role `j`, and may show it or not. -/
def Service.access (S : Service Addr Req Ans) (j : Role) (x : Addr → ℕ) (r : Bool × Req) : Ans :=
  S.serve (if r.1 then {j} else ∅) r.2 x

open Classical in
/-- The oracle that refuses the queries that name `k`. -/
def censored (k : Key) (O : Tables Addr) (q : Query Req) : Answer Ans :=
  if q.Mentions k then .reply none else oracle S O q

open Classical in
/-- The tables with the session of the keys `sk` replaced by `x`. -/
def replaceSession (O : Tables Addr) (κ : ℕ) (sk : Role → ℕ) (x : Addr → ℕ) : Tables Addr
  | .gen k => O (.gen k)
  | .data κ' sk' a => if κ' = κ ∧ sk' = sk then x a else O (.data κ' sk' a)

variable {S} {s κ q : ℕ} {μ : Law (Tables Addr)} {known : Finset Key} {sk : Role → ℕ}

/-! ## Refusing the honest key -/

/-- Refusing the honest key hardly changes the output of an algorithm, even one that is given the public key and all the
sessions. -/
theorem IsSource.censor (src : IsSource S s μ known) (le : κ ≤ s) (pos : 0 < (S κ).keys) (j : Role)
    (f : Surroundings Addr → (Query Req → Answer Ans) → α) (few : ∀ x, HasQueries (f x) q) :
    ((uniformBelow (S κ).keys).ex fun a => μ.pr fun O => ⟨κ, j, a⟩ ∈ known ∨
      f (surroundings S O ⟨κ, j, a⟩) (censored S ⟨κ, j, a⟩ O) ≠ f (surroundings S O ⟨κ, j, a⟩) (oracle S O)) ≤
      2 * (q + known.card) / (S κ).keys := by
  choose A few run using few
  refine le_trans (Law.ex_mono _ fun a => Law.pr_mono _ fun O => Or.imp_right fun differ => ?_)
    (src.key_hidden le pos j A few)
  rw [← run, ← run] at differ
  exact by_contra fun h => differ (QueryAlg.run_congr fun x hx => ite_eq_right fun m => h ⟨x, hx, m⟩)

/-- If a header has secret keys, then any key for one of its public keys is among them. -/
theorem eq_of_resolve {O : Tables Addr} {H : Header} (found : resolve S O H = some sk) {j : Role} {a : ℕ}
    (h : IsKeyFor S O (H.key j) a) : sk j = a := by
  obtain ⟨keys, only⟩ := theOnly_eq_some.1 found
  rw [← only (Function.update sk j a) (by grind), Function.update_self]

theorem replaceSession_gen (O : Tables Addr) (x : Addr → ℕ) (k : Key) :
    replaceSession O κ sk x (.gen k) = O (.gen k) := rfl

theorem resolve_replaceSession (O : Tables Addr) (x : Addr → ℕ) :
    resolve S (replaceSession O κ sk x) = resolve S O := rfl

theorem session_replaceSession (O : Tables Addr) (x : Addr → ℕ) : session (replaceSession O κ sk x) κ sk = x :=
  funext fun _ => ite_eq_left ⟨rfl, rfl⟩

theorem session_replaceSession_of_ne (O : Tables Addr) (x : Addr → ℕ) {κ' : ℕ} {sk' : Role → ℕ}
    (h : ¬(κ' = κ ∧ sk' = sk)) : session (replaceSession O κ sk x) κ' sk' = session O κ' sk' :=
  funext fun _ => ite_eq_right h

/-- A session with an unknown key may be drawn afresh. -/
theorem IsSource.ex_replaceSession (src : IsSource S s μ known) (le : κ ≤ s) (valid : ∀ j, sk j < (S κ).keys)
    (new : ∃ j, ⟨κ, j, sk j⟩ ∉ known) (φ : Tables Addr → ℝ) :
    μ.ex φ = μ.ex fun O => (S κ).sessionLaw.ex fun x => φ (replaceSession O κ sk x) := by
  classical
  rw [← src.fresh κ le sk valid new, ← src.indep (Set.range (Cell.data κ sk)) φ]
  refine Law.ex_congr _ fun O => Law.ex_congr _ fun O' => congrArg φ (funext fun c => ?_)
  cases c <;> grind [Set.piecewise, replaceSession, session]

/-- Without the key of the role `!j`, a query to the oracle is at most one request to the session in the role `j`. -/
theorem censored_by_access (O : Tables Addr) (κ : ℕ) (sk : Role → ℕ) (j : Role) (q : Query Req) :
    ∃ C : QueryAlg (Bool × Req) Ans (Answer Ans), C.AtMost 1 ∧
      ∀ x, C.run ((S κ).access j x) = censored S ⟨κ, !j, sk !j⟩ (replaceSession O κ sk x) q := by
  by_cases named : q.Mentions ⟨κ, !j, sk !j⟩
  · exact ⟨.ret (.reply none), by simp, fun x => (ite_eq_left named).symm⟩
  simp only [censored, ite_eq_right named]
  rcases q with k | p | ⟨H, shown, r⟩
  · exact ⟨.ret (oracle S O (.gen k)), by simp, fun _ => rfl⟩
  · exact ⟨.ret (oracle S O (.test p)), by simp, fun _ => rfl⟩
  by_cases ours : H.κ = κ ∧ resolve S O H = some sk
  · obtain ⟨rfl, found⟩ := ours
    refine ⟨.ask (decide (shown j = some (sk j)), r) fun a => .ret (.reply (some a)), by simp, fun x => ?_⟩
    have hidden : shown (!j) ≠ some (sk !j) := fun h => named ⟨rfl, h⟩
    have roles : {i | shown i = some (sk i)} = if shown j = some (sk j) then {j} else ∅ := by
      ext i
      split_ifs <;> cases i <;> cases j <;> simp_all
    simp [oracle, resolve_replaceSession, found, session_replaceSession, Service.access, roles]
  · refine ⟨.ret (oracle S O (.ask H shown r)), by simp, fun x => ?_⟩
    simp only [QueryAlg.run_ret, oracle, resolve_replaceSession]
    cases found : resolve S O H with
    | none => rfl
    | some sk' =>
      have other : ¬(H.κ = κ ∧ sk' = sk) := fun h => ours ⟨h.1, h.2 ▸ found⟩
      simp only [Option.map_some, session_replaceSession_of_ne O x other]

/-! ## Privacy against a semi-honest party -/

/-- The views `v` and `v'` are functions of a fresh session. No algorithm that makes `q` requests to that session in
the role `j` accepts the first more often than the second by more than `ε`. -/
def Service.HidesFrom (S : Service Addr Req Ans) (j : Role) (q : ℕ) (ε : ℝ) (v v' : (Addr → ℕ) → X) : Prop :=
  ∀ A : X → QueryAlg (Bool × Req) Ans Bool, (∀ y, (A y).AtMost q) →
    (S.sessionLaw.pr fun x => (A (v x)).run (S.access j x) = true) ≤
      (S.sessionLaw.pr fun x => (A (v' x)).run (S.access j x) = true) + ε

/-- Two honest parties draw their keys. The one with the role `j` has a view `v`, which depends on the two public keys,
on its own secret key and on their session (`none` after a collision). This is the probability that `D` accepts it. -/
def accepts (S : ℕ → Service Addr Req Ans) (μ : Law (Tables Addr)) (κ : ℕ) (j : Role)
    (v : (Role → ℕ) → ℕ → Option (Addr → ℕ) → X) (D : X → QueryAlg (Query Req) (Answer Ans) Bool) : ℝ :=
  μ.ex fun O => (uniformBelow (S κ).keys).ex fun own => (uniformBelow (S κ).keys).pr fun other =>
    let pk (i : Role) := O (.gen ⟨κ, i, if i = j then own else other⟩)
    (D (v pk own (sessionOf S O ⟨κ, pk⟩))).run (oracle S O) = true

/-- What `D` says when it has the oracle `o`. The view needs only the surroundings `x` of the other party's key. -/
private def decision (κ : ℕ) (j : Role) (v : (Role → ℕ) → ℕ → Option (Addr → ℕ) → X)
    (D : X → QueryAlg (Query Req) (Answer Ans) Bool) (own : ℕ) (x : Surroundings Addr) (o : Query Req → Answer Ans) :
    Bool :=
  let pk (i : Role) := if i = j then x.others own else x.pk
  (D (v pk own (x.session ⟨κ, pk⟩))).run o

variable (S μ known κ) in
/-- The probability that the other party's key is unknown, and that `D` accepts when the oracle refuses that key. -/
def acceptsCensored (j : Role) (v : (Role → ℕ) → ℕ → Option (Addr → ℕ) → X)
    (D : X → QueryAlg (Query Req) (Answer Ans) Bool) (own other : ℕ) : ℝ :=
  μ.pr fun O => ⟨κ, !j, other⟩ ∉ known ∧
    decision κ j v D own (surroundings S O ⟨κ, !j, other⟩) (censored S ⟨κ, !j, other⟩ O) = true

variable {ε : ℝ} {v v' : (Role → ℕ) → ℕ → Option (Addr → ℕ) → X} {D : X → QueryAlg (Query Req) (Answer Ans) Bool}

/-- The distinguisher hardly notices that the other party's key is refused. -/
theorem IsSource.accepts_near_censored (src : IsSource S s μ known) (le : κ ≤ s) (pos : 0 < (S κ).keys) (j : Role)
    (v : (Role → ℕ) → ℕ → Option (Addr → ℕ) → X) (few : ∀ y, (D y).AtMost q) :
    |accepts S μ κ j v D -
      (uniformBelow (S κ).keys).ex fun own => (uniformBelow (S κ).keys).ex (acceptsCensored S κ μ known j v D own)| ≤
      2 * (q + known.card) / (S κ).keys := by
  have real : accepts S μ κ j v D = (uniformBelow (S κ).keys).ex fun own => (uniformBelow (S κ).keys).ex fun other =>
      μ.pr fun O => decision κ j v D own (surroundings S O ⟨κ, !j, other⟩) (oracle S O) = true := by
    rw [accepts, Law.ex_comm]
    refine Law.ex_congr _ fun own => (Law.ex_comm ..).trans (Law.ex_congr _ fun other => μ.pr_congr fun O => ?_)
    have pk (i : Role) : O (.gen ⟨κ, i, if i = j then own else other⟩) =
        if i = j then O (.gen ⟨κ, !(!j), own⟩) else O (.gen ⟨κ, !j, other⟩) := by cases i <;> cases j <;> rfl
    simp only [pk, decision, surroundings]
  rw [real]
  refine Law.abs_ex_sub_le_const _ fun own => le_trans (Law.abs_ex_sub_le _ fun other => ?_)
    (src.censor le pos (!j) (decision κ j v D own) fun _ => (few _).hasQueries)
  refine abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (μ.pr_le_add ?_), sub_le_iff_le_add.2 (μ.pr_le_add ?_)⟩
  all_goals
    intro O
    generalize decision κ j v D own _ (oracle S O) = real
    generalize decision κ j v D own _ _ = refused
    cases real <;> cases refused <;> simp [em]

/-- When all else is fixed, a distinguisher with the censored oracle has access only to the one session. -/
theorem Service.HidesFrom.censored {j : Role} {v v' : Option (Addr → ℕ) → X}
    (hides : (S κ).HidesFrom j q ε (fun x => v (some x)) fun x => v' (some x)) (nonneg : 0 ≤ ε)
    (lost : v none = v' none) (O : Tables Addr) (valid : ∀ i, sk i < (S κ).keys) (few : ∀ y, (D y).AtMost q) :
    let accepts (v : Option (Addr → ℕ) → X) := (S κ).sessionLaw.pr fun x =>
      (D (v (sessionOf S (replaceSession O κ sk x) ⟨κ, fun i => O (.gen ⟨κ, i, sk i⟩)⟩))).run
        (censored S ⟨κ, !j, sk !j⟩ (replaceSession O κ sk x)) = true
    accepts v ≤ accepts v' + ε := by
  simp only [sessionOf, resolve_replaceSession]
  cases found : resolve S O ⟨κ, fun i => O (.gen ⟨κ, i, sk i⟩)⟩ with
  | none => simpa [lost] using nonneg
  | some sk' =>
    obtain rfl : sk' = sk := funext fun i => eq_of_resolve found ⟨valid i, rfl⟩
    choose C once run using censored_by_access (S := S) O κ sk' j
    simpa only [QueryAlg.run_subst, run, Option.map_some, session_replaceSession] using
      hides (fun y => (D y).subst C) fun y => ((few y).subst once).mono (by omega)

/-- That session is fresh, because the other party's key is unknown. -/
theorem IsSource.acceptsCensored_le (src : IsSource S s μ known) (le : κ ≤ s) {j : Role} (nonneg : 0 ≤ ε)
    {own other : ℕ} (ownValid : own < (S κ).keys) (otherValid : other < (S κ).keys)
    (lost : ∀ pk, v pk own none = v' pk own none)
    (hides : ∀ pk, (S κ).HidesFrom j q ε (fun x => v pk own (some x)) fun x => v' pk own (some x))
    (few : ∀ y, (D y).AtMost q) :
    acceptsCensored S κ μ known j v D own other ≤ acceptsCensored S κ μ known j v' D own other + ε := by
  by_cases old : (⟨κ, !j, other⟩ : Key) ∈ known
  · simpa [acceptsCensored, old] using nonneg
  let sk (i : Role) := if i = j then own else other
  have valid (i) : sk i < (S κ).keys := by simp only [sk]; split_ifs <;> assumption
  have hidden : sk (!j) = other := by simp [sk]
  have afresh (E : Tables Addr → Prop) :
      μ.pr E = μ.ex fun O => (S κ).sessionLaw.pr fun x => E (replaceSession O κ sk x) :=
    src.ex_replaceSession le valid ⟨!j, hidden.symm ▸ old⟩ _
  simp only [acceptsCensored, old, not_false_eq_true, true_and]
  rw [afresh, afresh, ← μ.ex_const ε, ← Law.ex_add]
  refine Law.ex_mono _ fun O => ?_
  have pk (i : Role) :
      (if i = j then O (.gen ⟨κ, !(!j), own⟩) else O (.gen ⟨κ, !j, other⟩)) = O (.gen ⟨κ, i, sk i⟩) := by
    cases i <;> cases j <;> rfl
  simpa only [decision, surroundings, replaceSession_gen, pk, hidden] using
    (hides fun i => O (.gen ⟨κ, i, sk i⟩)).censored nonneg (lost _) O valid few

/-- **Two views that cannot be told apart with their own session cannot be told apart with the whole oracle.** -/
theorem IsSource.accepts_le (src : IsSource S s μ known) (le : κ ≤ s) (pos : 0 < (S κ).keys) (j : Role)
    (nonneg : 0 ≤ ε) (lost : ∀ pk own, v pk own none = v' pk own none)
    (hides : ∀ pk own, (S κ).HidesFrom j q ε (fun x => v pk own (some x)) fun x => v' pk own (some x))
    (few : ∀ y, (D y).AtMost q) :
    accepts S μ κ j v D ≤ accepts S μ κ j v' D + ε + 4 * (q + known.card) / (S κ).keys := by
  have first := (abs_sub_le_iff.1 (src.accepts_near_censored le pos j v few)).1
  have last := (abs_sub_le_iff.1 (src.accepts_near_censored le pos j v' few)).2
  have middle := (uniformBelow (S κ).keys).ex_mono_support fun own ownValid =>
    (uniformBelow (S κ).keys).ex_mono_support fun other otherValid =>
      src.acceptsCensored_le le nonneg ((mem_support_uniformBelow pos).1 ownValid)
        ((mem_support_uniformBelow pos).1 otherValid) (lost · own) (hides · own) few
  simp only [Law.ex_add, Law.ex_const] at middle
  rw [mul_div_assoc] at first last ⊢
  linarith

end EvaluationWithoutOT
