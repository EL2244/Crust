import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
/-! Per-challenge perfect WI on Good views implies WI against every adaptive strategy.
Histories are lists, newest first, so causality holds by construction: with coins fixed, a prover
is a map (challenges so far) → next message, a strategy is a map (messages so far) → next challenge.
Openings are further rounds (challenge = positions, message = answers). -/
namespace HashProofs.AdaptiveIndist
open Finset
variable {Msg C : Type*}

abbrev View (Msg C : Type*) := List Msg × List C

/-- view after n rounds of deterministic prover P against deterministic strategy S -/
def run (P : List C → Msg) (S : List Msg → C) : ℕ → View Msg C
  | 0 => ([], [])
  | n + 1 => (P (run P S n).2 :: (run P S n).1,
      S (P (run P S n).2 :: (run P S n).1) :: (run P S n).2)

/-- messages of P when fed the fixed challenge list -/
def fed (P : List C → Msg) : List C → List Msg
  | [] => []
  | _ :: cs => P cs :: fed P cs

/-- challenges S gives on the fixed message list -/
def chal (S : List Msg → C) : List Msg → List C
  | [] => []
  | m :: ms => S (m :: ms) :: chal S ms

theorem run_eq_iff (P : List C → Msg) (S : List Msg → C) (n : ℕ) (v : View Msg C) :
    run P S n = v ↔ (v.2.length = n ∧ chal S v.1 = v.2) ∧ fed P v.2 = v.1 := by
  induction n generalizing v with
  | zero =>
    obtain ⟨ms, cs⟩ := v
    constructor
    · intro h; cases h; simp [chal, fed]
    · rintro ⟨⟨h1, -⟩, h3⟩
      have : cs = [] := List.length_eq_zero_iff.mp h1
      subst this
      have : ms = [] := h3.symm
      subst this; rfl
  | succ n ih =>
    obtain ⟨ms, cs⟩ := v
    constructor
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := (ih (run P S n)).mp rfl
      rw [← h]
      simp [run, chal, fed, h1, h2, h3]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      cases cs with
      | nil => simp at h1
      | cons c cs =>
        simp only [fed] at h3
        subst h3
        simp only [chal, List.cons.injEq] at h2
        have h : run P S n = (fed P cs, cs) :=
          (ih _).mpr ⟨⟨by simpa using h1, h2.2⟩, rfl⟩
        simp [run, h, h2.1]

variable [DecidableEq Msg] [DecidableEq C] {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

/-- p_w(v): mass of the coins on which the prover, fed v's challenges, sends v's messages -/
noncomputable def pFed (μ : Ω → ℝ) (P : Ω → List C → Msg) (v : View Msg C) : ℝ :=
  ∑ r, if fed (P r) v.2 = v.1 then μ r else 0

/-- mass of view v in the n-round run against S -/
noncomputable def pRun (μ : Ω → ℝ) (P : Ω → List C → Msg) (S : List Msg → C) (n : ℕ)
    (v : View Msg C) : ℝ :=
  ∑ r, if run (P r) S n = v then μ r else 0

/-- Pr[v] = p_w(v) * 1[consistent] -/
theorem pRun_eq (μ : Ω → ℝ) (P : Ω → List C → Msg) (S : List Msg → C) (n : ℕ) (v : View Msg C) :
    pRun μ P S n v = if v.2.length = n ∧ chal S v.1 = v.2 then pFed μ P v else 0 := by
  unfold pRun pFed
  simp only [run_eq_iff]
  by_cases h : v.2.length = n ∧ chal S v.1 = v.2 <;> simp [h]

/-- (PWI) for two provers (two witnesses; coin spaces and weights may differ) -/
def PWI (Good : View Msg C → Prop) (n : ℕ) (μ : Ω → ℝ) (P : Ω → List C → Msg)
    (μ' : Ω' → ℝ) (P' : Ω' → List C → Msg) : Prop :=
  ∀ v, v.2.length = n → Good v → pFed μ P v = pFed μ' P' v

variable {Good : View Msg C → Prop} {n : ℕ} {μ : Ω → ℝ} {P : Ω → List C → Msg}
  {μ' : Ω' → ℝ} {P' : Ω' → List C → Msg}

/-- adaptive WI, pointwise -/
theorem adaptiveWI (h : PWI Good n μ P μ' P') (S : List Msg → C) (v : View Msg C) (hv : Good v) :
    pRun μ P S n v = pRun μ' P' S n v := by
  rw [pRun_eq, pRun_eq]
  split_ifs with hc
  · exact h v hc.1 hv
  · rfl

/-- counting form for uniform coins -/
theorem adaptive_wi_card
    (h : ∀ v : View Msg C, v.2.length = n → Good v →
      (univ.filter fun r => fed (P r) v.2 = v.1).card
        = (univ.filter fun r => fed (P' r) v.2 = v.1).card)
    (S : List Msg → C) (v : View Msg C) (hv : Good v) :
    (univ.filter fun r => run (P r) S n = v).card
      = (univ.filter fun r => run (P' r) S n = v).card := by
  simp only [run_eq_iff]
  by_cases hc : v.2.length = n ∧ chal S v.1 = v.2
  · simpa [hc] using h v hc.1 hv
  · simp [hc]

theorem sum_push {A : Type*} [DecidableEq A] (μ : Ω → ℝ) (f : Ω → A) (φ : A → ℝ) (s : Finset A)
    (hs : ∀ r, f r ∈ s) :
    ∑ r, μ r * φ (f r) = ∑ v ∈ s, (∑ r, if f r = v then μ r else 0) * φ v := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [ite_mul, hs r]

/-- adaptive WI, test-function form: every φ vanishing off Good has the same expectation -/
theorem adaptive_wi_test (h : PWI Good n μ P μ' P') (S : List Msg → C) (φ : View Msg C → ℝ)
    (hφ : ∀ v, ¬ Good v → φ v = 0) :
    ∑ r, μ r * φ (run (P r) S n) = ∑ r, μ' r * φ (run (P' r) S n) := by
  let s := univ.image (fun r => run (P r) S n) ∪ univ.image (fun r => run (P' r) S n)
  rw [sum_push μ (fun r => run (P r) S n) φ s (by intro r; simp [s]),
    sum_push μ' (fun r => run (P' r) S n) φ s (by intro r; simp [s])]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : Good v
  · have := adaptiveWI h S v hv
    unfold pRun at this
    rw [this]
  · simp [hφ v hv]

/-- output law "view if Good, else bot": every test of it (φ on Good views, constant b on abort)
has the same expectation; φ = 0, b = 1 is the abort rate -/
theorem adaptive_wi_abort [DecidablePred Good] (h : PWI Good n μ P μ' P') (htot : ∑ r, μ r = ∑ r, μ' r)
    (S : List Msg → C) (φ : View Msg C → ℝ) (b : ℝ) :
    ∑ r, μ r * (if Good (run (P r) S n) then φ (run (P r) S n) else b)
      = ∑ r, μ' r * (if Good (run (P' r) S n) then φ (run (P' r) S n) else b) := by
  have key := adaptive_wi_test h S (fun v => if Good v then φ v - b else 0) (by intro v hv; simp [hv])
  have e : ∀ v, (if Good v then φ v else b) = (if Good v then φ v - b else 0) + b := by
    intro v; split_ifs <;> simp
  simp only [e, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, htot, key]

/-- randomised strategies with coins independent of the prover's; the test sees S's coins -/
theorem adaptive_wi_rand [DecidablePred Good] {Ξ : Type*} [Fintype Ξ] (h : PWI Good n μ P μ' P')
    (htot : ∑ r, μ r = ∑ r, μ' r) (ν : Ξ → ℝ) (S : Ξ → List Msg → C)
    (φ : Ξ → View Msg C → ℝ) (b : Ξ → ℝ) :
    ∑ x, ν x * ∑ r, μ r * (if Good (run (P r) (S x) n) then φ x (run (P r) (S x) n) else b x)
      = ∑ x, ν x *
        ∑ r, μ' r * (if Good (run (P' r) (S x) n) then φ x (run (P' r) (S x) n) else b x) :=
  Finset.sum_congr rfl fun x _ => by rw [adaptive_wi_abort h htot]

omit [DecidableEq Msg] [DecidableEq C] in
theorem fed_length (Q : List C → Msg) (cs : List C) : (fed Q cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [fed, ih]

omit [DecidableEq Msg] [DecidableEq C] in
theorem exists_nonadaptive [Nonempty C] (cs : List C) :
    ∃ g : ℕ → C, ∀ ms : List Msg, ms.length = cs.length → chal (fun l => g l.length) ms = cs := by
  classical
  have aux : ∀ (g g' : ℕ → C) (ms : List Msg), (∀ i ≤ ms.length, g i = g' i) →
      chal (fun l => g l.length) ms = chal (fun l => g' l.length) ms := by
    intro g g' ms
    induction ms with
    | nil => intro _; rfl
    | cons m ms ih =>
      intro hh
      simp only [chal]
      rw [hh _ le_rfl, ih (fun i hi => hh i (by simp; omega))]
  induction cs with
  | nil =>
    refine ⟨fun _ => Classical.arbitrary C, fun ms hm => ?_⟩
    have : ms = [] := List.length_eq_zero_iff.mp hm
    subst this; rfl
  | cons c cs ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨fun i => if i = cs.length + 1 then c else g i, fun ms hm => ?_⟩
    cases ms with
    | nil => simp at hm
    | cons m ms =>
      have hl : ms.length = cs.length := by simpa using hm
      have := aux (fun i => if i = cs.length + 1 then c else g i) g ms
        (fun i hi => by rw [if_neg (by omega)])
      simp only [chal]
      rw [this, hg ms hl]
      simp [hl]

/-- PWI is necessary: equality against non-adaptive strategies already forces it -/
theorem pwi_necessary [Nonempty C]
    (h : ∀ (g : ℕ → C) v, Good v →
      pRun μ P (fun l => g l.length) n v = pRun μ' P' (fun l => g l.length) n v) :
    PWI Good n μ P μ' P' := by
  intro v hn hv
  by_cases hl : v.1.length = v.2.length
  · obtain ⟨g, hg⟩ := exists_nonadaptive (Msg := Msg) v.2
    have := h g v hv
    rwa [pRun_eq, pRun_eq, if_pos ⟨hn, hg _ hl⟩, if_pos ⟨hn, hg _ hl⟩] at this
  · have : ∀ Q : List C → Msg, fed Q v.2 ≠ v.1 := fun Q e => hl (by rw [← e, fed_length])
    simp [pFed, this]

/-! Statistical WI at each fixed challenge is not enough. -/
section Counter
variable {X : Type*} [DecidableEq X] [Fintype X]
/-- m₁ = r; m₂ leaks the witness bit iff c₁ = m₁ -/
def leakP (w : Bool) (r : X) : List X → X ⊕ Bool
  | [] => .inl r
  | c :: _ => .inr (if c = r then w else false)
def echoS (d : X) : List (X ⊕ Bool) → X
  | .inl x :: _ => x
  | _ => d

/-- at each fixed challenge pair the two witnesses differ on exactly one coin value -/
theorem counter_fixed (c₁ c₂ : X) :
    (univ.filter fun r : X => fed (leakP true r) [c₂, c₁] ≠ fed (leakP false r) [c₂, c₁]).card
      = 1 := by
  have : (univ.filter fun r : X => fed (leakP true r) [c₂, c₁] ≠ fed (leakP false r) [c₂, c₁])
      = {c₁} := by
    ext r; simp [fed, leakP, eq_comm]
  simp [this]

omit [Fintype X] in
/-- against the echo strategy the last message is always the witness -/
theorem counter_adaptive (w : Bool) (r d : X) :
    (run (leakP w r) (echoS d) 2).1.head? = some (.inr w) := by
  simp [run, leakP, echoS]
end Counter

#print axioms run_eq_iff
#print axioms adaptiveWI
#print axioms adaptive_wi_card
#print axioms adaptive_wi_test
#print axioms adaptive_wi_abort
#print axioms adaptive_wi_rand
#print axioms pwi_necessary
#print axioms counter_fixed
#print axioms counter_adaptive
end HashProofs.AdaptiveIndist
