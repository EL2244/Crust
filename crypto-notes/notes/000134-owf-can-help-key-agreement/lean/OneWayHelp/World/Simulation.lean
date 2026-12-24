import OneWayHelp.World.Surprises
import OneWayHelp.World.Random
import Shared.Cryptography.Ideal.Basic

/-!
# Running an algorithm by the ground rules

Lemma 11.2. At the large parameters `B`, we run an algorithm with the substitute for `dec`, and stop it if it brings a
second key with the same public key. If the algorithm is fixed in advance, this almost never changes its output.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Function

/-- A run in progress: the visits to each layer so far, and what remains of the algorithm. -/
structure Simulation (α : Type) where
  log : ∀ κ, List (Visit κ)
  rest : QueryAlg (Σ κ, Query (Helper κ)) (Σ κ, Answer (Helper κ)) α

namespace Simulation
variable {α : Type} [Nonempty α] (B : Finset Param) (Z : World)

/-- The true answers. -/
def oracle : (Σ κ, Query (Helper κ)) → Σ κ, Answer (Helper κ) := ask Z.toHelper

open Classical in
/-- Answer one query. -/
def step : Simulation α → Simulation α
  | ⟨l, .ret y⟩ => ⟨l, .ret y⟩
  | ⟨l, .ask ⟨κ, x⟩ k⟩ =>
    if κ ∈ B then
      if (Z κ).Distinct (visit x :: l κ) then ⟨update l κ (visit x :: l κ), k ⟨κ, ask ((Z κ).limited (l κ)) x⟩⟩
      else ⟨l, .ret (Classical.arbitrary α)⟩
    else ⟨l, k ⟨κ, ask (Z κ).toHelper x⟩⟩

variable (a : QueryAlg (Σ κ, Query (Helper κ)) (Σ κ, Answer (Helper κ)) α)

/-- The run of `a` after `n` queries. -/
def after : ℕ → Simulation α
  | 0 => ⟨fun _ => [], a⟩
  | n + 1 => (after n).step B Z

/-- The output of a run that has finished. -/
def output (r : Simulation α) : α :=
  match r.rest with
  | .ret y => y
  | .ask _ _ => Classical.arbitrary α

/-! ## The log -/

theorem log_step (r : Simulation α) (κ : Param) :
    (r.step B Z).log κ = r.log κ ∨ ∃ v, (r.step B Z).log κ = v :: r.log κ ∧ (Z κ).Distinct (v :: r.log κ) := by
  obtain ⟨l, y | ⟨⟨κ', x⟩, k⟩⟩ := r
  · exact .inl rfl
  rw [step]
  split_ifs with large distinct
  · by_cases e : κ = κ'
    · subst e
      exact .inr ⟨_, update_self .., distinct⟩
    · exact .inl (update_of_ne e ..)
  all_goals exact .inl rfl

theorem log_after (n : ℕ) (κ : Param) :
    ((after B Z a n).log κ).length ≤ n ∧ (Z κ).Distinct ((after B Z a n).log κ) := by
  induction n with
  | zero => exact ⟨le_rfl, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
  | succ n ih =>
    obtain e | ⟨v, e, distinct⟩ := log_step B Z (after B Z a n) κ <;> rw [after, e]
    · exact ⟨Nat.le_succ_of_le ih.1, ih.2⟩
    · exact ⟨Nat.succ_le_succ ih.1, distinct⟩

/-! ## A run depends only on its visits -/

/-- The world `Z'` looks like `Z` to the run `r`. A run that has been stopped knows one thing more than its log shows,
namely that two keys collide. So either the run is still going, or collisions are the same in both worlds. -/
structure LooksAlike (Z' : World) (r : Simulation α) : Prop where
  small : ∀ κ ∉ B, Z' κ = Z κ
  visits : ∀ κ ∈ B, ∀ v ∈ r.log κ, (Z' κ).AgreeOn (Z κ) v
  stopped : ∀ y, r.rest = .ret y → ∀ κ l, (Z' κ).Distinct l → (Z κ).Distinct l

variable {B Z} in
theorem LooksAlike.of_step {Z' : World} {r : Simulation α} (h : LooksAlike B Z Z' (r.step B Z)) :
    LooksAlike B Z Z' r ∧ r.step B Z' = r.step B Z := by
  have before : ∀ κ ∈ B, ∀ v ∈ r.log κ, (Z' κ).AgreeOn (Z κ) v := fun κ large v hv => h.visits κ large v <| by
    obtain e | ⟨_, e, -⟩ := log_step B Z r κ <;> simp [e, hv]
  obtain ⟨l, y | ⟨⟨κ, x⟩, k⟩⟩ := r
  · exact ⟨h, rfl⟩
  refine ⟨⟨h.small, before, fun _ e => nomatch e⟩, ?_⟩
  rw [step] at h
  rw [step, step]
  by_cases large : κ ∈ B
  · by_cases distinct : (Z κ).Distinct (visit x :: l κ)
    · rw [ite_eq_left large, ite_eq_left distinct] at h
      have same : ∀ v ∈ visit x :: l κ, (Z' κ).AgreeOn (Z κ) v := by simpa only [update_self] using h.visits κ large
      rw [ite_eq_left large, ite_eq_left large, ite_eq_left distinct, ite_eq_left (distinct.congr same), Layer.ask_limited_congr same]
    · rw [ite_eq_left large, ite_eq_right distinct] at h
      rw [ite_eq_left large, ite_eq_left large, ite_eq_right distinct, ite_eq_right (mt (h.stopped _ rfl κ _) distinct)]
  · rw [ite_eq_right large, ite_eq_right large, h.small κ large]

variable {B Z a} in
theorem LooksAlike.after_eq {Z' : World} {n : ℕ} (h : LooksAlike B Z Z' (after B Z a n)) :
    after B Z' a n = after B Z a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨before, same⟩ := LooksAlike.of_step (r := after B Z a n) h
    rw [after, after, ih before, same]

/-! ## The output is almost always right -/

/-- After `n` queries, the run has made the visits `p.1` to the layer `κ` and is about to ask it `p.2`. -/
def AboutToAsk (n : ℕ) (κ : Param) (p : List (Visit κ) × Query (Helper κ)) : Prop :=
  (after B Z a n).log κ = p.1 ∧ ∃ k, (after B Z a n).rest = .ask ⟨κ, p.2⟩ k

/-- The query after the first `n` is a surprise in the layer `κ`. -/
def Surprised (n : ℕ) (κ : Param) : Prop := ∃ p, AboutToAsk B Z a n κ p ∧ (Z κ).Surprise p.1 p.2

theorem isMoment {n s : ℕ} (early : n ≤ s) {κ : Param} (large : κ ∈ B) :
    IsMoment s fun L => AboutToAsk B (update Z κ L) a n κ where
  unique := fun L p ⟨hl, k, hx⟩ p' ⟨hl', k', hx'⟩ =>
    Prod.ext (hl'.symm.trans hl) (eq_of_heq (Sigma.mk.inj (QueryAlg.ask.inj (hx'.symm.trans hx)).1).2)
  short L p h := h.1 ▸ (log_after ..).1.trans early
  congr := fun L L' p ⟨hl, k, hx⟩ same => by
    have alike : LooksAlike B (update Z κ L) (update Z κ L') (after B (update Z κ L) a n) := by
      refine ⟨fun κ' small => ?_, fun κ' _ v hv => ?_, fun y e => nomatch hx.symm.trans e⟩
      · have ne : κ' ≠ κ := fun e => small (e ▸ large)
        rw [update_of_ne ne, update_of_ne ne]
      · by_cases e : κ' = κ
        · subst e
          rw [update_self, update_self]
          exact same v (hl ▸ hv)
        · rw [update_of_ne e, update_of_ne e]
          cases v <;> exact ⟨rfl, rfl⟩
    rw [AboutToAsk, alike.after_eq]
    exact ⟨hl, k, hx⟩

/-- Until it is surprised, the run follows the true one. -/
theorem follows (n : ℕ) (calm : ∀ κ ∈ B, ∀ i < n, ¬Surprised B Z a i κ) :
    (after B Z a n).rest.run (oracle Z) = a.run (oracle Z) ∧
      ((after B Z a n).rest.asked (oracle Z)).length = (a.asked (oracle Z)).length - n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨run, length⟩ := ih fun κ large i hi => calm κ large i (Nat.lt_succ_of_lt hi)
    rw [← run, Nat.sub_add_eq, ← length, after]
    rcases e : after B Z a n with ⟨l, y | ⟨⟨κ, x⟩, k⟩⟩
    · exact ⟨rfl, rfl⟩
    suffices next : (step B Z ⟨l, .ask ⟨κ, x⟩ k⟩).rest = k (oracle Z ⟨κ, x⟩) by
      rw [next]
      exact ⟨rfl, rfl⟩
    rw [step]
    by_cases large : κ ∈ B
    · have distinct := (log_after B Z a n κ).2
      rw [e] at distinct
      obtain ⟨still, same⟩ : (Z κ).Distinct (visit x :: l κ) ∧ ask ((Z κ).limited (l κ)) x = ask (Z κ).toHelper x :=
        by_contra fun h => calm κ large n n.lt_succ_self ⟨(l κ, x), ⟨by rw [e], k, by rw [e]⟩, distinct, h⟩
      rw [ite_eq_left large, ite_eq_left still, same]
      rfl
    · rw [ite_eq_right large]
      rfl

/-- **Lemma 11.2.** -/
theorem pr_output_ne {ν : Law World} (uniform : ∀ κ ∈ B, UniformAt κ ν) {s : ℕ}
    (few : ∀ Z, (a.asked (oracle Z)).length ≤ s) :
    (ν.pr fun Z => a.run (oracle Z) ≠ (after B Z a s).output) ≤ ∑ κ ∈ B, s * ((2 * s + 1) / 2 ^ κ.val : ℝ) := by
  have rare (κ : Param) (large : κ ∈ B) :
      (ν.pr fun Z => ∃ i ∈ Finset.range s, Surprised B Z a i κ) ≤ s * ((2 * s + 1) / 2 ^ κ.val) := by
    refine (ν.pr_exists_mem_le_card_mul _ fun i hi => (uniform κ large).pr_le fun Z => ?_).trans_eq
      (congrArg (fun n : ℕ => (n : ℝ) * _) (Finset.card_range s))
    simpa only [Surprised, update_self] using (isMoment B Z a (Finset.mem_range.1 hi).le large).pr_surprise
  refine (ν.pr_mono fun Z wrong => by_contra fun calm => wrong ?_).trans
    ((ν.pr_exists_mem_le B _).trans (Finset.sum_le_sum rare))
  obtain ⟨run, length⟩ := follows B Z a s fun κ large i hi h => calm ⟨κ, large, i, Finset.mem_range.2 hi, h⟩
  rw [Nat.sub_eq_zero_of_le (few Z)] at length
  rw [← run, output]
  cases e : (after B Z a s).rest with
  | ret y => rfl
  | ask x k => simp [e] at length

end Simulation
end OneWayHelp
