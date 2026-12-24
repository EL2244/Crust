import OneQuantumParty.Decoys.Experiment

/-!
# Learners

A learner says which points it wants to read after each history. When it wants none, it either receives the next decoy
or stops. The paper stops after a random number of decoys. We leave the choice open here, and the decoy lemma makes it.
-/

noncomputable section
namespace OneQuantumParty.Decoys
open Finset Function Cryptography
variable {X Y B : Type} [Fintype X] {F : Finset X} {t : ℕ}

variable (Y B) in
/-- A learner that reads at most `t` points, all in `F`, and none of them twice. -/
structure Learner (F : Finset X) (t : ℕ) where
  Wants : History X Y B → X → Prop
  allowed : ∀ {h x}, Wants h x → x ∈ F
  new : ∀ {h x}, Wants h x → h.answers x = none
  affordable : ∀ {h x}, Wants h x → (domain h.answers).card < t

/-- At most `t` points have been read, all in `F`. -/
def History.Within (h : History X Y B) (F : Finset X) (t : ℕ) : Prop :=
  domain h.answers ⊆ F ∧ (domain h.answers).card ≤ t

theorem History.within_start (J : ℕ) : (start J : History X Y B).Within F t := by simp [Within, start]

variable [DecidableEq X] {L : Learner Y B F t} {h : History X Y B} {x : X}

theorem History.card_read (new : h.answers x = none) (y : Y) :
    (domain (h.read x y).answers).card = (domain h.answers).card + 1 := by
  rw [read, domain_update, card_insert_of_notMem (by simpa using new)]

theorem History.Within.read (within : h.Within F t) (wants : L.Wants h x) (y : Y) : (h.read x y).Within F t :=
  ⟨(domain_update ..).subset.trans (insert_subset (L.allowed wants) within.1),
    (card_read (L.new wants) y).trans_le (L.affordable wants)⟩

variable [Fintype Y] [Nonempty Y] {ν : Law (View X Y B)} {final : Law (History X Y B)}

/-! ## Algorithms that take the hidden decoys as their input -/

/-- Starting from `h`, the algorithm `A` makes one query for each new answer in its final history, and those answers are
true. In the decoy experiment, that history has the law `final` weighted by the likelihood. -/
structure Runs (ν : Law (View X Y B)) (F : Finset X) (t : ℕ) (A : List (View X Y B) → QueryAlg X Y (History X Y B))
    (h : History X Y B) (final : Law (History X Y B)) : Prop where
  allowed : ∀ l H, ∀ x ∈ (A l).asked H, x ∈ F
  within : ∀ l H, ((A l).run H).Within F t
  count : ∀ l H, (domain ((A l).run H).answers).card = (domain h.answers).card + ((A l).asked H).length
  truthful : ∀ l H x, ((A l).run H).answers x = h.answers x ∨ ((A l).run H).answers x = some (H x)
  distribution : ∀ v G (φ : History X Y B → ℝ),
    ((draw ν h.hidden).ex fun l => fit h.answers (h.oracle v l G) * φ ((A l).run (h.oracle v l G))) =
      final.ex fun h' => h'.joint ν v G * φ h'

omit [DecidableEq X] in
theorem Runs.stop (within : h.Within F t) : Runs ν F t (fun _ => .ret h) h (.pure h) :=
  ⟨nofun, fun _ _ => within, fun _ _ => rfl, fun _ _ _ => .inl rfl, fun _ _ φ => Law.ex_mul_const _ _ (φ h)⟩

theorem Runs.read {A : Y → List (View X Y B) → QueryAlg X Y (History X Y B)} {final : Y → Law (History X Y B)}
    (allowed : x ∈ F) (new : h.answers x = none) (runs : ∀ y, Runs ν F t (A y) (h.read x y) (final y)) :
    Runs ν F t (fun l => .ask x (A · l)) h ((unif Y).bind final) where
  allowed l H := List.forall_mem_cons.2 ⟨allowed, (runs (H x)).allowed l H⟩
  within l H := (runs (H x)).within l H
  count l H := by
    rw [QueryAlg.run_ask, (runs _).count, History.card_read new, QueryAlg.asked_ask, List.length_cons]
    omega
  truthful l H z := by
    have := (runs (H x)).truthful l H z
    by_cases hz : z = x
    · exact .inr (by simpa [History.read, hz] using this)
    · simpa [History.read, hz] using this
  distribution v G φ := by
    rw [Law.ex_bind, ← Law.ex_congr _ fun y => (runs y).distribution v G φ]
    refine (Law.ex_congr _ fun l => ?_).trans (Law.ex_comm (draw ν h.hidden) (unif Y) _)
    exact (ex_fit_update new (h.oracle v l G) fun y => φ ((A y l).run (h.oracle v l G))).symm

omit [DecidableEq X] in
theorem Runs.receive {A : View X Y B → List (View X Y B) → QueryAlg X Y (History X Y B)}
    {final : View X Y B → Law (History X Y B)} (within : h.Within F t) (left : 0 < h.hidden)
    (runs : ∀ d, Runs ν F t (A d) (h.receive d) (final d)) :
    Runs ν F t (fun | [] => .ret h | d :: l => A d l) h (ν.bind final) where
  allowed | [] => nofun | d :: l => (runs d).allowed l
  within | [] => fun _ => within | d :: l => (runs d).within l
  count | [] => fun _ => rfl | d :: l => (runs d).count l
  truthful | [] => fun _ _ => .inl rfl | d :: l => (runs d).truthful l
  distribution v G φ := by
    rw [Law.ex_bind, ← Law.ex_congr _ fun d => (runs d).distribution v G φ, ← Nat.sub_add_cancel left]
    simp only [History.oracle_receive]
    rfl

/-! ## Running a learner -/

/-- Under some rule for stopping, and with uniform answers, the learner goes from `h` to a history with the law
`final`. -/
inductive Learner.Reaches (L : Learner Y B F t) (ν : Law (View X Y B)) : History X Y B → Law (History X Y B) → Prop
  | stop {h : History X Y B} : (∀ x, ¬L.Wants h x) → L.Reaches ν h (.pure h)
  | read {h : History X Y B} {x : X} {final : Y → Law (History X Y B)} :
    L.Wants h x → (∀ y, L.Reaches ν (h.read x y) (final y)) → L.Reaches ν h ((unif Y).bind final)
  | receive {h : History X Y B} {final : View X Y B → Law (History X Y B)} :
    0 < h.hidden → (∀ d, L.Reaches ν (h.receive d) (final d)) → L.Reaches ν h (ν.bind final)

namespace Learner.Reaches

/-- At the end the learner has kept to its limits, and wants nothing more. -/
theorem finished (reaches : L.Reaches ν h final) (within : h.Within F t) :
    ∀ h' ∈ final.support, h'.Within F t ∧ ∀ x, ¬L.Wants h' x := by
  induction reaches with
  | stop content => simpa using ⟨within, content⟩
  | read wants _ ih =>
    intro h' mem
    obtain ⟨y, -, possible⟩ := Law.mem_support_bind.1 mem
    exact ih y (within.read wants y) h' possible
  | receive _ _ ih =>
    intro h' mem
    obtain ⟨d, -, possible⟩ := Law.mem_support_bind.1 mem
    exact ih d within h' possible

/-- Optional stopping: if no single step increases `φ` on average, then neither does the whole run. -/
theorem ex_le (reaches : L.Reaches ν h final) {φ : History X Y B → ℝ}
    (read : ∀ h x, L.Wants h x → ((unif Y).ex fun y => φ (h.read x y)) ≤ φ h)
    (receive : ∀ h : History X Y B, 0 < h.hidden → (ν.ex fun d => φ (h.receive d)) ≤ φ h) : final.ex φ ≤ φ h := by
  induction reaches with
  | stop => exact le_rfl
  | read wants _ ih => exact ((unif Y).ex_mono ih).trans (read _ _ wants)
  | receive left _ ih => exact (ν.ex_mono ih).trans (receive _ left)

/-- The likelihood is a martingale. -/
theorem ex_joint (reaches : L.Reaches ν h final) (v : View X Y B) (G : X → Y) :
    final.ex (·.joint ν v G) = h.joint ν v G := by
  induction reaches with
  | stop => rfl
  | read wants _ ih => exact ((unif Y).ex_congr ih).trans (History.ex_joint_read ν (L.new wants) v G)
  | receive left _ ih => exact (ν.ex_congr ih).trans (History.ex_joint_receive ν left v G)

/-- A learner with a rule for stopping is a query algorithm. -/
theorem exists_algorithm (reaches : L.Reaches ν h final) (within : h.Within F t) : ∃ A, Runs ν F t A h final := by
  induction reaches with
  | stop => exact ⟨_, .stop within⟩
  | read wants _ ih =>
    choose A runs using fun y => ih y (within.read wants y)
    exact ⟨_, .read (L.allowed wants) (L.new wants) runs⟩
  | receive left _ ih =>
    choose A runs using fun d => ih d within
    exact ⟨_, .receive within left runs⟩

end Learner.Reaches
end OneQuantumParty.Decoys
