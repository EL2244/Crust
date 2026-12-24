import Vrf.Hash.Clock.Statement
import Vrf.Hash.Clock.Proof.Honest
/-! Honest signatures are accepted, under each hash and after any requests. -/
noncomputable section
namespace Vrf.Hash.Clock.Runs
open Classical Common Function Shape
variable {s : Shape} {Msg : Type} {g : Point s Msg → Node} {y : Name s → Node}

/-- The digests of key o of the present run. -/
def row (g : Point s Msg → Node) (y : Name s → Node) (now : ℕ) (m : Msg) (o : Fin s.m) (c : Fin s.tries) : Node :=
  g (.digest (s.key (now / s.w) o) (ck y (s.key (now / s.w) o) (now % s.w)) (.ofNat _ now) m c)
theorem sign_id (u : State s) (m) : sign (M := Id) g u m = ((spend (M := Id) g u m u.keys).1,
    if (spend (M := Id) g u m u.keys).1.isSome then tick (M := Id) g { u with keys := (spend (M := Id) g u m u.keys).2 }
    else { u with keys := (spend (M := Id) g u m u.keys).2 }) := by
  rw [sign]; show (fun x => (_, x)) (ite _ _ _) = _; rfl
theorem choose_pick {row : Fin s.m → Fin s.tries → Node} {l r} (h : (choose row l).1 = some r) : pick (row r.1) = some r.2 := by
  induction l with
  | nil => cases h
  | cons o l ih =>
    rw [choose] at h
    cases e : pick (row o) <;> rw [e] at h
    · exact ih h
    · cases h; exact e
variable (h : Holds g y) {now : ℕ} (l : now < s.N)
include h l
theorem signs (rest m) : sign (M := Id) g (conc y now rest) m =
    ((choose (row g y now m) rest).1.map fun r => sig y (s.key (now / s.w) r.1) (now % s.w) r.2,
      if (choose (row g y now m) rest).1.isSome then conc y (now + 1) (later s now (choose (row g y now m) rest).2.1)
      else conc y now (choose (row g y now m) rest).2.1) := by
  have e := h.spend l rest m rest
  rw [sign_id, show (conc y now rest).keys = rest.map fun o => ent y (now % s.w) (s.key (now / s.w) o) from rfl, e,
    Option.isSome_map, ← h.tick' l]
  rfl
theorem accepts {m o d} (p : pick (row g y now m o) = some d) :
    let σ := sig y (s.key (now / s.w) o) (now % s.w) d
    root (M := Id) g now m σ = some (roots y (s.tree (σ.key now))) := by
  intro σ
  have k : σ.key now = s.key (now / s.w) o := congrArg _ (key_o (slot_run l) o)
  exact h.root d.2 (pick_some p).1 (by rw [k]; rfl) (by rw [k]; exact (pick_some p).2) (fun i => by rw [k]; rfl) (by rw [k]; rfl)
omit l in
theorem reach (c : List (Option Msg)) (u : State s) (hu : (∃ now rest, now < s.N ∧ u = conc y now rest) ∨ s.N ≤ u.now ∧ u.keys = []) :
    (∃ now rest, now < s.N ∧ after g u c = conc y now rest) ∨ s.N ≤ (after g u c).now ∧ (after g u c).keys = [] := by
  induction c generalizing u with
  | nil => exact hu
  | cons c l ih =>
    refine ih _ ?_
    have nx : ∀ now rest, (∃ a b, a < s.N ∧ conc y (now + 1) (later s now rest) = conc y a b) ∨
        s.N ≤ (conc y (now + 1) (later s now rest)).now ∧ (conc y (now + 1) (later s now rest)).keys = [] := fun now rest => by
      by_cases e : s.N ≤ now + 1
      · exact .inr ⟨e, by simp [conc, later, e]⟩
      · exact .inl ⟨_, _, not_le.1 e, rfl⟩
    rcases hu with ⟨now, rest, a, rfl⟩ | ⟨a, b⟩ <;> cases c <;> simp only [Option.elim]
    · rw [h.tick' a]; exact nx ..
    · rw [signs h a]; dsimp only; split_ifs; exacts [nx .., .inl ⟨_, _, a, rfl⟩]
    · rw [tick, if_pos (by omega)]; exact .inr ⟨Nat.le_succ_of_le a, rfl⟩
    · rw [sign_id, b]; exact .inr ⟨a, rfl⟩
end Vrf.Hash.Clock.Runs
namespace Vrf.Hash.Clock
theorem correct : Correct := fun s Msg g x c m σ => by
  obtain ⟨y, h, rfl⟩ := exists_holds g x
  rw [h.keygen]
  intro k u l e
  obtain ⟨now, rest, a, b⟩ | ⟨a, -⟩ := Runs.reach h c k.2 (.inl ⟨0, _, Nat.pos_of_neZero _, rfl⟩)
  · replace b : u = conc y now rest := b
    rw [b, Runs.signs h a] at e ⊢
    obtain ⟨r, p, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨Runs.accepts h a (Runs.choose_pick p), by rw [p]; rfl⟩
  · exact absurd l (not_lt.2 a)
end Vrf.Hash.Clock
