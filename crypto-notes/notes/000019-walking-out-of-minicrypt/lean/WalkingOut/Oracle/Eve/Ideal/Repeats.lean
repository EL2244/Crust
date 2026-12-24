import WalkingOut.Oracle.Eve.Ideal.Invariants
import Shared.Probability.Part

/-!
# Repeated labels are rare (Section 10.5, step 3)

Before each step, the part of the speaker's tape that its notes do not mention is still uniform. So a label that the
step creates is unlikely to be one of the few that have been seen.
-/

noncomputable section
namespace WalkingOut.Oracle.Ideal
open Finset Function
variable {W : Forest} {Cn M : Type} {ω : Bool → Cn × W.Config} {S : Bool} {e j n B N : ℕ} {σ : ℝ}

/-- The randomness `ω`, with `y` as the tape of the party `S`. -/
def withTape (S : Bool) (ω : Bool → Cn × W.Config) (y : W.Config) : Bool → Cn × W.Config := update ω S ((ω S).1, y)

theorem isPart_tape (S : Bool) : IsPart (fun ω : Bool → Cn × W.Config => (ω S).2) (withTape S) := by
  constructor <;> simp [withTape]

namespace Attack
variable [Finite Cn] [Nonempty Cn] (T : Attack W Cn M)

/-- The places of its tape that the party `S` has read before step `j` of epoch `e`. -/
def readBy (S : Bool) (e j : ℕ) (ω : Bool → Cn × W.Config) : W.Cell × Bool → Prop :=
  Reads ((T.view ω e j).notes S (ω S))

/-- The randomness `ω`, with the values `z` at all the other places of that tape. -/
def redrawUnread (S : Bool) (e j : ℕ) (ω : Bool → Cn × W.Config) (z : W.Config) : Bool → Cn × W.Config :=
  withTape S ω (mix (T.readBy S e j ω) (ω S).2 z)

/-- This changes neither the view nor anybody's notes. -/
theorem view_redrawUnread (z : W.Config) : T.view (T.redrawUnread S e j ω z) e j = T.view ω e j ∧
    ∀ S', (T.view ω e j).notes S' (T.redrawUnread S e j ω z S') = (T.view ω e j).notes S' (ω S') := by
  refine view_congr (fun S' => ?_) fun S' place read => ?_ <;> obtain rfl | other := eq_or_ne S' S <;>
    simp [redrawUnread, withTape, readBy, mix_pos, *]

/-- **The unread part of a tape is uniform,** so it may be drawn again. -/
theorem pr_redrawUnread (S : Bool) (e j : ℕ) (E : (Bool → Cn × W.Config) → Prop) :
    (unif _).pr E = (unif _).ex fun ω => (unif W.Config).pr fun z => E (T.redrawUnread S e j ω z) := by
  have tape := isPart_tape (W := W) (Cn := Cn) S
  have tape_last (φ : (Bool → Cn × W.Config) → ℝ) :
      (unif _).ex φ = (unif _).ex fun ω => (unif W.Config).ex fun y => φ (withTape S ω y) :=
    congrArg (·.ex φ) (tape.law_eq id)
  have stable (ω z) : T.readBy S e j (T.redrawUnread S e j ω z) = T.readBy S e j ω := by
    simp only [readBy, T.view_redrawUnread]
  refine (tape_last _).trans (Eq.trans (Law.ex_congr _ fun ω => ?_) (tape_last _).symm)
  simp only [redrawUnread, tape.get_set, tape.set_set]
  exact ex_mix_dep (fun y => T.readBy S e j (withTape S ω y))
    (fun y z => by simpa only [redrawUnread, tape.get_set, tape.set_set] using stable (withTape S ω y) z) _

/-- Step `j` of epoch `e` creates a label that either party has seen, or that belongs to Eve's advice. -/
def ClashAt (s : View W Cn M) (e j : ℕ) (ω : Bool → Cn × W.Config) : Prop :=
  ∃ q ∈ T.queries s e j (ω (T.speaker e)),
    Clash s.table (ω (T.speaker e)).2 ((s.notes (!T.speaker e) (ω (!T.speaker e))).seen ∪ s.table.Z) q

variable {T}

/-- There are at most `4N + 2|U|` such labels, and a query creates each with probability at most `σ`. -/
theorem pr_clashAt_le (sparse : W.Sparse B σ) (pos : 1 ≤ B) (few : T.AtMost n) (within : T.spent n e j + cost n j ≤ N) :
    ((unif _).pr fun ω => T.ClashAt (T.view ω e j) e j ω) ≤ cost n j * ((4 * N + 2 * #T.U : ℕ) * σ) := by
  rw [T.pr_redrawUnread (T.speaker e) e j]
  refine Law.ex_le_const _ fun ω => ?_
  simp only [ClashAt, queries, T.view_redrawUnread]
  simp only [redrawUnread, withTape, update_self]
  refine pr_clash_le sparse pos _ (atMost_algorithm few _) ?_ (ω (T.speaker e)).2
  grw [card_union_le, card_Z, view_U, card_seen_view_le few, card_seen_view_le few]
  omega

/-- **Step (3), for the labels that are created.** It is unlikely that one of the `N` queries creates a label that was
seen before. -/
theorem clashes_are_rare (sparse : W.Sparse B σ) (pos : 1 ≤ B) (few : T.AtMost n) (total : T.totalQueries n ≤ N) :
    ((unif _).pr fun ω => ∃ e < T.count, ∃ j ≤ T.probes e, T.ClashAt (T.view ω e j) e j ω) ≤
      N * ((4 * N + 2 * #T.U) * σ) :=
  calc _ ≤ ∑ e ∈ range T.count, (n + 2 * T.probes e) * ((4 * N + 2 * #T.U : ℕ) * σ) :=
        pr_some_step_le fun _ epoch _ step => pr_clashAt_le sparse pos few ((spent_le epoch step).trans total)
    _ = T.totalQueries n * ((4 * N + 2 * #T.U) * σ) := by simp [totalQueries, sum_mul]
    _ ≤ N * ((4 * N + 2 * #T.U) * σ) := by have := sparse.nonneg; gcongr

end Attack
end WalkingOut.Oracle.Ideal
