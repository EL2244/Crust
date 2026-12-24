import ShortCollisions.Runs.Advice
import Shared.Cryptography.Ideal.Basic

/-!
# Runs of a collision finder

Merkle–Damgård hashing and the sponge both make one query for each block, so a message is a walk. A run executes the adversary
and then queries every edge of its two walks. All that matters about its output is that it names at most `2 B` of its queries.
-/

noncomputable section
namespace ShortCollisions
open Cryptography

variable {Ω Q R V Block Digest : Type} {S T B : ℕ}

/-- A hash function whose state is the last answer of the oracle. -/
structure Iterated (Q R V Block Digest : Type) where
  start : V → R
  ask : R → Block → Q
  digest : R → Digest

namespace Iterated
variable (h : Iterated Q R V Block Digest) (O : Q → R)

/-- The state after the message `m`, from the state `r`. -/
def final (r : R) (m : List Block) : R := m.foldl (fun r b => O (h.ask r b)) r

/-- The hash value of `m` under the salt `a`. -/
def hash (a : V) (m : List Block) : Digest := h.digest (h.final O (h.start a) m)

/-- The queries that hashing makes, from the state `r`. -/
def walk : R → List Block → List Q
  | _, [] => []
  | r, b :: m => h.ask r b :: walk (O (h.ask r b)) m

@[simp] theorem length_walk (r : R) (m : List Block) : (h.walk O r m).length = m.length := by
  induction m generalizing r with
  | nil => rfl
  | cons b m ih => simp [walk, ih]

theorem walk_congr {O O' : Q → R} {r : R} {m : List Block} (agree : ∀ q ∈ h.walk O r m, O' q = O q) :
    h.walk O' r m = h.walk O r m ∧ h.final O' r m = h.final O r m := by
  induction m generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons b m ih =>
    rw [walk, List.forall_mem_cons] at agree
    simpa [walk, final, agree.1] using ih agree.2

/-- The algorithm that hashes a message and returns its queries. -/
def evaluate : R → List Block → QueryAlg Q R (List Q)
  | _, [] => .ret []
  | r, b :: m => .ask (h.ask r b) fun r' => (evaluate r' m).map (h.ask r b :: ·)

theorem evaluate_spec (r : R) (m : List Block) :
    (h.evaluate r m).run O = h.walk O r m ∧ (h.evaluate r m).asked O = h.walk O r m := by
  induction m generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons b m ih => simp [evaluate, walk, ih]

theorem evaluate_atMost (r : R) (m : List Block) : (h.evaluate r m).AtMost m.length := by
  induction m generalizing r with
  | nil => exact QueryAlg.atMost_ret _
  | cons b m ih => exact fun r' => (ih r').map _

end Iterated

/-- For each salt, a run of `T` queries that outputs at most `2 B` of them. -/
structure Finder (Q R V : Type) (T B : ℕ) where
  run : V → Strategy Q R (List Q)
  short : ∀ a O, ((run a).result O T).length ≤ 2 * B
  asks : ∀ a O, ∀ q ∈ (run a).result O T, (run a).Asks O T q

namespace Finder
variable (finder : Finder Q R V T B) (h : Iterated Q R V Block Digest)

/-- The output contains the two walks of a collision. -/
def Wins (O : Q → R) (a : V) : Prop := ∃ m m', IsCollision B (h.hash O a) m m' ∧
  h.walk O (h.start a) m ⊆ (finder.run a).result O T ∧ h.walk O (h.start a) m' ⊆ (finder.run a).result O T

/-- Whether a run wins is decided by its view. -/
theorem wins_of_view_eq {O O' : Q → R} {a : V} (view : (finder.run a).view O' T = (finder.run a).view O T) :
    finder.Wins h O a → finder.Wins h O' a := by
  rintro ⟨m, m', collision, hm, hm'⟩
  have agree (q) (hq : q ∈ (finder.run a).result O T) : O' q = O q := Strategy.view_eq_iff_asks.1 view q (finder.asks a O q hq)
  obtain ⟨walk, final⟩ := h.walk_congr fun q hq => agree q (hm hq)
  obtain ⟨walk', final'⟩ := h.walk_congr fun q hq => agree q (hm' hq)
  refine ⟨m, m', ?_, by rwa [walk, Strategy.result_eq view], by rwa [walk', Strategy.result_eq view]⟩
  simpa only [IsCollision, Iterated.hash, final, final'] using collision

/-- The probability, over the salt, that the run wins. -/
def chance [Finite V] [Nonempty V] (O : Q → R) : ℝ := (unif V).pr (finder.Wins h O)

end Finder

/-- Every online algorithm gives a run with three times as many queries. -/
theorem exists_finder [Nonempty Q] [Nonempty R] (h : Iterated Q R V Block Digest) (le : B ≤ T)
    (online : V → QueryAlg Q R (List Block × List Block)) (few : ∀ a, (online a).AtMost T) :
    ∃ finder : Finder Q R V (3 * T) B,
      ∀ O a, IsCollision B (h.hash O a) ((online a).run O).1 ((online a).run O).2 → finder.Wins h O a := by
  let checked (a : V) : QueryAlg Q R (List Q) := (online a).bind fun m =>
    (h.evaluate (h.start a) (m.1.take B)).bind fun w => (h.evaluate (h.start a) (m.2.take B)).map (w ++ ·)
  have short (r : R) (m : List Block) : (h.evaluate r (m.take B)).AtMost T :=
    (h.evaluate_atMost _ _).mono ((List.length_take_le _ _).trans le)
  have few' (a) : (checked a).AtMost (3 * T) :=
    ((few a).bind fun m => (short _ m.1).bind fun _ => (short _ m.2).map _).mono (by omega)
  choose run spec using fun a => Strategy.exists_of_atMost (few' a)
  have result (a O) : (run a).result O (3 * T) =
      h.walk O (h.start a) (((online a).run O).1.take B) ++ h.walk O (h.start a) (((online a).run O).2.take B) := by
    simp [(spec a O).1, checked, h.evaluate_spec]
  refine ⟨⟨run, fun a O => ?_, fun a O q hq => (spec a O).2 q ?_⟩, fun O a collision => ⟨_, _, collision, ?_⟩⟩
  · simp only [result, List.length_append, h.length_walk, List.length_take]; omega
  · rw [result] at hq
    simp only [checked, QueryAlg.asked_bind, QueryAlg.asked_map, h.evaluate_spec]
    exact List.mem_append_right _ hq
  · simp only [result, List.take_of_length_le collision.2.1.2, List.take_of_length_le collision.2.2.1.2]
    exact ⟨List.subset_append_left _ _, List.subset_append_right _ _⟩

/-- **From an adversary with advice to a run without.** -/
theorem exists_finder_of_advice [Finite Ω] [Nonempty Ω] [Nonempty Q] [Nonempty R] [Finite V] [Nonempty V] (oracle : Ω → Q → R)
    (h : Iterated Q R V Block Digest) (le : B ≤ T) (A : Adversary Ω Q R V (List Block × List Block) S T) {ε : ℝ} (hε : 0 ≤ ε)
    (success : ε ≤ Game.success ⟨unif Ω, oracle, fun _ => unif V, fun F a m => IsCollision B (h.hash (oracle F) a) m.1 m.2⟩ A) :
    ∃ finder : Finder Q R V (3 * T) B, (ε / 2) ^ S ≤ (unif Ω).ex fun F => finder.chance h (oracle F) ^ S := by
  choose finder wins using fun z => exists_finder h le (A.online z) (A.atMost z)
  obtain ⟨z, moment⟩ := guess_advice (fun z F => (finder z).chance h (oracle F)) (fun _ _ => Law.pr_nonneg _ _) A.advice hε
    (success.trans (Law.ex_mono _ fun F => Law.pr_mono _ (wins (A.advice F) (oracle F))))
  exact ⟨finder z, moment⟩

end ShortCollisions
