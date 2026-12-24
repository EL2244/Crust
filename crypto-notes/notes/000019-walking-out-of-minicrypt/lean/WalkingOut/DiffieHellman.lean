import WalkingOut.DiffieHellman.ElGamal
import WalkingOut.Runs.Protocol
import WalkingOut.Staircases

/-!
# Diffie–Hellman without commutativity (Sections 4 and 9.3)

The parties walk on pairs of points. Theorem 9.4 is the staircase theorem together with three facts.

1. In each row of the table, Bob can bring the offset of a pair to 1 in `L` steps, whatever the masks are
   (`DiffieHellman/Groups`).
2. So the pairs form a staircase, whose bottom is a pair of equal points (`DiffieHellman/Offsets`).
3. Decisional Diffie–Hellman says that this staircase is hiding (`DiffieHellman/Hiding`).

In an abelian group one step is enough, and a run is then ElGamal encryption (`DiffieHellman/ElGamal`).
-/

namespace WalkingOut
open Complexity Cryptography
open scoped RightActions

/-- **The walk on pairs is secure,** by the second bound of the staircase theorem. -/
theorem walk_on_pairs_is_secure {G X : Type} [Group G] [Finite G] [MulAction Gᵐᵒᵖ X] [DecidableEq X] [Bits X]
    [Faithful X] {D L S action : ℕ} {ε : ℝ} {R : Descent G D} {x : X} (lam : ℕ) (steps : 1 ≤ L)
    (valid : (R.onPairs L x).Valid) (acts : ∀ g : G, HasCirc (fun y : X => y <• g) action)
    (ddh : DDH G x (S + ((2 * D + 3) * action + 4 * len X + 1)) ε) :
    Secure ((R.onPairs L x).walk lam) S (16 * lam * L ^ 2 * (D + 2) * ε) := by
  obtain ⟨-, -, secure⟩ := staircase_theorem (G × G) (X × X) D L lam (R.onPairs L x) steps valid
  -- Acting on a pair is acting on two points, and the test compares them.
  have on_both (g : G × G) : HasCirc (fun y : X × X => y <• g) (action + action) :=
    ((acts g.1).comp_proj IsProj.id.fst).prodMk ((acts g.2).comp_proj IsProj.id.snd)
  have compares : HasCirc (R.onPairs L x).Z (0 + 0 + 2 * len X) := .decideEq IsProj.id.fst.hasCirc IsProj.id.snd.hasCirc
  exact (secure S _ _ ε on_both compares (hiding_of_ddh R acts (Indist.mono ddh (by linarith) le_rfl))).2
    (R.mask_preserves_test x)

/-- **The walk on pairs is a protocol of polynomial size,** if the action and Bob's descent are efficient. -/
theorem walk_on_pairs_is_efficient : ∃ c, ∀ {G X : Type} [Group G] [Finite G] [MulAction Gᵐᵒᵖ X] [DecidableEq X]
    [Bits G] [Bits X] {D L C : ℕ} {R : Descent G D} (x : X) (lam : ℕ),
    1 ≤ L → R.Sized (descentSize (D + L)) → EfficientAction G X C →
    (R.onPairs L x).conversation.RunsAsProtocol (stairRuns L lam) (2 * L + 1) ((D + L + C + lam) ^ c) := by
  obtain ⟨c, protocol⟩ := walks_are_protocols
  -- The number of runs and the size of a run, in terms of the sum `s` of all the parameters.
  let runs (s : ℕ) : ℕ := 8 * s * (4 * s) ^ 2
  let size (s : ℕ) : ℕ := (14 * (s + descentSize s) ^ 3) ^ 13
  obtain ⟨e, polynomial⟩ := Shared.PolyBounded.exists_le_pow (f := fun s => (s + runs s + size s + 1) ^ c)
    (by unfold runs size descentSize; fun_prop)
  refine ⟨e, fun {G X} _ _ _ _ _ _ D L C R x lam steps rule action => ?_⟩
  have moves := (R.index 1).pos
  generalize sum : D + L + C + lam = s
  have parts : (R.onPairs L x).Efficient (14 * (s + descentSize s) ^ 3) := Descent.onPairs_efficient x
    (action.mono (by omega)) (rule.mono (le_add_left (by unfold descentSize; gcongr; omega))) (by omega) (by omega)
  have one_run : (R.onPairs L x).conversation.Sized (size s) :=
    parts.sized steps (by have := Nat.le_self_pow three_ne_zero (s + descentSize s); omega)
  have few_runs : stairRuns L lam ≤ runs s := by unfold stairRuns totalWeight runs; gcongr <;> omega
  refine (protocol L _ _ _ _ _ _ _ _ steps one_run).mono (le_trans ?_ (polynomial s (by omega)))
  gcongr
  omega

/-- A group with a descent has a walk on pairs, for every action. -/
theorem walk_on_pairs : ∃ c, ∀ {G : Type} [Group G] [Finite G] [Bits G] {D L : ℕ}, 1 ≤ L → HasDescent G D L →
    Statements.WalksOnPairs c G D L := by
  obtain ⟨c, efficient⟩ := walk_on_pairs_is_efficient
  refine ⟨c, fun {G} _ _ _ D L steps ⟨R, descends, rule⟩ => ⟨R, fun X _ _ _ _ x lam moved => ?_⟩⟩
  have valid := Descent.onPairs_valid descends moved
  obtain ⟨-, correct, -⟩ := staircase_theorem (G × G) (X × X) D L lam (R.onPairs L x) steps valid
  exact ⟨correct, fun _ _ _ => walk_on_pairs_is_secure lam steps valid, fun _ => efficient x lam steps rule⟩

/-- **Theorem 9.4 (non-commutative Diffie–Hellman).** -/
theorem non_commutative_diffie_hellman : Statements.NonCommutativeDiffieHellman :=
  let ⟨c, walk⟩ := walk_on_pairs
  ⟨c, fun _ _ _ _ => walk le_rfl descent_abelian,
    fun _ _ _ _ _ _ steps short => walk steps (descent_nilpotent short),
    fun _ two => walk (by omega) (descent_symmetric two),
    fun _ three => walk (by omega) (descent_alternating three)⟩

/-- **Diffie–Hellman is the one-step case.** -/
theorem one_step_is_el_gamal : Statements.OneStepIsElGamal := fun _ _ _ _ _ _ _ x =>
  ⟨ElGamal.run_is_encryption x, fun _ =>
    ⟨ElGamal.error_le x, fun _ _ _ acts ddh => ElGamal.secure (mask_hides_pair acts ddh)⟩⟩

end WalkingOut
