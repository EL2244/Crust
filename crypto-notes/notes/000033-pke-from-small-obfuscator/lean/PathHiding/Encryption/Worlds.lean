import PathHiding.Encryption.Trace
import PathHiding.Trees.Pseudorandom

/-!
# The three worlds of Section 4, and the simulation of the programs

In the real world the sender runs the honest programs. In the middle world Start lies at his secret, and the target is
uniform. In the ideal world Start is honest again, and the target is still uniform.

The way from the first to the second leads through hybrids in which every program is simulated along the sender's path.
This file enters them (Step 1 of Theorem 9.3b) and leaves them (Step 3).
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

attribute [small_rule] isProj_wordLeaf isProj_overlap isProj_lastWord

theorem Encoding.HidesPath.alike {State Out : Type} [Zero State] [Zero Out] {P : TreeProgram State Out} {d : ℕ} {A : Budget}
    {E : Encoding (Punctured State Out d) Out d} (h : E.HidesPath (P.punctured d) A.S A.ε) (a : State) (z : Str d) :
    law (E.enc (whole a)) ∼[A, 0] law (E.enc (dummy z (P.coPath a z) (P.value a z))) :=
  .of_indist (h z _ _ (P.agreeOff_dummy a z))

namespace Scheme
variable {N : ℕ} (K : Scheme N)

/-- The hypotheses of Theorem 9.3(b), with the statistical error `2 ^ (-N)` counted into `ε`. -/
structure Sound (A : Budget) : Prop where
  key_le : N ≤ A.size
  sized : K.PartsHaveSize A.size
  correct : K.PartsAreCorrect
  secure : K.PartsAreSecure A.S A.ε
  rare : 1 / 2 ^ N ≤ A.ε

abbrev View : Type := K.PublicKey × Shown N

def shown (k : Keys N) (t : Tag N) : Shown N := (t, K.tree.coPath (k (Fin.last _)) (lastWord t.1))

/-- The view that is made from a published Start, published steps, and what else is shown. -/
def world (start : Law (Str K.startEncoding.length)) (steps : Law (∀ i, Str (K.stepEncoding i).length)) (rest : Shown N) :
    Law K.View := (start.prod steps).prod (.pure rest)

/-- Start, simulated along the path to `x` with the output `o` there. -/
def startSaying (k : Keys N) (x : Secret N) (o : Tag N) : Law (Str K.startEncoding.length) :=
  (unif (Branch N)).bind fun b => law (K.startEncoding.enc (dummy x (K.start.coPath (0, k 0, b) x) o))

/-- The steps, each simulated along the path of a sender who goes from `x` to `y`. -/
def simulatedSteps (k : Keys N) (x : Secret N) (y : Blocks N) : Law (∀ i, Str (K.stepEncoding i).length) :=
  Law.pi fun i => law ((K.stepEncoding i).enc (dummy (overlap x y i)
    ((K.step i).coPath (K.stepRoot k i) (overlap x y i)) ((K.step i).value (K.stepRoot k i) (overlap x y i))))

/-- Every program is simulated, and Start gives the tag that steers the sender to `t`. -/
def simulated (k : Keys N) (x : Secret N) (t : Tag N) : Law K.View :=
  K.world (K.startSaying k x (K.firstTag k t x)) (K.simulatedSteps k x t.1) (K.shown k t)

def real : Law K.View := K.view fun pk => law (K.encapsulate pk)

/-- The first `j` parts of the target are uniform, and the others are true. -/
def hybrid (j : ℕ) : Law K.View :=
  (unif (Secret N)).bind fun x => (unif (Keys N)).bind fun k => (unif (Tag N)).bind fun t =>
    K.simulated k x (K.complete k x j t)

/-- Start lies at a uniform secret, so as to steer it to `t`. -/
def lyingStart (k : Keys N) (t : Tag N) : Law (Str K.startEncoding.length) :=
  (unif (Secret N)).bind fun x => K.startSaying k x (K.firstTag k t x)

def middle : Law K.View :=
  (unif (Keys N)).bind fun k => (unif (Tag N)).bind fun t => K.world (K.lyingStart k t) (K.publishSteps k) (K.shown k t)

def ideal : Law K.View := K.view fun _ => unif _

theorem real_eq : K.real = (unif (Secret N)).bind fun x => (unif (Keys N)).bind fun k => (unif (Tag N)).bind fun _ =>
    (unif (Branch N)).bind fun b => (K.publicKey k b).map fun pk => (pk, K.shown k (K.encapsulate pk x)) := by
  have sender (pk : K.PublicKey) : law (K.encapsulate pk) = (unif (Secret N)).map (K.encapsulate pk) := rfl
  simp only [real, view, keyGen, publishStart, publicKey, shown, sender, Law.prod, Law.map, Law.bind_bind, Law.pure_bind,
    Law.bind_const]
  simp only [Law.bind_comm _ (unif (Secret N))]

theorem ideal_eq : K.ideal = (unif (Keys N)).bind fun k => (unif (Tag N)).bind fun t =>
    K.world (K.publishStart k) (K.publishSteps k) (K.shown k t) := by
  simp only [ideal, view, keyGen, world, shown, Law.prod, Law.map, Law.bind_bind, Law.pure_bind]
  simp only [Law.bind_comm _ (unif (Tag N))]

theorem steps_alike : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ k x y,
    K.publishSteps k ∼[A, e] K.simulatedSteps k x y :=
  ⟨_, fun h k x y => .pi (by small) fun i => (h.secure.step i).alike _ (overlap x y i)⟩

/-- A real session looks like the simulation along its own path, unless the hidden branch is triggered. -/
theorem session_alike : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → ∀ {k x t}, K.Truthful k x t →
    ((unif (Branch N)).bind fun b => (K.publicKey k b).map fun pk => (pk, K.shown k (K.encapsulate pk x))) ∼[A, e]
      K.simulated k x t := by
  apply Exists.intro
  intro N A K h k x t truthful
  rw [simulated, world, startSaying, ← Law.bind_prod_left, ← Law.bind_prod_left]
  apply Alike.fix_unless 1 (K.pr_triggered.trans (h.rare.trans_eq (by simp)))
  intro b free
  have honest : K.firstTag k t x = K.start.value (0, k 0, b) x := by
    rw [K.value_start _ _ _ rfl, ite_eq_right fun zero => free ⟨_, zero⟩, K.firstTag_of_truthful k x truthful]
  rw [honest, Law.map_congr_support _ (g := fun pk => (pk, K.shown k t)) fun pk published => by
    rw [encapsulate_eq h.correct free published truthful]]
  exact ((h.secure.start.alike (0, k 0, b) x).prod (steps_alike.choose_spec h k x t.1)).prod_left (.pure (K.shown k t))

/-- **Step 1.** Simulate every program along the path on which the sender runs it. -/
theorem simulate_programs : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → K.real ∼[A, e] K.hybrid 0 :=
  ⟨session_alike.choose, fun {_ _ K} h => by
    rw [real_eq, hybrid]
    exact .fix fun x => .fix fun k => .fix fun t => session_alike.choose_spec h (K.truthful_complete k x t)⟩

/-- **Step 3.** The steps are still simulated from their true states and outputs, so their real encodings can be restored. -/
theorem restore_steps : ∃ e, ∀ {N : ℕ} {A : Budget} {K : Scheme N}, K.Sound A → K.hybrid (3 * N + 1) ∼[A, e] K.middle := by
  refine ⟨steps_alike.choose, fun {N A K} h => ?_⟩
  simp only [hybrid, middle, lyingStart, world, K.complete_end _ _ le_rfl, ← Law.bind_prod_left,
    Law.bind_comm _ (unif (Secret N))]
  exact .fix fun x => .fix fun k => .fix fun t => ((steps_alike.choose_spec h k x t.1).symm.prod_right _).prod_left _

end Scheme
end PathHiding
