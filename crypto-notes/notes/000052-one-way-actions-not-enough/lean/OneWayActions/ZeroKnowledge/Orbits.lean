import OneWayActions.Statements
import OneWayActions.ZeroKnowledge.Commitments
import Shared.Complexity.Boolean.Compose
import Shared.Complexity.Circuit.Universal
import Shared.Cryptography.Approximate.Permutations

/-!
# Corollary 7.5: a hard action gives a hard language in NP and SZK

The language consists of the pairs of points that lie in one orbit. A group element is a witness, and the protocol for
graph isomorphism is a zero-knowledge proof. The pair `(x, g x)` is a yes-instance that comes with its witness, two
independent points are almost always a no-instance, and to tell the two apart is to break pseudorandomness. All this
holds for any oracle.
-/

noncomputable section
namespace OneWayActions
open Complexity Cryptography

/-! ## Group elements as strings -/

/-- An efficient way to write the elements of `G n` as strings of one length. Every string stands for an element. -/
structure Spelling (G : ℕ → Type) [∀ n, Coded (G n)] where
  length : ℕ → ℕ
  write : ∀ n, G n → Str (length n)
  read : ∀ n, Str (length n) → G n
  read_write : ∀ n g, read n (write n g) = g
  polyTime_length : PolyTime length
  efficient_write : Efficient write
  efficient_read : Efficient read

theorem nonempty_spelling_perm : Nonempty (Spelling fun n => Equiv.Perm (Fin n)) := by
  obtain ⟨bound, small, le⟩ : Bounded enc fun n => Equiv.Perm (Fin n) := by ptime
  obtain ⟨length, write, read, hlength, hwrite, hread, right⟩ :=
    Recognized.exists_fixed_length (β := fun n => Equiv.Perm (Fin n)) (by ptime) small
  exact ⟨{ length, write
           read := fun n w => (read n w).getD 1
           read_write := fun n g => by rw [right n g ((codeLength_eq g).trans_le (le n g)), Option.getD_some]
           polyTime_length := hlength.polyTime
           efficient_write := efficient_iff.2 hwrite
           efficient_read := efficient_iff.2 (hread.optionGetD (.permOne (by ptime))) }⟩

/-! ## Two points define a commitment -/

namespace Action
variable {G : Type} [Group G] (A : Action G) (x y : Str A.length)

/-- To commit to a bit, move the first or the second point by a random group element. -/
def commit (b : F2) (g : G) : Str A.length := A.act g (if b = 0 then x else y)

variable {A x y}

/-- If the points lie in one orbit, then the result is uniform on that orbit, whatever the bit. -/
theorem commit_hides [Finite G] (together : ∃ h, A.act h x = y) (b : F2) : law (A.commit x y b) = law (A.commit x y 0) := by
  obtain ⟨h, rfl⟩ := together
  by_cases first : b = 0
  · rw [first]
  · unfold commit
    simpa [first] using law_comp (law_mul_right h) fun g => A.act g x

/-- If they do not, then the orbit of the result determines the bit. -/
theorem commit_binds (apart : ¬∃ h, A.act h x = y) {b b' : F2} {g g' : G}
    (same : A.commit x y b g = A.commit x y b' g') : b = b' := by
  have differ (g h : G) : A.act g x ≠ A.act h y := fun eq => apart ⟨h⁻¹ * g, by simp [eq]⟩
  obtain rfl | rfl := F2.eq_zero_or_one b <;> obtain rfl | rfl := F2.eq_zero_or_one b'
  exacts [rfl, absurd same (differ _ _), absurd same.symm (differ _ _), rfl]

end Action

/-! ## The language -/

variable {G : ℕ → Type} [∀ n, Group (G n)] [∀ n, Coded (G n)] (A : ∀ n, Action (G n)) (σ : Spelling G) {O : Oracle}

/-- An instance is two points, and a witness takes the first to the second. -/
abbrev sameOrbit : WitnessRelation where
  instanceLength n := (A n).length + (A n).length
  witnessLength := σ.length
  holds n p := (A n).act (σ.read n p.2) (left p.1) = right p.1

theorem mem_sameOrbit {x : Σ n, Str ((A n).length + (A n).length)} :
    x ∈ (sameOrbit A σ).language ↔ ∃ g, (A x.1).act g (left x.2) = right x.2 :=
  ⟨fun ⟨_, h⟩ => ⟨_, of_decide_eq_true h⟩, fun ⟨g, h⟩ => ⟨σ.write _ g, decide_eq_true (by rwa [σ.read_write])⟩⟩

variable {A}

/-- **The language is in NP.** -/
theorem checks_sameOrbit (efficient : Action.IsEfficient O A) : O.Checks (sameOrbit A σ) := by
  have length := efficient.length.ptime
  have moved := efficient.act.call (e := ext enc fun n => Str ((A n).length + (A n).length) × Str (σ.length n))
    (x := fun p => (σ.read p.1 p.2.2, left p.2.1)) PTime.self.weaken (PTime.oTime (by ptime [σ.efficient_read.call]))
  exact ⟨(length.addNat length).polyTime, σ.polyTime_length,
    Oracle.efficient_iff.2 (moved.apply fun p y => decide (y = right p.2.1))⟩

variable [∀ n, Finite (G n)]

/-- **The language is in SZK.** -/
theorem inSZK_sameOrbit (efficient : Action.IsEfficient O A) (uniform : PUniform enc G) :
    O.InSZK (sameOrbit A σ).language := by
  have parameter : PTime enc fun x : Σ n, Str ((A n).length + (A n).length) => x.1 := PTree.self.fst
  have length := efficient.length.ptime.pull _ parameter
  have uniform := uniform.pull _ parameter
  refine Oracle.inSZK_of_commitments (α := Σ n, Str ((A n).length + (A n).length)) (ρ := fun x => law (σ.write x.1))
    (commit := fun x b w => (A x.1).commit (left x.2) (right x.2) b (σ.read x.1 w))
    (σ.polyTime_length.ptime.pull _ parameter) length ?efficient
    (.law uniform (σ.efficient_write.call parameter.weaken .var)) ?hides ?binds
  case efficient =>
    have points : PTime enc fun x : Σ n, Str ((A n).length + (A n).length) => x.2 := PTree.self.snd
    exact Oracle.efficient_iff.2 <| efficient.act.call parameter.weaken <| PTime.oTime <|
      (σ.efficient_read.call parameter.weaken PTime.var.snd).pair
        (.ite (.eq PTime.var.fst (.const 0)) (length.left points).weaken (length.right length points).weaken)
  case hides =>
    intro x mem b
    simpa only [law_map, Function.comp_def, σ.read_write] using Action.commit_hides ((mem_sameOrbit A σ).1 mem) b
  case binds => exact fun x notMem _ _ _ _ => Action.commit_binds (mt (mem_sameOrbit A σ).2 notMem)

/-! ## The hard instances -/

variable (A) in
/-- The pair `(x, g x)`, with the witness `g`. -/
def solvedInstances (n : ℕ) : Law (Str ((A n).length + (A n).length) × Str (σ.length n)) :=
  ((A n).points.prod (unif (G n))).map fun p => (Fin.append p.1 ((A n).act p.2 p.1), σ.write n p.2)

variable (A) in
/-- Two independent points. -/
def independentPoints (n : ℕ) : Law (Str ((A n).length + (A n).length)) :=
  ((A n).points.prod (A n).points).map fun p => Fin.append p.1 p.2

theorem samples_solvedInstances (efficient : Action.IsEfficient O A) (uniform : PUniform enc G) :
    O.Samples (solvedInstances A σ) := by
  have length := efficient.length.ptime
  have moved := efficient.act.call (e := ext enc fun n => Str (A n).length × G n) PTime.self.weaken
    (PTime.var.snd.pair PTime.var.fst).oTime
  exact (efficient.points.prod (Oracle.samples_unif uniform)).map <| Oracle.efficient_iff.2 <|
    moved.apply (fun p y => (Fin.append p.2.1 y, σ.write p.1 p.2.2)) (by ptime [σ.efficient_write.call])

theorem holds_of_mem_solvedInstances {n : ℕ} {p} (mem : p ∈ (solvedInstances A σ n).support) :
    (sameOrbit A σ).holds n p := by
  obtain ⟨p, -, rfl⟩ := Law.mem_support_map.1 mem
  simp [σ.read_write]

omit [∀ n, Finite (G n)]

theorem samples_independentPoints (efficient : Action.IsEfficient O A) : O.Samples (independentPoints A) := by
  have length := efficient.length.ptime
  exact (efficient.points.prod efficient.points).map (Oracle.efficient_iff.2 (PTime.oTime (by ptime)))

/-- If every orbit is small, then two independent points are rarely in the language. -/
theorem pr_independentPoints_le {n : ℕ} {ε : ℝ} (small : ∀ x, (A n).orbitMass x ≤ ε) :
    ((independentPoints A n).pr fun x => ⟨n, x⟩ ∈ (sameOrbit A σ).language) ≤ ε := by
  refine Law.ex_le_const (A n).points fun x => le_trans (Law.pr_mono (A n).points fun y mem => ?_) (small x)
  simpa using (mem_sameOrbit A σ).1 mem

/-- To a circuit, a pair of strings is the same as their concatenation. -/
theorem Oracle.HardToDistinguish.append {S : ℝ} {k l : ℕ} {μ ν : Law (Str k × Str l)} (h : O.HardToDistinguish S μ ν) :
    O.HardToDistinguish S (μ.map fun p => Fin.append p.1 p.2) (ν.map fun p => Fin.append p.1 p.2) := by
  let source (j : Idx (Str (k + l))) : Idx (Str k × Str l) :=
    Fin.addCases (fun i => .inl ⟨i, ()⟩) (fun i => .inr ⟨i, ()⟩) j.1
  have wiring (p : Str k × Str l) : bitsOf (Fin.append p.1 p.2) = fun j => bitsOf p (source j) := by
    funext ⟨j, _⟩
    change decide (Fin.append p.1 p.2 j = 1) = _
    induction j using Fin.addCases with
    | left i => simp only [source, Fin.append_left, Fin.addCases_left]; rfl
    | right i => simp only [source, Fin.append_right, Fin.addCases_right]; rfl
  intro D small
  simpa only [Law.pr_map, wiring] using h _ (MapInSize.rename small source)

/-- **Corollary 7.5.** Relative to any oracle, a hard action of the symmetric group gives a language that is as hard. -/
theorem Oracle.HasHardAction.hasHardLanguage {S : ℕ → ℝ} (h : O.HasHardAction S) : O.HasHardLanguage S := by
  obtain ⟨A, efficient, hard⟩ := h
  obtain ⟨σ⟩ := nonempty_spelling_perm
  have uniform : PUniform enc fun n => Equiv.Perm (Fin n) := .perm .self
  refine ⟨sameOrbit A σ, solvedInstances A σ, independentPoints A, checks_sameOrbit σ efficient,
    inSZK_sameOrbit σ efficient uniform, samples_solvedInstances σ efficient uniform, samples_independentPoints efficient,
    fun _ _ => holds_of_mem_solvedInstances σ, ?_⟩
  filter_upwards [hard] with n ⟨_, pseudorandom, smallOrbits⟩
  exact ⟨pr_independentPoints_le σ smallOrbits, HardToDistinguish.append pseudorandom⟩

end OneWayActions
