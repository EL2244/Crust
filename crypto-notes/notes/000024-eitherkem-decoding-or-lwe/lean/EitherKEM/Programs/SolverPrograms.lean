import EitherKEM.Programs.LazySampling
import EitherKEM.Programs.Sequence
import EitherKEM.Programs.Solvers
/-!
# Every solver is matched by a program

We build the program from its end. A gate or a test is put in front of the program for the rest. The test takes a label
that the rest does not use, so their outcomes are independent. A random choice is replaced by the best one.
-/
noncomputable section
namespace EitherKEM
open Classical Function Sum ShannonKEM.KEM
open ShannonKEM (Bit Bits)
open Complexity (HasCirc IsProj Idx bits len)
variable {classical : Prop} {Ω ι Out X Y E : Type} [Wired X] [Wired Y] [Wired E] {c d : ℕ}

/-- The random function with the given part for each label. -/
def wholeFunction : (Label → RunFunction) ≃ (Bits (Fin (3 * 1088)) → Bits (Fin 1088)) where
  toFun ρ q := ρ (fun i => q (Fin.castAdd 2664 i)) fun i => q (Fin.natAdd 600 i)
  invFun := runFunction
  left_inv ρ := funext fun z => funext fun x =>
    congrArg₂ ρ (funext (Fin.append_left z x)) (funext (Fin.append_right z x))
  right_inv R := funext fun q => congrArg R (Fin.append_castAdd_natAdd (m := 600) (n := 2664) (f := q))

/-- The probability that `M` outputs `y` on the input `x`, on average over its random function. -/
def outputs (M : QuantumProgram randomFunction ι Out) (x : Bits ι) (y : Bits Out) : ℝ :=
  (unif (Label → RunFunction)).ex fun ρ => M.prob (fun _ => wholeFunction ρ) x y

/-- The program costs at most `c`. On the inputs `z ω` it uses at most `c` labels. -/
structure Fits (classical : Prop) (M : QuantumProgram randomFunction ι Out) (z : Ω → Bits ι) (c : ℕ) : Prop where
  cost : M.classicalCost + 2 ^ 12 * M.gates ≤ c
  noGates : classical → M.gates = 0
  labels : ∃ used : Finset Label, used.card ≤ c ∧ ∀ l ∉ used, ∀ ρ r ω y,
    M.prob (fun _ => wholeFunction (update ρ l r)) (z ω) y = M.prob (fun _ => wholeFunction ρ) (z ω) y

/-- One position of the input `z ω` holds `g ω`, in every situation `ω`. -/
def Among (z : Ω → Bits ι) (g : Ω → Bit) : Prop := ∃ i, ∀ ω, z ω i = g ω

variable {z : Ω → Bits ι} {x : Ω → X}

theorem Fits.mono {M : QuantumProgram randomFunction ι Out} (fits : Fits classical M z c) (le : c ≤ d) :
    Fits classical M z d := ⟨fits.cost.trans le, fits.noGates, fits.labels.imp fun _ => .imp_left (·.trans le)⟩

/-! ## A circuit or a test in front of a program -/

theorem Fits.after_gate {M : QuantumProgram randomFunction (ι ⊕ Unit) Out} {op : Bit → Bit → Bit} {a b : ι}
    (fits : Fits classical M (fun ω => z ω ⧺ fun _ => op (z ω a) (z ω b)) d) :
    ∃ M', Fits classical M' z (d + 1) ∧ ∀ v, outputs M' v = outputs M (v ⧺ fun _ => op (v a) (v b)) := by
  obtain ⟨M', cost, gates, same⟩ := exists_after_gate M op a b
  obtain ⟨total, noGates, used, few, ignores⟩ := fits
  refine ⟨M', ⟨by omega, fun h => by have := noGates h; omega, used, by omega, fun l unused ρ r ω y => ?_⟩,
    fun v => funext fun y => Law.ex_congr _ fun _ => congrFun (same _ v) y⟩
  rw [same, same, ignores l unused]

/-- For `c` gates, a program may have the output of a circuit among its input bits. -/
theorem after_circuit {f : X → Y} (circuit : HasCirc f c) (given : Carries (Among z) x) :
    ∃ (κ : Type) (z' : Ω → Bits κ), Carries (Among z') (fun ω => f (x ω)) ∧
      ∀ (M : QuantumProgram randomFunction κ Out) d, Fits classical M z' d →
        ∃ M', Fits classical M' z (c + d) ∧ ∀ ω, outputs M' (z ω) = outputs M (z' ω) := by
  obtain ⟨n, few, wires, gates, results⟩ := circuit
  suffices ∃ (κ : Type) (z' : Ω → Bits κ), (∀ g ∈ wires, Among z' fun ω => g (x ω)) ∧
      ∀ (M : QuantumProgram randomFunction κ Out) d, Fits classical M z' d →
        ∃ M', Fits classical M' z (d + n) ∧ ∀ ω, outputs M' (z ω) = outputs M (z' ω) by
    obtain ⟨κ, z', among, before⟩ := this
    exact ⟨κ, z', ⟨fun b => among _ (gates.subset (Complexity.const_mem_inputs b)), fun j => among _ (results j)⟩,
      fun M d fits => (before M d fits).imp fun _ h => ⟨h.1.mono (by omega), h.2⟩⟩
  clear few results
  induction gates with
  | start => exact ⟨ι, z, fun _ => given.inputs, fun M _ fits => ⟨M, fits, fun _ => rfl⟩⟩
  | gate op _ left right earlier =>
    obtain ⟨κ, z', among, before⟩ := earlier
    obtain ⟨a, ha⟩ := among _ left
    obtain ⟨b, hb⟩ := among _ right
    refine ⟨κ ⊕ Unit, fun ω => z' ω ⧺ fun _ => op (z' ω a) (z' ω b), ?_, fun M d fits => ?_⟩
    · rintro g (rfl | old)
      · exact ⟨inr (), fun ω => congrArg₂ op (ha ω) (hb ω)⟩
      · exact (among g old).elim fun i holds => ⟨inl i, holds⟩
    · obtain ⟨M₁, fits, first⟩ := Fits.after_gate (z := z') (op := op) fits
      obtain ⟨M₂, fits, second⟩ := before M₁ _ fits
      exact ⟨M₂, by rwa [Nat.add_right_comm] at fits, fun ω => (second ω).trans (first _)⟩

theorem exists_unused {n : ℕ} {used : Finset (Bits (Fin n))} (few : used.card < 2 ^ n) : ∃ l, l ∉ used :=
  not_forall.1 fun all => few.ne (by simp [Finset.eq_univ_of_forall all])

theorem ex_bool (μ : Law Bool) (φ : Bool → ℝ) : μ.ex φ = φ false + (φ true - φ false) * μ.mass true := by
  have total := μ.sum_mass
  rw [Fintype.sum_bool] at total
  rw [Law.ex_eq_sum_mass, Fintype.sum_bool]
  linear_combination φ false * total

theorem Fits.after_test {M : QuantumProgram randomFunction (ι ⊕ Unit) Out}
    (fits : Fits classical M (fun p : Ω × Bool => z p.1 ⧺ if p.2 then 1 else 0) d) (room : d < 2 ^ 600)
    {test : X → Law Bool} (tests : IsTest classical test c) (given : Carries (Among z) x) :
    ∃ M', Fits classical M' z (c + len X + 2 + d) ∧
      ∀ ω y, outputs M' (z ω) y = (test (x ω)).ex fun b => outputs M (z ω ⧺ if b then 1 else 0) y := by
  have := Fintype.ofFinite (Idx X)
  obtain ⟨total, noGates, used, few, ignores⟩ := fits
  have zero (l unused ρ r ω y) : M.prob _ (z ω ⧺ 0) y = M.prob _ (z ω ⧺ 0) y := ignores l unused ρ r (ω, false) y
  have one (l unused ρ r ω y) : M.prob _ (z ω ⧺ 1) y = M.prob _ (z ω ⧺ 1) y := ignores l unused ρ r (ω, true) y
  obtain ⟨label, fresh⟩ := exists_unused (few.trans_lt room)
  clear room ignores
  obtain ⟨F, accepts, programs⟩ := tests
  obtain ⟨T, cheap, classicalTest, runs⟩ := programs label
  choose source holds using given.bits
  obtain ⟨M', cost, gates, same⟩ := exists_after_program M T source
  have outcome (ρ ω) : T.accepts (fun _ => wholeFunction ρ) (z ω ∘ source) = F (ρ label) (x ω) := by
    rw [show z ω ∘ source = bits (x ω) from funext (holds · ω), runs,
      show runFunction (wholeFunction ρ) = ρ from wholeFunction.left_inv ρ]
  have size : len X = Fintype.card (Idx X) := Nat.card_eq_fintype_card
  refine ⟨M', ⟨by omega, fun h => by have := noGates h; have := classicalTest h; omega, insert label used,
    (Finset.card_insert_le _ _).trans (by omega), fun l unused ρ r ω y => ?_⟩, fun ω y => ?_⟩
  · rw [Finset.mem_insert, not_or] at unused
    rw [same, same, outcome, outcome, zero l unused.2, one l unused.2, update_of_ne (Ne.symm unused.1)]
  · rw [outputs, ex_redraw label, ex_bool]
    simp only [same, outcome, zero label fresh, one label fresh, update_self, Law.ex_add, Law.ex_mul_const,
      Law.ex_const_mul, Law.ex_const, Law.ex_sub, accepts]
    rfl

/-! ## The induction -/

/-- Let an algorithm output `y` on `x` with probability `g x y`. It is *matched* at the cost `c` if, for every random
input and target, some program of that cost hits the target at least as often. The input bits may lie anywhere. -/
def Matched (classical : Prop) (g : X → Bits Out → ℝ) (c : ℕ) : Prop :=
  ∀ (Ω ι : Type) (ν : Law Ω) (x : Ω → X) (target : Ω → Bits Out) (z : Ω → Bits ι), Carries (Among z) x →
    ∃ M, Fits classical M z c ∧ (ν.ex fun ω => g (x ω) (target ω)) ≤ ν.ex fun ω => outputs M (z ω) (target ω)

/-- The empty program outputs some of its input bits. -/
theorem matched_wires [Finite Out] {w : X → Bits Out} (wired : IsProj w) :
    Matched classical (fun x y => if w x = y then 1 else 0) 0 := by
  intro Ω ι ν x target z given
  choose place holds using (given.proj wired).apply
  let M : QuantumProgram randomFunction ι Out :=
    { Wire := Unit, Qubit := Unit, instructions := [], output := inl ∘ place }
  have same (O ω y) : M.prob O (z ω) y = if w (x ω) = y then 1 else 0 := by
    rw [QuantumProgram.prob, mean_nil, normSq_zeroState, one_mul, show w (x ω) = _ from (funext (holds · ω)).symm]
    rfl
  exact ⟨M, ⟨le_rfl, fun _ => rfl, ∅, le_rfl, by simp only [same, implies_true]⟩,
    by simp only [outputs, same, Law.ex_const, le_refl]⟩

theorem Matched.comp {g : Y → Bits Out → ℝ} (matched : Matched classical g d) {f : X → Y} (circuit : HasCirc f c) :
    Matched classical (fun x => g (f x)) (c + d) := by
  intro Ω ι ν x target z given
  obtain ⟨κ, z', computed, before⟩ := after_circuit (classical := classical) (Out := Out) circuit given
  obtain ⟨M, fits, hits⟩ := matched _ _ ν _ target z' computed
  obtain ⟨M', fits, same⟩ := before M d fits
  exact ⟨M', fits, by simpa only [same] using hits⟩

theorem Matched.comp_proj {g : Y → Bits Out → ℝ} (matched : Matched classical g d) {w : X → Y} (wired : IsProj w) :
    Matched classical (fun x => g (w x)) d := by
  rw [← Nat.zero_add d]
  exact Matched.comp matched wired.hasCirc

/-- A solver reads a part `w` of the data. If what comes after it is matched, then so is the whole. -/
theorem Solver.matched {f : X → Law Y} (solver : Solver classical f c) {w : E → X} (wired : IsProj w)
    {next : E × Y → Bits Out → ℝ} (rest : Matched classical next d) (room : c + d < 2 ^ 600) :
    Matched classical (fun e y => (f (w e)).ex fun a => next (e, a) y) (c + d) := by
  induction solver generalizing E d with
  | circuit h =>
    exact Matched.comp rest (((IsProj.id.hasCirc (s := 0)).prodMk (h.comp_proj wired)).mono (Nat.zero_add _).le)
  | @test X _ test c tests =>
    intro Ω ι ν x target z given
    have passed : Carries (Among fun p : Ω × Bool => z p.1 ⧺ if p.2 then (1 : Bits Unit) else 0)
        fun p => (x p.1, p.2) :=
      ⟨fun b => (given.const b).elim fun i holds => ⟨inl i, fun p => holds p.1⟩, fun
        | inl j => (given.bits j).elim fun i holds => ⟨inl i, fun p => holds p.1⟩
        | inr _ => ⟨inr (), fun | (_, false) | (_, true) => rfl⟩⟩
    obtain ⟨M, fits, hits⟩ :=
      rest _ _ (ν.bind fun ω => (test (w (x ω))).map (Prod.mk ω)) _ (fun p => target p.1) _ passed
    obtain ⟨M', fits, same⟩ := fits.after_test ((Nat.le_add_left _ _).trans_lt room) tests (given.proj wired)
    exact ⟨M', fits, by simpa only [same, Law.ex_bind, Law.ex_map] using hits⟩
  | @share X Y Z _ _ _ f g c c' _ _ first second =>
    rw [Nat.add_assoc] at room ⊢
    have later := second (E := E × Y) ((wired.comp IsProj.id.fst).prodMk IsProj.id.snd)
      (rest.comp_proj (IsProj.id.fst.fst.prodMk IsProj.id.snd)) ((Nat.le_add_left _ _).trans_lt room)
    exact (first wired later room :)
  | comp_proj _ wired' before => exact before (wired'.comp wired) rest room
  | @draw Coins X Y _ _ μ f c _ each =>
    intro Ω ι ν x target z given
    obtain ⟨best, good⟩ := μ.exists_ex_le fun r => ν.ex fun ω => (f r (w (x ω))).ex fun a => next (x ω, a) (target ω)
    obtain ⟨M, fits, hits⟩ := each best wired rest room Ω ι ν x target z given
    exact ⟨M, fits, (Law.ex_comm ν μ _).trans_le (good.trans hits)⟩
  | mono _ le cheaper =>
    intro Ω ι ν x target z given
    obtain ⟨M, fits, hits⟩ := cheaper wired rest ((Nat.add_le_add_right le _).trans_lt room) Ω ι ν x target z given
    exact ⟨M, fits.mono (Nat.add_le_add_right le _), hits⟩

/-- **A solver is no better than a program.** Its input and output are written as strings by `read` and `write`. Two
more gates make the constants. -/
theorem Solver.exists_program [Finite ι] [Nonempty ι] [Finite Out] {f : X → Law Y} (solver : Solver classical f c)
    (room : c < 2 ^ 600) {read : X → Bits ι} (complete : ∀ j, Among read (bits · j)) {write : Y → Bits Out}
    (wired : IsProj write) (ν : Law (X × Y)) :
    ∃ M : QuantumProgram randomFunction ι Out, M.classicalCost + 2 ^ 12 * M.gates ≤ c + 2 ∧
      (classical → M.gates = 0) ∧
      (ν.ex fun p => (f p.1).mass p.2) ≤ ν.ex fun p =>
        (unif (Bits (Fin (3 * 1088)) → Bits (Fin 1088))).ex fun R => M.prob (fun _ => R) (read p.1) (write p.2) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have matched :=
    solver.matched (d := 0) IsProj.id (matched_wires (wired.comp IsProj.id.snd)) (c.add_zero.trans_lt room)
  obtain ⟨M, fits, hits⟩ := matched _ _ ν Prod.fst (fun p => write p.2)
    (fun p => (read p.1 ⧺ (0 : Bits Unit)) ⧺ (1 : Bits Unit))
    ⟨fun | 0 => ⟨inl (inr ()), fun _ => rfl⟩ | 1 => ⟨inr (), fun _ => rfl⟩,
      fun j => (complete j).elim fun i holds => ⟨inl (inl i), fun p => holds p.1⟩⟩
  obtain ⟨M₁, fits, first⟩ := Fits.after_gate (z := fun p : X × Y => read p.1 ⧺ (0 : Bits Unit)) (op := fun _ _ => 1)
    (a := inl i) (b := inl i) fits
  obtain ⟨M₂, fits, second⟩ := Fits.after_gate (z := fun p : X × Y => read p.1) (op := fun _ _ => 0)
    (a := i) (b := i) fits
  refine ⟨M₂, fits.cost, fits.noGates, le_trans ?_ (hits.trans_eq ?_)⟩
  · exact Law.ex_mono _ fun p => ((f p.1).pr_mono fun _ same => congrArg write same).trans_eq (Law.pr_eq _ _)
  · refine Law.ex_congr _ fun p => Eq.trans ?_ (ex_unif_equiv wholeFunction _)
    exact (congrFun ((second _).trans (first _)) _).symm

end EitherKEM
