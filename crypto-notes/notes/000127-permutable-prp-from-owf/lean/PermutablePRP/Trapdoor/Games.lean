import PermutablePRP.Trapdoor.Attackers
import PermutablePRP.Trapdoor.Obfuscator

/-!
# Games with an obfuscated program

The program in a game is the obfuscation of a smallest circuit for its function. So a change of circuit that keeps the function
is no change of game at all, and the security of the obfuscator is used only in `any_circuit` and `replace`.
-/

noncomputable section
namespace PermutablePRP.Trapdoor
open Complexity Cryptography

variable {n s T : ℕ} {P H : Type} [Bits P] [Bits H] {ε : ℝ}

/-- An inverter has an oracle, and receives an obfuscated program and a target. -/
abbrev Inverter (n : ℕ) (P : Type) : Type := (Str n → Option (Str n)) → P × Str n → Law (Str n)

/-- The function that is obfuscated, the oracle, and the outputs with which the inverter wins. -/
@[ext] structure Game (n : ℕ) where
  program : Str n → Str n
  oracle : Str n → Option (Str n)
  goal : Str n → Prop

/-- The probability that `A` wins, when it is given the obfuscated program `p`. -/
def Game.given (g : Game n) (A : Inverter n P) (target : Str n) (p : P) : ℝ := (A g.oracle (p, target)).pr g.goal

/-- The probability that `A` wins. -/
def wins (O : ProgramObfuscator (Str n) (Str n) P) (A : Inverter n P) (target : Str n) (g : Game n) : ℝ :=
  (O.ofFunction g.program).ex (g.given A target)

/-- Circuits of size `s` compute the three parts of the game `g h` from the data `h`. -/
structure Small (g : H → Game n) (s : ℕ) : Prop where
  short : len H ≤ s
  program : HasCirc (fun p : H × Str n => (g p.1).program p.2) s
  oracle : HasCirc (fun p : H × Str n => (g p.1).oracle p.2) s
  goal : Decides (fun p : H × Str n => (g p.1).goal p.2) s

/-- The obfuscator withstands tests of size `T`, and `T` is enough to obfuscate a program of size `s` and play a game with `A`. -/
structure Obfuscates (C : Tests) (O : ProgramObfuscator (Str n) (Str n) P) (A : Inverter n P) (s T : ℕ) (ε : ℝ) : Prop where
  hides : HidesCircuit C O s T ε
  room : ∃ S t w, Runs C A S ∧ O.HasCost s t ∧ S + s + len P + 2 * n < w ∧ 32 * w ^ 2 + 9 * t + 4 * w ≤ T

variable {C : Tests} {O : ProgramObfuscator (Str n) (Str n) P} {A : Inverter n P} {target : Str n} {g : H → Game n}

omit [Bits P] in
theorem wins_nonneg (g : Game n) : 0 ≤ wins O A target g := Law.const_le_ex _ fun _ => Law.pr_nonneg _ _

omit [Bits P] in
theorem wins_le_one (g : Game n) : wins O A target g ≤ 1 := Law.ex_le_const _ fun _ => Law.pr_le_one _ _

/-- Playing the game is a test of the data and the obfuscated program. -/
theorem Small.test {S w : ℕ} (small : Small g s) (runs : Runs C A S) (room : S + s + len P + 2 * n < w) (target : Str n) :
    C.Has (fun v : H × P => (g v.1).given A target v.2) (32 * w ^ 2) :=
  have data : IsProj fun p : (H × P) × Str n => (p.1.1, p.2) := by fun_prop
  runs (fun v : H × P => (g v.1).oracle) (fun v => (v.2, target)) (fun v => (g v.1).goal)
    (by have := small.short; simp only [len_prod, len_fun, len_F2, Fintype.card_fin]; omega)
    ((small.oracle.comp_proj data).mono (by omega)) (by fun_prop) ((small.goal.comp (data.hasCirc (s := 0))).mono (by omega))

/-- It hardly matters which circuit for the program is obfuscated. -/
theorem Obfuscates.any_circuit (secure : Obfuscates C O A s T ε) (small : Small g s) (target : Str n) (h : H) {D}
    (le : D.1 ≤ s) (computes : Implements D (g h).program) :
    |(O.obf D).ex ((g h).given A target) - wins O A target (g h)| ≤ ε := by
  obtain ⟨S, t, w, runs, -, room, enough⟩ := secure.room
  obtain ⟨le', computes'⟩ := (exists_smallest (g h).program).choose_spec s (computes.hasCirc.mono le)
  have test := C.comp (small.test runs room target) (((IsProj.const h).prodMk (IsProj.id (α := P))).hasCirc (s := 0))
  exact secure.hides D _ _ le le' computes computes' _ (C.mono test (by have := small.short; rw [len_prod]; omega))

/-- The data of a game may be replaced by indistinguishable data. -/
theorem Obfuscates.replace (secure : Obfuscates C O A s T ε) (small : Small g s) (target : Str n) {μ ν : Law H}
    (alike : C.Indist T ε μ ν) : (μ.ex fun h => wins O A target (g h)) ≤ (ν.ex fun h => wins O A target (g h)) + 3 * ε := by
  obtain ⟨S, t, w, runs, cost, room, enough⟩ := secure.room
  -- The reduction wires its data into a fixed circuit, and obfuscates that.
  obtain ⟨D, computes, r, -, obfuscate, circ, draws⟩ := cost (fun h => (g h).program) small.program
  have wired (ρ : Law H) := ρ.abs_ex_sub_le_const fun h => secure.any_circuit small target h (computes h).1 (computes h).2
  have coins (ρ : Law H) : (ρ.ex fun h => (O.obf (D h)).ex ((g h).given A target)) =
      (unif (Str r)).ex fun c => ρ.ex fun h => (g h).given A target (obfuscate (h, c)) := by
    simp only [draws]
    exact Law.ex_comm ρ (unif (Str r)) fun h c => (g h).given A target (obfuscate (h, c))
  have reduction := (unif (Str r)).abs_ex_sub_le_const fun c => alike (fun h => (g h).given A target (obfuscate (h, c))) <|
    C.mono (C.comp (small.test runs room target)
      ((IsProj.id.hasCirc (s := 0)).prodMk (circ.comp_proj (IsProj.id.prodMk (.const c)))))
      (by have := small.short; rw [len_prod]; omega)
  rw [← coins, ← coins] at reduction
  linarith [(abs_le.1 (wired μ)).1, (abs_le.1 reduction).2, (abs_le.1 (wired ν)).2]

end PermutablePRP.Trapdoor
