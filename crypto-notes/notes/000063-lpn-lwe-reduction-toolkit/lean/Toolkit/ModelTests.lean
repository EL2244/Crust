import Toolkit.Example
import Toolkit.Reductions
import Toolkit.ModelTests.Circuits
import Toolkit.ModelTests.Inversion
import Toolkit.ModelTests.WordRAM.Calls
/-!
# Tests of the model of programs

Over `ZMod q`, programs lie between Boolean circuits and the word RAM with advice, and the prices in the theorems can be
met. The paper does not print these proofs.
-/
namespace Toolkit
open Law Complexity Cryptography

theorem prices_are_met : PricesAreMet := fun q _ => by
  have arith : Arith (ordinary q) (ZMod q) :=
    ⟨.prim .add, .prim .sub, .prim .mul, Computes.congr (.prim .eq) fun _ => decide_eq_decide.2 Iff.rfl, .prim (.draw _)⟩
  exact ⟨arith, fun β i => .prim (.digit _ β), .prim .bit, fun _ _ μ => .prim (.draw μ),
    fun ρ bits power size => Inversion.inverts power.local (by rwa [Nat.card_zmod])⟩

theorem circuits_are_programs : CircuitsArePrograms := by
  intro B q n S c _ _ X _ _ binary digits
  constructor
  all_goals
    rintro D ⟨gates, few, wires, circuit, output⟩
    obtain ⟨State, _, state, evaluates, stored⟩ := Circuits.evaluate circuit (Circuits.read_input digits binary)
    obtain ⟨spare, rfl⟩ := Nat.exists_eq_add_of_le few
  · obtain ⟨read, computesRead, value⟩ := stored _ (output ())
    refine Computes.congr ((Program.call (Computes.tableCell Bool.not) (Program.call computesRead evaluates)).le (by cost))
      fun x => ?_
    rw [value]
    show D x = !decide ((if D x then 1 else 0 : F2) = 0)
    cases D x <;> rfl
  · -- Each residue of the answer is put together from its binary digits.
    choose read computesRead value using fun (i : Fin n) (k : Fin (Nat.clog 2 q)) => stored _ (output ⟨i, k⟩)
    have assemble := Computes.array fun i => Computes.sum (s := Finset.univ) fun k =>
      Program.call (Computes.tableCell fun zero : Bool => if zero then 0 else (2 : ZMod q) ^ k.val) (computesRead i k)
    refine Computes.congr ((Program.call assemble evaluates).le (by cost)) fun x => funext fun i => ?_
    simp only [value, Circuits.isZero, decide_eq_true_eq]
    exact (Circuits.sum_bits (D x i)).symm

section
variable {B : Operations} {q S c : ℕ} [NeZero q] [Arith B (ZMod q)] (digits : ExtractsDigits B q 2 c) {ε : ℝ}
include digits

/-- So a decision problem that is `Hard` is hard for circuits, in the sense of the shared library. -/
theorem indist_of_hard {X : Type} [Layout X] [Bits X] (binary : InBinary q X) {P : Decision X}
    (hard : Hard B P.adv ((S + 1) * (2 * c + 20)) ε) : P.real ≈[S, ε] P.random := by
  intro D circuit
  have same (x : X) : (if decide (D x = 1) then 1 else 0 : F2) = D x := by generalize D x = z; revert z; decide
  have decides : HasCirc (fun x => decide (D x = 1)) S :=
    let ⟨gates, few, wires, built, output⟩ := circuit
    ⟨gates, few, wires, built, fun _ => (funext same : _ = D).symm ▸ (output () : D ∈ wires)⟩
  have accepts (μ : Law X) : (μ >>= fun x => pure (decide (D x = 1))).pr (· = true) = μ.pr (D · = 1) :=
    pr_congr μ fun _ => decide_eq_true_iff
  simpa only [Decision.adv, accepts] using hard _ ((circuits_are_programs B q 0 S c X binary digits).1 _ decides)

/-- The same for search. -/
theorem searchHard_of_hard {m n : ℕ} {P : NoisyEquations (ZMod q) (Fin m) (Fin n)}
    (hard : Hard B P.search.adv ((S + n * (Nat.clog 2 q + 1)) * (2 * c + 20)) ε) : P.SearchHard S ε := by
  intro A circuit
  have binary : InBinary q (Samples (ZMod q) (Fin m) (Fin n)) := .pair (.array _ (.array _ .residue)) (.array _ .residue)
  exact hard _ ((circuits_are_programs B q n S c _ binary digits).2 A circuit)

end

open RAM in
/-- The machine copies the input to its memory, runs the compiled program, and prints the result. -/
theorem programs_run_on_ram : ProgramsRunOnRAM := by
  intro q c w _ X Y _ _ input output f time writtenX writtenY program room
  rcases isEmpty_or_nonempty X with _ | inhabited
  · exact ⟨[], pure [], Nat.zero_le _, isEmptyElim⟩
  obtain ⟨draws, law, compile⟩ :=
    simulated_of_program (q := q) (w := w) (fun _ _ _ _ _ _ => simulated_ordinary (by omega)) program
  obtain ⟨read, shortRead, reads⟩ := read_input (w := w) writtenX 0 (by omega)
  obtain ⟨main, result, shortMain, -, runs⟩ := compile (cells X) (0 + offset q ·) inhabited
    (.block 0 (fun _ => rfl) fun j => by simpa using offset_lt q j) (by omega)
  obtain ⟨print, shortPrint, prints⟩ := print_output (w := w) writtenY (by omega) result
  have short : (read ++ main ++ print).length ≤ time := by simp only [List.length_append]; omega
  refine ⟨read ++ main ++ print, draws.map (·.1), short, fun x y => ?_⟩
  rw [law, pr_map, pr_map]
  refine ex_congr_support _ fun ω drawn => ?_
  have stores := (reads [] x (fun _ => 0) rfl).append (Nat.zero_le _) (fun _ M _ => runs ω drawn _ x M) 0 (fun _ => 0) [] []
  simp only [List.nil_append, List.append_nil] at stores
  have outputs := Ends.outputs (machine := read ++ main ++ print) (y := output (ω.2 x))
    (stores.append fun c ⟨_, nothing, _, holds⟩ => (prints _ _ c holds).mono fun _ h => by simpa [nothing] using h.1) short y
  by_cases printed : output (ω.2 x) = y <;> simp only [outputs, printed, ite_true, ite_false]

/-- So a decision problem that is hard for the word RAM with advice is `Hard`. -/
theorem hard_of_ram {q T w : ℕ} [NeZero q] {X : Type} [Layout X] (P : Decision X) {ε : ℝ} {input : X → List ℕ}
    (written : Written q X input) {time : ℕ} (steps : time = 15 * (T + cells X + 1)) (room : 2 * q ^ 2 + time < 2 ^ w)
    (hard : HardForRAM P input w time ε) :
    Hard (ordinary q) P.adv T ε := by
  intro D program
  subst steps
  obtain ⟨machine, advice, short, same⟩ := programs_run_on_ram q T w _ _ input _ D written .bool program room
  have accepts (x) : ((D x).pr fun b => [b.toNat] = [1]) = (D x).pr (· = true) := pr_congr _ (by decide)
  simp only [cells_atom] at same
  simpa only [Decision.adv, pr_bind', same, accepts] using hard machine advice short

/-- The same for the problem of finding a hidden value, such as the secret. -/
theorem search_hard_of_ram {q T w : ℕ} [NeZero q] {X Y : Type} [Layout X] [Layout Y] (planted : Law (X × Y)) {ε : ℝ}
    {input : X → List ℕ} {output : Y → List ℕ} (writtenX : Written q X input) (writtenY : Written q Y output) {time : ℕ}
    (steps : time = 15 * (T + cells X + cells Y)) (room : 2 * q ^ 2 + time < 2 ^ w)
    (hard : ∀ (machine : WordRAM.Program) (advice : Law (List ℕ)), machine.length ≤ time →
      (planted.ex fun p => advice.pr fun stream => machine.Outputs w (input p.1) stream (output p.2) time) ≤ ε) :
    Hard (ordinary q) (Search.mk planted fun _ s y => y = s).adv T ε := by
  intro A program
  subst steps
  obtain ⟨machine, advice, short, same⟩ := programs_run_on_ram q T w _ _ input output A writtenX writtenY program room
  refine le_trans (ex_mono _ fun p => ?_) (hard machine advice short)
  rw [same]
  exact pr_mono _ fun y found => congrArg output found

open RAM in
/-- The first machine reads the input, and the later ones the memory of the one before. -/
theorem reductions_run_on_ram : ReductionsRunOnRAM := by
  intro q k c w _ X Y X' Y' _ _ _ _ query answer input output W time writtenX writtenY writtenX' writtenY' calls room
  have enough : 6 * cells X' + 15 * c + k * (5 * cells X + 7 * (cells X' + c + k * cells Y) + 6 * cells Y) + 5 * cells Y'
      ≤ time := by simp only [time]; ring_nf; omega
  have small : cells X' + c + k * cells Y ≤ time := by simp only [time]; ring_nf; omega
  obtain ⟨read, short, reads⟩ := read_input (w := w) writtenX' 0 (by omega)
  obtain ⟨M, onRAM, same⟩ := calls_on_ram writtenX writtenY writtenY' (w := w) (by omega) calls (fun words x => words = input x)
    read (cells X') (0 + offset q ·) (.block 0 (fun _ => rfl) fun j => by simpa using offset_lt q j)
    (fun _ x M written => written ▸ reads [] x M rfl) le_rfl time (by omega)
  exact ⟨M, onRAM, fun D solver answers x => same D solver answers _ x rfl⟩

/-- So a reduction between decision problems is one on the word RAM, for every solver that reads words. -/
theorem Reduces.on_ram {q N k c w : ℕ} [NeZero q] {X X' : Type} [Layout X] [Layout X'] {P : Decision X'} {Q : Decision X}
    {bound : ℝ → ℝ} (reduces : Reduces (ordinary q) P.adv Q.adv N k c bound) {query input}
    (writtenX : Written q X query) (writtenX' : Written q X' input) {time : ℕ}
    (steps : time = (7 * k + 15) * (c + cells X' + cells X + k + 1)) (room : 2 * q ^ 2 + time < 2 ^ w) :
    ∃ M : Fin N → _, (∀ i, CallsOnRAM w (cells X) (M i) k time) ∧ ∀ (solver : List ℕ → Law Bool) (ε : ℝ),
      let replies (words : List ℕ) := (solver words).map fun b => [b.toNat]
      (∀ i, P.adv (fun x => (M i replies (input x)).map (· = [1])) ≤ ε) → Q.adv (solver ∘ query) ≤ bound ε := by
  obtain ⟨W, calls, advantage⟩ := reduces
  subst steps
  choose M onRAM same using fun i => reductions_run_on_ram q k c w _ _ _ _ query _ input _ (W i) writtenX .bool writtenX' .bool
    (calls i) (by simpa using room)
  refine ⟨M, by simpa using onRAM, fun solver ε => ?_⟩
  intro replies small
  refine advantage _ ε fun i => le_of_eq_of_le (congrArg P.adv (funext fun x => ?_)) (small i)
  rw [same i (solver ∘ query) replies (fun _ => rfl), Law.map_map]
  exact Law.ext' fun φ => ex_congr _ fun b => by cases b <;> rfl

/-- From the word RAM to programs, along the chain, and from programs to circuits. -/
theorem public_key_on_machines : PublicKeyOnMachines := by
  intro ψ input S w ε source cut short time isGaussian written room hard
  obtain ⟨arith, digits, -, draws, inverts⟩ := prices_are_met (2 ^ 16)
  have chain := (public_key_example (ordinary (2 ^ 16)) ψ isGaussian (fun p => draws _ _)
    ((inverts 2 16 ⟨Nat.prime_two, 15, rfl⟩ le_rfl).le (by decide)) ((draws _ _).le (by simp))).2
  have size (m n : ℕ) : cells (Samples (ZMod (2 ^ 16)) (Fin m) (Fin n)) = m * n + m := by simp
  have plain := hard_of_ram (T := 22 * S + 2 ^ 38 + 2095103) source.decision written (by rw [size]; omega) (by omega) hard
  exact indist_of_hard (P := vsUniform _) (digits 2) (.pair (.array _ (.array _ .residue)) (.array _ (.array _ .residue)))
    (hardness_transfers _ _ _ _ _ _ _ _ _ _ _ _ ε chain fun D program => plain D (program.le (by omega)))

end Toolkit
