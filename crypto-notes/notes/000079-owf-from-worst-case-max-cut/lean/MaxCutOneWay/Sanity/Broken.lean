import MaxCutOneWay.Attacks.ExhaustiveSearch
import MaxCutOneWay.Background.Turing
import MaxCutOneWay.Sanity.HardProblems
import MaxCutOneWay.Sanity.MustRead

/-!
# Broken functions are not one-way

The conclusions of the theorems speak of all attackers of some cost. There are such attackers, and they invert what they
should: the function without its values, `f_N` itself when there is time to try every secret, and the identity.
-/

noncomputable section
namespace MaxCutOneWay
open MerklePuzzles Cryptography Filter

section
variable {X Y : ℕ → Type} [∀ N, Finite (X N)] [∀ N, Nonempty (X N)] [∀ N, Written (X N)] [∀ N, Written (Y N)]
  {n : ℕ → ℕ} {f : ∀ N, X N → Y N} {S : ℕ → ℝ} {A : ∀ N, Y N → Law (X N)}

/-- An attacker that always succeeds contradicts both notions. -/
theorem not_oneWay_of_inverts (cheap : Explicit n A S) (inverts : ∀ N, inversion (f N) (A N) = 1)
    (one : ∀ᶠ N in atTop, 1 ≤ S N) : ¬ OneWayForCircuits f S ∧ ¬ OneWayForPrograms n f S := by
  have never : ¬ ∀ᶠ N in atTop, inversion (f N) (A N) < 1 / S N := fun h =>
    let ⟨N, lt, one⟩ := (h.and one).exists
    not_le.2 lt ((div_le_one_of_le₀ one (zero_le_one.trans one)).trans (inverts N).ge)
  exact ⟨fun h => never ((Filter.Eventually.and h cheap.2).mono fun N h => h.1 _ h.2), fun h => never (h A cheap.1)⟩

end

theorem one_le_exponential {ε : ℝ} (nonneg : 0 ≤ ε) (N : ℕ) : 1 ≤ exponential ε N :=
  Real.one_le_rpow one_le_two (mul_nonneg nonneg N.cast_nonneg)

/-- A problem that is solved is not hard, in either model. -/
theorem SolvedIn.not_hard {γ : ℝ} {P : ℕ → Problem} (h : SolvedIn γ P) :
    ¬ HardForCircuits P (exponential γ) ∧ ¬ HardForPrograms (2 ^ ·) P (exponential γ) :=
  let ⟨circuits, A, fast, solves⟩ := h
  ⟨fun hard => let ⟨_, fails, works⟩ := (Filter.Eventually.and hard circuits).exists; fails works,
    fun hard => let ⟨_, fails, works⟩ := ((hard A fast).and solves).exists; fails works⟩

/-! ## The function for cuts -/

/-- The function of Construction 8.2 with `⊥` in place of every value. -/
def Parameters.withoutValues (P : Parameters) (z : Fin P.copies → P.Seed) : Fin P.copies → P.Puzzle :=
  fun i => ((P.draw (z i)).1, none)

set_option synthInstance.maxSize 2048 in
open Exponential in
/-- However small `ε` is, the time `2 ^ (ε N)` is enough to read the tables and write bits that draw them. -/
theorem withoutValues_not_oneWay (σ : ℚ) (C : ℕ) (nonneg : 0 ≤ σ) (le_one : σ ≤ 1) (C_pos : 0 < C) {ε : ℝ}
    (pos : 0 < ε) : ¬ OneWayForCircuits (fun N => (cutParameters σ C N).withoutValues) (exponential ε) ∧
      ¬ OneWayForPrograms (2 ^ ·) (fun N => (cutParameters σ C N).withoutValues) (exponential ε) := by
  let _ := circuitsAndPrograms
  have : CutConstants σ C := ⟨nonneg, le_one, C_pos⟩
  have sizes := cutParameters.sizes σ C
  have : Small fun N => (cutParameters σ C N).b := ⟨sizes.vertices⟩
  have inputs := (Parameters.passable_input _ sizes.vertices (mul_zero 2).le).readable
  have outputs := (Parameters.passable_output _ sizes.vertices (mul_zero 2).le).readable
  have : Sized (fun N => (cutParameters σ C N).Puzzle) 0 := .infer
  have : Sized (fun N => (cutParameters σ C N).Seed) 0 := .infer
  have zero : Local fun N (_ : (cutParameters σ C N).Puzzle) (_ : Fin (cutParameters σ C N).k) =>
    (0 : Fin (cutParameters σ C N).b) := by locality
  have one : Fast 0 fun N (y : (cutParameters σ C N).Puzzle) => (cutParameters σ C N).seedOf y.1 fun _ => 0 :=
    .of_local ((Parameters.local_seedOf (cutParameters σ C)).comp (Local.id.fst.pair zero))
  have explicit := (one.times fun N => (cutParameters σ C N).copies).realized.explicit outputs.known inputs.known pos
  simp only [scale_rpow] at explicit
  refine not_oneWay_of_inverts explicit (fun N => ?_) (.of_forall (one_le_exponential pos.le))
  refine (Law.ex_congr _ fun z => ite_eq_left (funext fun i => ?_)).trans (Law.ex_const _ 1)
  simp only [Parameters.withoutValues, Parameters.draw_seedOf]

/-- So the `ε` of Theorem 1.1 cannot exceed `σ`. -/
theorem cutFunction_not_oneWay (σ : ℚ) (C : ℕ) (pos : 0 < σ) (lt_one : σ < 1) (C_pos : 0 < C) {ε : ℝ} (lt : σ < ε) :
    ¬ OneWayForCircuits (cutFunction σ C) (exponential ε) ∧
      ¬ OneWayForPrograms (2 ^ ·) (cutFunction σ C) (exponential ε) :=
  let ⟨_, explicit, inverts⟩ := exhaustive_search_inverts σ C ε pos lt_one C_pos lt
  not_oneWay_of_inverts explicit inverts (.of_forall (one_le_exponential ((Rat.cast_pos.2 pos).trans lt).le))

/-! ## Functions on strings -/

theorem explicit_copy {c : ℝ} (lt : 1 < c) : Explicit id (fun n (y : Str n) => Law.pure y) (power c) := by
  let _ := Scale.polynomial
  let _ := circuitsAndPrograms
  have := Grows.length
  have strings : Passable (fun n => Fin n → ZMod 2) 1 := ⟨.infer, .infer⟩
  have := strings.readable
  exact (Local.id.fast strings.sized strings.sized).realized.explicit strings.readable.known strings.readable.known lt

theorem inversion_id (n : ℕ) : inversion (fun z : Str n => z) Law.pure = 1 :=
  (Law.ex_congr _ fun _ => ite_eq_left rfl).trans (Law.ex_const _ 1)

theorem id_not_oneWay {c : ℝ} (lt : 1 < c) : ¬ OneWayForCircuits (fun n (z : Str n) => z) (power c) ∧
    ¬ OneWayForPrograms id (fun n (z : Str n) => z) (power c) :=
  not_oneWay_of_inverts (explicit_copy lt) inversion_id
    ((eventually_power_le (zero_le_one.trans lt.le)).mono fun n le => (Real.rpow_zero _).ge.trans le)

/-- Solvers do not come for free: an inverter for the identity does not solve a hard problem. -/
theorem exists_not_invertersGiveSolvers {c : ℝ} (lt : 1 < c) (T : ℕ → ℝ) : ∃ yes : ∀ n, BitString n → Prop,
    ¬ InvertersGiveSolvers id (fun n (z : Str n) => z) (power c) (power (-c)) (fun n => .decide (yes n)) T := by
  obtain ⟨yes, hard⟩ := exists_hard_for_programs id T
  refine ⟨yes, fun gives => ?_⟩
  obtain ⟨solver, fast, solves⟩ := gives _ (explicit_copy lt).1
  obtain ⟨n, ⟨solves, fails⟩, le⟩ :=
    ((solves.and (hard solver fast)).and (eventually_power_le (show -c ≤ 0 by linarith))).exists
  exact fails (solves (le.trans ((Real.rpow_zero _).trans (inversion_id n).symm).le))

end MaxCutOneWay
