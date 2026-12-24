import EKEX.Quantum.Rules
import EKEX.Cost

/-! # The state of the inverter, and the classical circuits that maintain it -/

noncomputable section
namespace EKEX.Inverter
open Complexity Geometry
variable {p N m : ℕ} [Modulus p]

/-- Two codes of length `N + 1`. -/
abbrev Instance (p N : ℕ) [Modulus p] : Type := Code p (Fin (N + 1)) × Code p (Fin (N + 1))

/-- The instance, a permutation that moves the coordinates of the second code back, and the first coordinate that it has yet to
get right. -/
abbrev State (p N : ℕ) [Modulus p] : Type := Instance p N × Equiv.Perm (Fin (N + 1)) × Fin (N + 1)

def following (k : Fin (N + 1)) : Fin (N + 1) := ⟨min (k + 1) N, by omega⟩

/-- Accept the candidate `j`. -/
def advance (s : State p N) (j : Fin (N + 1)) : State p N := (s.1, s.2.1 * Equiv.swap s.2.2 j, following s.2.2)

/-- The `l`-th candidate from `k` on. Beyond the end we name a coordinate that is already taken. -/
def candidate (k : Fin (N + 1)) (l : Fin m) : Fin (N + 1) := if h : k.val + l.val < N + 1 then ⟨_, h⟩ else 0

variable (p N) in
structure SmallCircuits : Prop where
  stay : Cheap fun s : State p N => Law.pure s
  withCandidate : ∀ j : Fin (N + 1), HasCirc (fun s : State p N => (s, j)) preparation
  verdict : HasCirc (fun x : State p N × Bool => x.2) preparation
  checkLength : len (State p N × Fin (N + 1)) + len Bool + len (State p N) + len Bool ≤ preparation
  choose : Samples (fun x : State p N × (Fin (N + 1) → Bool) => (uniformOn (x.2 · = true)).map (advance x.1)) preparation
  chooseLength : len (State p N × (Fin (N + 1) → Bool)) + len (State p N) ≤ preparation

theorem samples_passing (short : N + 1 ≤ 2 ^ 14) :
    Samples (fun passes : Fin (N + 1) → Bool => uniformOn (passes · = true)) (2 ^ 90) := by
  have uniform : Samples (fun _ : Fin (N + 1) → Bool => unif (Fin (N + 1))) (2 ^ 60) := by circuit
  have test : HasCirc (fun y : (Fin (N + 1) → Bool) × Fin (N + 1) => y.1 y.2 = true) (2 ^ 60) := by circuit
  refine ((Samples.reject (n := 2 ^ 14) (l := 2 ^ 60) (E := fun (passes : Fin (N + 1) → Bool) j => passes j = true) default uniform test
    (by circuit) fun passes some => ?_).congr fun passes => ?_).mono (by norm_num)
  · obtain ⟨j, yes⟩ := Law.exists_of_pr_pos _ ((Law.pr_nonneg _ _).lt_of_ne' some)
    have one := (unif (Fin (N + 1))).mass_le_pr (E := (passes · = true)) yes
    rw [mass_unif, Fintype.card_fin, div_le_iff₀' (by positivity)] at one
    exact one.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 short) (Law.pr_nonneg _ _))
  · by_cases some : ∃ j, passes j = true
    · rw [ite_eq_right (pr_unif_pos some).ne', uniformOn, ite_eq_left some]
    · rw [ite_eq_left (Law.pr_eq_zero _ (not_exists.1 some)), uniformOn, ite_eq_right some]

theorem smallCircuits (short : N + 1 ≤ 2 ^ 14) : SmallCircuits p N := by
  have := samples_passing short
  refine ⟨by cheap, fun j => ?_, ?_, ?_, ?_, ?_⟩ <;> unfold preparation <;> circuit [Law.map, advance]

variable (p N m) in
structure SearchCircuits : Prop where
  keep : HasCirc (fun x : (State p N × Fin m) × Bool => if x.2 then advance x.1.1 (candidate x.1.1.2.2 x.1.2) else x.1.1) preparation
  candidate : HasCirc (fun x : State p N × Fin m => (x.1, candidate x.1.2.2 x.2)) preparation
  verdict : HasCirc (fun x : (State p N × Fin m) × Bool => x.2) preparation
  length : len (State p N × Fin (N + 1)) + len Bool + len (State p N × Fin m) + len Bool ≤ preparation
  length' : len (State p N × Fin (N + 1)) + len Bool + len (State p N × Fin m) + len (State p N) ≤ preparation

theorem searchCircuits (short : N + 1 ≤ 2 ^ 14) (few : m ≤ 2 ^ 14) : SearchCircuits p N m := by
  constructor <;> unfold preparation <;> circuit [advance]

end EKEX.Inverter
