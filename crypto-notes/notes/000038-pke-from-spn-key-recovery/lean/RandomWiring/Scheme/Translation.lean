import BlockCiphers.SchemeSecurity.Background.Translation.NaturalPropertiesAsAvoiders
import BlockCiphers.Standard.Translation.Foundations
import RandomWiring.Algorithms.Defs
import Shared.Probability.Part
import ThreeXors.ThreeObjects.HintProblem.GuessingAnyHiddenBit

/-!
# The two algorithms in the terms of the companion papers

The proofs of the companion papers have their own formulas, circuits and distributions, the last two in the namespace
`Pke`. This file checks that their natural properties and their solvers are also such in our sense.
-/

namespace RandomWiring.Scheme
open Complexity Cryptography Filter
open BlockCiphers.Standard (SameBits hasCirc_iff pr_unif_eq_pr)

/-! ## Natural properties -/

theorem exists_formula {μ e : ℕ} {f : Str μ → F2} (shallow : HasDepth e f) :
    ∃ φ : ThreeXors.Formula (Fin μ), φ.depth ≤ e ∧ f = fun x => φ.val x := by
  induction shallow with
  | leaf input =>
    obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ := input
    · exact ⟨.var i.1, Nat.zero_le _, rfl⟩
    · exact ⟨.const c, Nat.zero_le _, rfl⟩
  | gate op _ _ left right =>
    obtain ⟨φ, φ_depth, rfl⟩ := left
    obtain ⟨ψ, ψ_depth, rfl⟩ := right
    exact ⟨.gate op φ ψ, Nat.succ_le_succ (max_le φ_depth ψ_depth), rfl⟩

theorem naturalProperty {μ e Z : ℕ} (property : NaturalProperties.ExistsAt μ e Z) : NaturalProperty μ e Z := by
  obtain ⟨A, size, accepts, rejects⟩ := property
  have natural : ThreeXors.Natural (n := μ) (HasDepth (X := Str μ) e) Z := by
    refine ⟨A, size, accepts, fun f shallow => ?_⟩
    obtain ⟨φ, depth, rfl⟩ := exists_formula shallow
    exact rejects φ depth
  obtain ⟨test, size, accepts, rejects⟩ := ThreeXors.Nat'.natural_iff.1 natural
  exact ⟨test, hasCirc_iff.1 size, accepts.trans_eq (pr_unif_eq_pr _), rejects⟩

theorem naturalPropertiesExist (exist : NaturalProperties.ExistAgainstNC1) : NaturalPropertiesExist :=
  fun d => (frequently_atTop.2 (exist d)).mono fun _ property => Nat.log2_eq_log_two ▸ naturalProperty property

/-! ## Solvers -/

/-- The hints can be drawn by taking two uniform strings for each hidden bit and overwriting one of them. -/
theorem hints_eq_law {I : Type} [Finite I] {l : ℕ} (V : I → F2) (labels : I → Str l) :
    hints V labels = law fun (noise : I → F2 → Str l) q b => if b = V q then labels q else noise q b := by
  let inactive : (I → F2 → Str l) →+ I → Str l := .mk' (fun noise q => noise q (V q + 1)) fun _ _ => rfl
  have onto : Function.Surjective inactive := fun noise => ⟨fun q _ => noise q, rfl⟩
  have other : ∀ b c : F2, b ≠ c → c + 1 = b := by decide
  refine (law_comp (law_of_surjective inactive onto) _).symm.trans (law_congr fun noise => ?_)
  exact funext₂ fun q b => ite_congr rfl (fun _ => rfl) fun wrong => congrArg (noise q) (other _ _ wrong)

/-- **Fact 8.7,** a lemma of Three XORs. A solver for its hint problem guesses any hidden bit, for any label map of the
permitted size. -/
theorem hintSolved {l Z : ℕ} (solved : Notions.HintSolved l (l ^ 3) Z) : HintSolved l Z := by
  intro R I _ _ φ T few circuit small q
  let : Pke.Bits R := ⟨Idx R, bit⟩
  have : SameBits R := ⟨rfl⟩
  obtain ⟨Ω, _, _, solver, size, finds⟩ :=
    Pke.Kdm.Coord.Finds.of_hintSolved (g := φ.curry) solved (hasCirc_iff.2 circuit) few small q
  refine ⟨law solver, by simpa using fun ω => hasCirc_iff.1 (size ω), fun ρ V => ?_⟩
  have errs := finds ρ V
  simp only [pr_unif_eq_pr, Pke.Kdm.Coord.plant_two, ne_eq, Law.pr_not] at errs
  rw [hints_eq_law, ← law_pair, pr_law]
  exact le_trans (le_of_eq (by ring)) (sub_le_comm.1 errs)

end RandomWiring.Scheme
