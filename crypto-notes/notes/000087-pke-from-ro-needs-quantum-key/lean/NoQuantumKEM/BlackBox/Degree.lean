import NoQuantumKEM.Background.Outputs
import NoQuantumKEM.Definitions.BlackBox
import Shared.Quantum.Queries.PolynomialMethod

/-!
# The polynomial method for a function on all strings

A query to `F` has degree 1 in the values of `F`, so whatever an algorithm does with `q` queries has degree at most
`2 q` (Beals, Buhrman, Cleve, Mosca and de Wolf). The separation needs to know nothing else about an experiment. So we
keep track of degrees, and never have to write out a reduction and its adversary as one algorithm.
-/

noncomputable section
namespace NoQuantumKEM
open Matrix Finset Shared.Quantum
open scoped Kronecker ComplexOrder

/-- The values of `F`. A function of `F` has degree `d` in them if it is a sum of functions of `d` values each. -/
abbrev values (F : LengthPreserving) (x : Σ ℓ, BitString ℓ) : BitString x.1 := F x.1 x.2

variable {L d e s : ℕ} {α Q In Out : Type} [Fintype Q] [DecidableEq Q] [Fintype In] [DecidableEq In] [Fintype Out]

theorem isUnitary_oracleOf (F : LengthPreserving) : IsUnitary (oracleOf F (L := L)) :=
  isIsometry_basisMap <| Function.LeftInverse.injective
    (g := fun q : QueryUpTo L => (⟨q.1, q.2.1, q.2.2 - F q.1 q.2.1⟩ : QueryUpTo L)) fun ⟨ℓ, x, y⟩ => by simp

theorem degreeIn_oracleOf : DegreeIn values 1 fun F => oracleOf F (L := L) :=
  .matrix fun answer ⟨ℓ, x, y⟩ => .entry (table := values) ⟨ℓ, x⟩ fun v => if answer = ⟨ℓ, x, y + v⟩ then 1 else 0

/-! ## Probabilities, states and channels of low degree -/

/-- A probability that depends on `F`, with degree at most `d`. -/
structure ProbOfDegree (d : ℕ) (f : LengthPreserving → ℝ) : Prop where
  nonneg : ∀ F, 0 ≤ f F
  le_one : ∀ F, f F ≤ 1
  degree : DegreeIn values d f

/-- A state that depends on `F`, with degree at most `d`. -/
structure StateOfDegree (d : ℕ) (ρ : LengthPreserving → Op Out) : Prop where
  isDensity : ∀ F, IsDensity (ρ F)
  degree : DegreeIn values d ρ

/-- A channel that depends on `F`, and raises the degree of its input by at most `d`. -/
structure ChannelOfDegree (d : ℕ) (Φ : LengthPreserving → Op In → Op Out) : Prop where
  isChannel : ∀ F, IsChannel (Φ F)
  degree : ∀ {e : ℕ} {ρ : LengthPreserving → Op In}, DegreeIn values e ρ → DegreeIn values (d + e) fun F => Φ F (ρ F)

theorem ProbOfDegree.mono {f : LengthPreserving → ℝ} (h : ProbOfDegree d f) (le : d ≤ e) : ProbOfDegree e f :=
  ⟨h.nonneg, h.le_one, h.degree.mono le⟩

theorem ProbOfDegree.ex (μ : Law α) {f : α → LengthPreserving → ℝ} (h : ∀ a, ProbOfDegree d (f a)) :
    ProbOfDegree d fun F => μ.ex fun a => f a F where
  nonneg F := μ.const_le_ex fun a => (h a).nonneg F
  le_one F := μ.ex_le_const fun a => (h a).le_one F
  degree := .ex μ fun a _ => (h a).degree

theorem StateOfDegree.mono {ρ : LengthPreserving → Op Out} (h : StateOfDegree d ρ) (le : d ≤ e) : StateOfDegree e ρ :=
  ⟨h.isDensity, h.degree.mono le⟩

theorem stateOfDegree_ket (i : In) : StateOfDegree 0 fun _ => ketbra (ket i) (ket i) :=
  ⟨fun _ => (isState_ket i).isDensity, .const _⟩

/-- Measure the state, and ask whether the outcome lies in a set that may itself depend on `F`. -/
theorem StateOfDegree.prob {ρ : LengthPreserving → Op In} (h : StateOfDegree d ρ) (E : LengthPreserving → In → Prop)
    (event : DegreeIn values e fun F => proj (E F)) : ProbOfDegree (d + e) fun F => expectation (proj (E F)) (ρ F) where
  nonneg F := expectation_nonneg (isEffect_proj _).posSemidef (h.isDensity F).posSemidef
  le_one F := (isEffect_proj _).expectation_le_one (h.isDensity F)
  degree := (event.map₂ h.degree expectation expectation_add_left expectation_add_right).mono (add_comm e d).le

namespace ChannelOfDegree
variable {Φ : LengthPreserving → Op In → Op Out}

theorem mono (h : ChannelOfDegree d Φ) (le : d ≤ e) : ChannelOfDegree e Φ :=
  ⟨h.isChannel, fun input => (h.degree input).mono (Nat.add_le_add_right le _)⟩

theorem apply (h : ChannelOfDegree d Φ) {ρ : LengthPreserving → Op In} (input : StateOfDegree e ρ) :
    StateOfDegree (d + e) fun F => Φ F (ρ F) :=
  ⟨fun F => (h.isChannel F).isDensity (input.isDensity F), h.degree input.degree⟩

protected theorem onLeft (h : ChannelOfDegree d Φ) (R : Register) :
    ChannelOfDegree d fun F => onLeft (R := R) (Φ F) where
  isChannel F := (h.isChannel F).onLeft
  degree input := .matrix fun p q =>
    (h.degree (input.map (fun ρ => of fun i j => ρ (i, p.2) (j, q.2)) fun _ _ => rfl)).matrix_apply p.1 q.1

end ChannelOfDegree

/-- **The polynomial method**, for an oracle of any degree. -/
theorem channelOfDegree_run (A : QueryChannel Q In Out) {O : LengthPreserving → Op Q} (unitary : ∀ F, IsUnitary (O F))
    (oracle : DegreeIn values d O) : ChannelOfDegree (2 * (d * A.queries)) fun F => A.run (O F) where
  isChannel F := A.isChannel_run (unitary F)
  degree input := by
    have isometry : DegreeIn values (d * A.queries) fun F => A.isometry (O F) :=
      (oracle.evolve_queries A.step A.queries).map (A.finish * · * A.prepare) fun _ _ => by
        rw [Matrix.mul_add, Matrix.add_mul]
    exact (((isometry.matrix_mul input).matrix_mul isometry.conjTranspose).map traceRight traceRight_add).mono
      (by omega)

theorem channelOfDegree_queries {A : QueryChannel (QueryUpTo L) In Out} (queries : A.queries ≤ s) :
    ChannelOfDegree (2 * s) fun F => A.run (oracleOf F) :=
  (channelOfDegree_run A isUnitary_oracleOf degreeIn_oracleOf).mono (by omega)

theorem stateOfDegree_queries {A : QueryChannel (QueryUpTo L) Unit Out} (queries : A.queries ≤ s) :
    StateOfDegree (2 * s) fun F => A.run (oracleOf F) 1 :=
  (channelOfDegree_queries queries).apply (e := 0) ⟨fun _ => isDensity_unit, .const _⟩

/-! ## The two experiments on an encryption scheme -/

namespace Encryption.SizeAtMost
variable {E : Encryption (QueryUpTo L)} (size : E.SizeAtMost s)
include size

theorem correctness_ofDegree : ProbOfDegree (6 * s) fun F => E.correctness (oracleOf F) := by
  refine .ex (unif Bool) fun m => ?_
  have ciphertext (pk) := stateOfDegree_queries (size.enc pk m)
  have term (F pk) : (E.dec pk).prob (oracleOf F) (stateWith E.gen (oracleOf F) pk ⊗ₖ (E.enc pk m).run (oracleOf F) 1)
      (· = m) ∈ Set.Icc 0 (probOf E.gen (oracleOf F) pk) := by
    have decrypt := (E.dec pk).isChannel_run (isUnitary_oracleOf F)
    have positive := decrypt.hasKraus.posSemidef <| Matrix.PosSemidef.kronecker
      (posSemidef_stateWith E.gen (isUnitary_oracleOf F) pk) ((ciphertext pk).isDensity F).posSemidef
    refine ⟨expectation_nonneg (isEffect_proj _).posSemidef positive,
      ((isEffect_proj _).expectation_le_trace positive).trans_eq ?_⟩
    rw [decrypt.trace_eq, trace_kronecker, ((ciphertext pk).isDensity F).trace_eq_one, mul_one, trace_stateWith]
  refine ⟨fun F => sum_nonneg fun pk _ => (term F pk).1,
    fun F => (sum_le_sum fun pk _ => (term F pk).2).trans_eq (sum_probOf E.gen (isUnitary_oracleOf F)),
    .sum fun pk _ => ?_⟩
  have secretKey := (stateOfDegree_queries size.gen).degree.map (branch · pk) fun _ _ => rfl
  exact (((channelOfDegree_queries (size.dec pk)).degree (secretKey.kronecker (ciphertext pk).degree)).map
    (expectation (proj (· = m))) (expectation_add_right _)).mono (by omega)

theorem challenge_ofDegree (m : Bool) : StateOfDegree (4 * s) fun F => E.challenge (oracleOf F) m := by
  have ciphertext (pk) := stateOfDegree_queries (size.enc pk m)
  have publicKey (pk) : ProbOfDegree (2 * s) fun F => probOf E.gen (oracleOf F) pk :=
    (stateOfDegree_queries size.gen).prob (e := 0) (fun _ keys => keys.1 = pk) (.const _)
  refine ⟨fun F => isDensity_controlled (fun pk => ?_) ?_, .matrix fun c c' => ?_⟩
  · exact ((ciphertext pk).isDensity F).posSemidef.smul ((publicKey pk).nonneg F)
  · simp only [trace_smul, ((ciphertext _).isDensity F).trace_eq_one]
    rw [← sum_smul, sum_probOf E.gen (isUnitary_oracleOf F), one_smul]
  · have block := (publicKey c.1).degree.map₂ (ciphertext c.1).degree (· • ·) add_smul smul_add
    exact (block.map (fun ρ => if c.1 = c'.1 then ρ c.2 c'.2 else 0) fun _ _ => by split_ifs <;> simp).mono (by omega)

theorem guessProb_ofDegree {A : QueryChannel (QueryUpTo L) E.Challenge Bool} {q : ℕ} (queries : A.queries ≤ q) :
    ProbOfDegree (2 * q + 4 * s) fun F => E.guessProb (oracleOf F) (A.run (oracleOf F)) :=
  .ex (unif Bool) fun m =>
    ((channelOfDegree_queries queries).apply (size.challenge_ofDegree m)).prob (e := 0) (fun _ => (· = m)) (.const _)

end Encryption.SizeAtMost

end NoQuantumKEM
