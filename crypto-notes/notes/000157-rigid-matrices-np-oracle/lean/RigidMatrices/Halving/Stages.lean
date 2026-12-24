import RigidMatrices.Halving.Initial
import RigidMatrices.Halving.Sizes

/-!
# The systems of a proof, and the first of them

The first system is too large for the verifier to solve, but it can check that this system says what it should.

The initial system is larger than the constraint system by a factor `2 ^ O(√ν)`. The number of rounds is chosen to
overcome this loss, and the sizes of the systems depend on the number of rounds. So the loss is bounded first, for all
sizes at once.
-/

noncomputable section

namespace RigidMatrices

variable {K : Type} [Field K] [Fintype K] {q : ℕ}

/-! ## The loss does not depend on the sizes -/

variable (K) in
/-- A constraint system, together with any choice of sizes for the invariant system that is to express it. -/
structure Blueprint (φ : Format) (c : ℕ) where
  ν : ℕ
  n : Fin (c * (ν + 1))
  (h j : Fin (ν + 1))
  (W V : ℕ)
  tables : Tables K φ (2 ^ ν) (n + 1)
  constraints : BitSystem (h + j) ν (2 ^ margin ν)

instance {φ : Format} {c : ℕ} : Context (Blueprint K φ c) :=
  .comap (Γ := Σ ν : ℕ, Σ n : Fin (c * (ν + 1)), Σ h j : Fin (ν + 1),
      ℕ × ℕ × Tables K φ (2 ^ ν) (n + 1) × BitSystem (h + j) ν (2 ^ margin ν))
    fun x => ⟨x.ν, x.n, x.h, x.j, x.W, x.V, x.tables, x.constraints⟩

variable (K q) in
theorem Blueprint.expressible [CharP K q] (φ : Format) (c : ℕ) :
    Expressible (fun x : Blueprint K φ c => System.language x.tables x.j x.W x.V (colors x.ν)) (fun x => 2 ^ x.h.val)
      (fun _ => 1) fun x _ => x.constraints.Satisfiable q := by
  apply initial_system (Γ := Blueprint K φ c) (wide := fun x => lt_colors x.ν)
    (few_variables := fun x => two_pow_margin_le_colors x.ν) (colors := fun _ => le_rfl) <;> checkable

/-! ## The sizes that the verifier uses -/

omit [Fintype K] in
theorem System.nonempty {φ : Format} {ν n j W V : ℕ} (pos : 0 < W) : Nonempty (System K φ ν n j W V) :=
  let i : Fin W := ⟨0, pos⟩
  ⟨fun _ => ⟨fun _ => i, fun _ => i, fun _ _ => i, i, i, 0, i, fun _ => Classical.ofNonempty⟩, fun _ => (i, 0)⟩

namespace HalvingReduction

variable (H : HalvingReduction K) (A : ℕ)

/-- The sizes of the systems, when there are `2 A (√ν + 1)` rounds. -/
abbrev sizes : Rounds := ⟨H.κ, A⟩

/-- What the verifier is given: the tables, which are for `n + 1` places, and a constraint system. -/
structure Instance where
  ν : ℕ
  n : Fin (H.c * (ν + 1))
  tables : Tables K H.φ (2 ^ ν) (n + 1)
  constraints : BitSystem ((H.sizes A).μ ν) ν (2 ^ margin ν)

instance : Context (H.Instance A) :=
  .comap (Γ := Σ ν : ℕ, Σ n : Fin (H.c * (ν + 1)),
      Tables K H.φ (2 ^ ν) (n + 1) × BitSystem ((H.sizes A).μ ν) ν (2 ^ margin ν))
    fun x => ⟨x.ν, x.n, x.tables, x.constraints⟩

namespace Instance

variable {H A} (x : H.Instance A)

/-- The number of rounds. -/
abbrev rounds : ℕ := (H.sizes A).rounds x.ν

/-- The systems from which `t` rounds remain. -/
abbrev Stage (t : ℕ) : Type :=
  System K H.φ x.ν (x.n + 1) (H.κ * t) ((H.sizes A).equations x.ν t) ((H.sizes A).dense x.ν t)

/-- The sizes of the first system. -/
abbrev blueprint (large : (H.sizes A).Large x.ν) : Blueprint K H.φ H.c where
  ν := x.ν
  n := x.n
  h := ⟨6 * (H.sizes A).unit x.ν, by unfold Rounds.Large Rounds.μ at large; omega⟩
  j := ⟨(H.sizes A).κ * (H.sizes A).rounds x.ν, by unfold Rounds.Large Rounds.μ at large; omega⟩
  W := (H.sizes A).equations x.ν x.rounds
  V := (H.sizes A).dense x.ν x.rounds
  tables := x.tables
  constraints := x.constraints

end Instance

/-- The verifier's check that the first system expresses the constraints, whose products are modulo `q`. -/
structure Start (q : ℕ) where
  Expresses : ∀ x : H.Instance A, x.Stage x.rounds → Prop
  many_rounds : H.κ + 2 * H.c ≤ A
  checks : Checkable (fun y : Σ x : H.Instance A, x.Stage x.rounds => (H.sizes A).m y.1.ν + 2 * y.1.ν)
    fun y => Expresses y.1 y.2
  sound {x s} : Expresses x s → s.Satisfiable x.tables → x.constraints.Satisfiable q
  complete {x} : (H.sizes A).Large x.ν → x.constraints.Satisfiable q → ∃ s, Expresses x s ∧ s.Satisfiable x.tables

/-- With enough rounds, there is such a check. -/
theorem exists_start (q : ℕ) [CharP K q] : ∃ A, Nonempty (H.Start A q) := by
  obtain ⟨c, expressible⟩ := Blueprint.expressible K q H.φ H.c
  obtain ⟨A, room, many⟩ : ∃ A, 6 * c + (H.φ.length + 3 + 1) ≤ A ∧ H.κ + 2 * H.c ≤ A :=
    ⟨_, le_max_left .., le_max_right ..⟩
  have fits := Rounds.initial_fits (σ := H.sizes A) room
  have sized := expressible.comp (fun x : {x : H.Instance A // (H.sizes A).Large x.ν} => x.1.blueprint x.2)
    (by checkable) fun _ => rfl
  obtain ⟨R, checks, sound, complete⟩ := (sized.mono (fun _ => le_rfl) fun x => (fits x.1.ν).1).reduction
  refine ⟨A, fun x s => ∃ large, R ⟨x, large⟩ s, many, ?checks, ?sound, ?complete⟩
  case checks =>
    have budget {w W c : ℕ} (h : (H.φ.length + 3) * w < W) (pos : 0 < c) : w * (c + 1) ≤ W * c := by
      nlinarith [Nat.zero_le (H.φ.length * w)]
    have := (H.sizes A).checkable (fun y : Σ x : {x : H.Instance A // _}, x.1.Stage x.1.rounds => y.1.1.rounds)
      (fun _ => le_rfl) (checks.of_le fun y => Nat.add_le_add_right (budget (fits y.1.1.ν).2 (Nat.two_pow_pos _)) _)
    checkable
  case sound => exact fun ⟨_, r⟩ solved => sound r ((System.language_satisfiable _).2 solved)
  case complete =>
    intro x large satisfiable
    have few : (H.sizes A).equations x.ν x.rounds ≤ 2 ^ x.ν := Nat.pow_le_pow_right Nat.two_pos <|
      le_trans (by simp only [Rounds.m, Rounds.μ, Instance.rounds, Rounds.rounds]; omega) large
    obtain ⟨s, r, solved⟩ := complete (γ := ⟨x, large⟩) (System.hasRoom _ (fits x.ν).2 few) satisfiable
    exact ⟨s, ⟨large, r⟩, (System.language_satisfiable _).1 solved⟩

end HalvingReduction

end RigidMatrices
