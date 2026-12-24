import RigidMatrices.AlmostLinear.Carries
import RigidMatrices.AlmostLinear.Combinations
import RigidMatrices.AlmostLinear.Traces

/-!
# The norm of a quadratic expression

Suppose that some small matrices are given modulo `p ^ a` by descriptions. The pairing of two products of such matrices
is small, so it is determined by its residue, which trace queries give. The squared norm of a quadratic expression is a
combination of these pairings. This is how the verifier tests a square matrix without writing it out.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

attribute [checkable] bdiv_eq_ediv Int.bmod_eq_self_sub_mul_bdiv

/-- A sequence of descriptions, of which the first `a` give a matrix modulo `p ^ a`. -/
abbrev Lifting (p ν : ℕ) : Type := ℕ → Description p ν

section

variable {p ν a b : ℕ} {J : Type} [Fintype J]

/-- The sum of the `p ^ i Fᵢ`. The paper writes `Φ`. -/
def lifted (a : ℕ) (F : Lifting p ν) : IntMatrix ν := integers (expansion p a fun i => (F i).value)

/-- Its centered representative modulo `p ^ a`. -/
abbrev lowPart (a : ℕ) (F : Lifting p ν) : IntMatrix ν := remainder (p ^ a) (lifted a F)

theorem lifted_eq (a : ℕ) (F : Lifting p ν) :
    lifted a F = ∑ i : Fin a, ((p ^ i.val : ℕ) : ℤ) • integers (F i).value := by
  ext u v
  simp only [lifted, integers, expansion, sum_range, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.cast_sum, Nat.cast_mul]

/-- Modulo `p ^ a`, a product of two such matrices is a combination of products of described matrices. -/
theorem cast_lowPart_mul (F G : Lifting p ν) : (lowPart a F * lowPart a G).map Int.cast =
    residues (p ^ a) (∑ i : Fin a × Fin a, p ^ (i.1.val + i.2) • ((F i.1).value * (G i.2).value)) := by
  have expand : ∑ i : Fin a × Fin a, p ^ (i.1.val + i.2) • ((F i.1).value * (G i.2).value) =
      (expansion p a fun i => (F i).value) * expansion p a fun i => (G i).value := by
    simp only [expansion, sum_range, sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm, pow_add]
  rw [expand]
  ext u v
  simp only [map_apply, residues, lowPart, remainder, lifted, integers, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, sub_zero, Nat.cast_sum, Nat.cast_mul]

/-- A pair of descriptions, one from each of two liftings. -/
abbrev Factors (J : Type) (a : ℕ) : Type := (J × J) × Fin a × Fin a

/-- The answer to the trace query on two such pairs. -/
def query (F : J → Lifting p ν) (y y' : Factors J a) : ℕ :=
  pairing ((F y.1.1 y.2.1).value * (F y.1.2 y.2.2).value) ((F y'.1.1 y'.2.1).value * (F y'.1.2 y'.2.2).value) % p ^ a

/-- The squared norm of the quadratic expression with the coefficients `c`, as computed from the answers. -/
def estimate (p : ℕ) (c : J × J → ℤ) (answer : Factors J a → Factors J a → ℕ) : ℤ :=
  ∑ j, ∑ j', c j * c j' *
    let z : ℕ :=
      ∑ i : Fin a × Fin a, ∑ i' : Fin a × Fin a, p ^ (i.1.val + i.2) * p ^ (i'.1.val + i'.2) * answer (j, i) (j', i')
    Int.bmod z (p ^ a)

/-- The estimate is exact if the matrices are small. -/
theorem estimate_eq {F : J → Lifting p ν} (small : ∀ j, Small b (lowPart a (F j)))
    (large : 2 ^ (4 * (ν + b) + 2) ≤ p ^ a) (c : J × J → ℤ) :
    let X := ∑ j, c j • (lowPart a (F j.1) * lowPart a (F j.2))
    estimate p c (query (a := a) F) = pairing X X := by
  refine .trans (sum_congr rfl fun j _ => sum_congr rfl fun j' _ => congrArg _ ?_) (pairing_sum_sum ..).symm
  have short := ((small j.1).mul (small j.2)).abs_pairing ((small j'.1).mul (small j'.2))
  refine bmod_eq_of_small (short.trans_eq (by ring)) large ?_
  have cast (X Y : IntMatrix ν) :
      ((pairing X Y : ℤ) : ZMod (p ^ a)) = pairing (X.map Int.cast) (Y.map Int.cast) := by simp [pairing]
  rw [cast, cast_lowPart_mul, cast_lowPart_mul, ← cast_pairing, pairing_sum_sum, Int.cast_natCast]
  simp only [query, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_mod]

end

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Context Γ] {J : Γ → Type} [∀ γ, Data (J γ)] [∀ γ, Word (J γ)]
  [∀ γ, Fintype (J γ)] {a n : Γ → ℕ} {F : ∀ γ, Batch (logOrder γ) → J γ → Lifting p (logOrder γ)}

/-- A batch of estimates takes polylog(N) batches of trace queries. -/
theorem verifiable_estimate {c : ∀ γ, Batch (logOrder γ) → J γ × J γ → ℤ} {bound : Γ → ℤ} (hF : Accessible F)
    (hc : Accessible c) (hbound : Accessible bound) (ha : Accessible a) (few : Polylog a) (hJ : Guessable .polylog J)
    (range : Enumerated .polylog n J) (short : Polylog n) :
    Verifiable p fun γ => ∀ x, estimate p (c γ x) (query (a := a γ) (F γ x)) ≤ bound γ := by
  have answers : Answerable p (fun z : Σ γ, Factors (J γ) (a γ) × Factors (J γ) (a γ) => a z.1) fun z x =>
      pairing ((F z.1 x z.2.1.1.1 z.2.1.2.1).value * (F z.1 x z.2.1.1.2 z.2.1.2.2).value)
        ((F z.1 x z.2.2.1.1 z.2.2.2.1).value * (F z.1 x z.2.2.1.2 z.2.2.2.2).value) :=
    trace_queries (by checkable) (by checkable)
  refine .by_way_of
    (fun γ (answer : Factors (J γ) (a γ) × Factors (J γ) (a γ) → Batch (logOrder γ) → Fin (p ^ a γ)) =>
      ∀ y x, (answer y x).val = query (F γ x) y.1 y.2)
    (fun γ answer => ∀ x, estimate p (c γ x) (fun y y' => answer (y, y') x) ≤ bound γ)
    (.all (.comp answers fun z => ⟨⟨z.1.1, z.2⟩, z.1.2 z.2⟩)) (.of_checkable (by checkable [parameters_on Γ]))
    (fun γ => ⟨fun y x => ⟨query (F γ x) y.1 y.2, Nat.mod_lt _ (NeZero.pos _)⟩, fun _ _ => rfl⟩)
    fun _ _ correct => by simp only [correct]

/-- **Norms.** There is a verifiable test which, if the given matrices are small, compares the squared norm of a
quadratic expression in them with a bound. -/
theorem exists_norm_test {X : ∀ γ : Γ, Batch (logOrder γ) → IntMatrix (logOrder γ)}
    (quadratic : Combination (J := fun γ => J γ × J γ)
      (fun γ x j => lowPart (a γ) (F γ x j.1) * lowPart (a γ) (F γ x j.2)) X)
    (bound : Γ → ℤ) (hF : Accessible F := by checkable) (hbound : Accessible bound := by checkable)
    (ha : Accessible a := by checkable) (few : Polylog a := by checkable) (hJ : Guessable .polylog J := by checkable)
    (range : ∃ n, Enumerated .polylog n J ∧ Polylog n := by apply Exists.intro; constructor; checkable; checkable) :
    ∃ Test : ∀ γ : Γ, Batch (logOrder γ) → Prop, (Verifiable p fun γ => ∀ x, Test γ x) ∧
      ∀ γ x b, (∀ j, Small b (lowPart (a γ) (F γ x j))) → 2 ^ (4 * (logOrder γ + b) + 2) ≤ p ^ a γ →
        (Test γ x ↔ pairing (X γ x) (X γ x) ≤ bound γ) := by
  obtain ⟨-, c, hc, expanded⟩ := quadratic
  obtain ⟨n, range, short⟩ := range
  refine ⟨_, verifiable_estimate hF hc hbound ha few hJ range short, fun γ x b small large => ?_⟩
  rw [expanded, ← estimate_eq small large]

end RigidMatrices.AlmostLinear
