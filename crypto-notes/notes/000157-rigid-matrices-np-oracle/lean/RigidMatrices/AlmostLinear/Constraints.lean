import RigidMatrices.AlmostLinear.Entrywise

/-!
# Verifying the constraints without unpacking

The proof holds a description of each matrix of a solution. One program amplifies the descriptions and computes the
error. It has about `2 ^ (3 √ν)` steps for each constraint and each member of a stack, and so fewer than `K` in all.
Only the top matrices of the inputs are unpacked.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

variable {p : ℕ}

/-! ## The bits that descriptions stand for -/

section

variable {μ ν w b : ℕ}

/-- The support of the described matrix modulo `p`. -/
def Description.bits (F : Description p ν) : BitMatrix ν := .of fun u v => F.value u v % p ≠ 0

/-- The values of the variables, given a description of each member of each stack. -/
def bitsOf (F : Fin w → BitVec μ → Description p ν) (a : Fin w) : Stack μ ν := fun x => (F a x.1).bits x.2.1 x.2.2

/-- The error of the amplified descriptions. -/
def amplifiedError (k : ℕ) (s : BitSystem μ ν w) (F : Fin w → BitVec μ → Description p ν) : IntMatrix ν :=
  error s fun a l => amplified p k (integers (F a l).value)

/-- Modulo `p ^ k` this is the error of the bits. So if `k` is large enough, it shows whether that error vanishes. -/
theorem error_eq_zero_iff_divides [Fact p.Prime] {s : BitSystem μ ν w} {F : Fin w → BitVec μ → Description p ν}
    (small : Small b (error s (asNumbers (bitsOf F)))) :
    (∀ u v, error s (asNumbers (bitsOf F)) u v = 0) ↔ Divides (p ^ (b + 1)) (amplifiedError (b + 1) s F) := by
  have same a l : (amplified p (b + 1) (integers (F a l).value)).map Int.cast =
      (asNumbers (bitsOf F) a l).map (Int.cast (R := ZMod (p ^ (b + 1)))) :=
    Matrix.ext fun u v => (cast_amplified ..).trans (Int.cast_natCast _).symm
  have large : 2 ^ b < p ^ (b + 1) :=
    (Nat.pow_lt_pow_right (by omega) b.lt_succ_self).trans_le (Nat.pow_le_pow_left (Nat.Prime.two_le Fact.out) _)
  refine forall₂_congr fun u v => ?_
  rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, amplifiedError, cast_error]
  simp only [same]
  rw [← cast_error, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun zero => zero ▸ dvd_zero _,
    fun divides => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divides ((small_iff.1 small u v).trans_lt large)⟩

end

variable [Fact p.Prime] {Γ : Type} [Context Γ]

/-- The prover describes any matrix of bits. -/
theorem describes_bits (M : ∀ γ : Γ, BitMatrix (logOrder γ)) (hM : Accessible M := by checkable) :
    OrAborts (Hard p) fun γ => ∃ F : Description p (logOrder γ), ∀ u v, F.bits u v = M γ u v := by
  refine (describes fun γ => reduced p (zeroOne ℕ (M γ))).mono fun γ => .imp fun F agrees u v => ?_
  have same : (if M γ u v then 1 else 0) % p = F.value u v % p := agrees u v
  cases bit : M γ u v <;> simp [Description.bits, ← same, bit, Nat.mod_eq_of_lt (Nat.Prime.one_lt (p := p) Fact.out)]

/-- The verifier unpacks one description, and compares its bits with a given matrix. -/
theorem verifiable_bits {F : ∀ γ : Γ, Description p (logOrder γ)} {M : ∀ γ : Γ, BitMatrix (logOrder γ)}
    (hF : Accessible F := by checkable) (hM : Accessible M := by checkable) :
    Verifiable p fun γ => ∀ u v, (F γ).bits u v = M γ u v :=
  .by_way_of (fun γ (C : Square (2 ^ logOrder γ) (Fin (p ^ 1))) => Agrees C (F γ).value)
    (fun γ C => ∀ u v, decide ((C u v).val ≠ 0) = M γ u v) verifiable_value (.of_checkable (by checkable))
    (fun _ => ⟨_, agrees_reduced _⟩) fun _ _ unpacked => by
      simp only [Description.bits, of_apply, unpacked _ _, pow_one]

/-! ## The program for the error -/

namespace Yields

variable {μ w k : Γ → ℕ} {d : ℕ} {s : ∀ γ : Γ, List (IntMatrix (logOrder γ))} (coloring : HasColoring Γ)
include coloring

section

variable {e : ∀ γ, BitConstraints (μ γ) (logOrder γ) (w γ)} {l : ∀ γ, BitVec (μ γ)}
  {F : ∀ γ, Fin (w γ) → BitVec (μ γ) → Description p (logOrder γ)}

theorem nandError (he : Accessible e := by checkable) (hF : Accessible F := by checkable)
    (hl : Accessible l := by checkable) (hk : Accessible k := by checkable) (few : Polylog k := by checkable)
    (hμ : Accessible μ := by checkable) (low : Polylog μ := by checkable) :
    YieldsByColors p (d + 17) s fun γ =>
      nandError (e γ) (fun a l => AlmostLinear.amplified p (k γ) (integers (F γ a l).value)) (l γ) :=
  .sub (.add (.amplified coloring) (.hadamard coloring (.amplified coloring) (.flip fun _ => .amplified coloring)))
    .ones

theorem productError (he : Accessible e := by checkable) (hF : Accessible F := by checkable)
    (hl : Accessible l := by checkable) (hk : Accessible k := by checkable) (few : Polylog k := by checkable) :
    YieldsByColors p (d + 17) s fun γ =>
      productError (e γ) (fun a l => AlmostLinear.amplified p (k γ) (integers (F γ a l).value)) (l γ) :=
  .sub (.sum (e' := fun γ => logColors (logOrder γ)) fun _ => .shift (.amplified coloring.weaken))
    (.mul (.amplified coloring) (.amplified coloring))

end

/-- With `2 ^ w` constraints on stacks of `2 ^ μ` matrices, the error costs about `2 ^ (μ + w)` entrywise products. -/
theorem amplifiedError (k : Γ → ℕ) (system : ∀ γ, BitSystem (μ γ) (logOrder γ) (2 ^ w γ))
    (F : ∀ γ, Fin (2 ^ w γ) → BitVec (μ γ) → Description p (logOrder γ)) (known : Accessible system := by checkable)
    (hF : Accessible F := by checkable) (hk : Accessible k := by checkable) (few : Polylog k := by checkable)
    (hμ : Accessible μ := by checkable) (low : Logarithmic μ := by checkable) (hw : Accessible w := by checkable)
    (narrow : Logarithmic w := by checkable) :
    Yields p (fun γ => logColors (logOrder γ) + μ γ + w γ) 32 (fun _ => [])
      fun γ => amplifiedError (k γ) (system γ) (F γ) := by
  refine .sum (e' := fun γ => logColors (logOrder γ) + μ γ) fun _ =>
    .sum (e' := fun γ => logColors (logOrder γ)) fun _ => ?_
  have colors : HasColoring (Σ x : Σ γ, Fin (2 ^ w γ), Fin (2 ^ μ x.1)) := coloring.weaken.weaken
  exact .add (.add (.power colors (.nandError colors)) (.power colors (.productError colors)))
    (.power colors (.mul .keep (.amplified colors)))

end Yields

/-! ## The verifier -/

/-- The systems of the chain: `2 ^ margin ν` constraints of each kind, on stacks of `2 ^ (3 margin ν)` matrices. -/
abbrev Systems : Type := Σ ν, BitSystem (3 * margin ν) ν (2 ^ margin ν)

/-- A description of each matrix of each variable of a system. -/
abbrev Descriptions (p : ℕ) (x : Systems) : Type := Fin (2 ^ margin x.1) → BitVec (3 * margin x.1) → Description p x.1

/-- It is verifiable that the error of the described bits vanishes. The prover supplies Behrend's coloring. -/
theorem verifiable_error : ∃ ν₀, Verifiable p fun y : Σ x, Descriptions p x =>
    ν₀ ≤ y.1.1 ∧ ∀ u v, error y.1.2 (asNumbers (bitsOf y.2)) u v = 0 := by
  obtain ⟨c, small⟩ := moderate_error (fun y : Σ x, Descriptions p x => y.1.2) fun y => bitsOf y.2
  have coloring : HasColoring {z : Σ y : Σ x, Descriptions p x, Coloring y.1.1 // ProgressionFree fun u => z.2 u} :=
    ⟨fun z => z.1.2, by checkable, fun z => z.2⟩
  have program := Yields.amplifiedError coloring (fun z => (logOrder z + 2) ^ c + 1) (·.1.1.1.2) (·.1.1.2)
  obtain ⟨ν₀, verifiable⟩ := program.verifiable (fun z => p ^ ((logOrder z + 2) ^ c + 1))
    (fun _ => by simp only [logOrder_subtype, logOrder_sigma, logOrder_nat, logColors, margin]; omega)
    fun z => error_eq_zero_iff_divides (small z.1.1)
  refine ⟨ν₀, .congr (P := fun y => ∃ (color : Coloring y.1.1) (_ : ProgressionFree fun u => color u),
    ν₀ ≤ y.1.1 ∧ ∀ u v, error y.1.2 (asNumbers (bitsOf y.2)) u v = 0) (.guess (.andThen verifiable)) fun y => ?_⟩
  exact ⟨fun holds => (exists_free_coloring y.1.1).imp fun _ free => ⟨free, holds⟩, fun ⟨_, _, holds⟩ => holds⟩

/-- It is verifiable that the described bits solve the system. The size of the verifier is that of its inputs. -/
theorem verifiable_solution : ∃ ν₀, Verifiable p
    (fun y : Σ x, Descriptions p x => ν₀ ≤ y.1.1 ∧ ∀ i, (y.1.2 i).Hold 0 (bitsOf y.2)) fun y => margin y.1.1 := by
  obtain ⟨ν₀, error⟩ := verifiable_error (p := p)
  have inputs : Verifiable p (fun y : Σ x, Descriptions p x =>
      ∀ i u v, (y.2 (y.1.2 i).input 0).bits u v = (y.1.2 i).value u v) fun y => margin y.1.1 := .many verifiable_bits
  exact ⟨ν₀, (error.larger.and inputs).congr fun _ => (and_congr_right' holds_iff).trans and_assoc.symm⟩

end RigidMatrices.AlmostLinear
