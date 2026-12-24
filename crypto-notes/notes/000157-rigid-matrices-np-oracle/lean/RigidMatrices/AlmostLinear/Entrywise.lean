import RigidMatrices.AlmostLinear.Errors
import RigidMatrices.AlmostLinear.Programs

/-!
# Programs for entrywise products and powers

A program multiplies matrices only in the ordinary way. Given Behrend's coloring, the formula of `Hadamard.lean` gives
an entrywise product in `2 ^ (3 √ν)` steps, up to logarithmic factors.
-/

noncomputable section

namespace RigidMatrices.AlmostLinear

open Finset Matrix

/-- Up to a logarithmic factor, Behrend's coloring has `2 ^ logColors ν` colors. -/
abbrev logColors (ν : ℕ) : ℕ := 3 * (ν.sqrt + 1)

/-- A coloring of the rows with that many colors. -/
abbrev Coloring (ν : ℕ) : Type := Fin (2 ^ ν) → Fin (2 * (ν.sqrt + 2) * 2 ^ logColors ν)

theorem exists_free_coloring (ν : ℕ) : ∃ color : Coloring ν, ProgressionFree fun u => color u :=
  let ⟨color, few, free⟩ :=
    exists_progressionFree (2 ^ ν) (ν.sqrt + 1) (Nat.pow_le_pow_right Nat.two_pos ν.lt_succ_sqrt.le)
  ⟨fun u => ⟨color u, few u⟩, free⟩

/-- The verifier has a coloring without progressions. -/
def HasColoring (Γ : Type) [Context Γ] : Prop :=
  ∃ color : ∀ γ : Γ, Coloring (logOrder γ), Accessible color ∧ ∀ γ, ProgressionFree fun u => color γ u

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Context Γ] {e n : Γ → ℕ} {d : ℕ}
  {s : ∀ γ : Γ, List (IntMatrix (logOrder γ))} {X Y : ∀ γ : Γ, IntMatrix (logOrder γ)}
  {f : ∀ γ : Γ, Fin (2 ^ logOrder γ) → Fin (2 ^ logOrder γ)}

theorem HasColoring.weaken {D : Γ → Type} [∀ γ, Data (D γ)] : HasColoring Γ → HasColoring (Σ γ, D γ)
  | ⟨color, _, free⟩ => ⟨fun x => color x.1, by checkable, fun x => free x.1⟩

variable (p) in
/-- A program for `X` costs about as much as one entrywise product. -/
abbrev YieldsByColors (d : ℕ) (s : ∀ γ : Γ, List (IntMatrix (logOrder γ))) (X : ∀ γ : Γ, IntMatrix (logOrder γ)) :=
  Yields p (fun γ => logColors (logOrder γ)) d s X

namespace Yields

/-! ## Matrices whose descriptions the verifier knows -/

theorem ones : Yields p e d s fun _ => ones _ ℤ :=
  (described fun _ => .simple p (fun u => u) (fun _ => false) true).congr fun _ => by
    ext
    simp [AlmostLinear.ones, integers, Description.value_simple]

theorem keep {I : ∀ γ : Γ, Fin (2 ^ logOrder γ) → Prop} {_ : ∀ γ, DecidablePred (I γ)}
    (hI : Accessible fun γ u => decide (I γ u) := by checkable) : Yields p e d s fun γ => keep (I γ) := by
  obtain ⟨kept, _, same⟩ : ∃ kept : ∀ γ : Γ, Fin (2 ^ logOrder γ) → Bool,
    Accessible kept ∧ ∀ γ u, kept γ u = decide (I γ u) := ⟨_, hI, fun _ _ => rfl⟩
  refine (described fun γ => .simple p (fun u => u) (kept γ) false).congr fun γ => Matrix.ext fun u v => ?_
  by_cases h : I γ u <;> simp [RigidMatrices.keep, integers, Description.value_simple, diagonal_apply, same, h]

theorem permutation (hf : Accessible f := by checkable) :
    Yields p e d s fun γ => .of fun u v => if f γ u = v then 1 else 0 :=
  (described fun γ => .simple p (f γ) (fun _ => true) false).congr fun _ => by
    ext
    simp [integers, Description.value_simple]

theorem rotation {a : ∀ γ : Γ, Fin (2 ^ logOrder γ)} (ha : Accessible a := by checkable) :
    Yields p e d s fun γ => rotation (a γ) :=
  permutation (f := fun γ u => u + a γ)

/-! ## Moving entries -/

/-- Bits of the row and column indices are flipped by two permutation matrices. -/
theorem flip {a b : ∀ γ : Γ, Fin (2 ^ logOrder γ)} (h : ∀ s, Yields p e (d + 1) s X)
    (ha : Accessible a := by checkable) (hb : Accessible b := by checkable) :
    Yields p e (d + 2) s fun γ => (X γ).submatrix (· ^^^ a γ) (· ^^^ b γ) := by
  refine (((permutation (f := fun γ u => u ^^^ a γ)).mul (h _)).mul (permutation (f := fun γ u => u ^^^ b γ))).congr
    fun γ => Matrix.ext fun u v => ?_
  have inverse x : x ^^^ b γ = v ↔ x = v ^^^ b γ := by constructor <;> rintro rfl <;> rw [xor_cancel_right]
  simp [Matrix.mul_apply, inverse]

/-- A shear takes one pass for each bit of the shifts. -/
theorem shearColumns (h : Yields p e (d + 4) s X) (hf : Accessible f := by checkable) :
    Yields p e (d + 4) s fun γ => shearColumns (f γ) (X γ) := by
  have Z : Moderate fun x : Σ γ : Γ, Fin (logOrder γ) => RigidMatrices.shearColumns (lowBits x.2 (f x.1)) (X x.1) :=
    h.moderate.weaken.of_le fun _ _ _ => ⟨_, _, le_rfl⟩
  refine (iterate (n := logOrder) (e' := fun _ => 0) (fun γ i => RigidMatrices.shearColumns (lowBits i (f γ)) (X γ))
    (h.congr fun _ => shearColumns_lowBits_zero ..) ?_).congr fun _ => by rw [lowBits_eq le_rfl]
  simp only [← shearStep_shearColumns, shearStep]
  exact .add (.mul (.mul .rotation (.copy 1 Z)) .keep) (.mul (.copy 1 Z) .keep)

theorem shearRows (h : Yields p e (d + 5) s X) (hf : Accessible f := by checkable) :
    Yields p e (d + 5) s fun γ => shearRows (f γ) (X γ) := by
  have Z : Moderate fun x : Σ γ : Γ, Fin (logOrder γ) => RigidMatrices.shearRows (lowBits x.2 (f x.1)) (X x.1) :=
    h.moderate.weaken.of_le fun _ _ _ => ⟨_, _, le_rfl⟩
  refine (iterate (n := logOrder) (e' := fun _ => 0) (fun γ i => RigidMatrices.shearRows (lowBits i (f γ)) (X γ))
    (h.congr fun _ => shearRows_lowBits_zero ..) ?_).congr fun _ => by rw [lowBits_eq le_rfl]
  simp only [← rowStep_shearRows, rowStep]
  exact .add (.mul .keep (.mul (.copy 1 Z) .rotation)) (.mul .keep (.copy 2 Z))

/-! ## Entrywise operations -/

variable (coloring : HasColoring Γ)
include coloring

/-- The entrywise product is a sum over the colors. Both factors stay on the stack meanwhile. -/
theorem hadamard (h : YieldsByColors p (d + 10) s X) (h' : YieldsByColors p (d + 9) (fun γ => X γ :: s γ) Y) :
    YieldsByColors p (d + 10) s fun γ => X γ ⊙ Y γ := by
  obtain ⟨color, _, free⟩ := coloring
  refine h.bind (h'.bind ?_)
  simp only [← fun γ => hadamardByColors_eq (fun u => (color γ u).2) (free γ) (X γ) (Y γ), hadamardByColors,
    hadamardOfColor, sum_range]
  exact .sum (e' := fun _ => 0) fun _ => .mul .keep <| .shearColumns <| .mul
    (.shearRows (.shearColumns (.mul .keep (.copy 4 h.moderate.weaken))))
    (.shearColumns (.mul .keep (.copy 4 h'.moderate.weaken)))

/-- An entrywise power is a loop of entrywise products. -/
theorem power (h : YieldsByColors p (d + 12) s X) (hn : Accessible n := by checkable)
    (few : Polylog n := by checkable) : YieldsByColors p (d + 12) s fun γ => (X γ).map (· ^ n γ) := by
  have powers := h.moderate.weaken.power (n := fun x : Σ γ, Fin (n γ) => x.2) (by checkable)
  refine h.bind <| iterate (e' := fun γ => logColors (logOrder γ)) (fun γ i => (X γ).map (· ^ i))
    (ones.congr fun _ => Matrix.ext fun _ _ => pow_zero _) ?_
  exact (hadamard coloring.weaken (.copy 0 powers) (.copy 2 h.moderate.weaken)).congr
    fun _ => Matrix.ext fun _ _ => pow_succ ..

/-- Modulus amplification takes two entrywise powers. -/
theorem amplified {F : ∀ γ : Γ, Description p (logOrder γ)} (hF : Accessible F := by checkable)
    (hn : Accessible n := by checkable) (few : Polylog n := by checkable) :
    YieldsByColors p (d + 14) s fun γ => amplified p (n γ) (integers (F γ).value) :=
  .sub .ones (.power coloring (.sub .ones (.power coloring (.described F))))

end Yields

end RigidMatrices.AlmostLinear
