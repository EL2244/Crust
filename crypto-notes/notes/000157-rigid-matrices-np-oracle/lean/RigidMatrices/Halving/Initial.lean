import RigidMatrices.Halving.Embedding
import RigidMatrices.Halving.Entrywise

/-!
# The initial system

A constraint system on stacks of `2 ^ (h + j)` matrices becomes an invariant system on families of `2 ^ j`. Up to a
factor `2 ^ O(√ν)`, it has `2 ^ h` equations, and just one that is dense. The prover supplies Behrend's coloring, and
the verifier checks it by looking at all progressions.
-/

noncomputable section

namespace RigidMatrices

open Finset Matrix

/-- The entrywise products in the equations of a constraint system may be computed from a coloring. -/
theorem BitSystem.satisfiable_iff_colored (K : Type) [Field K] (n : ℕ) [NeZero n] {q ν h j w colors : ℕ} [CharP K q]
    (enough : 2 ^ (5 * (ν.sqrt + 1)) ≤ colors) (s : BitSystem (h + j) ν w) :
    s.Satisfiable q ↔ ∃ color : Fin (2 ^ ν) → Fin colors, ProgressionFree (fun u => color u) ∧
      s.SolvableWith (K := K) (n := n) fun X Y ℓ => hadamardByColors (fun u => color u) colors (X ℓ) (Y ℓ) := by
  have same (color : Fin (2 ^ ν) → Fin colors) (free : ProgressionFree fun u => color u) :
      (fun (X Y : Family K ν n j) ℓ => hadamardByColors (fun u => color u) colors (X ℓ) (Y ℓ)) = Family.hadamard :=
    funext fun _ => funext fun _ => funext fun _ => hadamardByColors_eq (fun u => (color u).2) free ..
  rw [s.satisfiable_iff (K := K) (n := n)]
  refine ⟨fun solvable => ?_, fun ⟨color, free, solvable⟩ => same color free ▸ solvable⟩
  obtain ⟨color, bound, free⟩ := exists_coloring ν
  exact ⟨fun u => ⟨color u, (bound u).trans_le enough⟩, free, by rwa [same _ free]⟩

variable {Γ K : Type} [Context Γ] [Field K] [Finite K] {φ : Format} {n h j w W V slack : Γ → ℕ}
  {T : ∀ γ, Tables K φ (2 ^ logOrder γ) (n γ)}
  (hW : Accessible W) (hn : Accessible n) (few : Polylog n) (hj : Accessible j) (short : Polylog j)
include hW hn few hj short

local notation "𝓛" => fun γ => System.language (T γ) (j γ) (W γ) (V γ) (slack γ)

/-- Flipping bits of the index translates a family, and permutes the rows and the columns of its members. -/
theorem IsTerm.flipped {X : ∀ γ, BitVec (h γ) → ℕ} {c : ∀ γ, Position (h γ + j γ) (logOrder γ)}
    {a : ∀ γ, BitVec (h γ)} (hX : Accessible fun γ => X γ (a γ ^^^ (c γ).1.extractLsb' (j γ) (h γ)))
    (hc : Accessible c) : IsTerm 𝓛 fun γ y => flipped (fun a => y (X γ a)) (c γ) (a γ) := by
  have flip (c : ∀ γ : Γ, Fin (2 ^ logOrder γ)) (hc : Accessible c) :
      IsTerm 𝓛 fun γ _ _ => (Equiv.xor (c γ)).permMatrix (Fin (n γ) → K) :=
    permMatrix hW hn few hj short _ (by simp only [Equiv.xor_apply]; checkable)
  have rows := flip (fun γ => (c γ).2.1) (by checkable)
  have columns := flip (fun γ => (c γ).2.2) (by checkable)
  have members := translate hW (c := fun γ => (c γ).1.extractLsb' 0 (j γ)) (by checkable) (unknown (L := 𝓛) hX)
  refine (mul_apply hW (mul_apply hW rows members) columns).congr fun γ y => funext fun ℓ => Matrix.ext fun u v => ?_
  simp [RigidMatrices.flipped, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, LawfulXor.xor_comm u,
    LawfulXor.xor_comm v]

/-- Multiplying by a known scalar is multiplying by a diagonal matrix. -/
theorem IsTerm.const_smul {c : Γ → K} {t} (hc : Accessible c) (ht : IsTerm 𝓛 t) : IsTerm 𝓛 fun γ y => c γ • t γ y :=
  (mul_apply hW (IsTerm.diagonal hW hn few hj short fun γ _ _ => c γ) ht).congr
    fun _ _ => funext fun _ => Matrix.ext fun _ _ => by rw [diagonal_mul]; rfl

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible_and_instances apply IsTerm.const_smul)

/-- The family with the given binary digits. -/
theorem IsTerm.ofDigits {X : Γ → ℕ → ℕ} (hX : Addresses X) (wide : ∀ γ, logOrder γ < slack γ) :
    IsTerm 𝓛 fun γ y => ∑ t ∈ range (logOrder γ + 1), ((2 ^ t : ℕ) : K) • y (X γ t) := by
  refine sum_range (by checkable) (.of_le wide) (zero hW) ?_
  expressible <;> checkable

macro_rules | `(tactic| expressible_step) => `(tactic| with_reducible_and_instances first
  | apply IsTerm.flipped
  | apply IsTerm.ofDigits
  | apply IsTerm.hadamardByColors
  | refine IsTerm.zero ?_ ?_ ?_ ?_ ?_)

/-- **The initial system** says that the constraints `s` can be satisfied. -/
theorem initial_system {q : ℕ} [CharP K q] [∀ γ, NeZero (n γ)] {s : ∀ γ, BitSystem (h γ + j γ) (logOrder γ) (w γ)}
    (hV : Accessible V) (hh : Accessible h) (low : Polylog h) (hw : Accessible w) (hs : Accessible s)
    (hslack : Accessible slack) (wide : ∀ γ, logOrder γ < slack γ) (few_variables : ∀ γ, w γ ≤ slack γ)
    (colors : ∀ γ, 2 ^ (5 * ((logOrder γ).sqrt + 1)) ≤ slack γ) :
    Expressible 𝓛 (fun γ => 2 ^ h γ) (fun _ => 1) fun γ _ => (s γ).Satisfiable q := by
  simp only [fun γ => (s γ).satisfiable_iff_colored K (n γ) (colors γ), BitSystem.SolvableWith,
    BitVec.forall_ofNatLT, BitConstraints.Equations]
  refine .exists_known (by checkable) <| .and ?coloring <| .exists_array₂ <| .exists_unknown <|
    .and ?ones <| .and ?inputs ?equations
  case coloring =>
    refine .known_dense ?_ fun _ => Nat.one_pos
    dsimp only [System.language]
    checkable
  case ones => exact .mono (.boundary (.unknown (a := fun _ => 1) .const)) (fun _ => Nat.zero_le _) fun _ => le_rfl
  case inputs =>
    exact .few (by checkable) (.of_le fun _ => few_variables _) <|
      .mono (.boundary (.unknown (by checkable))) (fun _ => Nat.zero_le _) fun _ => le_rfl
  case equations =>
    refine .mono (.all (w := fun _ => 0) (v := fun _ => 0) (by checkable) ?_) (by simp) (by simp)
    refine .few (by checkable) (.of_le fun _ => few_variables _) ?_
    expressible <;> checkable

end RigidMatrices
