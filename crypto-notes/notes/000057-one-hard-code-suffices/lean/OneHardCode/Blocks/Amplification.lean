import OneHardCode.Blocks.Hard
import Shared.LinearAlgebra.Blocks

/-!
# More checks, at the price of noise

Encode the columns of a parity-check matrix `H` and of its syndrome by a long code `G`, and add noise to `G * H`. If noisy
codewords look uniform, the result is a uniform matrix with many more rows. Its syndrome is wrong only by the noise on the few
active blocks.

The paper uses this three times: for the masks of Step 3, and in Stages 2 and 4 of Step 4.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype Function

variable {Ω K P M R R₀ R₁ I B Q A : Type} [AddCommGroup P] [Fintype M] [Fintype R] [Fintype R₀] [Fintype R₁] [Fintype I]
  [Fintype B] [Fintype Q] [Fintype A] {ρ : Law Ω} {σ : Ω → P} {ε δ : ℝ} {g u : ℕ}

/-- The noisy codewords `G * H i + Ξ i` of uniform messages look uniform, given `σ`. -/
def NoisyCode (ε : ℝ) (ρ : Law Ω) (σ : Ω → P) (G : Ω → Matrix M R F2) (Ξ : Ω → I → Matrix M B F2) : Prop :=
  Pseudorandom ε (ρ.prod (unif (I → Matrix R B F2))) (fun p => σ p.1) fun p i => G p.1 * p.2 i + Ξ p.1 i

/-- They do so even beside a few exact codewords, which are indexed by `A`. -/
def NoisyCodeWith (A : Type) [Fintype A] (ε : ℝ) (ρ : Law Ω) (σ : Ω → P) (G : Ω → Matrix M R F2) (Ξ : Ω → I → Matrix M B F2) : Prop :=
  (ρ.bind fun ω => law fun p : Matrix R A F2 × (I → Matrix R B F2) => (σ ω, G ω * p.1, fun i => G ω * p.2 i + Ξ ω i)) ∼[ε]
    ρ.bind fun ω => law fun U => (σ ω, U)

/-- A few uniform columns in the code make room for the exact codewords. -/
theorem NoisyCode.with_exact {G : Ω → Matrix M R₀ F2} {Ξ : Ω → I → Matrix M B F2} (h : NoisyCode ε ρ σ G Ξ)
    (room : card A + g ≤ card R₁) :
    NoisyCodeWith A (ε + 1 / 2 ^ g) (ρ.prod (unif (Matrix M R₁ F2))) (fun p => σ p.1) (fun p => fromCols (G p.1) p.2)
      fun p => Ξ p.1 := by
  let lower : Matrix R₁ (R₀ ⊕ R₁) F2 := open Classical in fromCols 0 1
  have low {C : Type} (Z₀ : Matrix R₀ C F2) (Z₁ : Matrix R₁ C F2) : lower * fromRows Z₀ Z₁ = Z₁ := by
    simp [lower, fromCols_mul_fromRows]
  clear_value lower
  have rare := (pr_unif_comp (law_onto (f := fun Z : Matrix (R₀ ⊕ R₁) A F2 => lower * Z) fun Z => ⟨_, low 0 Z⟩)
    fun Z => ¬OneToOne Z).trans_le (pr_not_oneToOne room)
  refine (Near.bind_unless _ (ν := fun _ => ρ.bind fun ω => law fun U => (σ ω, U))
    (μ := fun Z : Matrix (R₀ ⊕ R₁) A F2 => ρ.bind fun ω => law fun p : Matrix M R₁ F2 × (I → Matrix (R₀ ⊕ R₁) B F2) =>
      (σ ω, fromCols (G ω) p.1 * Z, fun i => fromCols (G ω) p.1 * p.2 i + Ξ ω i))
    rare (Pseudorandom.nonneg h) fun Z _ one => ?_).congr (by reorder) (by reorder)
  obtain ⟨Z₀, Z₁, rfl⟩ : ∃ Z₀ Z₁, Z = fromRows Z₀ Z₁ := ⟨_, _, (fromRows_toRows Z).symm⟩
  rw [low] at one
  obtain ⟨L, rfl⟩ := one.onto Z₀
  -- Change the basis of the messages, so that the exact codewords use only the new columns.
  have change := law_onto (f := fun p : (I → Matrix R₀ B F2) × Matrix M R₁ F2 × (I → Matrix R₁ B F2) =>
    (p.2.1, fun i => fromRows (p.1 i + L * p.2.2 i) (p.2.2 i))) fun y =>
      ⟨(fun i => (y.2 i).toRows₁ - L * (y.2 i).toRows₂, y.1, fun i => (y.2 i).toRows₂), by simp⟩
  refine (Near.process' h (unif (Matrix M R₁ F2 × (I → Matrix R₁ B F2)))
    fun x c => (x.1, c.1 * Z₁, fun i => x.2 i + c.1 * c.2 i)).congr (each% ρ fun ω _ => ?_) (each% ρ fun ω _ => ?_)
  · refine Eq.trans ?_ ((law_comp change _).trans (law_shift (-(G ω * L), 0) _))
    simp only [Prod.fst_add, Prod.snd_add, add_zero, fromCols_mul_fromRows, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul,
      Matrix.mul_assoc]
    refine Eq.trans ?_ (law_prod _).symm
    refine (unif _).bind_congr fun H => law_congr fun c => Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_)) <;> dsimp only <;> abel
  · refine (law_prod fun p : (I → Matrix M B F2) × Matrix M R₁ F2 × (I → Matrix R₁ B F2) =>
      (σ ω, p.2.1 * Z₁, fun i => p.1 i + p.2.1 * p.2.2 i)).symm.trans (law_comp (law_onto
        (f := fun p : (I → Matrix M B F2) × Matrix M R₁ F2 => (p.2 * Z₁, p.1))
        fun y => (one.onto y.1).elim fun G e => ⟨(y.2, G), Prod.ext e rfl⟩) (fun U => (σ ω, U)) ▸ ?_)
    rw [law_prod', law_prod' fun p : (I → Matrix M B F2) × Matrix M R₁ F2 => (σ ω, p.2 * Z₁, p.1)]
    refine (Law.bind_congr _ fun c : Matrix M R₁ F2 × (I → Matrix R₁ B F2) =>
      law_shift (fun i => c.1 * c.2 i) fun U : I → Matrix M B F2 => (σ ω, c.1 * Z₁, U)).trans ?_
    reorder

/-- The list `p.2`, with its blocks in `S` replaced by those of `p.1`. -/
def fill [DecidableEq I] (S : Finset I) (p : Matrix R (S × B) F2 × (I → Matrix R B F2)) (i : I) : Matrix R B F2 :=
  if h : i ∈ S then p.1.submatrix id fun β => (⟨i, h⟩, β) else p.2 i

theorem fill_add [DecidableEq I] (S : Finset I) (p q : Matrix R (S × B) F2 × (I → Matrix R B F2)) :
    fill S (p + q) = fill S p + fill S q := funext fun i => by simp only [fill, Pi.add_apply]; split_ifs <;> rfl

theorem law_fill [DecidableEq I] (S : Finset I) : law (fill (R := R) (B := B) S) = unif _ :=
  law_onto (fun H => ⟨(.of fun r x => H x.1 r x.2, H), funext fun i => by unfold fill; split_ifs <;> rfl⟩)
    ((AffineIn.refl _).additive _ (fill_add S))

variable {μ : Law (I → Matrix B Q F2)} {κ : Law K} {noise : P → K → Matrix M B F2}

/-- Amplification, for a code that stays pseudorandom beside a few exact codewords. These are the active blocks when the syndrome is
real, and the syndrome itself when it is uniform. -/
theorem Hard.amplify_with {G : Ω → Matrix M R F2} (hard : Hard R μ ε)
    (sparse : ∀ W ∈ μ.support, ∃ S : Finset I, S.card ≤ u ∧ ∀ i ∉ S, W i = 0) (linear : ∀ c, Affine fun x => noise x c)
    (code : ∀ (A : Type) [Fintype A], card A ≤ u * card B + card Q →
      NoisyCodeWith A δ (ρ.prod (κ.iid I)) (fun p => σ p.1) (fun p => G p.1) fun p i => noise (σ p.1) (p.2 i)) :
    Fresh (δ + ε + δ) (μ.prod (ρ.prod (κ.iid I)))
      fun p (H : I → Matrix M B F2) => dot H p.1 + dot (fun i => noise (σ p.2.1) (p.2.2 i)) p.1 := by
  classical
  have reduction := Near.process' hard (ρ.prod (κ.iid I)) fun x p => (fun i => G p.1 * x.1 i + noise (σ p.1) (p.2 i), G p.1 * x.2)
  refine (Near.trans (Near.bind μ
    (μ := fun W => (ρ.prod (κ.iid I)).bind fun p => law fun H => (H, dot H W + dot (fun i => noise (σ p.1) (p.2 i)) W))
    (ν := fun W => (unif _).bind fun H => (ρ.prod (κ.iid I)).map fun p =>
      (fun i => G p.1 * H i + noise (σ p.1) (p.2 i), G p.1 * dot H W))
    fun W hW => .symm ?_) reduction).trans
    ((Near.map (code Q (by omega)) fun x => (x.2.2, x.2.1)).congr (by reorder) (by reorder))
  obtain ⟨S, few, zero⟩ := sparse W hW
  -- The active blocks are exact codewords, to which the reduction adds noise that it knows.
  let out (x : P) (c : I → K) (H : I → Matrix M B F2) := (H, dot H W + dot (fun i => noise x (c i)) W)
  let known (x : P) (c : I → K) (i : I) := if i ∈ S then noise x (c i) else 0
  refine (Near.process' (code (S × B) (by simpa using Nat.le_add_right_of_le (Nat.mul_le_mul_right _ few))) (κ.iid I)
    (fun x c => out x.1 c (fill S x.2 + known x.1 c)) (by unfold out known; affine [fill_add, add_dot])).congr ?_ ?_
  · let real (ω) (c : I → K) (H : I → Matrix R B F2) := (fun i => G ω * H i + noise (σ ω) (c i), G ω * dot H W)
    have same (ω) (c c' : I → K) (Z : Matrix R (S × B) F2) (H : I → Matrix R B F2) :
        out (σ ω) c' (fill S (G ω * Z, fun i => G ω * H i + noise (σ ω) (c i)) + known (σ ω) c') =
        real ω (fun i => if i ∈ S then c' i else c i) (fill S (Z, H)) := by
      have list : fill S (G ω * Z, fun i => G ω * H i + noise (σ ω) (c i)) + known (σ ω) c' =
          fun i => G ω * fill S (Z, H) i + noise (σ ω) (if i ∈ S then c' i else c i) := funext fun i => by
        simp only [Pi.add_apply, fill, known]
        split_ifs
        exacts [rfl, add_zero _]
      refine Prod.ext list ?_
      simp only [out, real, list, mul_dot, ← add_dot]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i ∈ S
      · simp only [Pi.add_apply, ite_eq_left h, add_add_cancel_right]
      · simp only [zero i h, Matrix.mul_zero]
    calc _ = ρ.bind fun ω => ((κ.iid I).bind fun c => (κ.iid I).map fun c' i => if i ∈ S then c' i else c i).bind fun c =>
          (law (fill S)).map (real ω c) := by reorder using exact same _ _ _ _ _
      _ = (unif (I → Matrix R B F2)).bind fun H => (ρ.prod (κ.iid I)).map fun p => real p.1 p.2 H := by
          rw [Law.pi_resample, law_fill]; reorder
  · exact each% ρ fun ω _ => each% (κ.iid I) fun c _ =>
      (law_comp (law_fill S) fun H => out (σ ω) c (H + known (σ ω) c)).trans (law_shift (known (σ ω) c) (out (σ ω) c))

/-- **Amplification.** The noise of each block is drawn independently, from public information. -/
theorem Hard.amplify {G : Ω → Matrix M R₀ F2} (hard : Hard R μ ε)
    (sparse : ∀ W ∈ μ.support, ∃ S : Finset I, S.card ≤ u ∧ ∀ i ∉ S, W i = 0) (linear : ∀ c, Affine fun x => noise x c)
    (code : NoisyCode δ (ρ.prod (κ.iid I)) (fun p => σ p.1) (fun p => G p.1) fun p i => noise (σ p.1) (p.2 i))
    (room : card R₀ + (u * card B + card Q + g) ≤ card R) (small : 1 / 2 ^ g ≤ ε) :
    Fresh (2 * δ + 3 * ε) (μ.prod (ρ.prod (κ.iid I)))
      fun p (H : I → Matrix M B F2) => dot H p.1 + dot (fun i => noise (σ p.2.1) (p.2.2 i)) p.1 := by
  let R₁ := Fin (u * card B + card Q + g)
  refine (Near.congr ((hard.rows (R' := R₀ ⊕ R₁) (by simpa [R₁] using room)).amplify_with (ρ := ρ.prod (unif (Matrix M R₁ F2)))
    (κ := κ) (δ := δ + 1 / 2 ^ g) (σ := fun p => σ p.1) (G := fun p => fromCols (G p.1) p.2) sparse linear
    fun A _ fits => ?_) (by reorder) rfl).mono (by linarith)
  exact Near.congr (code.with_exact (A := A) (R₁ := R₁) (g := g) (by simpa [R₁] using fits)) (by reorder) (by reorder)

end OneHardCode
