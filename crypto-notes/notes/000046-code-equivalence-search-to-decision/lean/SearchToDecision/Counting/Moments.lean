import SearchToDecision.Counting.Families
import SearchToDecision.Codes.FullRank

/-!
# Operations on the moments of a family

All that matters about a family of terms is its joint moments `m n π Y`. By using more auxiliary variables, we can smooth all of
these moments at once, multiply them by cutoffs, or raise them to a power. This is the construction in part (e) of the proof of
Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix MonomialMap
open Fintype (card)

variable {F E G G' ρ ι : Type} [Field F] [Fintype G] [Fintype G'] [Fintype ρ] [DecidableEq ρ] [Fintype ι]

/-- A function of two sets of auxiliary variables, as a function of their concatenation. -/
def joinAux (Θ : Matrix ρ ι F → Matrix ρ G F → Matrix G ι F → Matrix ρ G' F → Matrix G' ι F → ℝ) : AuxFn F (G ⊕ G') ρ ι :=
  fun Y D V => Θ Y D.toCols₁ V.toRows₁ D.toCols₂ V.toRows₂

omit [Fintype G] [Fintype G'] [Fintype ι] in
theorem admissible_joinAux {Θ : Matrix ρ ι F → Matrix ρ G F → Matrix G ι F → Matrix ρ G' F → Matrix G' ι F → ℝ}
    (rows : ∀ (S : Matrix ρ ρ F) Y D V D' V', IsUnit S → Θ (S * Y) (S * D) V (S * D') V' = Θ Y D V D' V')
    (shift : ∀ (Ξ : Matrix G ρ F) (Ξ' : Matrix G' ρ F) Y (D : Matrix ρ G F) V (D' : Matrix ρ G' F) V',
      Ξ * D = 0 → Ξ * D' = 0 → Ξ' * D = 0 → Ξ' * D' = 0 → Θ Y D (V + Ξ * Y) D' (V' + Ξ' * Y) = Θ Y D V D' V') :
    Admissible (joinAux Θ) where
  rows S Y D V hS := rows S Y D.toCols₁ V.toRows₁ D.toCols₂ V.toRows₂ hS
  shift Ξ Y D V kills :=
    shift Ξ.toRows₁ Ξ.toRows₂ Y D.toCols₁ V.toRows₁ D.toCols₂ V.toRows₂
      (congrArg toBlocks₁₁ kills) (congrArg toBlocks₁₂ kills) (congrArg toBlocks₂₁ kills) (congrArg toBlocks₂₂ kills)

omit [Fintype G'] [Fintype ι] in
/-- A step by new auxiliary variables preserves admissibility, because their shift is a row operation that fixes the old ones. -/
theorem Admissible.step {Θ : AuxFn F G' ρ ι} (hΘ : Admissible Θ) (C : Matrix G G F) (R : Matrix G ι F) :
    Admissible (joinAux fun Y (D : Matrix ρ G F) V => Θ (Y + D * (C * V + R))) := by
  classical
  refine admissible_joinAux (fun S Y D V D' V' hS => ?_) fun Ξ Ξ' Y D V D' V' new old new' old' => ?_
  · rw [Matrix.mul_assoc, ← Matrix.mul_add, hΘ.rows S _ _ _ hS]
  have kills {κ : Type} (W : Matrix G κ F) : Ξ * (D * W) = 0 := by rw [← Matrix.mul_assoc, new, Matrix.zero_mul]
  have unit : IsUnit (1 + D * (C * Ξ)) := by simp [isUnit_iff_isUnit_det, det_one_add_mul_comm D, Matrix.mul_assoc, new]
  have moved : Y + D * (C * (V + Ξ * Y) + R) = (1 + D * (C * Ξ)) * (Y + D * (C * V + R)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_assoc, kills, Matrix.mul_zero]
    abel
  have fixed : D' = (1 + D * (C * Ξ)) * D' := by simp [Matrix.add_mul, Matrix.mul_assoc, old]
  have same : Ξ' * Y = Ξ' * (Y + D * (C * V + R)) := by rw [Matrix.mul_add, ← Matrix.mul_assoc, new', Matrix.zero_mul, add_zero]
  rw [← hΘ.shift Ξ' (Y + D * (C * V + R)) D' V' old', ← hΘ.rows _ (Y + D * (C * V + R)) D' _ unit, ← moved, ← fixed, ← same]

variable [Fintype F] [Bits F] [DecidableEq ι]

/-- The functions `m n π` are the joint moments of a family of cost `s` whose auxiliary variables have `e` components. -/
def Machine.HasMoments (M : Machine F) (m : ∀ n, (Fin n → Index F E ι) → Matrix ρ ι F → ℝ) (B : Finset ι) (e : ℕ)
    (s : ℝ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (Θ : Index F E ι → AuxFn F G ρ ι),
    card G = e ∧ M.Family Θ B s ∧ ∀ n π Y, m n π Y = jointMoment Θ π Y

omit [DecidableEq ρ] [Bits F] [DecidableEq ι] in
theorem jointMoment_joinAux {n : ℕ} (π : Fin n → Index F E ι) (Y : Matrix ρ ι F)
    (Θ : Index F E ι → Matrix ρ ι F → Matrix ρ G F → Matrix G ι F → Matrix ρ G' F → Matrix G' ι F → ℝ) :
    jointMoment (fun ν => joinAux (Θ ν)) π Y = 𝔼 D, 𝔼 V, 𝔼 D', 𝔼 V', ∏ j, Θ (π j) Y D V D' V' := by
  rw [jointMoment, mean_fromCols]
  refine Law.ex_congr _ fun D => ?_
  rw [Law.ex_comm (unif (Matrix G ι F))]
  exact Law.ex_congr _ fun D' => mean_fromRows _

namespace Machine.HasMoments
variable {M : Machine F} {m m' : ∀ n, (Fin n → Index F E ι) → Matrix ρ ι F → ℝ} {B : Finset ι} {e e' : ℕ} {s t : ℝ}

theorem mono (hm : M.HasMoments m B e s) (le : s ≤ t) : M.HasMoments m B e t :=
  let ⟨G, finite, Θ, size, hΘ, moments⟩ := hm
  ⟨G, finite, Θ, size, hΘ.mono le, moments⟩

theorem congr (hm : M.HasMoments m B e s) (same : ∀ n π Y, m' n π Y = m n π Y) : M.HasMoments m' B e s :=
  funext₃ same ▸ hm

/-- Multiplying every term by an invariant `ζ` multiplies the moments of order `n` by `ζ ^ n`. -/
theorem cutoff (hm : M.HasMoments m B e s) {ζ : Matrix ρ ι F → ℝ} (hζ : M.Invariant ζ B t) :
    M.HasMoments (fun n π Y => ζ Y ^ n * m n π Y) B e (t + s + 1) := by
  obtain ⟨G, finite, Θ, size, hΘ, moments⟩ := hm
  refine ⟨G, finite, fun ν Y D V => ζ Y * Θ ν Y D V, size, ⟨fun ν => ?_, fun ν => ⟨?_, ?_⟩, ?_⟩, fun n π Y => ?_⟩
  · exact ((hζ.estimates.comp Computes.id.fst).mul (hΘ.estimates ν)).mono (by simp)
  · exact fun S Y D V hS => congrArg₂ (· * ·) (hζ.rows S Y hS) ((hΘ.admissible ν).rows S Y D V hS)
  · exact fun Ξ Y D V kills => congrArg (ζ Y * ·) ((hΘ.admissible ν).shift Ξ Y D V kills)
  · exact fun g hg ν Y D V => congrArg₂ (· * ·) (hζ.marked g hg Y) (hΘ.permuted g hg ν Y D V)
  · simp only [moments, jointMoment, Finset.prod_mul_distrib, Law.ex_const_mul, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- Multiplying terms with independent auxiliary variables multiplies the moments. -/
theorem mul (hm : M.HasMoments m B e s) (hm' : M.HasMoments m' B e' t) :
    M.HasMoments (fun n π Y => m n π Y * m' n π Y) B (e + e') (s + t + 1) := by
  obtain ⟨G, _, Θ, rfl, hΘ, moments⟩ := hm
  obtain ⟨G', _, Θ', rfl, hΘ', moments'⟩ := hm'
  refine ⟨G ⊕ G', inferInstance, fun ν => joinAux fun Y D V D' V' => Θ ν Y D V * Θ' ν Y D' V', Fintype.card_sum,
    ⟨fun ν => ?_, fun ν => admissible_joinAux ?_ ?_, fun g hg ν Y D V => ?_⟩, fun n π Y => ?_⟩
  · have x : M.Computes (fun x : Matrix ρ ι F × Matrix ρ (G ⊕ G') F × Matrix (G ⊕ G') ι F => x) 0 := .id
    have first := (hΘ.estimates ν).comp (x.fst.pair (x.snd.fst.toCols₁.pair x.snd.snd.toRows₁))
    have second := (hΘ'.estimates ν).comp (x.fst.pair (x.snd.fst.toCols₂.pair x.snd.snd.toRows₂))
    exact (first.mul second).mono (by simp)
  · intro S Y D V D' V' hS
    rw [(hΘ.admissible ν).rows S _ _ _ hS, (hΘ'.admissible ν).rows S _ _ _ hS]
  · intro Ξ Ξ' Y D V D' V' kills _ _ kills'
    rw [(hΘ.admissible ν).shift Ξ _ _ _ kills, (hΘ'.admissible ν).shift Ξ' _ _ _ kills']
  · exact congrArg₂ (· * ·) (hΘ.permuted g hg ν Y _ V.toRows₁) (hΘ'.permuted g hg ν Y _ V.toRows₂)
  · rw [jointMoment_joinAux]
    simp only [moments, moments', jointMoment, Finset.prod_mul_distrib, Law.ex_const_mul, Law.ex_mul_const]

theorem pow (hm : M.HasMoments m B e s) {β : ℕ} (pos : 0 < β) :
    M.HasMoments (fun n π Y => m n π Y ^ β) B (β * e) (β * (s + 1)) := by
  induction β, pos using Nat.le_induction with
  | base => simpa using hm.mono (le_add_of_nonneg_right zero_le_one)
  | succ β _ ih =>
    rw [Nat.succ_mul]
    exact ((ih.mul hm).mono (by push_cast; linarith)).congr fun _ _ _ => pow_succ _ _

variable [M.Fits ρ] [M.Fits ι]

/-- Moving `Y` by new auxiliary variables averages the moments over the move. -/
theorem average [M.Fits G] (hm : M.HasMoments m B e s) (C : Matrix G G F) {R : Matrix G ι F}
    (fixed : ∀ g ∈ fixing F B, R * g.matrix = R) :
    M.HasMoments (fun n π Y => 𝔼 D : Matrix ρ G F, 𝔼 V : Matrix G ι F, m n π (Y + D * (C * V + R))) B (card G + e) (s + 4) := by
  obtain ⟨G', _, Θ, rfl, hΘ, moments⟩ := hm
  refine ⟨G ⊕ G', inferInstance, fun ν => joinAux fun Y (D : Matrix ρ G F) V => Θ ν (Y + D * (C * V + R)), Fintype.card_sum,
    ⟨fun ν => ?_, fun ν => (hΘ.admissible ν).step C R, fun g hg ν Y D V => ?_⟩, fun n π Y => ?_⟩
  · have x : M.Computes (fun x : Matrix ρ ι F × Matrix ρ (G ⊕ G') F × Matrix (G ⊕ G') ι F => x) 0 := .id
    have rows := ((Computes.const C).mul x.snd.snd.toRows₁).add (.const R)
    have moved := x.fst.add (x.snd.fst.toCols₁.mul rows)
    exact ((hΘ.estimates ν).comp (moved.pair (x.snd.fst.toCols₂.pair x.snd.snd.toRows₂))).mono (by norm_num)
  · have commutes (D : Matrix ρ G F) (V : Matrix G ι F) :
        Y * g.matrix + D * (C * (V * g.matrix) + R) = (Y + D * (C * V + R)) * g.matrix := by
      simp only [Matrix.add_mul, Matrix.mul_assoc, fixed g hg]
    exact (congrArg (Θ ν · _ _) (commutes _ V.toRows₁)).trans (hΘ.permuted g hg ν _ _ V.toRows₂)
  · rw [jointMoment_joinAux]
    simp only [moments, jointMoment]

protected theorem T (hm : M.HasMoments m B e s) (j : ℕ) [M.Fits (Fin j)] :
    M.HasMoments (fun n π => T j (m n π)) B (j + e) (s + 4) := by
  have steps := hm.average (1 : Matrix (Fin j) (Fin j) F) (R := 0) fun _ _ => Matrix.zero_mul _
  rw [Fintype.card_fin] at steps
  exact steps.congr fun n π Y => by simp only [SearchToDecision.T, Matrix.one_mul, add_zero]

/-- If the rows of `R` are the unit vectors at marked columns, this resamples those columns. -/
theorem resample [M.Fits G] (hm : M.HasMoments m B e s) {R : Matrix G ι F} (fixed : ∀ g ∈ fixing F B, R * g.matrix = R) :
    M.HasMoments (fun n π Y => 𝔼 D : Matrix ρ G F, m n π (Y + D * R)) B (card G + e) (s + 4) :=
  (hm.average 0 fixed).congr fun n π Y => by simp only [Matrix.zero_mul, zero_add, Law.ex_const]

end Machine.HasMoments

end SearchToDecision
