import OneHardCode.Blocks.Decoding
import OneHardCode.Blocks.LowRank

/-!
# One term in each group, and noise of low rank

The reduction to polynomials leaves noise of low rank on the syndrome, and blocks whose rank is large but not full. One
multiplication of the error by a thin matrix repairs both.
-/

noncomputable section
namespace OneHardCode
open Complexity Matrix Fintype

/-- An error with one secret point and one block in each group, together with noise on the syndrome. -/
structure NoisySum (Γ Point M B Q : Type) where
  point : Γ → Point
  block : Γ → Matrix B Q F2
  noise : Matrix M Q F2

namespace NoisySum
variable {Γ Point J M R B Q : Type} [Fintype Γ] [Fintype J] [Fintype M] [Fintype R] [Fintype B] [Fintype Q]
  {φ : Point → J → F2} {ε : ℝ} {q n : ℕ}

/-- The noise has rank at most `q`, and each block is zero or has a much larger rank. -/
def Faint (q : ℕ) (e : NoisySum Γ Point M B Q) : Prop := e.noise.rank ≤ q ∧ ∀ i, e.block i = 0 ∨ 3 * q ≤ (e.block i).rank

/-- A uniform matrix with the noisy syndrome of `e`. -/
def sample (φ : Point → J → F2) (e : NoisySum Γ Point M B Q) : Law ((Γ × J → Matrix M B F2) × Matrix M Q F2) :=
  law fun H : Γ × J → Matrix M B F2 => (H, dot H (fun x => φ (e.point x.1) x.2 • e.block x.1) + e.noise)

/-- `μ` looks like a uniform matrix with a syndrome, for an independent error with faint noise. -/
def LooksNoisy (φ : Point → J → F2) (q : ℕ) (ε : ℝ) (μ : Law ((Γ × J → Matrix M B F2) × Matrix M Q F2)) : Prop :=
  ∃ ρ : Law (NoisySum Γ Point M B Q), (∀ e ∈ ρ.support, e.Faint q) ∧ μ ∼[ε] ρ.bind (sample φ)

namespace LooksNoisy
variable {Ω : Type} {δ : ℝ} {μ ν : Law ((Γ × J → Matrix M B F2) × Matrix M Q F2)}
  {f : Ω → Law ((Γ × J → Matrix M B F2) × Matrix M Q F2)}

theorem of_near (near : μ ∼[δ] ν) (h : LooksNoisy φ q ε ν) : LooksNoisy φ q (δ + ε) μ :=
  Exists.imp (fun _ h => ⟨h.1, near.trans h.2⟩) h

theorem bind (coins : Law Ω) (h : ∀ ω ∈ coins.support, LooksNoisy φ q ε (f ω)) : LooksNoisy φ q ε (coins.bind f) := by
  have : Nonempty (Law (NoisySum Γ Point M B Q)) := let ⟨ω, hω⟩ := coins.support_nonempty; (h ω hω).nonempty
  choose! ρ faint near using h
  exact ⟨coins.bind ρ, fun e he => let ⟨ω, hω, he⟩ := Law.mem_support_bind.1 he; faint ω hω e he, Near.bind coins near⟩

/-- Rare coins may be excluded. -/
theorem of_mostly (ξ : Γ → Point) {coins : Law Ω} {Good : Ω → Prop} (rare : (coins.pr fun ω => ¬Good ω) ≤ ε)
    (h : ∀ ω, Good ω → ∃ ρ : Law (NoisySum Γ Point M B Q), (∀ e ∈ ρ.support, e.Faint q) ∧ f ω = ρ.bind (sample φ)) :
    LooksNoisy φ q ε (coins.bind f) := by
  have always (ω) : ∃ ρ : Law (NoisySum Γ Point M B Q), (∀ e ∈ ρ.support, e.Faint q) ∧ (Good ω → f ω = ρ.bind (sample φ)) := by
    by_cases good : Good ω
    · simpa only [good, true_imp_iff] using h ω good
    · exact ⟨.pure ⟨ξ, 0, 0⟩, by simp [Faint], (absurd · good)⟩
  choose ρ faint same using always
  exact ⟨coins.bind ρ, fun e he => let ⟨ω, _, he⟩ := Law.mem_support_bind.1 he; faint ω e he,
    (Near.bind_unless coins rare le_rfl fun ω _ good => .of_eq le_rfl (same ω good)).mono (zero_add ε).le⟩

end LooksNoisy

/-- Faint noise can be removed. -/
theorem hardSums {ρ : Law (NoisySum Γ Point M B Q)} (h : ρ.bind (sample φ) ∼[ε] unif _) (faint : ∀ e ∈ ρ.support, e.Faint q)
    {one : J} (constant : ∀ v, φ v one = 1) (columns : 3 * q ≤ card Q) (tall : q ≤ card R) (rows : 7 * card R ≤ card M)
    (small : 1 / 2 ^ q ≤ ε) (tiny : (n * (1 / 2 ^ q) : ℝ) ≤ 1 / 8)
    (hM : card M ≤ n) (hJ : card (Γ × J) ≤ n) (hB : card B ≤ n) (hQ : card Q ≤ n) :
    HardSums R Γ B (Fin q) φ (removalError n ε) := by
  obtain ⟨ρ', spec, hard⟩ := remove_low_rank (ρ := ρ) (W := fun e (x : Γ × J) => φ (e.point x.1) x.2 • e.block x.1)
    (N := noise) h (fun e he => (faint e he).1) columns tall rows small tiny hM hJ hB hQ
  refine ⟨ρ'.map fun p => (p.1.point, fun i => p.1.block i * p.2), fun _ member i => ?_,
    by simpa only [Law.map_map, Matrix.smul_mul] using hard⟩
  rw [Law.mem_support_map] at member
  obtain ⟨p, hp, rfl⟩ := member
  have active := (spec p hp).2 (i, one)
  simp only [constant, one_smul] at active
  exact ((faint _ (spec p hp).1).2 i).imp (fun zero => by simp only [zero, Matrix.zero_mul]) active

end NoisySum
end OneHardCode
