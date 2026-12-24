import SearchToDecision.LargeNorm.Cutoffs
import SearchToDecision.LargeNorm.Unmarking
import SearchToDecision.Counting.Moments

/-!
# The moments of the new invariant

From a moment `ψ` of the signed terms we make a moment of a new family: apply the chain of cutoffs, resample some marked
columns, smooth, and take an even power. This file bounds the mean of the result from below and from above in terms of `ψ`. See
parts (e) and (f) of the proof of Lemma 11.12, where that mean is called `Πₙ(ψ)`.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix
open Fintype (card)

/-- A function with values in `[0, 1]`, a mean of at most `3w` and a tiny variance has its `n`-th moment of the order of `wⁿ`. -/
theorem ex_pow_le_of_variance_le {Ω : Type} (μ : Law Ω) {z : Ω → ℝ} (z0 : ∀ x, 0 ≤ z x) (z1 : ∀ x, z x ≤ 1) {w : ℝ} (hw : 0 < w)
    (mean : μ.ex z ≤ 3 * w) {n : ℕ} (variance : μ.variance z ≤ w ^ (n + 2)) :
    (μ.ex fun x => z x ^ n) ≤ (4 ^ n + 1) * w ^ n := calc
  _ ≤ (4 * w) ^ n + μ.pr fun x => μ.ex z + w ≤ z x :=
    μ.ex_le_add_pr (by positivity) (fun x => pow_le_one₀ (z0 x) (z1 x)) fun x low =>
      pow_le_pow_left₀ (z0 x) (by linarith [not_le.1 low]) n
  _ ≤ (4 * w) ^ n + w ^ (n + 2) / w ^ 2 := by grw [Law.chebyshev_upper μ z hw, variance]
  _ = _ := by field

variable {F E ρ ι : Type} [Field F] [Fintype F] [Fintype ρ] [Fintype ι] [DecidableEq ι]

/-- Resample the columns `I`, take `m` steps, and raise the result to the power `2β`. -/
def smoothPower (I : Finset ι) (m β : ℕ) (ψ : Matrix ρ ι F → ℝ) (Y : Matrix ρ ι F) : ℝ := T m (forget I ψ) Y ^ (2 * β)

variable (I : Finset ι) (m β : ℕ) (ψ : Matrix ρ ι F → ℝ)

theorem smoothPower_nonneg (Y : Matrix ρ ι F) : 0 ≤ smoothPower I m β ψ Y := (even_two_mul β).pow_nonneg _

theorem le_mean_smoothPower : (𝔼 Y, ψ Y) ^ (2 * β) ≤ 𝔼 Y, smoothPower I m β ψ Y := by
  rw [← mean_forget I, ← mean_T m]
  exact Law.jensen_even_pow _ _ (even_two_mul β)

theorem mean_smoothPower_le : 𝔼 Y, smoothPower I m β ψ Y ≤ 𝔼 Y, ψ Y ^ (2 * β) := by
  have jensen {Ω : Type} (μ : Law Ω) (f : Ω → ℝ) := Law.jensen_even_pow μ f (even_two_mul β)
  rw [← mean_forget I fun Y => ψ Y ^ (2 * β), ← mean_T m (forget I _)]
  exact Law.ex_mono _ fun Y => (jensen _ _).trans (Law.ex_mono _ fun _ => (jensen _ _).trans (Law.ex_mono _ fun _ => jensen _ _))

variable [Bits F] [DecidableEq ρ] {M : Machine F} [M.Fits ρ] [M.Fits ι] {ζs : List (Matrix ρ ι F → ℝ)} {B B' : Finset ι}
  {s t γ : ℝ} {I m β ψ}

/-- Let `ψ` lie below an invariant `x` with a small mean and with `m` marked columns too many. If the invariants with at most
`H` marked columns lose nearly all their variance in `D` steps, then so does `x` after some of its marked columns have been
resampled. -/
theorem mean_smoothPower_cutOff_le (cutoffs : ∀ ζ ∈ ζs, M.IsCutoff ζ B t γ) {x : Matrix ρ ι F → ℝ} (hx : M.Invariant x B' s)
    (below : ∀ Y, |ψ Y| ≤ x Y) {w : ℝ} (hw : 0 < w) (mean : 𝔼 Y, x Y ≤ 3 * w) {H D : ℕ} (few : B'.card ≤ H + m) (sub : I ⊆ B')
    (many : 2 * m ≤ I.card) (fragile : ∀ (y : Matrix ρ ι F → ℝ) (C : Finset ι),
      M.Invariant y C (s + 1 + 1 + 2 * m) → C.card ≤ H → Var (T D y) ≤ w ^ (2 * β + 2)) (n : ℕ) :
    𝔼 Y, smoothPower I (m + D) β (cutOff n ψ ζs) Y ≤ (4 ^ (2 * β) + 1) * w ^ (2 * β) := by
  have resampled := (hx.T (64 * ζs.length)).forget sub
  obtain ⟨y, C, hy, fewer, variance⟩ := resampled.exists_fewer_marks (ignores_forget I _) sub many D
  have bound (Y) : |T (m + D) (forget I (cutOff n ψ ζs)) Y| ≤ T (m + D) (forget I (T (64 * ζs.length) x)) Y :=
    abs_T_le_T _ (fun _ => (Law.abs_ex_le _ _).trans (Law.ex_mono _ fun _ => abs_cutOff_le cutoffs n below _)) Y
  refine le_trans (Law.ex_mono _ fun Y => ?_) (ex_pow_le_of_variance_le (unif _) (fun Y => (abs_nonneg _).trans (bound Y))
    (fun Y => le_of_abs_le ((resampled.T _).abs_le Y)) hw (by rwa [mean_T, mean_forget, mean_T])
    (variance.trans (fragile y C hy (by omega))))
  rw [smoothPower, ← (even_two_mul β).pow_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (bound Y) _

/-- Moments remain moments after a chain of cutoffs. -/
theorem Machine.HasMoments.cutOff [M.Fits (Fin 64)] {f : ∀ n, (Fin n → Index F E ι) → Matrix ρ ι F → ℝ} {e : ℕ}
    (hf : M.HasMoments f B e s) (cutoffs : ∀ ζ ∈ ζs, M.IsCutoff ζ B t γ) :
    M.HasMoments (fun n π => cutOff n (f n π) ζs) B (64 * ζs.length + e) (s + ζs.length * (t + 5)) := by
  induction ζs with
  | nil => simpa [SearchToDecision.cutOff] using hf
  | cons ζ ζs ih =>
    obtain ⟨hζ, rest⟩ := List.forall_mem_cons.1 cutoffs
    rw [List.length_cons, show 64 * (ζs.length + 1) + e = 64 + (64 * ζs.length + e) by omega]
    exact (((ih rest).cutoff hζ.invariant).T 64).mono (by push_cast; linarith)

end SearchToDecision
