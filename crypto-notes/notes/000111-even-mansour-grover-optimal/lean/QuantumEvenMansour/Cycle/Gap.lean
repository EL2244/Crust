import QuantumEvenMansour.Cycle.QuantumQuery
import QuantumEvenMansour.Cycle.ClassicalQuery

/-! # The distance between the real state and the corrected ideal state

It starts at zero, the attacker's own operations do not increase it, and a query increases it by at most its error. -/

noncomputable section
namespace QuantumEvenMansour.Cycle
open Finset Equiv Matrix Majority
open scoped BigOperators
variable {X Key ι κ : Type} [Fintype X] [DecidableEq X] [Fintype Key] [Fintype ι] [Fintype κ] {r : ℕ}

/-- A state for each key, as a function of the transcript and the rounds. -/
abbrev Family (Key X : Type) (r : ℕ) (ι : Type) : Type := Key → Table X → (Fin r → Perm X) → ι → ℝ

/-- The length of a family. -/
def len (f : Family Key X r ι) : ℝ := √(𝔼 K : Key, 𝔼 P : Fin r → Perm X, ∑ τ, sqLen (f K τ P))

theorem len_mono {f : Family Key X r ι} {g : Family Key X r κ} (h : ∀ K P, ∑ τ, sqLen (f K τ P) ≤ ∑ τ, sqLen (g K τ P)) :
    len f ≤ len g :=
  Real.sqrt_le_sqrt (expect_le_expect fun K _ => expect_le_expect fun P _ => h K P)

theorem len_le_add {f : Family Key X r ι} (g g' : Family Key X r ι) (h : ∀ K τ P i, f K τ P i = g K τ P i + g' K τ P i) :
    len f ≤ len g + len g' := by
  simpa only [len, sqLen, Fintype.sum_prod_type, Pi.add_apply, h] using
    sqrt_expect_expect_sqLen_add_le (fun K P (p : Table X × ι) => g K p.1 P p.2) fun K P p => g' K p.1 P p.2

/-- The length of a state that is written as a function of the pairs and the paths. -/
def size (F : Key → ι → Finset (X × X) → Layers r X → ℝ) : ℝ := √(𝔼 K : Key, ∑ i, total (F K i))

theorem size_eq (F : Key → ι → Finset (X × X) → Layers r X → ℝ) :
    size F = √(𝔼 K : Key, 𝔼 H : Layers r X, ∑ μ ∈ pairings X, sqLen (F K · μ H)) := by
  refine congrArg _ (expect_congr rfl fun K _ => ?_)
  simp only [total, sqLen, expect_sum_comm]
  exact sum_comm

theorem size_mono {F : Key → ι → Finset (X × X) → Layers r X → ℝ} {G : Key → κ → Finset (X × X) → Layers r X → ℝ}
    (h : ∀ K μ H, DisjointPairs μ → sqLen (F K · μ H) ≤ sqLen (G K · μ H)) : size F ≤ size G := by
  rw [size_eq, size_eq]
  gcongr with K _ H _ μ hμ
  exact h K μ H (mem_pairings.1 hμ)

theorem size_le_add {F : Key → ι → Finset (X × X) → Layers r X → ℝ} (G G' : Key → ι → Finset (X × X) → Layers r X → ℝ)
    (h : ∀ K i μ H, DisjointPairs μ → F K i μ H = G K i μ H + G' K i μ H) : size F ≤ size G + size G' := by
  refine (size_mono (G := fun K i μ H => G K i μ H + G' K i μ H)
    fun K μ H hμ => by simp only [h K _ μ H hμ, le_rfl]).trans ?_
  simpa only [size_eq, ← sum_coe_sort (pairings X), sqLen, Fintype.sum_prod_type, Pi.add_apply] using
    sqrt_expect_expect_sqLen_add_le (fun K H (p : pairings X × ι) => G K p.2 p.1 H) fun K H p => G' K p.2 p.1 H

variable [AddCommGroup X] (k : Key → ℕ → X) (R : Finset (Fin r))

/-- One amplitude of a family, as a function of the paths. -/
def amplitude (f : Family Key X r ι) (K : Key) (i : ι) : Table X → Layers r X → ℝ := fun τ H => f K τ (rounds (k K) H) i

/-- The real state `ψ` minus the corrected ideal state `f`. -/
def difference (ψ f : Family Key X r ι) (K : Key) (i : ι) (μ : Finset (X × X)) (H : Layers r X) : ℝ :=
  amplitude k ψ K i (realTranscript (k K) μ H) H - corrected (k K) R (amplitude k f K i) μ H

def gap (ψ f : Family Key X r ι) : ℝ := size (difference k R ψ f)

variable {k R}

theorem size_corrected_le (odd : #R % 2 = 1) (f : Family Key X r ι) :
    (size fun K i => corrected (k K) R (amplitude k f K i)) ≤ len f := by
  refine Real.sqrt_le_sqrt (expect_le_expect fun K _ => (sum_le_sum fun i _ => total_corrected_le odd _).trans_eq ?_)
  rw [← expect_rounds (k K)]
  simp only [sqLen, expect_sum_comm, amplitude]
  exact sum_comm

theorem size_real_le (odd : #R % 2 = 1) (ψ f : Family Key X r ι) :
    (size fun K i μ H => amplitude k ψ K i (realTranscript (k K) μ H) H) ≤ gap k R ψ f + len f :=
  (size_le_add (difference k R ψ f) (fun K i => corrected (k K) R (amplitude k f K i))
    fun _ _ _ _ _ => (sub_add_cancel _ _).symm).trans (add_le_add le_rfl (size_corrected_le odd f))

theorem gap_le_add_len (odd : #R % 2 = 1) (ψ f f' : Family Key X r ι) : gap k R ψ f' ≤ gap k R ψ f + len (f - f') := by
  refine (size_le_add (difference k R ψ f) _ fun K i μ H _ => ?_).trans
    (add_le_add le_rfl (size_corrected_le (k := k) odd _))
  have := corrected_sub (k := k K) (R := R) (μ := μ) (amplitude k f K i) (amplitude k f' K i) H
  exact ((congrArg _ this).trans (sub_add_sub_cancel _ _ _)).symm

theorem gap_start (odd : #R % 2 = 1) (v : Table X → ι → ℝ) : gap k R (fun _ τ _ => v τ) (fun _ τ _ => v τ) = 0 := by
  have zero (K : Key) (i : ι) : total (difference k R (fun _ τ _ => v τ) (fun _ τ _ => v τ) K i) = 0 :=
    sum_eq_zero fun μ hμ => by
      have h := mem_pairings.1 hμ
      unfold difference amplitude
      simp [corrected_eq h, majorities_const odd h]
  simp [gap, size, zero]

theorem gap_map (M : Key → Table X → Matrix κ ι ℝ) (hM : ∀ K τ, IsContraction (M K τ)) (ψ f : Family Key X r ι) :
    gap k R (fun K τ P => M K τ *ᵥ ψ K τ P) (fun K τ P => M K τ *ᵥ f K τ P) ≤ gap k R ψ f := by
  refine size_mono fun K μ H h => le_of_eq_of_le (congrArg sqLen (funext fun j => ?_)) (hM K (realTranscript (k K) μ H) _)
  refine (congrArg (_ - ·) (corrected_sum h (fun τ i => M K τ j i) (amplitude k f K) H)).trans ?_
  simp only [difference, mulVec, dotProduct, mul_sub, sum_sub_distrib]
  rfl

theorem gap_query (x : ι → Point (Fin r) X) {φ : ι → X → ℝ} (hφ : ∀ i y, |φ i y| ≤ 1) (ψ f : Family Key X r ι) :
    gap k R (fun K τ => query x φ (ψ K τ)) (fun K τ => query x φ (f K τ)) ≤
      gap k R ψ f + size fun K i => queryError (k K) R (x i) (φ i) (amplitude k f K i) := by
  refine (size_le_add (fun K i μ H => phase (k K) (x i) (φ i) H * difference k R ψ f K i μ H)
    (fun K i μ H => -queryError (k K) R (x i) (φ i) (amplitude k f K i) μ H) fun K i μ H _ => ?_).trans
    (add_le_add (size_mono fun K μ H _ => sqLen_mul_le (fun i => hφ i _) _) (size_mono fun K μ H _ => by simp [sqLen]))
  simp only [difference, queryError, commutatorWith_apply, corrected, amplitude, query, phase]
  ring

theorem gap_classical (x : κ → Bool × X) (ψ f : Family Key X r (ι ⊕ κ)) :
    gap k R (fun K τ P => classicalQuery x (ψ K · P) τ) (fun K τ P => classicalQuery x (f K · P) τ) ≤
      gap k R ψ f + size fun K (p : κ × X) => classicalError (k K) R (x p.1) p.2 (amplitude k f K (.inr p.1)) := by
  refine (size_le_add
    (fun K => Sum.elim (fun i => difference k R ψ f K (.inl i))
      fun p : κ × X => addPair (k K) (x p.1) p.2 fun μ _ => difference k R ψ f K (.inr p.1) μ)
    (fun K => Sum.elim (fun _ _ _ => 0) fun p : κ × X => classicalError (k K) R (x p.1) p.2 (amplitude k f K (.inr p.1)))
    ?_).trans (add_le_add (Real.sqrt_le_sqrt (expect_le_expect fun K _ => ?_))
      (Real.sqrt_le_sqrt (expect_le_expect fun K _ => ?_)))
  · rintro K (i | ⟨i, y⟩) μ H h
    · exact (add_zero _).symm
    · exact answered_sub_corrected h (amplitude k ψ K (.inr i)) (amplitude k f K (.inr i)) H
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type]
    exact add_le_add le_rfl (sum_le_sum fun i _ => sum_total_addPair_le _)
  · simp [Fintype.sum_sum_type, show total (fun _ (_ : Layers r X) => 0) = 0 by simp [total]]

end QuantumEvenMansour.Cycle
