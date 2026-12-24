import ShannonKEM.SquareRootBound.Trial.OneInstance
/-! This file proves `unif_view`: if a selection of distinct columns of a uniform matrix misses a
position where `e` has a one, then these columns and the syndrome of `e` are jointly uniform. It
also shows that, for a test whose input is uniform, averaging over fresh columns joined to a matrix
does not increase the mean square deviation from a given value (`dev_join`), and it defines the
`rate` of a test as such an average. -/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {ι κ μ ρ : Type} {t : ℕ} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ρ]
/-- If the selected columns miss an error, then they and the syndrome are jointly uniform. -/
theorem unif_view {e : μ → Bit} (τ : κ ↪ μ) (h : ¬ Covers e τ.1) : Unif (view (ι := ι) e τ.1) := by
  obtain ⟨l, h⟩ := Classical.not_forall.1 h
  obtain ⟨h1, h2⟩ := Classical.not_imp.1 h
  refine Unif.pi (unif_lin (fun z (o : Option κ) => o.elim (z ⬝ᵥ e) fun j => z (τ.1 j)) (fun x y => funext fun o => ?_) fun y => ?_)
  · cases o with
    | none => exact dot_add ..
    | some _ => rfl
  · refine ⟨fun k => Function.extend τ.1 (y ∘ some) (fun _ => 0) k + (y none + (Function.extend τ.1 (y ∘ some) (fun _ => 0)) ⬝ᵥ e) * unit l k, funext fun o => ?_⟩
    cases o with
    | none => simp only [Option.elim, dot_add, dot_smul, dot_unit, h1]; generalize (_ ⬝ᵥ e) = u; generalize y none = v; revert u v; decide
    | some j => simp only [Option.elim, extend_on τ.2, unit, ite_eq_right (not_exists.1 h2 j), mul_zero, add_zero]; rfl
/-- The columns of `H`, followed by those of `K`. -/
def join (H : Table ι μ) (K : Table ι κ) : Table ι (μ ⊕ κ) := fun i => Sum.elim (H i) (K i)
/-- Two independent uniform matrices, side by side, form a uniform matrix. -/
theorem avg_join (φ : Table ι (μ ⊕ κ) → ℚ) : (avg fun K => avg fun H => φ (join H K)) = avg φ := by
  rw [← avg_prod fun p : Table ι κ × Table ι μ => φ (join p.2 p.1)]
  exact avg_inv (fun p : Table ι κ × Table ι μ => join p.2 p.1) (fun M => (fun i => M i ∘ inr, fun i => M i ∘ inl)) (fun _ => rfl)
    (fun M => funext fun i => funext fun x => by cases x <;> rfl) φ
/-- The mean of a test over the fresh columns `K` deviates from `p`, in mean square, no more than
the test itself does on a uniform input. -/
theorem dev_join {Y : Type} (φ : Table ι (μ ⊕ κ) → Y) (u : Unif φ) (g : Y → ℚ) (p : ℚ) : meanSquareDeviation (fun H => avg fun K => g (φ (join H K))) p ≤ meanSquareDeviation g p := by
  have := dev_avg (fun H (K : Table ι κ) => g (φ (join H K))) fun _ => p
  rw [avg_const] at this
  exact Rat.le_trans this (le_of_eq ((avg_join fun M => (g (φ M) - p) * (g (φ M) - p)).trans (u fun y => (g y - p) * (g y - p))))
/-- The rate of the test `g` on the columns selected by `τ`, some taken from `H` and some fresh, is
its average value over the fresh columns `K`. -/
def rate (g : Augmented ρ κ → ℚ) (e : μ ⊕ κ → Bit) (τ : κ → μ ⊕ κ) (H : Table ρ μ) : ℚ := avg fun K => g (view e τ (join H K))
end ShannonKEM
