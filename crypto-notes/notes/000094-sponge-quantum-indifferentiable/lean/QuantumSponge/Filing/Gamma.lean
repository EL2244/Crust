import QuantumSponge.Filing.Map
import QuantumSponge.Filing.Fibres

/-! # The map Γ from the real world to the ideal world

It writes the random primitive as a superposition of databases, discards those with an inner collision, files the others by
paths, and compresses the registers of the paths. -/

noncomputable section
namespace QuantumSponge.Setting
open Matrix Finset Shared.Quantum
variable {Φ Z M Ω X G : Type} (S : Setting Φ Z M Ω X G) [DecidableEq M] [Fintype Ω] [DecidableEq Ω] [Fintype X] [DecidableEq X]
  [Nonempty X] [Fintype G] [DecidableEq G] [Inhabited G] [Fintype Φ] [DecidableEq Φ]

/-- From right to left: embed, discard, file, compress. -/
def Γ (e : S.prim.Embedding) : Matrix S.Ideal Φ ℂ := S.write [] * basisMap S.file * proj S.Good * e.W

/-- At the start, the oracle is in uniform superposition and the simulator's memory is empty. -/
def idealStart : Ket S.Ideal := tensor (uniformKet _) (ket (fun _ => none, ∅))

variable {S} (e : S.prim.Embedding) {Kept : Finset (Ω × X) → Prop} {o : List M}

theorem Γ_mulVec (ψ : Ket Φ) : S.Γ e *ᵥ ψ = S.write [] *ᵥ rewrite S.Good S.file (e.W *ᵥ ψ) := by
  simp only [Γ, ← mulVec_mulVec, proj_eq_mask, rewrite]

omit [Fintype Φ] [DecidableEq Φ] in
theorem norm_file_le (good : ∀ I, Kept I → S.Good I) (h : Ket (Finset (Ω × X))) : ‖rewrite Kept S.file h‖₂ ≤ ‖mask Kept h‖₂ := by
  rw [norm₂_le_norm₂, normSq_mask]
  exact normSq_rewrite_le fun I J hI hJ => file_injective (good I hI).isDatabase (good J hJ).isDatabase

omit [Fintype Φ] [DecidableEq Φ] in
theorem norm_write_file_le (good : ∀ I, Kept I → S.Good I ∧ ∃ s, S.Reaches I o s) (h : Ket (Finset (Ω × X))) :
    ‖S.write o *ᵥ rewrite Kept S.file h‖₂ ≤ ‖h‖₂ := by
  refine (norm_write_le fun x hx => ?_).trans ((norm_file_le (fun I hI => (good I hI).1) h).trans (norm_mask_le _ _))
  obtain ⟨I, hI, -, rfl⟩ := exists_of_rewrite_ne_zero hx
  exact ⟨prefixClosed_file (good I hI).1.isDatabase, (has_file (good I hI).1.isDatabase).2 (good I hI).2⟩

/-- **Lemma 9.3.** Γ is a contraction. -/
theorem norm_Γ_le (ψ : Ket Φ) : ‖S.Γ e *ᵥ ψ‖₂ ≤ ‖ψ‖₂ := by
  rw [Γ_mulVec, ← e.isIsometry.norm₂_mulVec ψ]
  exact norm_write_file_le (fun _ good => ⟨good, _, .nil⟩) _

/-- It takes the initial state of one world to that of the other. -/
theorem Γ_start [Nonempty Φ] : S.Γ e *ᵥ uniformKet Φ = S.idealStart := by
  have root {p s} (h : S.Reaches ∅ p s) : p = [] := by
    cases h with
    | nil => rfl
    | snoc _ _ mem => simp at mem
  have good : S.Good ∅ := ⟨IdealOracle.isDatabase_empty, fun h h' _ _ _ => (root h).trans (root h').symm⟩
  have empty : S.file ∅ = (fun _ => none, ∅) :=
    Prod.ext (funext fun p => dite_eq_right fun ⟨_, h⟩ => ne_nil_of_mem p.2 (root h)) (subset_empty.1 file_subset)
  rw [Γ_mulVec, e.uniform, rewrite, mask_eq_self fun I hI => (by_contra fun ne => hI (ket_of_ne ne) : I = ∅) ▸ good,
    basisMap_mulVec_ket, mulVec_ket, empty, idealStart, ← tensor_ket]
  funext k
  simp only [write, of_apply, Iteration.cell_none, prod_mul_distrib, tensor_apply, mul_assoc]
  refine congrArg₂ _ ?_ (congrArg (· * _) ?_)
  · rw [uniformKet, Fintype.card_pi, Nat.cast_prod, Real.sqrt_prod _ fun _ _ => Nat.cast_nonneg _, ← prod_inv_distrib, Complex.ofReal_prod]
  · simp only [ket_apply, Fintype.prod_boole, funext_iff]

end QuantumSponge.Setting
