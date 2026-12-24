import QuantumLubyRackoff.FourRounds.PartialEntries
import QuantumLubyRackoff.Feistel.Triples

/-! # Writing a word into a triple

The one-query lemma builds its real states by writing first b into the cell D₂(a), and then c into the cell D₃(b). Here are
the rules for such states. -/

noncomputable section
namespace QuantumLubyRackoff.Four
open Matrix Finset Function Shared.Quantum
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (cell : InnerRound × G) (w : G) (χ ξ : G → Ket (Triple G))

/-- The uniform superposition over `v` of the state `χ v`, with `w + v` written into its empty `cell`. -/
def place : Ket (Triple G) := fun D => (D cell).elim 0 fun u => amplitude G * χ (w + u) (update D cell none)

theorem place_sub : place cell w χ - place cell w ξ = place cell w fun v => χ v - ξ v := by
  ext D
  simp only [Pi.sub_apply, place]
  cases D cell <;> simp [mul_sub]

/-- Different words give orthogonal states. -/
theorem normSq_place_le : normSq (place cell w χ) ≤ (unif G).ex fun v => normSq (χ v) := by
  have entry (D : Triple G) : ‖place cell w χ D‖ ^ 2 =
      (∑ u, if D cell = some u then ‖χ (w + u) (update D cell none)‖ ^ 2 else 0) / Fintype.card G := by
    rw [place]
    cases D cell <;> simp [mul_pow, norm_amplitude_sq, div_eq_inv_mul]
  rw [normSq, sum_congr rfl fun D _ => entry D, ← sum_div, sum_comm, ex_unif,
    ← Equiv.sum_comp (.addLeft w) fun v => normSq (χ v)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) (Nat.cast_nonneg _)
  rw [sum_cell_eq cell (some u) none]
  refine sum_le_sum fun D _ => ?_
  split_ifs with blank
  · rw [update_idem, ← blank, update_eq_self]
    rfl
  · positivity

/-- Decompressing an empty cell writes a uniform word into it. -/
theorem compress_of_blank {φ : Ket (Triple G)} (blank : ∀ D v, D cell = some v → φ D = 0) :
    (Address.fixed cell).compress *ᵥ φ = place cell w fun _ => φ := by
  ext D
  rw [Address.compress_of_empty (c := cell) rfl fun v => blank _ v (update_self ..), place]
  cases D cell <;> simp

/-- Once a word has been written, decompression disturbs only the mean of the `χ v`. -/
theorem disturbance_place_le : normSq ((Address.fixed cell).compress *ᵥ place cell w χ - place cell w χ) ≤
    2 / Fintype.card G * normSq (∑ v, amplitude G • χ v) := by
  rw [Address.Filled.disturbance_eq (by rintro D _ ⟨⟩ blank; simp [place, blank]),
    Fintype.sum_eq_single cell fun c ne => by simp [ne.symm]]
  refine mul_le_mul_of_nonneg_left ((sum_congr rfl fun D hD => ?_).trans_le
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)) (by positivity)
  rw [Finset.sum_apply, ← Equiv.sum_comp (.addLeft w) fun v => (amplitude G • χ v) D]
  have same : update D cell none = D := update_eq_self_iff.2 (mem_filter.1 hD).2.2.symm
  simp [place, same]

/-- After b has been written into D₂(a), the operator C₃ acts on the cell D₃(b). -/
theorem cell₃_place (a r : G) : (cell₃ false a r).compress *ᵥ place (side false, a) r χ =
    place (side false, a) r fun b => (Address.fixed (middle, b)).compress *ᵥ χ b := by
  ext D
  rcases first : D (side false, a) with _ | u
  · rw [Address.compress, Address.act_of_none (by simp [cell₃, first])]
    simp [place, first]
  · rw [Address.compress, Address.act_of_some (c := (middle, r + u)) (by simp [cell₃, first])]
    conv_rhs => rw [place, first, Option.elim_some, Address.compress, Address.act_of_some (c := (middle, r + u)) rfl]
    have other : (middle, r + u) ≠ (side false, a) := by simp
    simp [place, first, mulVec, dotProduct, mul_add, mul_sum, mul_left_comm, update_comm other]

/-- Decompression does not magnify earlier errors. -/
theorem rms_compress_add_le {K : Type} {keys : Law K} {α : K → Address (InnerRound × G) (Option G)} {φ ψ : K → Ket (Triple G)}
    {ε δ : ℝ} (earlier : rms keys φ ≤ ε) (later : rms keys ψ ≤ δ) :
    (rms keys fun k => (α k).compress *ᵥ φ k + ψ k) ≤ ε + δ :=
  (rms_add_le _ _).trans (add_le_add ((rms_congr fun k => (α k).isUnitary_compress.norm₂_mulVec _).trans_le earlier) later)

end QuantumLubyRackoff.Four
