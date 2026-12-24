import ShannonKEM.Quantum.Solver.Mixing
/-!
# One small matrix recombines all the rows

Uniform combinations would be too many bits for a run to look up in superposition. So the rows are cut
into blocks, and the run draws a matrix `Θ` with the height of one block. To block `b` of a column it adds
`Θ (β_b s)`, where the spare bits `s` of the column are read as an element of a finite field with the
basis `β`. This is the paper's (Slot-mixing). It mixes as well as uniform combinations do, because a
field has no zero divisors.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Finset Function Cube
variable {ι γ Place : Type} [Fintype ι] [Fintype γ] [Fintype Place] {w : ℕ}

/-- The multiplication table of the field with `2^w` elements. -/
theorem exists_product (w0 : 0 < w) (few : Fintype.card γ ≤ w) :
    ∃ table : Fin w → γ → Fin w → ZMod 2, ∀ y : Fin w → ZMod 2, y ≠ 0 →
      Injective fun s : γ → ZMod 2 => ∑ b, y b • ∑ g, s g • table b g := by
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le (few.trans (Fintype.card_fin w).ge)
  have β := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 w) (GaloisField.finrank 2 w0.ne')
  refine ⟨fun b g => β.equivFun (β b * β (e g)), fun y y0 s s' same => ?_⟩
  have product (s : γ → ZMod 2) : ∑ b, y b • ∑ g, s g • β.equivFun (β b * β (e g)) =
      β.equivFun ((∑ b, y b • β b) * ∑ g, s g • β (e g)) := by
    rw [sum_mul]
    simp only [smul_mul_assoc]
    simp only [mul_sum, mul_smul_comm, map_sum, map_smul]
  have nonzero : ∑ b, y b • β b ≠ 0 := fun zero =>
    y0 (funext (Fintype.linearIndependent_iff.1 β.linearIndependent y zero))
  exact funext (Fintype.linearIndependent_iffₛ.1 (β.linearIndependent.comp e e.injective) s s'
    (mul_left_cancel₀ nonzero (β.equivFun.injective ((product s).symm.trans (same.trans (product s'))))))

/-- A sum of independent terms rarely vanishes, if one of them takes each of its values once. -/
theorem pr_sum_eq_zero_le {J A G : Type} [Fintype J] [Fintype A] [Nonempty A] [AddCommGroup G]
    (term : J → A → G) (j : J) (distinct : Injective (term j)) :
    (unif (J → A)).pr (fun S => ∑ i, term i (S i) = 0) ≤ 1 / Fintype.card A := by
  classical
  rw [Law.pr_eq, ← ex_update j]
  refine Law.ex_le_const _ fun S => ?_
  have split (a : A) : ∑ i, term i (update S j a i) = term j a + ∑ i ∈ univ.erase j, term i (S i) := by
    rw [← add_sum_erase _ _ (mem_univ j), update_self]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)])
  simp only [split, ← Law.pr_eq]
  rw [← pr_unif_eq (invFun (term j) (-∑ i ∈ univ.erase j, term i (S i)))]
  exact Law.pr_mono _ fun a zero => by
    rw [← eq_neg_of_add_eq_zero_left zero, leftInverse_invFun distinct a]

/-- **Recombining by blocks.** Row `i` has the given place in the given block. Block `b` reads the spare
bits through the matrix `table b`. -/
theorem exists_blockMixer (w0 : 0 < w) (few : Fintype.card γ ≤ w) (block : ι → Fin w) (place : ι → Place)
    (distinct : ∀ i i', block i = block i' → place i = place i' → i = i') :
    ∃ (table : Fin w → γ → Bits (Fin w)) (mixer : Mixer γ ι),
      mixer.law = law fun (Θ : Place → Bits (Fin w)) g i => Θ (place i) ⬝ᵥ table (block i) g := by
  classical
  obtain ⟨table, nonsingular⟩ := exists_product w0 few
  refine ⟨table, ⟨_, fun {J _ y} y0 => ?_⟩, rfl⟩
  -- Row `χ` of `Θ` sees column `j` times the field element `Y j χ`.
  let Y (j : J) (χ : Place) (b : Fin w) : ZMod 2 := ∑ i, if block i = b ∧ place i = χ then y (j, i) else 0
  let term (χ : Place) (j : J) (s : γ → ZMod 2) := ∑ b, Y j χ b • ∑ g, s g • table b g
  obtain ⟨⟨j, i⟩, one⟩ := ne_iff.1 y0
  have nonzero : Y j (place i) ≠ 0 := ne_iff.2 ⟨block i, ne_of_eq_of_ne
    ((Fintype.sum_eq_single i fun i' ne => ite_eq_right fun h => ne (distinct _ _ h.1 h.2)).trans
      (ite_eq_left ⟨rfl, rfl⟩)) one⟩
  have rare := pr_sum_eq_zero_le (term (place i)) j (nonsingular _ nonzero)
  rw [Fintype.card_fun, ZMod.card] at rare
  push_cast at rare
  refine le_of_eq_of_le (Eq.trans (Law.ex_congr _ fun S => ?_)
    (ex_kept _ fun (S : J → γ → ZMod 2) (q : Place × Fin w) => ∑ j, term q.1 j (S j) q.2))
    (le_trans (Law.pr_mono _ fun S all => funext fun v =>
      (Finset.sum_apply ..).trans (congrFun all (place i, v))) rare)
  have gather (j : J) (F : Place → Fin w → ZMod 2) :
      ∑ i, y (j, i) * F (place i) (block i) = ∑ χ, ∑ b, Y j χ b * F χ b := by
    simp only [Y, sum_mul, Finset.sum_comm (t := (univ : Finset ι))]
    simp [ite_and]
  have transpose (Θ : Place × Fin w → ZMod 2) :
      (y ⬝ᵥ fun p => ∑ g, S p.1 g * ∑ v, Θ (place p.2, v) * table (block p.2) g v) =
        (fun q : Place × Fin w => ∑ j, term q.1 j (S j) q.2) ⬝ᵥ Θ := by
    simp only [dotProduct, sum_mul, Finset.sum_comm (t := (univ : Finset J))]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ =>
      (gather j fun χ b => ∑ g, S j g * ∑ v, Θ (χ, v) * table b g v).trans
        (Finset.sum_congr rfl fun χ _ => ?_)
    simp only [term, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans ?_) Finset.sum_comm
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine congrArg (· ^ 2) ((ex_entries (A := Place) (ι := Fin w) _).trans (Law.ex_congr _ fun Θ => ?_))
  simp only [← transpose]
  rfl

end ShannonKEM.KEM.Solver
