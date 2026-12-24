import GateProtocol
/-! The hypotheses of gate_sound, gate_complete and benchmark_sound hold together at the benchmark's shape. -/
open Finset Classical
namespace GateProtocolRounds

/-- An input cell (false) and an output cell (true) for each gate of each copy. -/
abbrev BenchCell := ((Fin 10 × Fin 64) × Fin 32) × Bool

/-- Every gate inverts its input, and one glue equation α·(ab + 1) = 0 ties an output a of layer 0 to an input b of
layer 1. The relation has a good layout and a rule, the all-one witness is valid and the zero witness is not. -/
theorem benchmark_instance : ∃ (bs : Module.Basis (Tm 7) (ZMod 2) (GaloisField 2 128))
    (ρ : Rel (GaloisField 2 128) BenchCell (Tm 7) (Fin 10) (Fin 64) (Fin 32) Unit Unit Unit)
    (Λ : Layout (GaloisField 2 128) (Fin 10) (Fin 64) (Fin 32) (Option (Fin 64) ⊕ Unit) Unit Unit (Fin 8) 7),
    Λ.Good ρ bs ∧ Nonempty (Rule ρ Λ 7) ∧
    (∀ w, ρ.Valid bs w ↔ (∀ g, w (g, true) = (w (g, false))⁻¹) ∧ w (((0, 0), 0), true) * w (((1, 0), 0), false) = 1) ∧
    ρ.Valid bs 1 ∧ ¬ ρ.Valid bs 0 := by
  obtain ⟨bs, h⟩ := benchmark_layout (Cell := BenchCell) (A := Unit) (E := Unit) (T := Unit) (by simp)
  choose x q1 q2 l1 l2 hg using fun (g : Fin 10 × Fin 64) (j : Fin 32) =>
    inversion_forms (Cell := BenchCell) bs (.proj ((g, j), false)) (.proj ((g, j), true)) 0
  obtain ⟨a, ha⟩ := linear_is_form (Cell := BenchCell) bs (.proj (((0, 0), 0), true))
  obtain ⟨b, hb⟩ := linear_is_form (Cell := BenchCell) bs (.proj (((1, 0), 0), false))
  have ep : ∀ (w : BenchCell → GaloisField 2 128) (c : MvPolynomial Unit (GaloisField 2 128)) φ,
      evP bs w (fun o => c * MvPolynomial.C (φ o)) = c * MvPolynomial.C (ev bs w φ) := fun w c φ => by
    simp only [evP, ev, ip, map_sum, map_mul, mul_sum, mul_assoc]
  let ρ : Rel (GaloisField 2 128) BenchCell (Tm 7) (Fin 10) (Fin 64) (Fin 32) Unit Unit Unit :=
    ⟨x, q1, q2, l1, l2, id, fun _ o => .X () * .C (a o), fun _ o => 1 * .C (b o),
      fun _ o => .X () * .C ((Pi.single none 1 : Form BenchCell (Tm 7) _) o)⟩
  have gl : ∀ w e, ρ.glue bs w e = .X () * .C (w (((0, 0), 0), true) * w (((1, 0), 0), false) + 1) := fun w e => by
    have k : ev bs w (Pi.single none 1) = 1 := by simp [ev_split]
    simp only [Rel.glue, ρ, ep, ha, hb, k, id, filter_true, univ_unique,
      sum_singleton, LinearMap.proj_apply, map_add, map_mul]
    ring
  obtain ⟨Λ, G⟩ := h ρ fun w e => by
    rw [gl]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]; omega)
  have v : ∀ w, ρ.Valid bs w ↔ (∀ g, w (g, true) = (w (g, false))⁻¹) ∧
      w (((0, 0), 0), true) * w (((1, 0), 0), false) = 1 := fun w => by
    refine and_congr ⟨fun h g => by simpa using (hg g.1 g.2 w).1 (h g.2 g.1), fun h j g => (hg g j w).2 (by simpa using h (g, j))⟩ ?_
    simp only [gl, mul_eq_zero, MvPolynomial.X_ne_zero, MvPolynomial.C_eq_zero, false_or, forall_const, CharTwo.add_eq_zero]
  exact ⟨bs, ρ, Λ, G, ⟨fullRule⟩, v, (v 1).2 (by simp), fun h => by simpa using ((v 0).1 h).2⟩

end GateProtocolRounds
#print axioms GateProtocolRounds.benchmark_instance
