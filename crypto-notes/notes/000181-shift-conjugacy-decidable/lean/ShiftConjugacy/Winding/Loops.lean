import ShiftConjugacy.Winding.Cycles
import ShiftConjugacy.Winding.Multiplication
/-!
# Shifting and swapping loops

The companion matrix of a graph with one loop t^d at each vertex is a union of cycles of length d. A symmetry of it is a
renumbering, so `Cycles` gives its residues. We need two of them: the shift, which turns every cycle by one step, and
the swap of two cycles.
-/
namespace ShiftConjugacy.Companion
open PowerSeries Matrix Finset SignGyration
noncomputable section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {d : ℕ} [NeZero d]

/-- A loop of length `d` at each vertex. -/
def loops (d : ℕ) (σ : Type) [DecidableEq σ] : SeriesMatrix σ := diagonal fun _ => 1 - X ^ d

omit [NeZero d] in
theorem loop_mem_polys : (1 - X ^ d : Series) ∈ polys := sub_mem (one_mem _) (pow_mem X_mem_polys _)

omit [Fintype σ] in
theorem normal_loops : Normal (loops d σ) :=
  ⟨.diagonal fun _ => loop_mem_polys, by rw [atZero, loops, diagonal_map (map_zero _)]; simp [NeZero.ne d]⟩

omit [Fintype σ] [NeZero d] in
theorem degreeLT_loops : DegreeLT (d + 1) (loops d σ) := fun x y s hs => by
  rw [loops, diagonal_apply]
  split_ifs <;> simp [coeff_one, coeff_X_pow, show s ≠ 0 by omega, show s ≠ d by omega]

/-- The vertex that the cycle of `x` reaches at time `s`. -/
def vertex (d : ℕ) [NeZero d] (x : σ) (s : ℤ) : Fin d × σ := (⟨(s : ZMod d).val, ZMod.val_lt _⟩, x)

section
omit [Fintype σ] [DecidableEq σ]

theorem vertex_eq_iff {x y : σ} {s t : ℤ} : vertex d x s = vertex d y t ↔ x = y ∧ (s : ZMod d) = t := by
  simp [vertex, (ZMod.val_injective d).eq_iff, and_comm]

theorem vertex_self (p : Fin d × σ) : vertex d p.2 (p.1 : ℕ) = p :=
  Prod.ext (Fin.ext (by simp only [vertex, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt p.1.2])) rfl

/-- Permute the cycles by `π` and turn them by `r`. -/
def rotate (d : ℕ) [NeZero d] (r : ℤ) (π : σ ↪ σ) : Fin d × σ ↪ Fin d × σ :=
  ⟨fun p => vertex d (π p.2) ((p.1 : ℕ) + r), fun p q e => by
    rw [← vertex_self p, ← vertex_self q]; simpa [vertex_eq_iff] using e⟩

theorem rotate_vertex (r s : ℤ) (π : σ ↪ σ) (x : σ) : rotate d r π (vertex d x s) = vertex d (π x) (s + r) :=
  vertex_eq_iff.2 ⟨rfl, by simp only [vertex, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]⟩

end

theorem companion_loops : companion d (loops d σ) = inclusion (rotate d 1 (.refl σ)) := by
  ext ⟨s, x⟩ ⟨t, y⟩
  have next : rotate d 1 (.refl σ) (s, x) = (t, y) ↔ (s.1 + 1) % d = t ∧ x = y := by
    rw [← ZMod.val_natCast]; simp [rotate, vertex, Fin.ext_iff]
  simp only [companion_apply, inclusion, of_apply, next, loops, diagonal_apply]
  by_cases same : x = y
  · by_cases last : s.1 + 1 = d
    · simp [same, last, coeff_one, NeZero.ne d, t.2.ne', eq_comm (a := 0)]
    · simp only [same, ite_true, map_sub, coeff_one, coeff_X_pow, Nat.mod_eq_of_lt (show s.1 + 1 < d by omega),
        true_and, and_true]
      split_ifs <;> first | rfl | contradiction | omega
  · simp [same]

theorem isCycles_rotate : IsCycles d (inclusion (rotate d 1 (.refl σ))) (vertex d) where
  pos := NeZero.pos d
  eq_iff := by simp [vertex_eq_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero]
  onto p := ⟨_, _, (vertex_self p).symm⟩
  edges x s j := by simp [inclusion, rotate_vertex]

/-- **The residues of a symmetry of the loops**: a turn of each cycle, and half turns for each inversion of π. -/
theorem hasResidue_rotate (r : ℤ) (π : σ ↪ σ) :
    HasResidue (levels d σ) (levels d σ) (companion d (loops d σ)) (companion d (loops d σ)) (inclusion (rotate d r π))
      fun k => (if k = d then Fintype.card σ • ((-r : ℤ) : ZMod k) else 0) +
        ∑ x, ∑ y, if number σ x < number σ y ∧ number σ (π y) < number σ (π x) then halfTurns d k else 0 := by
  have cycles := isCycles_rotate (d := d) (σ := σ)
  have onto (p) : p ∈ Set.range (rotate d r π) := by
    obtain ⟨y, s, rfl⟩ := cycles.onto p
    obtain ⟨x, rfl⟩ := Finite.surjective_of_injective π.injective y
    exact ⟨vertex d x (s - r), by rw [rotate_vertex, sub_add_cancel]⟩
  have symmetry : (companion d (loops d σ)).submatrix (rotate d r π) (rotate d r π) = companion d (loops d σ) := by
    ext p q
    obtain ⟨x, s, rfl⟩ := cycles.onto p
    obtain ⟨y, t, rfl⟩ := cycles.onto q
    simp [companion_loops, inclusion, rotate_vertex, vertex_eq_iff, add_right_comm s r]
  have natural : companion d (loops d σ) = toInt (inclusion (rotate d 1 (.refl σ))) := by
    ext; simp [companion_loops, inclusion]
  -- If the vertices take their numbers along, there is no residue. So it all comes from renumbering them first.
  have moved := hasResidue_sources (B := companion d (loops d σ)) (levels d σ) (rotate d r π) fun p => absurd (onto p)
  rw [symmetry] at moved
  convert (HasResidue.renumber (levels d σ) _ _).trans moved using 1
  · rw [Matrix.one_mul]
  rw [add_zero, ← toInt_one, natural, stepClass_toInt]
  funext k
  rw [cycles.natClass_eq (r := -r)] <;>
    simp only [Function.Embedding.trans_apply, rotate_vertex, neg_add_cancel, levels_apply] <;> simp [vertex]

/-- The residues of the shift on `n` orbits of length `d`. It turns each of them by one step. -/
def shiftResidue (d n : ℕ) : ∀ k, ZMod k := fun k => if k = d then -n else 0

theorem hasResidue_shift : HasResidue (levels d σ) (levels d σ) (companion d (loops d σ)) (companion d (loops d σ))
    (companion d (loops d σ)) (shiftResidue d (Fintype.card σ)) := by
  convert hasResidue_rotate (d := d) 1 (.refl σ) using 1
  · exact companion_loops
  · funext k
    rw [sum_eq_zero fun x _ => sum_eq_zero fun y _ => ite_eq_right fun h => lt_asymm h.1 h.2]
    simp [shiftResidue]

/-- Swapping two loops is an odd permutation of the orbits of length d, and so has the half turns. -/
theorem multiplies_swap :
    Multiplies (loops d (Fin 2)) (loops d (Fin 2)) (inclusion (Equiv.swap 0 1)) (halfTurns d) := by
  let π := (Equiv.swap (0 : Fin 2) 1).toEmbedding
  refine .of_sizes (D := d) (E := d) (P := inclusion π) normal_loops normal_loops
    (fun _ _ => ite_mem' (one_mem _) (zero_mem _)) ?_
    degreeLT_loops degreeLT_loops (by rw [inclusion_mul]; exact fun _ => degreeLT_monomials le_rfl _) ?_
  · exact Matrix.ext fun x y => by simp [loops, atZero, inclusion]
  convert hasResidue_rotate (d := d) 0 π using 1
  · rw [toeplitz_inclusion]
    exact congrArg _ (funext fun p => by simpa [rotate, Prod.map] using (vertex_self (p.1, π p.2)).symm)
  · simp [number_fin, Fin.sum_univ_two, π]

end
end ShiftConjugacy.Companion
