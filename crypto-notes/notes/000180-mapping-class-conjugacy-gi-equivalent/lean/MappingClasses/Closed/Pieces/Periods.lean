import MappingClasses.Closed.Pieces.Canonical
import MappingClasses.Periodic.Realization
import MappingClasses.Groups.DehnNielsenBaer

/-!
# Finite orbits are short

On a punctured surface, a curve with a finite orbit is canonical or lies in a periodic piece, so the bound (6.2) on the
order of that piece bounds its period. On a closed surface we first pass to a power that fixes a canonical curve, and
put the puncture there. This costs one more factor, so our bound is cubic in the number `m` of edges where the proof of
Theorem 4.1(a) has `2m²`.
-/

noncomputable section

namespace MappingClasses

open Equiv

namespace Triangulation

variable {T Y : Triangulation} {R : Set (Perm Cusp)} {c : Cusp → Cusp} {f γ : Perm Cusp} {x : T.Circle}

/-- A piece returns as soon as one of its ends does. -/
private theorem IsPiece.exists_early_return (h : T.IsPiece R Y c) (hf : IsLift T T f) (keeps : Preserves f R) :
    ∃ n, 0 < n ∧ n ≤ T.size ∧ ∃ δ ∈ T.deck, ∃ g, Induces c c (δ * f ^ n) g ∧ g ⊤ = ⊤ := by
  obtain ⟨p, fibre⟩ | ⟨γ, hγ, fibre⟩ := h.fibre ⊤
  · obtain ⟨n, pos, le, δ, hδ, fixed⟩ := hf.exists_pow_fixes p
    exact ⟨n, pos, le, δ, hδ, h.exists_induces_of_keeps ((hf.pow n).deck_mul hδ)
      ((h.system.preserves hδ).mul (keeps.pow n)) fibre fun _ => (δ * f ^ n).injective.eq_iff' fixed⟩
  · obtain ⟨n, pos, le, same⟩ := h.system.exists_period hf keeps hγ
    obtain ⟨δ, hδ, fixed⟩ := same.symm
    exact ⟨n, pos, le, δ, hδ, h.exists_induces_of_side ((hf.pow n).deck_mul hδ)
      ((h.system.preserves hδ).mul (keeps.pow n)) fibre (by simpa [mul_assoc] using fixed)⟩

/-- On a punctured surface, a finite orbit has length at most `T.size ^ 2`. -/
theorem HasFiniteOrbit.exists_period_le (h : T.HasFiniteOrbit f γ) (hf : IsLift T T f) :
    ∃ n, 0 < n ∧ n ≤ T.size * T.size ∧ T.SameCurve γ (f ^ n * γ * (f ^ n)⁻¹) := by
  have crs := isReduction_crs hf
  by_cases mem : γ ∈ T.crs f
  · obtain ⟨n, pos, le, same⟩ := crs.system.exists_period hf crs.preserves mem
    exact ⟨n, pos, le.trans (Nat.le_mul_self _), same⟩
  obtain ⟨Y, c, β, piece, hβ, i⟩ := crs.system.exists_piece_curve h.1 mem fun δ hδ cross => hδ.2 γ h cross.symm
  obtain ⟨n, pos, le, δ, hδ, g, hg, -⟩ := piece.exists_early_return hf crs.preserves
  have returns : T.IsReturnMap f c g := ⟨n, pos, δ, hδ, hg⟩
  have periodic := (crs.types Y c g piece returns).resolve_right
    fun pA => pA.2 β ((piece.hasFiniteOrbit_iff hf returns h.1.mem i hβ).2 h)
  have small : Y.size ≤ T.size := by
    obtain ⟨C, -⟩ := crs.system.exists_cut
    obtain ⟨j, u, ε, hε, hu⟩ := C.exists_of_isPiece piece
    exact (piece.isLift (C.isPiece j) (.of_mem hε) hu).size_eq.trans_le (C.size_le j)
  have same := (piece.sameCurve_iff h.1.mem ((((hf.pow n).deck_mul hδ).pow (Y.order g)).conj_mem h.1.mem) i
    ((hg.pow _).conj i) hβ.apply_ne).1 ⟨_, periodic.pow_order_mem, rfl⟩
  refine ⟨n * Y.order g, Nat.mul_pos pos periodic.order_pos,
    Nat.mul_le_mul le ((periodic.order_le (piece.isLift_of_isReturnMap hf returns)).trans small),
    same.trans (.symm ⟨_, (hf.pow n).pow_mul_inv_mem (f' := δ * f ^ n) (by simpa using hδ) (Y.order g), ?_⟩)⟩
  simp [pow_mul, mul_assoc]

/-- On a closed surface, a finite orbit of a class of infinite order has length at most `T.size ^ 3`. -/
theorem ClosedFiniteOrbit.exists_period_le [T.IsClosed] (h : T.ClosedFiniteOrbit f x) (hf : IsLift T T f)
    (infinite : ¬ T.ClosedPeriodic f) :
      ∃ n, 0 < n ∧ n ≤ T.size * (T.size * T.size) ∧ x.SameCurve ((T.act f ^ n) x) := by
  obtain ⟨z, hz⟩ := closedCrs_nonempty hf infinite h
  obtain ⟨k, pos, le, p, hp, eq⟩ := exists_period_of_mem_closedCrs hf hz
  obtain ⟨φ, hφ, -, e⟩ := mem_mod_iff.1 (mul_mem (pi_le_mod (inv_mem hp)) (pow_mem (act_mem_mod hf) k))
  have power : T.IsClosedPower φ f := ⟨hφ, k, pos, _, inv_mem hp, e⟩
  obtain ⟨γ, hγ, avoids, rfl⟩ := z.isArc.exists_avoids (x := x) fun y hy cross =>
    ((isWallSystem_closedCrs hf).walls_subset hz (by simpa using hy)).2 x h (Linked.symm cross)
  obtain ⟨n, pos', le', same⟩ := (z.isArc.hasFiniteOrbit_of_avoids hφ (by simp [e, eq]) hγ avoids
    ((power.closedFiniteOrbit_iff hf).2 h)).exists_period_le hφ
  obtain ⟨q, hq, e'⟩ := exists_pi_mul_pow (pow_mem (act_mem_mod hf) k) (inv_mem hp) n
  exact ⟨k * n, Nat.mul_pos pos pos', Nat.mul_le_mul le le',
    (same.axis_pow hγ hφ).trans (.symm ⟨q, hq, by rw [e, e', pow_mul]; rfl⟩)⟩

end Triangulation

end MappingClasses
