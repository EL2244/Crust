import MappingClasses.Closed.Pieces.Glue
import MappingClasses.Gluing.Criterion

/-!
# The criterion for conjugacy on closed surfaces

Section 8.5 says that Lemma 7.7 applies to closed surfaces without change. `Gluing/Criterion` proves it for any group
that is glued from the groups of pieces. To apply it we need that a conjugator restricts to the pieces (`Restrict`), and
that classes of the pieces can be glued (`Glue`). We also deduce from the punctured case that the pieces of the
canonical system are periodic or pseudo-Anosov.
-/

noncomputable section

namespace MappingClasses

open Equiv Triangulation

/-- `D` is the dissection, along the curve system `W`, of the class that `f` induces on the closed surface. It lists the
pieces, the restrictions of the class, the permutation of the ends and the screw numbers. -/
def Dissection.ClosedDissects (D : Dissection) (T : Triangulation) (W : Set T.Circle) (f : Perm Cusp) : Prop :=
  ∃ (_ : T.IsClosed) (hf : IsLift T T f) (C : ClosedCut T W D.piece D.pieceOf D.cusp D.opp), D.Describes C.atlas hf.onPi

variable {D D' : Dissection} {T T' : Triangulation} {W : Set T.Circle} {f f' : Perm Cusp}

theorem Dissection.ClosedDissects.valid (h : D.ClosedDissects T W f) : D.Valid :=
  let ⟨_, _, _, h⟩ := h
  h.valid

private theorem restricts_pow [T.IsClosed] {A : D.Charts T.pi} {i : Fin D.count} {u : Perm Cusp} {b : T.pi}
    {hf : IsLift T T f} (h : A.Restricts A hf.onPi i i u b) (n : ℕ) :
      ∃ b, A.Restricts A (hf.pow n).onPi i i (u ^ n) b := by
  rw [← hf.onPi_iterate]
  induction n with
  | zero => exact ⟨_, .id A i⟩
  | succ n ih =>
    rw [Function.iterate_succ', pow_succ']
    exact ⟨_, h.comp (Ψ := hf.onPi.toMonoidHom) ih.choose_spec⟩

/-- The first-return map of a piece has a power in common with the return map of any lift of a power. -/
theorem Dissection.Describes.exists_common_power [T.IsClosed] {hf : IsLift T T f} {φ u : Perm Cusp} {i : Fin D.count}
    {C : ClosedCut T W D.piece D.pieceOf D.cusp D.opp} (h : D.Describes C.atlas hf.onPi) (power : T.IsClosedPower φ f)
    (returns : T.IsReturnMap φ (C.collapse i) u) :
    ∃ k, 0 < k ∧ Conjugates (D.piece i) (D.piece i) 1 (u ^ D.period i) ((D.firstReturn i).1 ^ k) := by
  have hφ := power.isLift
  obtain ⟨n, hn, δ, hδ, induces⟩ := returns
  obtain ⟨m, hm, p, hp, eq⟩ := power.act_eq
  have hu := (C.exists_restricts_of_induces C (hφ.pow n)).choose_spec.2 i i u ⟨δ, hδ⟩⁻¹ induces
  obtain ⟨_, hg⟩ := h.restricts_iterate i (D.period i)
  rw [D.next_pow_period, hf.onPi_iterate, ← firstReturn] at hg
  obtain ⟨z, hz, e⟩ := exists_pi_mul_pow (pow_mem (act_mem_mod hf) m) hp (n * D.period i)
  have same := (((restricts_pow hg (m * n)).choose_spec.inner (z := ⟨z, hz⟩) fun a => Subtype.ext <| by
    simp only [IsLift.onPi_val, Subgroup.coe_mul, Subgroup.coe_inv, ← pow_mul, act_pow hφ, act_pow hf, eq, e]
    group).unique (restricts_pow hu (D.period i)).choose_spec).2.1
  exact ⟨m * n, Nat.mul_pos hm hn, .one _, by simpa using same⟩

/-- **Fact 6.3(b) on closed surfaces.** The pieces are periodic or pseudo-Anosov, because this is so for a lift of a
power that keeps the puncture on its curve. -/
theorem Dissection.ClosedDissects.types (h : D.ClosedDissects T (T.closedCrs f) f) (i : Fin D.count) :
    (D.piece i).IsPeriodic (D.firstReturn i).1 ∨ (D.piece i).IsPseudoAnosov (D.firstReturn i).1 := by
  obtain ⟨_, hf, C, h⟩ := h
  obtain ⟨φ, power, fixed⟩ := C.point_mem.1.exists_fixes hf
  have hφ := power.isLift
  have system := C.isArc.curvesOver_closedCrs hφ fixed ((Set.ext_iff.1 (power.closedCrs_eq hf) _).2 C.point_mem)
  rw [power.closedCrs_eq hf] at system
  have piece := C.isPiece i
  rw [system] at piece
  have keeps : Preserves φ (T.pushOffs C.arc ∪ T.crs φ) := fun γ =>
    or_congr (C.isArc.preserves_pushOffs_of_act_eq hφ fixed γ) ((isReduction_crs hφ).preserves γ)
  obtain ⟨u, returns⟩ := piece.exists_isReturnMap hφ keeps
  have types := ((isReduction_iff hφ piece.system keeps).2 fun _ => .inr).types _ _ u piece returns
  have hu := piece.isLift_of_isReturnMap hφ returns
  obtain ⟨n, pos, conj⟩ := h.exists_common_power power returns
  refine types.imp (fun ⟨k, hk, mem⟩ => ⟨n * k, by positivity, ?_⟩) fun pA =>
    (isPseudoAnosov_pow (h.valid.isLift_firstReturn i) pos).1
      (((isPseudoAnosov_pow hu (D.period_pos i)).2 pA).conj (hu.pow _) conj)
  rw [pow_mul, conj.pow_mem_iff (hu.pow _), ← pow_mul, mul_comm, pow_mul]
  exact pow_mem mem _

/-- **Lemma 7.7 on closed surfaces.** Two classes are conjugate if and only if their dissections along their canonical
reduction systems match. -/
theorem exists_closedConjugates_iff_matches (h : D.ClosedDissects T (T.closedCrs f) f)
    (h' : D'.ClosedDissects T' (T'.closedCrs f') f') : (∃ ψ, ClosedConjugates T T' ψ f f') ↔ D.Matches D' := by
  obtain ⟨_, hf, C, h⟩ := h
  obtain ⟨_, hf', C', h'⟩ := h'
  constructor
  · rintro ⟨ψ, hψ⟩
    obtain ⟨z, conj⟩ := (hψ.isLift.closedConjugates_iff hf hf').1 hψ
    have image := hψ.circle_mem_closedCrs hf hf'
    exact h.matches_of_conj h' conj (C.exists_restricts C' _ image) (C.exists_restricts_symm C' _ image)
  · rintro ⟨η, matching⟩
    obtain ⟨_, _, _, glue, conj⟩ := h.exists_isGluing h' matching
    obtain ⟨ψ, hψ, seams⟩ := C.exists_isLift_hasSeams C' glue
    exact ⟨ψ, (hψ.closedConjugates_iff hf hf').2 (conj hψ.onPi.toMonoidHom seams)⟩

end MappingClasses
