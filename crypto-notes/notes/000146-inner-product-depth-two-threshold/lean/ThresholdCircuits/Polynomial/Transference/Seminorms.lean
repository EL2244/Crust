import Mathlib

/-!
# Seminorms and their dual balls

A functional on `ℝ ^ m` is written as a vector, which acts by the dot product. A seminorm in dimension `m + 1` restricts
to the hyperplane where the first coordinate is zero. Here are the facts that lead back from the hyperplane to the whole
space.
-/

noncomputable section

namespace ThresholdCircuits.Transference

open Matrix

variable {ι : Type} {m : ℕ} {r s : ℝ}

/-- An integer vector, as a real vector. -/
def toReal (z : ι → ℤ) : ι → ℝ := fun i => z i

@[simp] theorem toReal_apply (z : ι → ℤ) (i : ι) : toReal z i = z i := rfl

@[simp] theorem toReal_zero : toReal (0 : ι → ℤ) = 0 := funext fun _ => Int.cast_zero

@[simp] theorem toReal_cons (k : ℤ) (z : Fin m → ℤ) : toReal (vecCons k z) = vecCons (k : ℝ) (toReal z) :=
  Fin.comp_cons ..

/-! ## The distance from a subspace -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] {ν : Seminorm ℝ E} {L : Submodule ℝ E} {x u : E}

/-- The distance from `L`, which is the norm in the quotient by `L`. -/
def modulo (ν : Seminorm ℝ E) (L : Submodule ℝ E) : Seminorm ℝ E :=
  letI := ν.toSeminormedAddCommGroup
  letI : NormedSpace ℝ E := ⟨fun t x => (map_smul_eq_mul ν t x).le⟩
  (normSeminorm ℝ (E ⧸ L)).comp L.mkQ

theorem modulo_lt_iff : modulo ν L x < r ↔ ∃ u ∈ L, ν (x - u) < r := by
  let := ν.toSeminormedAddCommGroup
  refine (QuotientAddGroup.norm_lt_iff (S := L.toAddSubgroup)).trans ⟨fun ⟨y, e, h⟩ => ?_, fun ⟨u, hu, h⟩ => ?_⟩
  · exact ⟨x - y, (Submodule.Quotient.eq L).1 e.symm, by rwa [sub_sub_cancel]⟩
  · exact ⟨x - u, (Submodule.Quotient.eq L).2 (by simpa), h⟩

theorem modulo_le (hu : u ∈ L) : modulo ν L x ≤ ν (x - u) := le_of_forall_gt fun _ h => modulo_lt_iff.2 ⟨u, hu, h⟩

end

/-! ## Dual balls -/

section
variable [Fintype ι] {ν : Seminorm ℝ (ι → ℝ)} {F G : ι → ℝ}

/-- The functionals of norm at most `s`. -/
def dualBall (ν : Seminorm ℝ (ι → ℝ)) (s : ℝ) : Set (ι → ℝ) := {F | ∀ x, |F ⬝ᵥ x| ≤ s * ν x}

theorem dualBall_mono (le : r ≤ s) : dualBall ν r ⊆ dualBall ν s := fun _ h x => (h x).trans (by gcongr)

theorem add_mem_dualBall (hF : F ∈ dualBall ν r) (hG : G ∈ dualBall ν s) : F + G ∈ dualBall ν (r + s) := fun x => by
  grw [add_dotProduct, abs_add_le, hF x, hG x, add_mul]

theorem smul_mem_dualBall (hF : F ∈ dualBall ν s) (t : ℝ) : t • F ∈ dualBall ν (|t| * s) := fun x => by
  grw [smul_dotProduct, smul_eq_mul, abs_mul, hF x, mul_assoc]

theorem convex_dualBall : Convex ℝ (dualBall ν s) := fun F hF G hG a b ha hb sum => by
  simpa [abs_of_nonneg, ha, hb, ← add_mul, sum] using add_mem_dualBall (smul_mem_dualBall hF a) (smul_mem_dualBall hG b)

end

/-! ## A hyperplane -/

/-- The seminorm on the hyperplane where the first coordinate is zero. -/
def restrict (ν : Seminorm ℝ (Fin (m + 1) → ℝ)) : Seminorm ℝ (Fin m → ℝ) := ν.comp (.vecCons 0 .id)

variable {ν : Seminorm ℝ (Fin (m + 1) → ℝ)}

@[simp] theorem restrict_apply (x : Fin m → ℝ) : restrict ν x = ν (vecCons 0 x) := rfl

/-- By the Hahn–Banach theorem, a functional on the hyperplane extends with the same norm. -/
theorem exists_cons_mem_dualBall {F : Fin m → ℝ} (hs : 0 ≤ s) (hF : F ∈ dualBall (restrict ν) s) :
    ∃ a, vecCons a F ∈ dualBall ν s := by
  lift s to NNReal using hs
  let H : Submodule ℝ (Fin (m + 1) → ℝ) := (LinearMap.vecCons 0 .id).range
  obtain ⟨g, agrees, bounded⟩ := Module.Dual.exists_extension_of_le_seminorm_real H
    ((dotProductBilin ℝ ℝ (vecCons 0 F)).domRestrict H) (p := s • ν) <| by
      rintro ⟨_, x, rfl⟩
      simpa [NNReal.smul_def] using le_of_abs_le (hF x)
  refine ⟨g (vecCons 1 0), Fin.consCases fun t x => (congrArg abs ?_).trans_le (bounded _)⟩
  have tail : g (vecCons 0 x) = F ⬝ᵥ x := by simpa using agrees ⟨_, x, rfl⟩
  calc _ = g (t • vecCons 1 0 + vecCons 0 x) := by
        rw [map_add, map_smul, tail, smul_eq_mul, mul_comm]; exact cons_dotProduct_cons ..
    _ = g (vecCons t x) := by simp

/-- Let `u` be the distance between the hyperplanes where the first coordinate is `0` and `1`. Then a vector of norm
about `u` leads from one to the other, and the first coordinate has dual norm `1 / u`. -/
theorem exists_spacing (ν : Seminorm ℝ (Fin (m + 1) → ℝ)) :
    ∃ u ≥ 0, (∀ r > u, ∃ b, ν (vecCons 1 b) < r) ∧ vecCons u 0 ∈ dualBall ν 1 := by
  let u := ⨅ b, ν (vecCons 1 b)
  have nonneg : 0 ≤ u := le_ciInf fun _ => apply_nonneg ..
  have bound (t x) : |t| * u ≤ ν (vecCons t x) := by
    obtain rfl | ht := eq_or_ne t 0
    · simp
    calc |t| * u ≤ |t| * ν (vecCons 1 (t⁻¹ • x)) := by
          gcongr; exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => apply_nonneg ..⟩ _
      _ = ν (t • vecCons 1 (t⁻¹ • x)) := (map_smul_eq_mul ν t _).symm
      _ = ν (vecCons t x) := by simp [ht]
  exact ⟨u, nonneg, fun _ => exists_lt_of_ciInf_lt, fun x => by
    simpa [abs_of_nonneg nonneg, mul_comm] using bound (vecHead x) (vecTail x)⟩

end ThresholdCircuits.Transference
