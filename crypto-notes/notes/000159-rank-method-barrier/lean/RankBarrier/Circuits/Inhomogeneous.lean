import RankBarrier.Amplification
import RankBarrier.Circuits.Sharing

/-!
# Targets that are not homogeneous

Polynomials of degree at most `d` reduce to forms: adjoin one variable, and later set it to 1. This substitution is a
linear surjection, so it keeps the rank ratio, and it costs no gates.
-/

noncomputable section

namespace RankBarrier

open MvPolynomial

variable {F : Type} [Field F] {n d : ℕ}

/-- Substituting for the inputs of a circuit substitutes in all its values. -/
theorem Derives.substitute {A B T : Type} [Ring A] [Algebra F A] [Ring B] [Algebra F B] [Grades T] {s : ℕ}
    {S S' : Set (T × A)} (h : Derives F s S S') (φ : A →ₐ[F] B) :
    Derives F s (Prod.map id φ '' S) (Prod.map id φ '' S') := by
  induction h with
  | done sub => exact done (Set.image_mono sub)
  | @gate _ S _ _ one _ ih =>
    rw [Set.image_insert_eq] at ih
    refine gate ?_ ih
    have mem {t : T} {f : A} (h : (t, f) ∈ S) : (t, φ f) ∈ Prod.map id φ '' S := ⟨_, h, rfl⟩
    cases one with
    | zero t => simpa using OneGate.zero t
    | add hf hg => simpa using OneGate.add (mem hf) (mem hg)
    | smul c hf => simpa using OneGate.smul c (mem hf)
    | mul hf hg joins => simpa using OneGate.mul (mem hf) (mem hg) joins

/-- Set the first of `n + 1` variables to 1. -/
def dehomogenize : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin n) F := bind₁ (Fin.cases 1 X)

theorem totalDegree_dehomogenize_le {f : MvPolynomial (Fin (n + 1)) F} (h : f ∈ forms (n + 1) d F) :
    totalDegree (dehomogenize f) ≤ d :=
  (totalDegree_bind₁_le (e := 1) (Fin.cases (by simp) (by simp)) f).trans (by simpa using IsHomogeneous.totalDegree_le h)

theorem exists_dehomogenize_eq {f : MvPolynomial (Fin n) F} (h : totalDegree f ≤ d) :
    ∃ g ∈ forms (n + 1) d F, dehomogenize g = f := by
  refine ⟨∑ e ∈ Finset.range (d + 1), X 0 ^ (d - e) * rename Fin.succ (homogeneousComponent e f),
    IsHomogeneous.sum _ _ _ fun e he => ?_, ?_⟩
  · have := ((isHomogeneous_X F (0 : Fin (n + 1))).pow (d - e)).mul
      ((homogeneousComponent_isHomogeneous e f).rename_isHomogeneous (f := Fin.succ))
    rwa [one_mul, Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 he)] at this
  · simpa [dehomogenize, bind₁_rename, Function.comp_def] using sum_homogeneousComponent_of_le h

theorem Derives.hasCircuit_dehomogenize {s : ℕ} {f : MvPolynomial (Fin (n + 1)) F}
    (h : Derives F s (Set.range fun i => (1, X i)) {(d, f)}) : HasCircuit s (dehomogenize f) := by
  have h := h.substitute dehomogenize
  rw [Set.image_singleton] at h
  obtain ⟨C, -, size, output, -⟩ := h.exists_circuit X (fun _ => 1) <| Set.forall_mem_image.2 <| Set.forall_mem_range.2 <|
    Fin.cases (.inr ⟨1, by simp [dehomogenize]⟩) fun i => .inl ⟨i, by simp [dehomogenize]⟩
  exact ⟨C, Nat.cast_le.2 size, output⟩

/-- Theorem 6.1(a) for all polynomials of degree at most `d`. -/
theorem all_polynomials : Statements.AllPolynomials := by
  refine ⟨24 * 10 ^ 11, fun F _ _ n d a δ h => ?_⟩
  have hd := one_le_two.trans h.two_le_d
  have hκ := four_le_kappa (F := F) h.a_pos h.δ_pos h.δ_lt_one
  refine IsEasyCone.barrier (X := dehomogenize.toLinearMap '' circuitCone (n + 1) d F) (v := 3)
    { subspace := ⟨restrictTotalDegree (Fin n) F d, inferInstance, Set.ext fun _ => (mem_restrictTotalDegree ..).symm⟩
      isCone := (isCone_circuitCone hd).image _
      subset := Set.image_subset_iff.2 fun _ hf => totalDegree_dehomogenize_le (circuitCone_subset hd hf)
      one_le := by norm_num
      ratio := ((rankRatio_circuitCone hd).image _).mono subset_rfl (fun _ => exists_dehomogenize_eq) le_rfl
      easy := fun f hf => ?_ } h.a_pos h.δ_pos h.δ_lt_one
  obtain ⟨g, hg, rfl⟩ := (image_sums _).superset hf
  obtain ⟨s, size, derives⟩ := derives_of_mem_sums_circuitCone n.succ_pos hd (by linarith) hg
  have hn : (n.succ : ℝ) ≤ 2 * n := by exact_mod_cast (by have := h.n_pos; omega : n.succ ≤ 2 * n)
  refine derives.hasCircuit_dehomogenize.mono (size.trans ?_)
  calc _ ≤ 10 ^ 11 * (kappa F a δ * 3) * (2 * n) ^ 3 * d ^ 5 := by gcongr
    _ = _ := by push_cast; ring

end RankBarrier
