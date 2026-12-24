import WorstCaseEquivalence.Lattice.Integrality
import WorstCaseEquivalence.Background.Threshold

/-!
# A subspace that imposes few equations has a small part

In the paper, a subspace of dimension `κ` in an irreducible module of dimension `r` imposes `κ (r - κ)` equations. If these are
too few for Proposition 7.4, then `κ` or `r - κ` is at most `κ₀`.

Here the subspace is the image of a projection `P` in the group ring, and the fraction `κ / r` that it takes up, its *share*, may
differ from one irreducible module to the next. These shares are the eigenvalues of the class average of `P`. So we can cut out
the modules in which the share has one value, without finding the modules themselves, and the paper's count holds there.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Equiv Matrix Module

variable {n : ℕ} {F : Type} [Field F] {G : Subgroup (Perm (Fin n))} {g : Perm (Fin n)} {E P z ε : Square F n} {ρ : F}

/-! ## The part of a code, or of its dual, that a central idempotent cuts out -/

/-- The image of `D` under `ε`, or the corresponding part of the dual code. -/
def partOf (ε : Square F n) (dual : Bool) (D : LinearCode F (Fin n)) : LinearCode F (Fin n) :=
  cond dual (D.perp.map εᵀ.mulVecLin) (D.map ε.mulVecLin)

private theorem smul_eq_map (g : Perm (Fin n)) (D : LinearCode F (Fin n)) : g • D = D.map (permMatrix F g).mulVecLin := by
  refine Submodule.ext fun x => ⟨fun h => ⟨x ∘ g, h, by simp [permMatrix_mulVec]⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa [mem_smul_code, permMatrix_mulVec, Function.comp_def] using hx

private theorem smul_perp (g : Perm (Fin n)) (D : LinearCode F (Fin n)) : g • D.perp = (g • D).perp := by
  ext x
  rw [smul_eq_map g D]
  have dot (v) : v ⬝ᵥ x ∘ g = (permMatrix F g).mulVecLin v ⬝ᵥ x := Fintype.sum_equiv g _ _ (by simp [permMatrix_mulVec])
  exact ⟨fun h _ ⟨v, hv, eq⟩ => eq ▸ (dot v).symm.trans (h v hv), fun h v hv => (dot v).trans (h _ ⟨v, hv, rfl⟩)⟩

/-- The part is permuted along with the code. -/
theorem smul_partOf (comm : ∀ g ∈ G, permMatrix F g * ε = ε * permMatrix F g) (hg : g ∈ G) (dual : Bool)
    (D : LinearCode F (Fin n)) : g • partOf ε dual D = partOf ε dual (g • D) := by
  have map {X : Square F n} (h : permMatrix F g * X = X * permMatrix F g) (D : LinearCode F (Fin n)) :
      g • D.map X.mulVecLin = (g • D).map X.mulVecLin := by
    simp only [smul_eq_map, ← Submodule.map_comp, ← mulVecLin_mul, h]
  cases dual
  · exact map (comm g hg) D
  · exact (map (by simpa [permMatrix_transpose] using congrArg transpose (comm _ (G.inv_mem hg)).symm) _).trans
      (congrArg _ (smul_perp g D))

variable (G P) in
/-- Within the image of `ε`, no element of `G` leads out of the image of `P`. -/
private def Sealed (ε : Square F n) : Prop := ∀ g ∈ G, (1 - P) * permMatrix F g * P * ε = 0

private theorem leak_mem (hP : P ∈ groupAlgebra F G) (hg : g ∈ G) : (1 - P) * permMatrix F g * P ∈ groupAlgebra F G :=
  mul_mem (mul_mem (sub_mem (one_mem _) hP) (groupAlgebra.perm_mem hg)) hP

private theorem fixes_of_sealed (hP : P ∈ groupAlgebra F G) (hε : IsCentral G ε) (h : Sealed G P ε) :
    Fixes G ((LinearMap.range P.mulVecLin).map ε.mulVecLin) := by
  have maps (g) (hg : g ∈ G) : ∀ x ∈ (LinearMap.range P.mulVecLin).map ε.mulVecLin,
      permMatrix F g *ᵥ x ∈ (LinearMap.range P.mulVecLin).map ε.mulVecLin := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    have := h g hg
    rw [hε.commute (leak_mem hP hg), sub_mul, sub_mul, mul_sub, one_mul, sub_eq_zero] at this
    refine ⟨_, ⟨permMatrix F g *ᵥ (P *ᵥ v), rfl⟩, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, hε.comm g hg] at this ⊢
    rw [this]
  refine fun g hg => Submodule.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · simpa [permMatrix_mulVec, -Submodule.mem_map] using maps g hg _ (mem_smul_code.1 hx)
  · exact mem_smul_code.2 (by simpa only [permMatrix_mulVec, inv_inv, Function.comp_def] using maps _ (G.inv_mem hg) x hx)

private theorem sealed_of_fixes (hP : P ∈ groupAlgebra F G) (idem : P * P = P) (hε : IsCentral G ε) {dual : Bool}
    (h : Fixes G (partOf ε dual (LinearMap.range P.mulVecLin))) : Sealed G P ε := fun g hg => by
  have orthogonal : (1 - P) * ε * P = 0 := by
    rw [hε.commute (sub_mem (one_mem _) hP), mul_assoc, sub_mul, idem, one_mul, sub_self, mul_zero]
  have stays {V : LinearCode F (Fin n)} {X : Square F n} (h : Fixes G (V.map X.mulVecLin)) {g v} (hg : g ∈ G) (hv : v ∈ V) :
      ∃ u ∈ V, X.mulVecLin u = permMatrix F g *ᵥ (X *ᵥ v) :=
    ((smul_eq_map g _).symm.trans (h g hg)).le (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hv))
  cases dual <;> simp only [partOf, Bool.cond_true, Bool.cond_false] at h
  · refine ext_iff_mulVec.2 fun v => ?_
    obtain ⟨_, ⟨u, rfl⟩, eq⟩ := stays h hg (LinearMap.mem_range_self _ v)
    rw [mulVecLin_apply, mulVecLin_apply, mulVecLin_apply] at eq
    rw [mul_assoc, hε.commute hP, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← eq, mulVec_mulVec, mulVec_mulVec,
      orthogonal, zero_mulVec, zero_mulVec]
  · refine transpose_injective (ext_iff_mulVec.2 fun v => ?_)
    have check : (1 - P)ᵀ *ᵥ v ∈ (LinearMap.range P.mulVecLin).perp := by
      rw [Submodule.perp_range_mulVecLin, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← transpose_mul]
      simp [sub_mul, idem]
    obtain ⟨u, hu, eq⟩ := stays h (G.inv_mem hg) check
    have hu : Pᵀ *ᵥ u = 0 := (Submodule.perp_range_mulVecLin P).le hu
    have : Pᵀ *ᵥ εᵀ.mulVecLin u = 0 := by
      rw [mulVecLin_apply, mulVec_mulVec, hε.transpose.commute (groupAlgebra.transpose_mem hP), ← mulVec_mulVec, hu, mulVec_zero]
    rw [hε.commute (leak_mem hP hg), transpose_zero, zero_mulVec, ← this, eq]
    simp only [mulVecLin_apply, mulVec_mulVec, transpose_mul, permMatrix_transpose, mul_assoc,
      hε.transpose.commute (groupAlgebra.transpose_mem (sub_mem (one_mem _) hP))]

private theorem exists_not_sealed (hE : IsCentral G E) (idem : E * E = E) :
    ¬Sealed G P E → ∃ ε, IsComponent G ε ∧ E * ε = ε ∧ ¬Sealed G P ε := by
  refine hE.idempotent_induction (p := fun E => ¬Sealed G P E → ∃ ε, IsComponent G ε ∧ E * ε = ε ∧ ¬Sealed G P ε)
    (fun h => (h fun _ _ => mul_zero _).elim) (fun E hE h => ⟨E, hE, hE.idem, h⟩) ?_ idem
  intro E E' hE hE' _ _ orthogonal ih ih' h
  by_cases first : Sealed G P E
  · obtain ⟨ε, hε, le, leaks⟩ := ih' fun second => h fun g hg => by rw [mul_add, first g hg, second g hg, add_zero]
    exact ⟨ε, hε, by rw [add_mul, le, ← le, ← mul_assoc, orthogonal, zero_mul, zero_add], leaks⟩
  · obtain ⟨ε, hε, le, leaks⟩ := ih first
    exact ⟨ε, hε, by rw [add_mul, le, ← le, ← mul_assoc, hE.commute hE'.mem, orthogonal, zero_mul, add_zero], leaks⟩

/-! ## The modules in which the share is `ρ` -/

variable (G) in
/-- The projection onto those irreducible modules in the image of `E` of which `P` keeps the share `ρ`. -/
def shareProjection (E P : Square F n) (ρ : F) : Square F n :=
  classAverage G (E * kernelProjection (classAverage G P - ρ • 1))

/-- Averaging any projection onto the kernel of a central element gives a central one. -/
private theorem classAverage_kernelProjection (hF : CharAbove F n) (hz : IsCentral G z) :
    IsCentral G (classAverage G (kernelProjection z)) ∧ z * classAverage G (kernelProjection z) = 0 ∧
      ∀ X : Square F n, z * X = 0 → classAverage G (kernelProjection z) * X = X := by
  obtain ⟨Y, hY, inverse⟩ := hF.exists_mul_mul_eq hz.mem
  have kills : z * classAverage G (kernelProjection z) = 0 := by
    rw [hz.mul_classAverage, mul_kernelProjection, ← classAverageMap_apply, map_zero]
  have keeps (X : Square F n) (h : z * X = 0) : classAverage G (kernelProjection z) * X = X := by
    refine (groupAverage.mul_right ..).trans (groupAverage.eq_const hF fun g hg => ?_)
    have : kernelProjection z * (permMatrix F g * X) = permMatrix F g * X := ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec, kernelProjection_mulVec]
      rw [mulVec_mulVec, ← mul_assoc, ← hz.comm g hg, mul_assoc, h, mul_zero, zero_mulVec]
    rw [mul_assoc, mul_assoc, this, ← mul_assoc, permMatrix_inv_mul, one_mul]
  have comm (g) (hg : g ∈ G) := classAverage_comm (kernelProjection z) hg
  have mem : 1 - Y * z ∈ groupAlgebra F G := sub_mem (one_mem _) (mul_mem hY hz.mem)
  have eq := keeps (1 - Y * z) (by rw [mul_sub, ← mul_assoc, inverse, mul_one, sub_self])
  rw [← groupAlgebra.commute comm mem, sub_mul, mul_assoc, kills, mul_zero, one_mul, sub_zero] at eq
  exact ⟨⟨eq ▸ mem, comm⟩, kills, keeps⟩

/-- If `G` does not fix the image of `P`, then it does not in the modules with some one share `i / j`. -/
private theorem exists_share (hF : CharAbove F n) (hE : IsCentral G E) (idemE : E * E = E) (hP : P ∈ groupAlgebra F G)
    (idem : P * P = P) (leaks : ¬Sealed G P E) : ∃ (i j : Fin (n + 1)) (ε : Square F n), shareProjection G E P (i.1 / j.1) = ε ∧
      IsCentral G ε ∧ ε * ε = ε ∧ E * ε = ε ∧ classAverage G P * ε = (i.1 / j.1 : F) • ε ∧ ¬Sealed G P ε := by
  obtain ⟨ε, hε, le, leaks⟩ := exists_not_sealed hE idemE leaks
  have share := hε.mul_classAverage_of_idem hF hP idem
  rw [← hε.commute (isCentral_classAverage hP).mem, trace_eq_rank_of_mul_self hε.idem, trace_eq_rank_of_mul_self (A := ε * P)
    (by rw [mul_assoc, ← mul_assoc P, hε.commute hP, mul_assoc, idem, ← mul_assoc, hε.idem])] at share
  refine ⟨⟨(ε * P).rank, Nat.lt_succ_of_le (rank_le_width _)⟩, ⟨ε.rank, Nat.lt_succ_of_le (rank_le_width _)⟩, _,
    (hE.mul_classAverage _).symm, ?_⟩
  dsimp only
  generalize ((ε * P).rank / ε.rank : F) = ρ at share ⊢
  obtain ⟨central, kills, keeps⟩ := classAverage_kernelProjection hF ((isCentral_classAverage hP).sub (IsCentral.one.smul ρ))
  generalize classAverage G (kernelProjection (classAverage G P - ρ • 1)) = κ at *
  simp only [sub_mul, sub_eq_zero, Matrix.smul_mul, one_mul] at kills keeps
  refine ⟨hE.mul central, ?_, by rw [← mul_assoc, idemE], ?_, fun h => leaks fun g hg => ?_⟩
  · rw [mul_assoc, ← mul_assoc κ, hE.commute central.mem, mul_assoc, keeps κ kills, ← mul_assoc, idemE]
  · rw [central.commute hE.mem, ← mul_assoc, kills, Matrix.smul_mul]
  · rw [← le, ← keeps ε share, ← mul_assoc E, ← mul_assoc, h g hg, zero_mul]

/-! ## Counting the equations -/

variable {q : ℕ} [Fact q.Prime] {E : Square ℚ n} {P ε : Square (𝔽 q) n} {ρ : 𝔽 q}

/-- **The count `κ (r - κ)`.** If `P` keeps the same share of all modules in the image of `ε`, altogether `a` dimensions out
of `a + b`, then it imposes at least `d a b / (n (a + b))` equations on a component of dimension `d`. The exact number is found
modulo `q`, as a trace, and `q` is so large that this determines it. -/
theorem le_finrank_equations (hE : IsComponent G E) (hq : n ^ 34 < q) (hP : P ∈ groupAlgebra (𝔽 q) G) (idem : P * P = P)
    (hε : IsCentral G ε) (idemε : ε * ε = ε) (le : reduce q E * ε = ε) (share : classAverage G P * ε = ρ • ε) :
    finrank ℚ (component G E) * ((ε * P).rank * (ε * (1 - P)).rank) ≤
      finrank (𝔽 q) ((equations G (LinearMap.range P.mulVecLin) (LinearMap.range P.mulVecLin)).map
        (LinearMap.mulLeft (𝔽 q) (reduce q E))) * (n * ((ε * P).rank + (ε * (1 - P)).rank)) := by
  have lt : n < q := (Nat.le_self_pow (by decide) n).trans_lt hq
  have hF : CharAbove (𝔽 q) n := charAbove_of_lt lt
  have hP' : 1 - P ∈ groupAlgebra (𝔽 q) G := sub_mem (one_mem _) hP
  have product {X} (hX : X ∈ groupAlgebra (𝔽 q) G) (Y) : ε * X * (ε * Y) = ε * (X * Y) := by
    rw [mul_assoc, ← mul_assoc X, hε.commute hX, mul_assoc, ← mul_assoc, idemε]
  -- The equations that we count are the matrices `ε P X (1 - P)`.
  let U := (groupAlgebra (𝔽 q) G).toSubmodule.map (sandwich (ε * P) (1 - P))
  have mem : ∀ Y ∈ U, Y ∈ groupAlgebra (𝔽 q) G ∧ reduce q E * Y = Y ∧ ε * P * Y * (1 - P) = Y := by
    rintro _ ⟨X, (hX : X ∈ groupAlgebra (𝔽 q) G), rfl⟩
    refine ⟨mul_mem (mul_mem (mul_mem hε.mem hP) hX) hP', by simp [← mul_assoc, le], ?_⟩
    rw [sandwich_apply, ← mul_assoc, ← mul_assoc, product hP, idem, mul_assoc _ (1 - P), IsIdempotentElem.one_sub idem]
  have subset : U ≤ (equations G (LinearMap.range P.mulVecLin) (LinearMap.range P.mulVecLin)).map
      (LinearMap.mulLeft (𝔽 q) (reduce q E)) := fun Y hY => by
    obtain ⟨mem, fixed, eq⟩ := mem Y hY
    refine ⟨Y, ⟨mem, fun x => ⟨(ε * Y * (1 - P)) *ᵥ x, ?_⟩, ?_⟩, fixed⟩
    · simp only [mulVecLin_apply, mulVec_mulVec, ← mul_assoc, hε.commute hP, eq]
    · rintro _ ⟨x, rfl⟩
      rw [← eq, mulVecLin_apply, mulVec_mulVec, mul_assoc, sub_mul, idem]
      simp
  -- The frame gives a multiple of a projection onto them, whose trace we compute.
  have count := trace_of_projection (U := U) (c := E.rank)
    (φ := (finrank ℚ (component G E) : 𝔽 q) • sandwich (ε * P) (1 - P) ∘ₗ frameOperator G (reduce q E))
    (fun X => U.smul_mem _ ⟨_, let ⟨Y, hY, eq⟩ := frameOperator_mem (G := G) (reduce q E) X
      eq ▸ (groupAlgebra (𝔽 q) G).mul_mem (hE.isCentral_reduce hE.idem lt).mem hY, rfl⟩) fun Y hY => by
      obtain ⟨mem, fixed, eq⟩ := mem Y hY
      rw [LinearMap.smul_apply, LinearMap.comp_apply, ← map_smul, hE.tight_frame_reduce lt mem, map_smul, fixed,
        sandwich_apply, eq]
  have trace : LinearMap.trace (𝔽 q) _ (sandwich (ε * P) (1 - P) ∘ₗ frameOperator G (reduce q E)) = ρ * (ε * (1 - P)).trace := by
    rw [trace_comp_frameOperator, ← smul_eq_mul ρ, ← trace_smul, ← Matrix.smul_mul, ← share,
      hε.commute (isCentral_classAverage hP).mem, hε.mul_classAverage, classAverage, groupAverage.mul_right, groupAverage.trace]
    refine groupAverage.congr fun g _ => ?_
    rw [sandwich_apply, trace_mul_comm, ← mul_assoc (ε * P),
      (hE.isCentral_reduce hE.idem lt).commute (mul_mem hε.mem hP), ← mul_assoc _ ε, le]
    simp only [mul_assoc]
  have ratio : (ε * P).trace = ρ * ((ε * P).trace + (ε * (1 - P)).trace) := by
    rw [← trace_add, ← mul_add, add_sub_cancel, mul_one, ← hε.trace_mul_classAverage hF, trace_mul_comm, share, trace_smul,
      smul_eq_mul]
  rw [map_smul, trace, smul_eq_mul] at count
  rw [trace_eq_rank_of_mul_self (A := ε * (1 - P)) (by rw [product hP', IsIdempotentElem.one_sub idem])] at count ratio
  rw [trace_eq_rank_of_mul_self (by rw [product hP, idem])] at ratio
  have total : (ε * P).rank + (ε * (1 - P)).rank ≤ n := by
    simpa using rank_add_rank_le_card_of_mul_eq_zero (A := ε * P) (B := ε * (1 - P)) (by rw [product hP]; simp [mul_sub, idem])
  generalize (ε * P).rank = a at *
  generalize (ε * (1 - P)).rank = b at *
  have small {x y z : ℕ} (hx : x ≤ n ^ 2) (hy : y ≤ n) (hz : z ≤ n) : x * (y * z) < q := by
    refine ((Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)).trans ?_).trans_lt hq
    rw [show n ^ 34 = n ^ 2 * (n * n ^ 31) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) n))
  have equal : finrank ℚ (component G E) * (a * b) = finrank (𝔽 q) U * (E.rank * (a + b)) := by
    refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff ..).1 ?_) (small (finrank_le_sq _) (by omega) (by omega))
      (small (finrank_le_sq _) (rank_le_width _) total)
    show ((_ : ℕ) : 𝔽 q) = (_ : ℕ)
    push_cast
    linear_combination ((a : 𝔽 q) + b) * count + (finrank ℚ (component G E) : 𝔽 q) * b * ratio
  exact equal.trans_le (Nat.mul_le_mul (Submodule.finrank_mono subset) (Nat.mul_le_mul_right _ (rank_le_width _)))

/-- **Few equations give a small part.** If `G` does not fix a summand in the component `E`, and the summand does not constrain
the component, then some part of it or of its dual has dimension at most `κ₀` and is not fixed either. -/
theorem exists_small_part (hE : IsComponent G E) (hq : n ^ 34 < q) (hP : P ∈ groupAlgebra (𝔽 q) G) (idem : P * P = P)
    {D : LinearCode (𝔽 q) (Fin n)} (range : LinearMap.range P.mulVecLin = D) (moved : ¬Fixes G (D.map (reduce q E).mulVecLin))
    (few : ¬Constrains G D E) : ∃ (i j : Fin (n + 1)) (dual : Bool),
      (partOf (shareProjection G (reduce q E) P (i.1 / j.1)) dual D).dim ≤ κ₀ n q ∧
      ¬Fixes G (partOf (shareProjection G (reduce q E) P (i.1 / j.1)) dual D) := by
  subst range
  have lt : n < q := (Nat.le_self_pow (by decide) n).trans_lt hq
  have prime : q.Prime := Fact.out
  have central := hE.isCentral_reduce hE.idem lt
  obtain ⟨i, j, ε, eq, hε, idemε, le, share, leaks⟩ :=
    exists_share (charAbove_of_lt lt) central (hE.reduce_idem hE.idem lt) hP idem (mt (fixes_of_sealed hP central) moved)
  suffices ∃ dual, (partOf ε dual (LinearMap.range P.mulVecLin)).dim ≤ κ₀ n q from
    ⟨i, j, eq ▸ this.imp fun _ small => ⟨small, mt (sealed_of_fixes hP idem hε) leaks⟩⟩
  have dim : (partOf ε false (LinearMap.range P.mulVecLin)).dim ≤ (ε * P).rank :=
    Submodule.finrank_mono (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, (mulVec_mulVec x ε P).symm⟩)
  have codim : (partOf ε true (LinearMap.range P.mulVecLin)).dim ≤ (ε * (1 - P)).rank := by
    rw [← rank_transpose, ← hε.commute (sub_mem (one_mem _) hP)]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx : Pᵀ *ᵥ x = 0 := (Submodule.perp_range_mulVecLin P).le hx
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply, transpose_mul, ← mulVec_mulVec, transpose_sub, sub_mulVec, hx, transpose_one, one_mulVec, sub_zero]
    rfl
  have count := le_finrank_equations hE hq hP idem hε idemε le share
  have pos : finrank ℚ (component G E) ≠ 0 := fun h => hE.finrank_ne_zero charAbove_rat (by rw [h, Nat.cast_zero])
  rw [Constrains, not_lt] at few
  have threshold {a b c d : ℕ} (le : a ≤ b) (pos : d ≠ 0) (count : d * (a * b) ≤ c * (n * (a + b))) (few : q ^ c ≤ (n ^ 17) ^ d) :
      a ≤ κ₀ n q := by
    rcases a.eq_zero_or_pos with rfl | ha
    · exact Nat.zero_le _
    have : a * d ≤ c * (2 * n) :=
      Nat.le_of_mul_le_mul_right (by nlinarith only [count, Nat.mul_le_mul_left (c * n) le]) (ha.trans_le le)
    refine (le_κ₀_iff prime.one_lt).2 ((Nat.pow_le_pow_iff_left pos).1 ?_)
    calc (q ^ a) ^ d ≤ (q ^ c) ^ (2 * n) := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right prime.pos this
      _ ≤ ((n ^ 17) ^ d) ^ (2 * n) := Nat.pow_le_pow_left few _
      _ = (n ^ (34 * n)) ^ d := by ring
  rcases le_total (ε * P).rank (ε * (1 - P)).rank with h | h
  · exact ⟨false, dim.trans (threshold h pos count few)⟩
  · exact ⟨true, codim.trans (threshold h pos (by rwa [mul_comm _ (ε * P).rank, add_comm]) few)⟩

end WorstCaseEquivalence
