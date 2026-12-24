import DeterminantPCP.Curve.Conjugates
import DeterminantPCP.Curve.Systematic
import DeterminantPCP.Curve.Truncation

/-!
# The algorithm of Proposition A.1

The torsion points are named by their constant terms, which lie in a field of polynomial size. A test on finitely many
coefficients decides which triples of them are conjugate. This gives the points of the curve and their action, and so
the words that span the code.
-/

noncomputable section

namespace DeterminantPCP.Curve

open PowerSeries Finset Matrix Complexity

section Test

variable {E k : Type} [Field E] [Field k] {M : ℕ} (D : ℕ)

/-- The first coefficients of the series `t ^ i * θ ^ b`, one in each column. -/
def relations (A B C : Matrix (Fin M) (Fin M) E) : Matrix (Fin M × Fin M) (Fin (3 * D + 1) × Fin (D + 1)) E :=
  of fun ij p => (shift E M ^ p.1.val * (A⁻¹ + shift E M * B⁻¹ + shift E M ^ 2 * C⁻¹) ^ p.2.val) ij.1 ij.2

variable [CharP k 2] {ℓ n : ℕ} [Admissible ℓ] {ι : E →+* k}

theorem relations_mulVec {x : Fin 3 → k⟦X⟧} (hx : ∀ i, x i ∈ torsion k ℓ n) {c : Fin 3 → E}
    (hc : ∀ i, ι (c i) = constantCoeff (x i)) (y : Fin (3 * D + 1) × Fin (D + 1) → k) :
    (relations D (torsionMatrix M ℓ n (c 0)) (torsionMatrix M ℓ n (c 1)) (torsionMatrix M ℓ n (c 2))).map ι *ᵥ y = 0 ↔
      t ^ M ∣ ∑ p, y p • (t ^ p.1.val * theta x ^ p.2.val) := by
  have inverse (i) := (represents_torsionMatrix (M := M) ι (hx i) (hc i)).inv
    (or_iff_not_imp_left.2 (isUnit_of_mem_torsion (hx i)))
  have column (p : Fin (3 * D + 1) × Fin (D + 1)) := (Represents.shift.pow p.1.val).mul
    ((((inverse 0).add (Represents.shift.mul (inverse 1))).add ((Represents.shift.pow 2).mul (inverse 2))).pow p.2.val)
  rw [← truncation_eq_zero, map_sum, ← Matrix.ext_iff, funext_iff, Prod.forall]
  refine forall₂_congr fun i j => Eq.congr_left ?_
  simp only [mulVec, dotProduct, Matrix.sum_apply, map_smul, theta, ← (show _ = _ from column _)]
  exact sum_congr rfl fun p _ => mul_comm _ _

end Test

variable {F k : Type} [Field F] [Fintype F] [Coded F] [Field k] [Algebra F k] [CharP k 2] [IsAlgClosed k] {ℓ : ℕ}
  [hℓ : Admissible ℓ] {α : Type} {e : α → Tree}

variable (k) in
/-- **The points and the code of a level are computed in time exponential in the level.** -/
theorem ptime_level (hF : Fintype.card F = ℓ ^ 2) {n : α → ℕ} (hn : PTime e n) (small : PBound e fun a => 2 ^ n a) :
    ∃ N : α → ℕ, PTime e N ∧ (∀ a, N a + 1 = Fintype.card (Point k ℓ (n a + 1))) ∧
      ∀ s : α → ℕ, PTime e s → (∀ a, s a ≤ Module.finrank k (code k ℓ (n a + 1))) →
        ∃ u : ∀ a, Fin (N a + 1) → Fin (s a) → F, PTime e u ∧ ∀ a, IsSquareCode (u a) (4 / (ℓ - 1)) := by
  classical
  have bound (c : ℕ) : PBound e fun a => (ℓ ^ c) ^ (n a + 1) := by
    obtain ⟨j, rfl⟩ := hℓ.power
    exact ((small.mul (.const 2)).pow (j * c)).of_le fun a => le_of_eq (by ring)
  -- The field of the coefficients.
  let m (a : α) := 2 ^ ((n a + 1).log2 + 1)
  have m_le (a) : m a ≤ 2 * (n a + 1) := by
    have := Nat.log2_self_le (n := n a + 1) (by omega)
    simp only [m, pow_succ]
    omega
  have hm : PTime e m := .powNat (.const 2) (by polytime) ((PTime.pbound (by polytime)).of_le m_le)
  have size : PBound e fun a => Fintype.card F ^ m a := (bound 4).of_le fun a => by
    rw [hF, show (ℓ ^ 4) ^ (n a + 1) = (ℓ ^ 2) ^ (2 * (n a + 1)) by ring]
    exact Nat.pow_le_pow_right (by have := ell_bounds ℓ; omega) (m_le a)
  obtain ⟨E⟩ := ComputedExtension.of_small (K := fun _ => F) (.const F) (.const F) hm (fun _ => by positivity) size
  have hE := E.listed (.const F) hm size
  have field := E.pfield
  have ⟨_, _, _, _⟩ := E.pfield
  let ι (a) : E.L a →ₐ[F] k := IsAlgClosed.lift
  have map_iterate (a i) (c : E.L a) : ι a ((fun x => x + x ^ ℓ ^ 2)^[i] c) = (fun x => x + x ^ ℓ ^ 2)^[i] (ι a c) :=
    Function.Semiconj.iterate_right (f := ι a) (fun x => by simp) i c
  -- The names of the torsion points.
  let R (a) := {c : E.L a // (fun x => x + x ^ ℓ ^ 2)^[n a + 1] c = 0}
  have hR : Listed e R := hE.subtype (by have := hE.bounded; polytime)
  choose series mem start using fun a (c : R a) =>
    exists_mem_fiber (ℓ := ℓ) (n := n a + 1) (a := ι a c.val) (y := 0) (by rw [← map_iterate, c.2, map_zero, map_zero])
  have distinct (a) : Function.Injective (series a) := fun c c' h =>
    Subtype.ext ((ι a).injective (show ι a _ = ι a _ by rw [← start, ← start, h]))
  have onto (a v) : v ∈ torsion k ℓ (n a + 1) ↔ ∃ z, series a z = v := by
    refine ⟨fun hv => ?_, fun ⟨z, h⟩ => h ▸ mem a z⟩
    letI := (ι a).toRingHom.toAlgebra
    obtain ⟨c, hc : ι a c = _⟩ := (FiniteField.pow_card_eq_self_iff (K := E.L a) (x := constantCoeff v)).1 <| by
      rw [E.card_eq, hF]
      exact constantCoeff_pow_eq hv Nat.lt_log2_self.le
    refine ⟨⟨c, (ι a).injective (show ι a _ = ι a _ from ?_)⟩, constantCoeff_injOn_fiber (mem a _) hv ((start a _).trans hc)⟩
    rw [map_iterate, hc, ← constantCoeff_iterate_φ, mem_fiber.1 hv, map_zero, map_zero]
  -- The test for conjugates.
  let D (a) := (ℓ ^ 4) ^ (n a + 1)
  have hD : PTime e D := .powNat (.const _) (by polytime) (bound 4)
  let Conjugate (a) (x x' : R a × R a × R a) : Prop := ∃ σ : Point k ℓ (n a + 1),
    σ • series a x.1 = series a x'.1 ∧ σ • series a x.2.1 = series a x'.2.1 ∧ σ • series a x.2.2 = series a x'.2.2
  have test : PDec (ext e fun a => (R a × R a × R a) × R a × R a × R a) fun p => Conjugate p.1 p.2.1 p.2.2 := by
    have hM : PTime e fun a => 6 * D a * D a + 1 := by polytime
    have hshift : PTime e fun a => shift (E.L a) (6 * D a * D a + 1) := by polytime
    obtain ⟨A, hA, is_A⟩ : ∃ A, PTime e A ∧ A = fun a (c : R a) => torsionMatrix (6 * D a * D a + 1) ℓ (n a + 1) c.val := by
      refine ⟨_, ?_, rfl⟩
      have := hE.bounded
      polytime
    obtain ⟨B, hB, is_B⟩ : ∃ B, PTime e B ∧ B = fun a (x : R a × R a × R a) =>
        relations (D a) (A a x.1) (A a x.2.1) (A a x.2.2) := ⟨_, by polytime, rfl⟩
    refine PDec.congr (p := fun p : Σ a, (R a × R a × R a) × R a × R a × R a =>
      B p.1 p.2.2 * kernelProjection (B p.1 p.2.1) = 0) (by polytime) fun ⟨a, x, x'⟩ => ?_
    have read (x : R a × R a × R a) := relations_mulVec (M := 6 * D a * D a + 1) (ℓ := ℓ) (n := n a + 1)
      (ι := (ι a).toRingHom) (D a) (x := ![series a x.1, series a x.2.1, series a x.2.2])
      (c := ![x.1.val, x.2.1.val, x.2.2.val])
      (by simp [Fin.forall_fin_succ, mem]) (by simp [Fin.forall_fin_succ, start])
    have criterion := conjugate_iff (card_point_le_pow k ℓ (n a))
      (x := ![series a x.1, series a x.2.1, series a x.2.2]) (x' := ![series a x'.1, series a x'.2.1, series a x'.2.2])
      (by simp [Fin.forall_fin_succ, mem]) (by simp [Fin.forall_fin_succ, mem])
    rw [mul_kernelProjection_eq_zero (ι a).toRingHom, is_B, is_A]
    refine Iff.trans ?_ (criterion.trans (forall_congr' fun c => imp_congr (read x c).symm (read x' c).symm))
    simp [Conjugate, Fin.forall_fin_succ]
  -- Two torsion points that only the identity fixes.
  obtain ⟨g, hg, rigid⟩ := PDec.exists_ptime (hR.prod hR)
    (p := fun a g => ∀ z z', Conjugate a (g.1, g.2, z) (g.1, g.2, z') → z = z') (by polytime) fun a => by
      obtain ⟨x, hx⟩ := exists_coordinate k ℓ
      obtain ⟨⟨v, hv⟩, w, hw⟩ := fiber_nonempty ℓ (n a) (1 : k⟦X⟧), fiber_nonempty ℓ (n a) x
      obtain ⟨⟨c, rfl⟩, d, rfl⟩ := (onto a v).1 (mem_fiber_trans hv one_mem_torsion), (onto a w).1 (mem_fiber_trans hw hx.mem)
      exact ⟨(c, d), fun z z' ⟨σ, first, second, third⟩ => distinct a <| by
        rwa [σ.eq_one_of_fixes hx hv hw first second, one_smul] at third⟩
  have determined (a) (σ τ : Point k ℓ (n a + 1)) (first : σ • series a (g a).1 = τ • series a (g a).1)
      (second : σ • series a (g a).2 = τ • series a (g a).2) : σ = τ := by
    refine (inv_mul_eq_one.1 (Subtype.ext (Equiv.ext fun v => Subtype.ext ((Point.smul_eq _ v.2).symm.trans ?_)))).symm
    obtain ⟨⟨z, hz⟩, z', hz'⟩ := (onto a _).1 v.2, (onto a _).1 ((τ⁻¹ * σ).smul_mem v.2)
    obtain rfl := rigid a z z' ⟨τ⁻¹ * σ, by rw [mul_smul, first, inv_smul_smul], by rw [mul_smul, second, inv_smul_smul],
      by rw [hz, hz']⟩
    exact hz'.symm.trans hz
  -- A point is named by their images.
  let P (a) := {p : R a × R a // Conjugate a ((g a).1, (g a).2, (g a).1) (p.1, p.2, p.1)}
  have hP : Listed e P := (hR.prod hR).subtype (by polytime)
  choose point first second _ using fun a (p : P a) => p.2
  have bijective (a) : Function.Bijective (point a) := by
    refine ⟨fun p p' h => Subtype.ext (Prod.ext (distinct a ?_) (distinct a ?_)), fun σ => ?_⟩
    · exact (first a p).symm.trans (h ▸ first a p')
    · exact (second a p).symm.trans (h ▸ second a p')
    obtain ⟨⟨c, hc⟩, d, hd⟩ := (onto a _).1 (σ.smul_mem (mem a (g a).1)), (onto a _).1 (σ.smul_mem (mem a (g a).2))
    exact ⟨⟨(c, d), σ, hc.symm, hd.symm, hc.symm⟩, determined a _ _ ((first a _).trans hc) ((second a _).trans hd)⟩
  choose act is_act using fun a (p : P a) (z : R a) => (onto a _).1 ((point a p).smul_mem (mem a z))
  have hact : PTime (ext e fun a => P a × R a) fun x => act x.1 x.2.1 x.2.2 :=
    .of_unique (ι := fun x : Σ a, P a × R a => R x.1)
      (p := fun x z' => Conjugate x.1 ((g x.1).1, (g x.1).2, x.2.2) (x.2.1.val.1, x.2.1.val.2, z'))
      (by polytime) (by polytime) fun ⟨a, p, z⟩ z' => by
        refine ⟨fun ⟨σ, h, h', h''⟩ => distinct a ?_, fun h => ⟨point a p, first a p, second a p, h ▸ (is_act a p z).symm⟩⟩
        obtain rfl := determined a _ _ (h.trans (first a p).symm) (h'.trans (second a p).symm)
        exact h''.symm.trans (is_act a p z).symm
  -- Number the points, and read off the words.
  have count (a) : Nat.card (P a) - 1 + 1 = Fintype.card (Point k ℓ (n a + 1)) := by
    rw [Nat.card_congr (.ofBijective _ (bijective a)), Nat.card_eq_fintype_card, Nat.sub_add_cancel Fintype.card_pos]
  obtain ⟨number, hnumber⟩ := Listed.exists_equiv (ι := fun a => Fin (Nat.card (P a) - 1 + 1)) (by polytime) hP fun a => by
    rw [Nat.card_fin, count, Nat.card_congr (.ofBijective _ (bijective a)), Nat.card_eq_fintype_card]
  refine ⟨_, by polytime, count, fun s hs room => ptime_code_of_values hF field (ptime_algebraMap E (.const F) hm) ι (by polytime) hR
    (fun a => (number a).trans (.ofBijective _ (bijective a))) series onto
    (fun a z i => (act a (number a i) z).val⁻¹) (by polytime) (fun a z i => ?_) hs room⟩
  show _ = constantCoeff (Ring.inverse (point a (number a i) • series a z))
  rw [map_inv₀, ← start, ← is_act]
  obtain zero | ne := eq_or_ne (series a (act a (number a i) z)) 0
  · simp [zero]
  · exact inv_eq_of_mul_eq_one_left (by rw [← map_mul, Ring.inverse_mul_cancel _ (isUnit_of_mem_torsion (mem a _) ne), map_one])

end DeterminantPCP.Curve
