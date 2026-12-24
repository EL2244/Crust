import Vrf.Math.Negacyclic.Statement
/-! # Windows over a field, and the annihilator modulo a prime -/
noncomputable section
namespace Vrf.Math.Negacyclic
open Digest Digest.Poly Vrf.Math.Ring Finset Classical Polynomial
open scoped Matrix
variable {d : ℕ} [NeZero d] {S K ι : Type} [CommRing S] [Field K] [Fintype ι]

theorem Onto.mono {w w' : ℕ} {x : ι → Poly d S} (h : Onto w x) (hw : w' ≤ w) : Onto w' x := fun s y =>
  (h s y).imp fun _ ha j hj => ha j (hj.trans_le hw)
/-- It is enough that one entry serves. -/
theorem Onto.of_entry {w : ℕ} {x : ι → Poly d S} (l : ι) (h : Onto w fun _ : Unit => x l) : Onto w x := fun s y => by
  obtain ⟨a, ha⟩ := h s y
  refine ⟨Pi.single l (a ()), fun j hj => ?_⟩
  rw [Fintype.sum_eq_single l fun l' h' => by simp [h'], Pi.single_eq_same, ← ha j hj, Fintype.sum_unique]
theorem onto_of_isUnit {w : ℕ} {x : ι → Poly d S} (l : ι) (h : IsUnit (x l)) : Onto w x :=
  .of_entry l fun _ y => ⟨fun _ => y * ↑h.unit⁻¹, fun j _ => by simp [mul_assoc]⟩
omit [NeZero d] in
theorem sign_mul_self (u v : Fin d) : (sign u v : S) * sign u v = 1 := by unfold sign; split_ifs <;> simp

/-- If no nonzero element of degree below w annihilates x, windows of width w are onto: a linear form on a window is one
coefficient of the product with such an element. -/
theorem onto_of_free {w : ℕ} (hw : w ≤ d) (x : Poly d K)
    (h : ∀ g : Poly d K, (∀ j : Fin d, w ≤ j.val → g j = 0) → g * x = 0 → g = 0) : Onto w fun _ : Unit => x := by
  intro s y
  rcases Nat.eq_zero_or_pos w with rfl | w0
  · exact ⟨0, fun j hj => absurd hj (by omega)⟩
  let W := {j : Fin d // (j - s).val < w}
  let F : Poly d K →ₗ[K] (W → K) :=
    { toFun := fun a j => (a * x) j.1
      map_add' := fun a b => funext fun j => by simp [add_mul]
      map_smul' := fun c a => funext fun j => by simp }
  suffices hF : LinearMap.range F = ⊤ by
    obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 hF fun j => y j.1
    exact ⟨fun _ => a, fun j hj => by rw [Fintype.sum_unique]; exact congrFun ha ⟨j, hj⟩⟩
  by_contra hne
  obtain ⟨f, f0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  let u : Fin d → K := fun j => if hj : (j - s).val < w then f (Pi.single ⟨j, hj⟩ 1) else 0
  let e : Fin d := ⟨w - 1, by omega⟩
  let c : Fin d := s + e
  let g : Poly d K := of fun t => sign c (c - t) * u (c - t)
  have key (v : Poly d K) : (g * v) c = f fun j => v j.1 := by
    rw [mul_apply, LinearMap.pi_apply_eq_sum_univ, ← Fintype.sum_subtype_add_sum_subtype fun j => (j - s).val < w]
    rw [sum_eq_zero (s := univ (α := {j : Fin d // ¬ (j - s).val < w})) fun j _ => by simp [g, u, j.2], add_zero]
    refine sum_congr rfl fun j _ => ?_
    simp only [g, u, of_apply, sub_sub_cancel, dif_pos j.2, ← mul_assoc, sign_mul_self, one_mul, smul_eq_mul]
    rw [mul_comm]; congr 2; ext i; simp [Pi.single_apply, eq_comm]
  have g0 : g = 0 := h g (fun t ht => by
    have : ¬ (c - t - s).val < w := by
      rw [show c - t - s = e - t by simp only [c]; abel, sub_val]
      have := t.2
      simp only [e, Fin.le_def]; split_ifs <;> omega
    simp [g, u, this]) (ext fun j => by
    have : f (F (Ring.X ^ (c - j).val)) = 0 := by
      rw [← Submodule.mem_bot K, ← hf]; exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    have e2 := (key (Ring.X ^ (c - j).val * x)).trans this
    rw [mul_left_comm, mul_comm, mul_X_pow_apply, sub_sub_cancel] at e2
    change _ = (0 : K)
    rw [← one_mul ((g * x) j), ← sign_mul_self c (c - j), mul_assoc, e2, mul_zero])
  refine f0 (LinearMap.ext fun v => ?_)
  have := key (of fun j => if hj : (j - s).val < w then v ⟨j, hj⟩ else 0)
  rw [g0, zero_mul] at this
  refine Eq.trans ?_ this.symm; congr 1; ext j; simp [j.2]

omit [NeZero d] in
theorem degree_poly_lt {w : ℕ} {g : Poly d S} (h : ∀ j : Fin d, w ≤ j.val → g j = 0) : (poly g).degree < w :=
  (degree_lt_iff_coeff_zero _ _).2 fun n hn => by rw [coeff_poly]; split_ifs; exacts [h _ hn, rfl]
theorem poly_ne_zero {g : Poly d S} (h : g ≠ 0) : poly g ≠ 0 := fun e => h (by rw [← ofPoly_poly g, e, map_zero])

/-- A nonzero element of degree below w in the annihilator gives it a dimension above d - w. -/
theorem onto_of_finrank {w κ : ℕ} (hw : w + κ ≤ d) (x : Poly d K)
    (h : Module.finrank K (LinearMap.ker (LinearMap.mulLeft K x)) ≤ κ) : Onto w fun _ : Unit => x := by
  refine onto_of_free (by omega) x fun g hg gx => by_contra fun g0 => ?_
  let F : degreeLT K (κ + 1) →ₗ[K] LinearMap.ker (LinearMap.mulLeft K x) :=
    { toFun := fun p => ⟨ofPoly p.1 * g, by simp [mul_left_comm x, mul_comm x, gx]⟩
      map_add' := fun a b => Subtype.ext (by simp [add_mul])
      map_smul' := fun c a => Subtype.ext (by simp [Polynomial.smul_eq_C_mul, smul_eq, mul_assoc]) }
  have inj : Function.Injective F := (injective_iff_map_eq_zero _).2 fun p hp => by_contra fun p0 => by
    have p0' : p.1 ≠ 0 := fun e => p0 (Subtype.ext e)
    have e : (ofPoly (p.1 * poly g) : Poly d K) = 0 := by rw [map_mul, ofPoly_poly]; exact congrArg Subtype.val hp
    have d1 := (natDegree_lt_iff_degree_lt p0').2 (mem_degreeLT.1 p.2)
    have d2 := (natDegree_lt_iff_degree_lt (poly_ne_zero g0)).2 (degree_poly_lt hg)
    have d3 : (p.1 * poly g).degree < d :=
      degree_le_natDegree.trans_lt (by rw [natDegree_mul p0' (poly_ne_zero g0)]; exact_mod_cast (by omega))
    have := poly_ofPoly d3
    rw [e] at this
    exact mul_ne_zero p0' (poly_ne_zero g0) (this.symm.trans (by simp [poly, Ring.val]))
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [(degreeLTEquiv K (κ + 1)).finrank_eq] at this
  simp at this; omega

omit [NeZero d] in
/-- Hadamard's bound. -/
theorem det_sq_le (M : Matrix (Fin d) (Fin d) ℝ) : M.det ^ 2 ≤ ∏ v, ∑ u, M u v ^ 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let v : Fin d → EuclideanSpace ℝ (Fin d) := fun j => WithLp.toLp 2 fun i => M i j
  have h := b.toBasis.orientation.abs_volumeForm_apply_le v
  rw [Orientation.volumeForm_robust' _ b, Module.Basis.det_apply, show b.toBasis.toMatrix v = M from by
    ext i j; simp [Module.Basis.toMatrix_apply, b, v]] at h
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq ?_
  rw [← prod_pow]; exact prod_congr rfl fun j _ => by simp [EuclideanSpace.norm_sq_eq, v]
theorem nm_sq_le (x : Poly d ℤ) : nm x ^ 2 ≤ (∑ j, x j ^ 2) ^ d := by
  have h := det_sq_le (mulMat (cast ℝ x))
  have e (v : Fin d) : ∑ u, mulMat (cast ℝ x) u v ^ 2 = ∑ j, (x j : ℝ) ^ 2 := by
    rw [← Equiv.sum_comp (Equiv.subRight v) fun j => (x j : ℝ) ^ 2]
    refine sum_congr rfl fun u _ => ?_
    simp only [mulMat, Matrix.of_apply, mul_pow, sq (sign u v), sign_mul_self, one_mul]; rfl
  simp only [e, prod_const, card_univ, Fintype.card_fin] at h
  have h2 : ((nm x : ℤ) : ℝ) = (mulMat (cast ℝ x)).det := (nm_map (Int.castRingHom ℝ) x).symm
  rw [← h2] at h; exact_mod_cast h

/-- The size of the annihilator modulo q divides the norm. -/
theorem card_ker_dvd [Pow2 d] (q : ℕ) [NeZero q] {x : Poly d ℤ} (hx : x ≠ 0) :
    Nat.card (LinearMap.ker (LinearMap.mulLeft (ZMod q) (cast (ZMod q) x))) ∣ (nm x).natAbs := by
  let f : Poly d (ZMod q) →+ Poly d (ZMod q) := AddMonoidHom.mulLeft (cast (ZMod q) x)
  have e1 : Nat.card f.ker = f.range.index := by
    have h1 := f.ker.card_mul_index; have h2 := f.range.card_mul_index
    rw [AddSubgroup.index_ker, ← h2, mul_comm] at h1
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  let L : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := Matrix.toLin' (mulMat x)
  have hL (y : Poly d ℤ) : L y = x * y := mulMat_mulVec x y
  have inj : Function.Injective L := fun a b h => mul_left_cancel₀ (M₀ := Poly d ℤ) hx ((hL a).symm.trans (h.trans (hL b)))
  have e2 := Submodule.natAbs_det_equiv (LinearMap.range L) (LinearEquiv.ofInjective L inj)
  rw [show (LinearMap.range L).subtype ∘ₗ AddMonoidHom.toIntLinearMap _ = L from LinearMap.ext fun _ => rfl,
    LinearMap.det_toLin'] at e2
  change Nat.card f.ker ∣ (mulMat x).det.natAbs
  rw [e1, e2, ← f.range.index_comap_of_surjective (f := (cast (ZMod q) : Poly d ℤ →+* _).toAddMonoidHom) (cast_zmod_surjective q)]
  refine AddSubgroup.index_dvd_of_le (H := (LinearMap.range L).toAddSubgroup) ?_
  rintro _ ⟨y, rfl⟩
  exact ⟨cast (ZMod q) (of y), (map_mul (cast (ZMod q)) x (of y)).symm.trans (congrArg _ (hL y).symm)⟩

theorem annihilator : Annihilator := fun d _ q κ hq x hx h => by
  have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 (nm_ne_zero hx)) (card_ker_dvd q hx)
  rw [Module.natCard_eq_pow_finrank (K := ZMod q), Nat.card_zmod] at h1
  have h2 := (nm_sq_le x).trans_lt h
  rw [← sq_abs, mul_comm, pow_mul] at h2
  have h3 := lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  rw [← Int.natCast_natAbs] at h3
  have h4 : q ^ _ < q ^ (κ + 1) := h1.trans_lt (by exact_mod_cast h3)
  exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right hq.out.one_lt).1 h4)
theorem short : Short := fun d _ q κ _ _ _ x l hq hx h hw =>
  have := Fact.mk hq
  .of_entry l (onto_of_finrank hw _ (annihilator d q κ (x l) hx h))
theorem scalar : Scalar := fun d _ q _ _ _ x l c hx ⟨a, b, h⟩ => onto_of_isUnit l <| by
  have e : ((a * c : ℤ) : ZMod q) = 1 := by simpa using congrArg (Int.cast : ℤ → ZMod q) h
  rw [red, hx, map_intCast, ← map_intCast (const : ZMod q →+* Poly d (ZMod q))]
  exact (IsUnit.of_mul_eq_one_right (a : ZMod q) (by exact_mod_cast e)).map _
end Vrf.Math.Negacyclic
