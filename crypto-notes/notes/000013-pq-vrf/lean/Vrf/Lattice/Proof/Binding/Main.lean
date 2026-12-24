import Vrf.Lattice.Statement.Binding
import Vrf.Math.Torus.Main
import Common.Tools.Mean
/-! # Lemma 2 -/
noncomputable section
namespace Vrf.Lattice.Binding
open Classical Common Digest Vrf.Math
variable {d n rows T q : ℕ} [NeZero d] {Body : Type}

theorem pinned : Pinned := by
  intro d n rows T J q Δ C _ Body D t A hC hJ tight x hx fx
  have ex : ∃ x, Difference D x ∧ Fits q Δ t A x := ⟨x, hx, fx⟩
  rw [ratio, dif_pos ex]
  obtain ⟨hy, fy⟩ := ex.choose_spec
  generalize ex.choose = y at hy fy
  have same : x.1 • y.2 = y.1 • x.2 := by_contra fun ne => tight ⟨t, x, y, hx, hy, fx, fy, ne⟩
  have dvd : y.1 ∣ J := by
    obtain ⟨odd, b, b', j, rfl⟩ := hy
    refine hJ _ odd ?_
    have := abs_le.1 (hC b j); have := abs_le.1 (hC b' j)
    obtain ⟨m, hm⟩ := odd
    simp only [Prod.fst_sub] at hm ⊢
    rw [abs_lt]; omega
  rw [smul_comm, same, smul_smul, Int.ediv_mul_cancel dvd]

/-- The representatives in [0, q). -/
def lift (A : Fin rows → Fin n → Digest.Poly d (ZMod q)) : Fin rows → Fin n → Digest.Poly d ℤ := fun i l => .of fun k => (A i l k).val
omit [NeZero d] in
theorem matrix_eq [NeZero q] : matrix d rows n q = (unif (Fin rows → Fin n → Digest.Poly d (ZMod q))).map lift := by
  let e : (Fin rows → Fin n → Fin d → Fin q) ≃ (Fin rows → Fin n → Digest.Poly d (ZMod q)) :=
    .piCongrRight fun _ => .piCongrRight fun _ => .piCongrRight fun _ => (ZMod.finEquiv q).toEquiv
  rw [← unif_map_equiv e, PMF.map_comp, matrix]
  congr 1
  funext A i l
  refine Digest.Poly.ext fun k => ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rfl

/-- An odd difference of two numbers of size at most C has size at most 2C - 1. -/
theorem odd_le {a b C : ℤ} (ha : |a| ≤ C) (hb : |b| ≤ C) (h : Odd (a - b)) : |a - b| ≤ 2 * C - 1 := by
  have := abs_le.1 ha; have := abs_le.1 hb
  obtain ⟨m, hm⟩ := h
  rw [abs_le]; omega
theorem cross_le {a a' e e' B E : ℤ} (ha : |a| ≤ B) (ha' : |a'| ≤ B) (he : |e| ≤ E) (he' : |e'| ≤ E) :
    |a * e' - a' * e| ≤ 2 * B * E := by
  have := abs_sub (a * e') (a' * e)
  rw [abs_mul, abs_mul] at this
  have h1 := mul_le_mul ha he' (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 := mul_le_mul ha' he (abs_nonneg _) ((abs_nonneg _).trans ha)
  linarith
/-- If two differences fit, t cancels. -/
theorem small_cross [NeZero q] {Δ : ℕ} {B : ℤ} {t : Fin rows → Digest.Poly d ℤ} {A : Fin rows → Fin n → Digest.Poly d (ZMod q)}
    {x y : ℤ × (Fin n → Digest.Poly d ℤ)} (hx : |x.1| ≤ B) (hy : |y.1| ≤ B) (fx : Fits q Δ t (lift A) x) (fy : Fits q Δ t (lift A) y)
    (r : Fin rows) : Torus.Small ((2 * B * Δ : ℤ) : ℝ) (0 + Torus.dot (A r) (x.1 • y.2 - y.1 • x.2)) := by
  choose e he ee using fx r
  choose e' he' ee' using fy r
  refine Torus.small_of_lift (fun k => x.1 * e' k - y.1 * e k) (fun k => ?_) fun k => ?_
  · have a (l) : A r l = Ring.cast (ZMod q) (lift A r l) := Digest.Poly.ext fun k => by simp [lift]
    have key : Torus.dot (A r) (x.1 • y.2 - y.1 • x.2) = Ring.cast (ZMod q)
        (x.1 * (y.1 * t r + ∑ l, lift A r l * y.2 l) - y.1 * (x.1 * t r + ∑ l, lift A r l * x.2 l) : Digest.Poly d ℤ) := by
      have : (x.1 * (y.1 * t r + ∑ l, lift A r l * y.2 l) - y.1 * (x.1 * t r + ∑ l, lift A r l * x.2 l) : Digest.Poly d ℤ) =
          ∑ l, lift A r l * (x.1 • y.2 - y.1 • x.2) l := by
        simp only [Pi.sub_apply, Pi.smul_apply]
        simp only [zsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_left_comm (lift A r _)]
        ring
      rw [this, map_sum, Torus.dot]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, ← a]
    rw [zero_add, key, Ring.cast_apply, Digest.Poly.sub_apply, Ring.intCast_mul_apply, Ring.intCast_mul_apply, ZMod.intCast_eq_intCast_iff]
    exact (((ee' k).mul_left _).sub ((ee k).mul_left _)).symm
  · exact_mod_cast cross_le hx hy (he k).le (he' k).le

theorem byLength : ByLength := by
  intro k n rows T q Δ C p _ Body _ D b hb tail hC range
  let diff (w : Body × Body × Fin T) := D w.1 w.2.2 - D w.2.1 w.2.2
  let cross (w : (Body × Body × Fin T) × Body × Body × Fin T) := (diff w.1).1 • (diff w.2).2 - (diff w.2).1 • (diff w.1).2
  let E (w) : Set (Fin rows → Fin n → Digest.Poly (2 ^ k) (ZMod q)) := {A | Odd (diff w.1).1 ∧ Odd (diff w.2).1 ∧ cross w ≠ 0 ∧
    ∀ r, Torus.Small ((2 * (2 * C - 1) * Δ : ℤ) : ℝ) (0 + Torus.dot (A r) (cross w))}
  have one (w) (h : Odd (diff w).1) : |(diff w).1| ≤ 2 * C - 1 := odd_le (range _ _).1 (range _ _).1 h
  have two (w l u) : |(diff w).2 l u| ≤ p := by
    have := (range w.1 w.2.2).2 l u; have := (range w.2.1 w.2.2).2 l u
    simp only [diff, Prod.snd_sub, Pi.sub_apply, Digest.Poly.sub_apply]
    rw [abs_le]; omega
  have c1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  set bound : ℝ := (2 * (((4 * C - 2) * (2 * Δ + 2 * b * p)) / q) ^ 2 ^ k) ^ rows with hbound
  have b0 : 0 ≤ bound := by have : (0 : ℝ) ≤ 4 * C - 2 := by linarith
                            positivity
  have each (w) : Torus.chance (E w) ≤ bound := by
    by_cases h : Odd (diff w.1).1 ∧ Odd (diff w.2).1 ∧ cross w ≠ 0
    · refine (Torus.chance_mono fun A hA => hA.2.2.2).trans ((Torus.cubeRows (2 ^ k) k q (Fin rows) (Fin n) rfl b
        ((2 * (2 * C - 1) * p : ℤ) : ℝ) _ ⟨hb, by exact_mod_cast tail⟩ ?_ (cross w) h.2.2 (fun l v => ?_) 0).trans_eq ?_)
      · push_cast; have : (0 : ℝ) ≤ 2 * C - 1 := by linarith
        positivity
      · exact_mod_cast cross_le (one _ h.1) (one _ h.2.1) (two w.1 l v) (two w.2 l v)
      · rw [hbound, Fintype.card_fin]; push_cast; congr 4; ring
    · rw [show E w = ∅ from Set.eq_empty_of_forall_notMem fun A hA => h ⟨hA.1, hA.2.1, hA.2.2.1⟩]
      simpa [Torus.chance] using b0
  rw [matrix_eq, Core.mass, PMF.toOuterMeasure_map_apply]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (MeasureTheory.measure_mono (t := ⋃ w, E w) ?_).trans ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_)
  · rintro A ⟨t, _, _, ⟨ox, b1, b2, j, rfl⟩, ⟨oy, b3, b4, j', rfl⟩, fx, fy, ne⟩
    exact Set.mem_iUnion.2 ⟨((b1, b2, j), b3, b4, j'), ox, oy, sub_ne_zero.2 ne,
      small_cross (one (b1, b2, j) ox) (one (b3, b4, j') oy) fx fy⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun w _ => Torus.outer_le (each w)).trans_eq ?_
    rw [nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    congr 2
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
end Vrf.Lattice.Binding
