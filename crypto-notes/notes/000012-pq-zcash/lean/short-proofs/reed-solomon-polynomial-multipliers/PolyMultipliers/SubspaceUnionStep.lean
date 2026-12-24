import PolyMultipliers.DirectTestBound
/-! A step of the direct proof by linearity, the ideal, and a finite union of subspaces. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
theorem stepCommon_union {B E W M : Type} [Field B] [Field E] [Algebra B E] [Infinite E] [Fintype W]
    {Dom : Finset B} {S : Finset Dom} {k r : ℕ} (hS : k + 3 * r ≤ #S) (V : (W → E) →ₗ[E] M → Dom → E)
    (h : ∀ l, ∃ D, Denom k r S (V l) D) : ∃ D, ∀ l, Denom k r S (V l) D := by
  choose D P hP using h
  obtain ⟨Ds, h0, hd⟩ : ∃ Ds : E[X], Ds ≠ 0 ∧ ∀ i, D (Pi.basisFun E W i) ∣ Ds :=
    ⟨∏ i, D (Pi.basisFun E W i), prod_ne_zero_iff.2 fun _ _ => (hP _).ne,
      fun i => dvd_prod_of_mem _ (mem_univ i)⟩
  have lin : ∀ l, ∀ c, ∃ Q : E[X], D l * Q = Ds * P l c ∧ ∀ x ∈ S, ev Ds x * V l c x = ev Q x := by
    intro l c
    have hl : l ∈ span E (Set.range (Pi.basisFun E W)) := by simp
    induction hl using span_induction with
    | mem l hl =>
      obtain ⟨i, rfl⟩ := hl
      obtain ⟨e, rfl⟩ := hd i
      exact ⟨e * P _ c, by ring, fun x hx => by rw [ev_mul, ev_mul, ← (hP _).eq c x hx]; ring⟩
    | zero =>
      have := eq_zero_of_ev (S := S) (deg_lt_mono ((hP 0).degP c) (by omega)) fun x hx => by
        simp [← (hP 0).eq c x hx]
      exact ⟨0, by simp [this], fun x _ => by simp⟩
    | add l l' _ _ ih ih' =>
      obtain ⟨Q, a, b⟩ := ih
      obtain ⟨Q', a', b'⟩ := ih'
      have d : ∀ a b e, (D a * (D b * P e c)).degree < (#S : ℕ) := fun a b e =>
        deg_mul_lt (hP a).degD (deg_mul_lt (hP b).degD ((hP e).degP c) le_rfl) (by omega)
      have e := eq_zero_of_ev (S := S) (deg_sub_lt (d l l' (l + l')) (deg_add_lt (d (l + l') l' l)
        (d (l + l') l l'))) fun x hx => by
          simp only [ev_sub, ev_add, ev_mul, ← (hP _).eq c x hx, map_add, Pi.add_apply]; ring
      exact ⟨Q + Q', mul_left_cancel₀ (mul_ne_zero (hP l).ne (hP l').ne) (by
        linear_combination D (l + l') * D l' * a + D (l + l') * D l * a' - Ds * e), fun x hx => by
          rw [map_add, Pi.add_apply, Pi.add_apply, mul_add, b x hx, b' x hx, ev_add]⟩
    | smul t l _ ih =>
      obtain ⟨Q, a, b⟩ := ih
      have e := (hP (t • l)).cross (P' := fun c => C t * P l c) ⟨(hP l).ne, (hP l).degD, fun c =>
        deg_mul_lt (natDegree_C _).le ((hP l).degP c) le_rfl, fun c x hx => by
          simp only [ev_mul, ev_C, ← (hP l).eq c x hx, map_smul, Pi.smul_apply, smul_eq_mul]; ring⟩
        (by omega) c
      exact ⟨C t * Q, mul_left_cancel₀ (hP l).ne (by
        linear_combination D (t • l) * C t * a + Ds * e), fun x hx => by
          simp only [ev_mul, ev_C, ← b x hx, map_smul, Pi.smul_apply, smul_eq_mul]; ring⟩
  have := fintypeSubtypeMonicDvd Ds h0
  by_contra hc
  obtain ⟨l, hl⟩ := exists_forall_notMem_of_forall_ne_top
    (fun G : {G : {G : E[X] // G.Monic ∧ G ∣ Ds} // G.1.natDegree ≤ r} =>
      (RS (k + r) S).comap (pm G.1.1 ∘ₗ V)) fun G e =>
    hc ⟨G.1.1, fun l => denom_iff.2 ⟨G.1.2.1.ne_zero, G.2, e.ge (mem_top (x := l))⟩⟩
  choose Q a b using lin l
  have hb := EuclideanDomain.gcd_eq_gcd_ab (D l) Ds
  obtain ⟨e, he⟩ := EuclideanDomain.gcd_dvd_left (D l) Ds
  have hg := EuclideanDomain.gcd_dvd_right (D l) Ds
  generalize EuclideanDomain.gcd (D l) Ds = G, EuclideanDomain.gcdA (D l) Ds = u,
    EuclideanDomain.gcdB (D l) Ds = v at hb he hg
  have hG : G ≠ 0 := left_ne_zero_of_mul (he ▸ (hP l).ne)
  have f : Frac k r S (V l) G fun c => P l c * u + Q c * v := ⟨hG, (natDegree_le_of_dvd ⟨e, he⟩
    (hP l).ne).trans (hP l).degD, fun c => by
      have : P l c = (P l c * u + Q c * v) * e := mul_left_cancel₀ hG (by
        linear_combination P l c * hb - v * a c + (P l c * u + Q c * v) * he)
      exact (degree_le_mul_left _ (right_ne_zero_of_mul (he ▸ (hP l).ne))).trans_lt
        (this ▸ (hP l).degP c), fun c x hx => by
      rw [hb]; simp only [ev_add, ev_mul, ← (hP l).eq c x hx, ← b c x hx]; ring⟩
  have f' := f.smul (inv_ne_zero (leadingCoeff_ne_zero.2 hG))
  exact hl ⟨⟨_, monic_mul_leadingCoeff_inv hG, (isUnit_C.2 (inv_ne_zero
    (leadingCoeff_ne_zero.2 hG)).isUnit).mul_right_dvd.2 hg⟩, f'.degD⟩ (denom_iff.1 ⟨_, f'⟩).2.2
end PolyMultLevels
