import AESIndependence.InversionColumn.FourCycle
import AESIndependence.InversionColumn.OneEquation
import AESIndependence.InversionColumn.Torus
import AESIndependence.Rounds.Keyed
import Shared.Algebra.Fields.Defs

/-!
# The torus and quadratic functions, for a column of two words

Almost every element of the torus takes word `o` to a linear form that is independent of it. The two forms are then the
two words of the column in another basis, and their quadratic additions are nearly orthogonal.

We cut 14 bits off each word, where the paper cuts it in half, and so the words have 28 bits or more.
-/

noncomputable section
namespace AESIndependence.InversionColumn
open Equiv
open scoped RealInnerProductSpace

variable {F E : Type} [Field F] [Fintype F] [CharP F 2] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : OrthRep (Perm (Fin 2 → F)) E} {M : (Fin 2 → F) ≃+ (Fin 2 → F)} {o : Fin 2} {f : E}

private theorem exists_cut (hq : 2 ^ 28 ≤ Fintype.card F) :
    ∃ n, 14 ≤ n ∧ Nonempty (F ≃+ GaloisField 2 14 × (Fin n → ZMod 2)) := by
  let _ := ZMod.algebra F 2
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Nat.pow_le_pow_iff_right one_lt_two] at hq
  refine ⟨Module.finrank (ZMod 2) F - 14, by omega, ⟨(LinearEquiv.ofFinrankEq (R := ZMod 2) _ _ ?_).toAddEquiv⟩⟩
  rw [Module.finrank_prod, GaloisField.finrank 2 (by norm_num), Module.finrank_pi, Fintype.card_fin]
  omega

variable [DecidableEq F] (hq : 2 ^ 28 ≤ Fintype.card F)
include hq

/-- Lemma 12.2(b) for the forms `x o` and `g x o`. -/
private theorem inner_map_le_of_independent (fixed : ρ.Fixed (quadraticAdditions F o) f)
    (bias : ρ.avg (alternatingGroup _) f = 0) {g : Perm (Fin 2 → F)} (linear : g ∈ fieldLinearGroup F 2)
    (independent : g (Pi.single (o + 1) 1) o ≠ 0) : ⟪f, ρ g f⟫ ≤ 0.028 * ‖f‖ ^ 2 := by
  let _ := ZMod.algebra F 2
  obtain ⟨n, hn, ⟨cut⟩⟩ := exists_cut hq
  obtain ⟨add, smul⟩ := mem_fieldLinearGroup.1 linear
  let forms : (Fin 2 → F) →+ F × F := .mk' (fun v => (g v o, v o)) fun _ _ => by simp [add]
  have injective : Function.Injective forms := (injective_iff_map_eq_zero _).2 fun v zero => by
    obtain ⟨first, second⟩ : g v o = 0 ∧ v o = 0 := Prod.mk.inj zero
    have line : v = v (o + 1) • (Pi.single (o + 1) 1 : Fin 2 → F) := funext fun j => by
      obtain rfl | rfl : j = o ∨ j = o + 1 := by omega
      exacts [by simp [second, show j ≠ j + 1 by omega], by simp]
    rw [line, smul] at first
    rw [line, (mul_eq_zero.1 first).resolve_right independent, zero_smul]
  obtain ⟨x, y, compl, hx, hy⟩ :
      ∃ x y : Block (Fin 2 → F) F, x.IsCompl y ∧ (∀ v, g v o = x.proj v) ∧ ∀ v, v o = y.proj v := by
    let e : (Fin 2 → F) ≃+ F × F :=
      ⟨.ofBijective forms ((Fintype.bijective_iff_injective_and_card _).2 ⟨injective, by simp [sq]⟩), map_add forms⟩
    exact ⟨.comp (.ofEquiv e) .fst, .comp (.ofEquiv e) .snd, ⟨⟨by simp, by simp⟩, fun v => e.injective (by simp)⟩,
      fun _ => rfl, fun _ => rfl⟩
  have adds {k : F → Fin 2 → F} (hk : DegreeLT 3 k) (zero : ∀ z, k z o = 0) (π : Perm (Fin 2 → F))
      (hπ : ∀ v, π v = v + k (v o)) : ρ π f = f := by
    rw [show π = additions o k by ext v j; by_cases hj : j = o <;> simp [hπ, additions_apply, hj, zero]]
    exact fixed _ (Involutions.mem_span _ hk)
  have card := GaloisField.fintype_card 2 14 (by norm_num)
  rw [ρ.inner_map_right, real_inner_comm]
  refine (inner_le_of_quadraticsFix compl cut (by omega)
    (by rw [card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos hn)
    (fun h hh π hπ => ?_) (fun h hh π hπ => ?_) bias).trans ?_
  · exact adds (hh.map x.incl) (fun z => (hy _).trans (compl.right _)) π fun v => by rw [hπ, hy v]
  · have moved := adds ((hh.map y.incl).map (.mk' g add)) (fun z => (hx _).trans (compl.left _))
      (g * π * g⁻¹) fun v => by
        show g (π (g.symm v)) = v + g (y.incl (h (v o)))
        rw [hπ, add, ← hx, g.apply_symm_apply]
    simpa only [ρ.mul_apply, ρ.inv_apply_apply] using congrArg (ρ g⁻¹) moved
  · have root : √(3 / Fintype.card (GaloisField 2 14)) ≤ 0.014 := Real.sqrt_le_iff.2 (by rw [card]; norm_num)
    rw [ρ.norm_map]
    linarith [mul_le_mul_of_nonneg_right root (sq_nonneg ‖f‖)]

/-- **Lemma 12.3** for two words of at least 28 bits. -/
theorem sq_norm_avg_quadratic_le_of_two (linear : IsFieldLinear M) (mds : IsMDS M) (o : Fin 2)
    (fixed : ρ.Fixed (torus M) f) (bias : ρ.avg (alternatingGroup _) f = 0) :
    ‖ρ.avg (quadraticAdditions F o) f‖ ^ 2 ≤ 0.03 * ‖f‖ ^ 2 := by
  have length := (ρ.isProjection (quadraticAdditions F o)).inner_self f
  have added := ρ.fixed_avg (quadraticAdditions F o) f
  have bias' : ρ.avg (alternatingGroup _) (ρ.avg (quadraticAdditions F o) f) = 0 := by
    rw [ρ.avg_comm fun g _ => normalizes_alternating g, bias, map_zero]
  generalize ρ.avg (quadraticAdditions F o) f = w at length added bias'
  let m (j : Fin 2) := M.symm (Pi.single j 1) o * M (Pi.single (o + 1) 1) j
  have term (c : Fin 2 → Fˣ) :
      ⟪w, ρ (torusElement M c) w⟫ ≤ (0.028 + if ∑ j, m j * (c j : F) = 0 then 1 else 0) * ‖w‖ ^ 2 := by
    split_ifs with dependent
    · linarith [ρ.norm_map (torusElement M c) w ▸ real_inner_le_norm w (ρ (torusElement M c) w), sq_nonneg ‖w‖]
    · rw [add_zero]
      refine inner_map_le_of_independent hq added bias' (torusElement_linear linear c) fun zero => dependent ?_
      rw [← zero, torusElement_apply, symm_apply_eq_sum linear]
      exact Finset.sum_congr rfl fun j _ => by ring
  have rare : ((unif (Fin 2 → Fˣ)).pr fun c => ∑ j, m j * (c j : F) = 0) ≤ 0.002 := by
    have large : (2 ^ 28 : ℝ) ≤ Fintype.card F := mod_cast hq
    exact (pr_sum_eq_zero_le (m := m) (Finset.mem_univ 0) (mul_ne_zero (symm_entry_ne_zero mds _ _)
      (entry_ne_zero mds _ _))).trans ((div_le_iff₀ (by linarith)).2 (by linarith))
  have small : ‖ρ.avg (torus M) w‖ ^ 2 ≤ 0.03 * ‖w‖ ^ 2 := by
    rw [← (ρ.isProjection _).inner_self, torus_eq_range, ρ.avg_range, real_inner_smul_right, inner_sum, inv_mul_eq_div,
      ← ex_unif]
    refine (Law.ex_mono _ term).trans ?_
    rw [Law.ex_mul_const, Law.ex_add, Law.ex_const, ← Law.pr_eq]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have bound := (sq_inner_le (ρ.avg (torus M) w) f).trans (mul_le_mul_of_nonneg_right small (sq_nonneg ‖f‖))
  rw [fixed.inner_avg, real_inner_comm, length] at bound
  exact le_of_sq_le_mul (by positivity) (by linarith)

end AESIndependence.InversionColumn
