import RankBarrier.Limits.Programs
import RankBarrier.Limits.TinyGap
import RankBarrier.Tools.PolyMatrix

/-!
# The width must grow with the degree and with the inverse of the gap

Proposition 8.1 applies to programs of width `w`, which have `ndw²` parameters.
-/

namespace RankBarrier

open MvPolynomial

/-- The counting condition of Proposition 8.1 holds for `D` of order `ndw² log (ndw)`. -/
private theorem few_monomials {n d w D : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hw : 1 ≤ w)
    (le : D ≤ 16 * n * d * w ^ 2 * Nat.log 2 (n * d * w)) (ge : 16 * n * d * w ^ 2 * Nat.log 2 (n * d * w) ≤ D + 1) :
    (d * D + 1) ^ (n * d * w ^ 2) < 2 ^ D := by
  have pos : 0 < Nat.log 2 (n * d * w) := Nat.log_pos (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hn hd) hw)
  have size : n * d * w ≤ 2 ^ (Nat.log 2 (n * d * w) + 1) := (Nat.lt_pow_succ_log_self (by omega) _).le
  generalize Nat.log 2 (n * d * w) = l at *
  have base : d * D < 2 ^ (10 * l) :=
    calc d * D ≤ n * (d * (16 * n * d * w ^ 2 * l)) := (Nat.mul_le_mul_left d le).trans (Nat.le_mul_of_pos_left _ hn)
      _ = 2 ^ 4 * (n * d * w) ^ 2 * l := by ring
      _ ≤ 2 ^ 4 * (2 ^ (l + 1)) ^ 2 * 2 ^ l := by gcongr; exact Nat.lt_two_pow_self.le
      _ < _ := by rw [← pow_mul, ← pow_add, ← pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have : 0 < n * d * w ^ 2 * l := by positivity
  exact (Nat.pow_le_pow_left base _).trans_lt (pow_mul 2 _ _ ▸ Nat.pow_lt_pow_right (by omega) (by linarith))

/-- **A class with few parameters is excluded** by its equation of degree `D`, or by the matrix root of that equation. The
space `W` contains all combinations of the monomials `index i`. -/
theorem excludes_of_few_parameters {F ι κ P : Type} [Field F] [Infinite F] [Fintype κ] [Fintype P]
    {W : Set (AddMonoidAlgebra F ι)} {Easy : AddMonoidAlgebra F ι → Prop} {index : κ → ι} (injective : index.Injective)
    (spans : ∀ c : κ → F, ∑ i, .single (index i) (c i) ∈ W) {e a bound : ℕ} {δ : ℝ} {Φ : (P → F) → AddMonoidAlgebra F ι}
    (degree : IsPolyMap e Φ) (covers : ∀ f, Easy f → ∃ ξ, Φ ξ = f) (pos : 0 < bound) (room : bound < Fintype.card κ)
    (few : ∀ D ≤ bound, bound ≤ D + 1 → (e * D + 1) ^ Fintype.card P < 2 ^ D) (ha : 1 ≤ a) (hδ : 0 < δ) (hδ' : δ < 1)
    (beyond : bound < a ∨ bound < 1 / δ) : Excludes a δ W Easy := by
  classical
  -- One of two consecutive integers is nonzero in `F`.
  obtain ⟨D, le, ge, ne⟩ : ∃ D ≤ bound, bound ≤ D + 1 ∧ (D : F) ≠ 0 := by
    by_cases zero : (bound : F) = 0
    exacts [⟨bound - 1, by omega, by omega, by simp [Nat.cast_sub pos, zero]⟩, ⟨bound, le_rfl, by omega, zero⟩]
  let monomials := (Fintype.equivFin κ).symm
  let parameters := Fintype.equivFin P
  let coordinates (f : AddMonoidAlgebra F ι) (i) : F := f.coeff (index (monomials i))
  have degree := (degree.comp fun i => hasDegreeLE_apply (parameters i)).mono (mul_one e).le
  -- It is enough to separate the class from some point, in these coordinates.
  suffices ∃ (r : ℕ) (M : _ → Matrix (Fin r) (Fin r) F) (c : _), IsPolyMap a M ∧
      ∀ ξ, (M (coordinates (Φ (ξ ∘ parameters)))).rank < (1 - δ) * (M c).rank by
    obtain ⟨r, M, c, hM, gap⟩ := this
    obtain ⟨N, rank⟩ := hM.exists_polyMatrix fun i => index (monomials i)
    refine ⟨N, _, spans (c ∘ monomials.symm), fun f _ easy => ?_⟩
    obtain ⟨ξ, rfl⟩ := covers f easy
    have target : coordinates (∑ i, .single (index i) ((c ∘ monomials.symm) i)) = c := _root_.funext fun i => by
      simp [coordinates, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, injective.eq_iff]
    have := gap (ξ ∘ parameters.symm)
    rw [← target, Function.comp_assoc, parameters.symm_comp_self] at this
    rwa [rank, rank]
  obtain ⟨⟨Γ, form, nonzero, vanishes⟩, r, Z, pos, ⟨c, full⟩, drop⟩ := high_degree_or_tiny_gap F _ _ e D
    (fun ξ => coordinates (Φ (ξ ∘ parameters))) (fun _ => degree.coeff _) (le.trans_lt room) ne (few D le ge)
  rcases beyond with high | tiny
  · obtain ⟨c, hc⟩ : ∃ c, eval c Γ ≠ 0 := not_forall.1 fun all => nonzero (MvPolynomial.funext (by simpa using all))
    exact ⟨1, fun c => eval c Γ • 1, c, .term (.of_eval ((IsHomogeneous.totalDegree_le form).trans (by omega))) 1,
      fun ξ => by simpa [vanishes, Matrix.rank_smul hc] using hδ'⟩
  · have : (0 : ℝ) < D := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at ne))
    have : δ < 1 / D := (lt_one_div this hδ).1 ((Nat.cast_le.2 le).trans_lt tiny)
    refine ⟨r, Z, c, (IsPolyMap.linear Z).mono ha, fun ξ => (drop ξ).trans_lt ?_⟩
    rw [full]
    exact mul_lt_mul_of_pos_right (by linarith) (Nat.cast_pos.2 pos)

theorem sum_single_mem_forms {F : Type} [Field F] {n d : ℕ} (c : monomialsOfDegree (Fin n) d → F) :
    ∑ s, .single s.1 (c s) ∈ forms n d F :=
  IsHomogeneous.sum _ _ _ fun s _ =>
    isHomogeneous_monomial _ ((Finsupp.degree_eq_sum _).trans (mem_monomialsOfDegree.1 s.2))

theorem width_must_grow : Statements.WidthMustGrow := by
  intro F _ _ n d w a δ ⟨hn, hd, ha, hδ, hδ'⟩ hw bound room beyond
  have : NeZero w := ⟨by omega⟩
  have edges : Fintype.card (Fin d × Fin w × Fin w × Fin n) = n * d * w ^ 2 := by simp; ring
  exact excludes_of_few_parameters Subtype.val_injective sum_single_mem_forms isPolyMap_programOutput
    (fun _ program => program.exists_parameters (w := w) (by omega) (by simp))
    (Nat.mul_pos (by positivity) (Nat.log_pos (b := 2) (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hn hd) hw)))
    (by rwa [Fintype.card_coe, card_monomialsOfDegree, Fintype.card_fin])
    (fun _ le ge => edges ▸ few_monomials hn hd hw le ge) ha hδ hδ' beyond

end RankBarrier
