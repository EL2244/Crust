import GridSoundness
import FoldParameters
/-! Toy statements for a grid and a scalar-fold scheme at the page's parameters, with no open hypothesis. -/
open Finset
namespace GridTest
/-- the statements w = 1 and w² + w = 1 at the first shape -/
noncomputable def trueGrid : Grid K16 (Fin 16) (Fin 74) Unit Empty := shape _ deg1
noncomputable def falseGrid : Grid K16 (Fin 16) (Fin 74) Unit Empty := shape _ deg2
/-- The honest table for w = 1 is accepted at every challenge, and meets the hypotheses of Lemma E3 on all rows and columns. -/
theorem trueGrid_honest : let T := trueGrid.honest 1 0 0
    (∀ ω, T.Accept ω) ∧ (∃ L, T.Best univ L) ∧ trueGrid.Cond 64512 32768 0 0 0 ∧ ∑ c, T.fails univ c ≤ 0 := by
  have p := trueGrid.complete 1 0 0 (fun _ => by simp) shape_true
  refine ⟨fun _ _ _ => p _ _, Grid.Table.best_exists _ (show 557 ≤ 32768 by norm_num) _, ?_,
    (sum_eq_zero fun c _ => by simp [Grid.Table.fails, p]).le⟩
  simp only [Grid.Cond, Grid.dQ, Grid.dP, trueGrid, shape, Fintype.card_fin]; norm_num
/-- The hypotheses of Theorem E for a false statement hold together. -/
theorem falseGrid_meets : ∃ g V Vc, falseGrid.Recursion g V Vc ∧ V falseGrid.tc falseGrid.nY < 0.51 ∧
    falseGrid.k ≤ falseGrid.nX ∧ ∀ w, ¬ falseGrid.Witness w :=
  let ⟨g, V, Vc, h, b⟩ := shape_recursion _ deg2
  ⟨g, V, Vc, h, b, show 557 ≤ 32768 by norm_num, shape_false⟩
open Classical in
/-- So every table for w² + w = 1 is accepted at fewer than 51% of the challenges. -/
theorem falseGrid_sound (T : falseGrid.Table) :
    ((univ.filter T.Accept).card : ℝ) / Fintype.card falseGrid.Chal < 0.51 :=
  let ⟨_, _, _, h, b, k, n⟩ := falseGrid_meets
  (Grid.soundness_false T k n h).trans_lt b
end GridTest

namespace FoldParameters
open QuarticPacking ScalarFoldExtractor
/-- 74 columns, the unit vectors -/
noncomputable def unit (j : Fin 74) : Vec 74 := Pi.single j 1
lemma co_one (t : ℕ) : co 1 t = if t = 0 then 1 else 0 := by
  rw [co, ← map_one (AdjoinRoot.mk Φ), AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff mon).2,
    Polynomial.coeff_one]
  rw [Polynomial.degree_one, ← Polynomial.natDegree_pos_iff_degree_pos, deg]; norm_num
lemma co_unit (j i : Fin 74) (t : ℕ) : co (unit j i) t = if i = j ∧ t = 0 then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [unit, co_one]
  · simp [unit, h, co]
lemma cof_unit (j : Fin 74) : ‖cof (unit j)‖ = 1 := by
  have : cof (unit j) = EuclideanSpace.single (j, 0) 1 := by
    ext i; change (co (unit j i.1) i.2 : ℝ) = _
    simp [co_unit, Pi.single_apply, Prod.ext_iff]
  simp [this]
lemma cof_sum (d : Fin 74 → ℤ) (h : ∀ j, |d j| ≤ (509 : ℕ)) : ‖cof (∑ j, d j • unit j)‖ ≤ 74 * 509 := by
  have : ∀ j, ‖cof (d j • unit j)‖ ≤ 509 := fun j => by
    rw [map_zsmul, norm_zsmul ℝ, cof_unit, mul_one, Real.norm_eq_abs]
    exact_mod_cast h j
  have k := le_sum_of_subadditive (fun x : Vec 74 => ‖cof x‖) (by simp)
    (fun x y => by rw [map_add]; exact norm_add_le _ _) univ fun j => d j • unit j
  exact k.trans ((sum_le_card_nsmul _ _ _ fun j _ => this j).trans (by simp))
/-- the sum of the coefficients of degree t of a vector -/
noncomputable def tot (t : Fin 1018) : Vec 74 →+ R := ∑ i, (Pi.evalAddMonoidHom (fun _ => R) (i, t)).comp toR
/-- the sums a and b at degrees 0 and 1 -/
noncomputable def head : Vec 74 →+ R × R := (tot 0).prod (tot 1)
lemma head_unit (j : Fin 74) : head (unit j) = (1, 0) := by
  have : ∀ i t, toR (unit j) (i, t) = if i = j ∧ t = 0 then 1 else 0 := fun i t => by
    change ((co (unit j i) t : ℤ) : R) = _; simp [co_unit]
  simp [head, tot, this]
noncomputable abbrev val0 : ((R × R) × (Fin 74 → R)) →ₗ[R] R := (LinearMap.fst _ _ _).comp (LinearMap.fst _ _ _)
noncomputable abbrev val1 : ((R × R) × (Fin 74 → R)) →ₗ[R] R := (LinearMap.snd _ _ _).comp (LinearMap.fst _ _ _)
/-- a - 1, homogenized in the coefficients of the fold -/
noncomputable def less : ((R × R) × (Fin 74 → R)) →ₗ[R] R := val0 - (∑ j, LinearMap.proj j).comp (LinearMap.snd _ _ _)
/-- the symmetric form of 2a(a - 1) -/
noncomputable def bit : ((R × R) × (Fin 74 → R)) →ₗ[R] ((R × R) × (Fin 74 → R)) →ₗ[R] R :=
  (LinearMap.mul R R).compl₁₂ val0 less + (LinearMap.mul R R).compl₁₂ less val0
lemma bit_apply (a b) : bit a b = a.1.1 * less b + less a * b.1.1 := rfl
variable {n : ℕ} (sg : ℕ → ℤˣ) (A : Vec 74 →ₗ[O] Fin n → O ⧸ Ideal.span {(q1 : O)})
/-- A toy statement, for any key: commitments to the unit vectors, the check a(a - 1) = 0, the row b = 0 and the honest prover with zero masks. -/
noncomputable def honest : Sch (1019 ^ 14) O (Vec 74) (Fin n → O ⧸ Ideal.span {(q1 : O)}) R (R × R) R (Fin 74) (Fin 14) Unit :=
  scheme sg (74 * 509) (74 * 42) A head (fun _ => bit) (fun _ a b => by rw [bit_apply, bit_apply]; ring) 0 val1
    (fun j => A (unit j)) 0 0 0 0 (fun c a => ∑ j, ((sym (c j) a : ℕ) - 509 : ℤ) • unit j)
    fun c => ∑ j, Polynomial.aeval ζ (code sg (c j)) • unit j
lemma less_unit (j : Fin 74) : less (head (unit j), Pi.single j 1) = 0 := by
  simp [less, head_unit, Pi.single_apply]
/-- The doubled unit vectors meet the row and fail the check. -/
theorem double_fails (j : Fin 74) : (honest sg A).L ((honest sg A).Om j (unit j + unit j)) = 0 ∧
    (honest sg A).E (fun j => unit j + unit j) () j j ≠ 0 := by
  have o : (honest sg A).Om j (unit j + unit j) = ((2, 0), Pi.single j 1) := by
    rw [Sch.Om, show (honest sg A).ι = head from rfl, map_add, head_unit, Prod.mk_add_mk, add_zero, one_add_one_eq_two]
  have l : less ((2, 0), Pi.single j 1) = 1 := by simp [less, Pi.single_apply]; norm_num
  refine ⟨by rw [o]; rfl, ?_⟩
  rw [Sch.E, o, show (honest sg A).B = fun _ => bit from rfl, bit_apply, l, mul_one, one_mul, ← two_mul]
  exact ((honest sg A).two.mul (honest sg A).two).ne_zero
/-- The unit vectors are a witness, every challenge is accepted, and the bound on solutions is far below q₁. -/
theorem honest_accepts : (honest sg A).Wit unit ∧ (∀ c, (honest sg A).Check c) ∧ (honest sg A).Rad < 2 ^ 24 := by
  have e : ∀ u i j, (honest sg A).E unit u i j = 0 := fun _ i j => by
    rw [Sch.E, Sch.Om, Sch.Om, show (honest sg A).B = fun _ => bit from rfl, show (honest sg A).ι = head from rfl, bit_apply, less_unit, less_unit, mul_zero, zero_mul, add_zero]
  have l : ∀ j, (honest sg A).L ((honest sg A).Om j (unit j)) = 0 := fun j => by
    rw [Sch.Om, show (honest sg A).ι = head from rfl, head_unit]; rfl
  refine ⟨⟨fun j => ⟨rfl, (cof_unit j).le.trans (show (1 : ℝ) ≤ 2 * (74 * 509) by norm_num), l j⟩, e⟩,
    fun c => (honest sg A).complete unit 0 0 0 (by simp only [Pi.zero_apply, map_zero, smul_zero, sum_const_zero, Prod.mk_zero_zero])
      (fun _ => rfl) l e (fun _ _ => by simp only [map_zero, LinearMap.zero_apply, mul_zero]; rfl)
      (fun _ => (map_zero A).symm) (map_zero A).symm (by rw [map_zero]; rfl) (fun _ => by simp only [map_zero, Prod.fst_zero, sub_zero]; rfl) c
      (fun _ => (zero_add _).symm) (zero_add _).symm (fun a => ?_) ?_,
    show 2 * ((2 * (509 : ℕ) + 1) * (74 * 42) + 84 * (74 * 509) : ℝ) < 2 ^ 24 by norm_num⟩
  · exact cof_sum _ fun j => (honest sg A).dg_le (c j) a
  · change ‖∑ j, Polynomial.aeval ζ (code sg (c j)) • unit j‖ ≤ 74 * 42
    refine (norm_sum_le_of_le _ (n := fun _ => 42) fun j _ => ?_).trans (by simp)
    refine (smul_le _ 42 (by norm_num) (code_norm sg _) _).trans ?_
    have := (le_cof _).trans (cof_unit j).le
    linarith
lemma line_ex (N : ℕ) [Fact (1 < N)] : ∃ c c', Sch.Line (N := N) (0 : Fin 74) c c' :=
  ⟨0, Pi.single 0 1, fun e => by simpa using congrFun e 0, fun i hi => by simp [hi]⟩
/-- The hypotheses of Lemma D2 and Theorem D5 hold together: two accepted challenges on a line, and a rule that selects a nonzero number E. -/
theorem honest_meets : (honest sg A).Acc = univ ∧ (∃ j c c', Sch.Line j c c' ∧ (honest sg A).Check c ∧ (honest sg A).Check c') ∧
    ∃ sel : (Fin 74 → Vec 74) → Unit × Fin 74 × Fin 74, ∀ W, (honest sg A).E W (sel W).1 (sel W).2.1 (sel W).2.2 = 0 →
      ∀ u i j, (honest sg A).E W u i j = 0 := by
  have h := (honest_accepts sg A).2.1
  obtain ⟨c, c', l⟩ := @line_ex (1019 ^ 14) ⟨by norm_num⟩
  refine ⟨by simp only [Sch.Acc, h, filter_true], ⟨0, c, c', l, h _, h _⟩,
    fun W => Classical.epsilon fun s => (honest sg A).E W s.1 s.2.1 s.2.2 ≠ 0, fun W z u i j => by_contra fun k => ?_⟩
  exact Classical.epsilon_spec (p := fun s : Unit × Fin 74 × Fin 74 => (honest sg A).E W s.1 s.2.1 s.2.2 ≠ 0) ⟨(u, i, j), k⟩ z
/-- No pair on a line gives a solution against the unit vectors, the last hypothesis of `lineL`. -/
theorem honest_unbroken {j c c'} (l : Sch.Line j c c') : ¬ (honest sg A).Brk unit j c c' := by
  have z : ∀ a, (honest sg A).z c' a - (honest sg A).z c a = (honest sg A).nb c c' j a • unit j := fun a =>
    (Sch.dsum (fun i s => (honest sg A).dg s a • unit i) l).trans (sub_smul ..).symm
  have r : (honest sg A).zr c' - (honest sg A).zr c = ((honest sg A).g (c' j) - (honest sg A).g (c j)) • unit j :=
    (Sch.dsum (fun i s => (honest sg A).g s • unit i) l).trans (sub_smul ..).symm
  have x : ∀ a, (honest sg A).cross c c' j a = 0 := fun a => by rw [Sch.cross, z, r, smul_comm, sub_self]
  have h := (honest_accepts sg A).2.1
  have o := (((honest sg A).line_extract l (h c) (h c')).resolve_left fun ⟨a, s⟩ => s.1 (x a)).2.2
  obtain ⟨a, ha⟩ := Function.ne_iff.1 ((honest sg A).dg_inj.ne l.ne)
  rintro ⟨-, ⟨a, s⟩ | s⟩
  · exact s.1 (x a)
  · have k := (honest sg A).nz ((honest sg A).nb c c' j a) ((honest sg A).op c c' j - unit j)
    rw [smul_sub, ← o, ← z, sub_self, norm_zero, eq_comm, mul_eq_zero, norm_eq_zero] at k
    exact k.elim (fun k => ha (sub_eq_zero.1 (abs_eq_zero.1 (by exact_mod_cast k))).symm) s.1
lemma wins {N : ℕ} [NeZero N] (hN : 76 < N) (P : Sch N O (Vec 74) (Fin n → O ⧸ Ideal.span {(q1 : O)}) R (R × R) R (Fin 74) (Fin 14) Unit)
    (u : P.Acc = univ) (sel) (h : ∀ W, P.E W (sel W).1 (sel W).2.1 (sel W).2.2 = 0 → ∀ u i j, P.E W u i j = 0) :
    ∃ c ∈ P.Acc, ∃ c', P.Win sel c c' := by
  classical
  by_contra k
  have b := P.accepted_pair_win sel h
  rw [sum_eq_zero fun c m => by rw [filter_false_of_mem fun c' _ w => k ⟨c, m, c', w⟩]; simp, u, card_univ,
    div_self (by exact_mod_cast Fintype.card_ne_zero), zero_div, Fintype.card_fin, sub_nonpos,
    one_le_div (by exact_mod_cast NeZero.pos N)] at b
  exact hN.not_ge (by exact_mod_cast b)
/-- The extractor wins on some pair of challenges, the hypothesis of `Win.exact`. -/
theorem honest_wins : ∃ sel, ∃ c ∈ (honest sg A).Acc, ∃ c', (honest sg A).Win sel c c' :=
  let ⟨u, _, sel, h⟩ := honest_meets sg A
  ⟨sel, wins (by norm_num) _ u sel h⟩
end FoldParameters
#print axioms GridTest.trueGrid_honest
#print axioms GridTest.falseGrid_sound
#print axioms FoldParameters.honest_accepts
#print axioms FoldParameters.honest_meets
#print axioms FoldParameters.double_fails
#print axioms FoldParameters.honest_unbroken
#print axioms FoldParameters.honest_wins
