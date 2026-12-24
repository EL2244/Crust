import SearchToDecision.Solvers.Scalars
import SearchToDecision.Circuits.Samples
import SearchToDecision.Codes.RandomCodes

/-!
# Repeat and verify

A candidate for the equivalence is easy to check, so wrong guesses do no harm. A procedure that finds the permutation with a
small probability `p` is repeated about `1/p` times, and its random choices are then fixed by averaging. Both reductions end
in this way.
-/

noncomputable section
namespace SearchToDecision
open Complexity Matrix LinearCode
open Fintype (card)
open Function (invFun invFun_eq invFun_neg)

variable {F α ρ ι : Type} [Field F] [Fintype ρ] [DecidableEq ρ] [Fintype ι] [DecidableEq ι]

/-- A matrix is monomial if each row has a nonzero entry and no column has two. -/
theorem exists_monomial_iff (Z : Matrix ι ι F) :
    (∃ g : MonomialMap F ι, g.matrix = Z) ↔ (∀ i, ∃ j, Z i j ≠ 0) ∧ ∀ j i i', Z i j ≠ 0 → Z i' j ≠ 0 → i = i' := by
  constructor
  · rintro ⟨g, rfl⟩
    have entry (i j : ι) : g.matrix i j ≠ 0 ↔ i = g.perm j := by simp [MonomialMap.matrix]
    simp only [entry]
    exact ⟨fun i => ⟨g.perm.symm i, by simp⟩, fun j i i' h h' => h.trans h'.symm⟩
  · rintro ⟨rows, columns⟩
    choose column nonzero using rows
    have injective : column.Injective := fun i i' same => columns _ i i' (nonzero i) (same ▸ nonzero i')
    let σ := Equiv.ofBijective column (Finite.injective_iff_bijective.1 injective)
    have entry (j : ι) : Z (σ.symm j) j ≠ 0 := by
      simpa only [show column (σ.symm j) = j from σ.apply_symm_apply j] using nonzero (σ.symm j)
    refine ⟨⟨σ.symm, fun j => .mk0 _ (entry j)⟩, Matrix.ext fun i j => ?_⟩
    by_cases hit : i = σ.symm j
    · simp [MonomialMap.matrix, hit]
    · exact (ite_eq_right hit).trans (by_contra fun other => hit (columns j _ _ (Ne.symm other) (entry j)))

namespace Machine
variable [Fintype F] [Bits F] [Bits α] {M : Machine F} {s : ℝ}

section
variable [M.Fits ρ] [M.Fits ι]

theorem decides_monomial : M.Decides (fun Z : Matrix ι ι F => ∃ g : MonomialMap F ι, g.matrix = Z) 17 := by
  have nonzero (i j : ι) : M.Decides (fun Z : Matrix ι ι F => Z i j ≠ 0) 8 := ((Poly.id.entry i j).eq (.const 0)).not.mono
  have rows := Decides.all fun i => .any (nonzero i)
  have columns := Decides.all fun j => .all fun i => .all fun i' => (nonzero i j).imp ((nonzero i' j).imp (.const (i = i')))
  exact .congr (rows.and columns).mono exists_monomial_iff

/-- A circuit turns a monomial matrix into its monomial map, and any other matrix into a fixed one. -/
theorem poly_invFun_matrix : M.Poly (invFun MonomialMap.matrix : Matrix ι ι F → _) 22 := by
  classical
  have written : M.Poly (fun Z : Matrix ι ι F => (invFun MonomialMap.matrix Z).matrix) 22 := by
    refine .congr (decides_monomial.matrix_ite .id (.const (Classical.arbitrary (MonomialMap F ι)).matrix)).mono fun Z => ?_
    split_ifs with monomial
    exacts [invFun_eq monomial, congrArg _ (invFun_neg monomial)]
  exact ⟨written.hasCirc⟩

/-- Make `m` independent proposals, and keep one that is an equivalence. -/
theorem Samples.repeated {κ : Matrix ρ ι F × Matrix ρ ι F → Law (Matrix ι ι F)} (hκ : M.Samples κ s) (m : ℕ) :
    ∃ κ' : Matrix ρ ι F × Matrix ρ ι F → Law (Matrix ι ι F), M.Samples κ' (m * (s + 1)) ∧
      ∀ x, (κ' x).pr (¬IsEquivalence x ·) ≤ (κ x).pr (¬IsEquivalence x ·) ^ m := by
  classical
  induction m with
  | zero => exact ⟨_, (Computes.const 0).samples.mono (by simp), fun x => (Law.pr_le_one ..).trans (pow_zero _).ge⟩
  | succ m ih =>
    obtain ⟨κ', hκ', fails⟩ := ih
    have input : M.Poly (fun x : (Matrix ρ ι F × Matrix ρ ι F) × Matrix ι ι F × Matrix ι ι F => x) 0 := .id
    have verify : M.Decides (fun x : (Matrix ρ ι F × Matrix ρ ι F) × Matrix ι ι F × Matrix ι ι F => IsEquivalence x.1 x.2.1) 21 :=
      ((decides_monomial.comp input.snd.fst).and ((input.fst.fst.mul input.snd.fst).same_code input.fst.snd)).mono
    refine ⟨_, ((hκ.prod hκ').map (fun x Z => if IsEquivalence x Z.1 then Z.1 else Z.2)
      (verify.matrix_ite input.snd.fst input.snd.snd).computes).mono (by push_cast; linarith), fun x => ?_⟩
    calc _ ≤ ((κ x).prod (κ' x)).pr fun Z => ¬IsEquivalence x Z.1 ∧ ¬IsEquivalence x Z.2 := by
          rw [Law.pr_map]
          exact Law.pr_mono _ fun Z => by by_cases good : IsEquivalence x Z.1 <;> simp [good]
      _ ≤ _ := by grw [Law.pr_prod_and _ _ (¬IsEquivalence x ·) (¬IsEquivalence x ·), fails x, pow_succ']

/-- On every input where a procedure finds the permutation with probability `p`, its repetition nearly always finds an
equivalence. -/
theorem Samples.reliable [M.Fits (ρ × ι)] {κ : Matrix ρ ι F × Matrix ρ ι F → Law (ι → ι → Bool)} (hκ : M.Samples κ s) (p : ℝ)
    (m : ℕ) :
    ∃ κ' : Matrix ρ ι F × Matrix ρ ι F → Law (MonomialMap F ι), M.Samples κ' (m * (s + 2) + 1) ∧
      ∀ x (g : MonomialMap F ι), g.image (ofGenerator x.1) = ofGenerator x.2 → p ≤ (κ x).pr (· = table g.perm) →
        1 - Real.exp (-(m * p)) ≤ (κ' x).pr fun g' => g'.image (ofGenerator x.1) = ofGenerator x.2 := by
  obtain ⟨κ', hκ', fails⟩ := (hκ.map withScalars M.computes_withScalars).repeated m
  refine ⟨_, (hκ'.map (fun _ => invFun MonomialMap.matrix) (poly_invFun_matrix.after_wiring IsProj.id.snd).computes).mono
    (by linarith), fun x g same found => ?_⟩
  rw [g.image_ofGenerator] at same
  have once : ((κ x).map (withScalars x)).pr (¬IsEquivalence x ·) ≤ Real.exp (-p) := by
    have good : p ≤ (κ x).pr fun b => IsEquivalence x (withScalars x b) :=
      found.trans (Law.pr_mono _ fun b right => right ▸ isEquivalence_withScalars same)
    rw [Law.pr_not, Law.pr_map]
    linarith [Real.one_sub_le_exp_neg p]
  have always := (fails x).trans (pow_le_pow_left₀ (Law.pr_nonneg ..) once m)
  rw [Law.pr_not, ← Real.exp_nat_mul, mul_neg, sub_le_comm] at always
  rw [Law.pr_map]
  exact always.trans (Law.pr_mono _ fun Z good => by rw [MonomialMap.image_ofGenerator, invFun_eq good.1, good.2])

end

/-- **From finding the permutation to solving the search problem.** Conditioning on full rank at most doubles the fraction of bad
codes. -/
theorem Finds.solver {n k : ℕ} {p μ J : ℝ} (finds : M.Finds (Fin k) (Fin n) s p μ) (lt : k < n) (room : n ^ 2 ≤ M.width)
    (hs : 1 ≤ s) (pos : 0 < p) (small : p ≤ J) :
    ∃ A : Input F n k → MonomialMap F (Fin n), M.Computes A (10 * (J / p) * s) ∧ 1 - 2 * (1 - μ) - Real.exp (-J) ≤ success A := by
  classical
  have : M.Fits (Fin n) := ⟨by rw [Fintype.card_fin]; nlinarith only [room]⟩
  have : M.Fits (Fin k) := ⟨by rw [Fintype.card_fin]; nlinarith only [lt, room]⟩
  have : M.Fits (Fin k × Fin n) := ⟨by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith only [lt, room]⟩
  obtain ⟨κ, hκ, share⟩ := finds
  obtain ⟨κ', hκ', solves⟩ := hκ.reliable p ⌈J / p⌉₊
  obtain ⟨A, hA, best⟩ := hκ'.exists_computes (equivalentCodes F n k) (present k) fun pair g => g.image pair.1 = pair.2
  refine ⟨A, hA.mono ?_, le_trans ?_ best⟩
  · have one : 1 ≤ J / p := (one_le_div pos).2 small
    grw [Nat.ceil_le_two_mul (by linarith)]
    nlinarith only [one, hs]
  have half : 1 / 2 ≤ ℙ[Y : Matrix (Fin k) (Fin n) F, Y.rank = k] := half_le_pr_full_rank F lt
  have possible := one_half_pos.trans_le half
  have bad : ((unif _).cond fun Y : Matrix (Fin k) (Fin n) F => Y.rank = k).pr (¬WorksOn κ p ·) ≤ 2 * (1 - μ) := by
    grw [Law.pr_cond_le possible, ← half, Law.pr_not]
    linarith
  rw [ex_equivalentCodes, randomCode_eq lt.le, Law.ex_map]
  refine le_trans ?_ (Law.ex_mono_support _ (φ := fun Y => 1 - Real.exp (-J) - if ¬WorksOn κ p Y then 1 else 0) fun Y mem =>
    Law.const_le_ex _ fun g => ?_)
  · rw [Law.ex_sub, Law.ex_const, ← Law.pr_eq]
    linarith
  by_cases works : WorksOn κ p Y
  · have full : Y.rank = k := ((Law.mem_support_cond possible).1 mem).2
    obtain ⟨S, hS, first⟩ := exists_echelon_eq_unit_mul full
    obtain ⟨S', hS', second⟩ := exists_echelon_eq_unit_mul ((g.rank_mul_matrix Y).trans full)
    have solved := solves (S * Y, S' * Y * g.matrix) g
    simp only [Matrix.mul_assoc S', ofGenerator_unit_mul hS, ofGenerator_unit_mul hS'] at solved
    simp only [present, g.image_ofGenerator, first, second, ite_eq_right (not_not.2 works), sub_zero]
    refine le_trans ?_ (solved (g.image_ofGenerator Y) (Matrix.mul_assoc S' Y g.matrix ▸ works g S S' hS hS'))
    gcongr
    exact (div_le_iff₀ pos).1 (Nat.le_ceil _)
  · rw [ite_eq_left works]
    exact le_trans (by linarith [Real.exp_pos (-J)]) (Law.pr_nonneg ..)

end Machine

end SearchToDecision
