import DecodingToLWE.Tools.FixedWeight

/-! # Sums of a few equations look like new equations

This is Döttling's way of making more samples, which the paper uses in Lemma 8.1 (Step 3) and again in Proposition 11.1 (Step 4).
Add up `2 w` random equations. The new row is a subset sum of the old rows, so it looks uniform. The point is that it looks
uniform even to someone who knows all the errors, and the error of the sum. For that error depends only on the summands that have
an error, and with high probability these are at most `w`. The other `w` or more summands still form a hard subset sum.

The paper chooses each summand independently. Here their number is fixed. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix Sum
local prefix:max "#" => Fintype.card
variable {M N Z C r u m : Type} [Fintype M] [Fintype N] [Fintype Z] [Fintype C] [Fintype r] [Fintype u] [Fintype m]
  {n w q K a : ℕ} [NeZero q]

/-! ## The problem -/

variable (r) in
/-- The old equations: uniform rows, and errors from `ζ`. -/
def oldEquations (ζ : Law (M → ZMod q)) := joint (unif (M → r → ZMod q)) fun _ => ζ

/-- Combine the rows `p.1`, and their errors `p.2`, with coefficients from `φ`. -/
def combination (φ : Law (M → ZMod q)) (p : (M → r → ZMod q) × (M → ZMod q)) : Law ((r → ZMod q) × ZMod q) := do
  let f ← φ
  pure (fun k => ∑ i, f i * p.1 i k, ∑ i, f i * p.2 i)

variable (r) in
/-- A new equation: a uniform row, and an error from `β`. -/
def newEquation (β : Law (ZMod q)) := joint (unif (r → ZMod q)) fun _ => β

variable (r) in
/-- Given the old equations with their errors, tell a combination of them from a new equation. -/
def oneSum (ζ φ : Law (M → ZMod q)) (β : Law (ZMod q)) :=
  Decision.mk (joint (oldEquations r ζ) (combination φ)) (joint (oldEquations r ζ) fun _ => newEquation r β)

variable (r m) in
/-- The same with many combinations, indexed by `m`. -/
def manySums (ζ φ : Law (M → ZMod q)) (β : Law (ZMod q)) :=
  Decision.mk (joint (oldEquations r ζ) fun p => iid (combination φ p) m)
    (joint (oldEquations r ζ) fun _ => iid (newEquation r β) m)

theorem ex_combinations (φ : Law (M → ZMod q)) (p) (F : (m → (r → ZMod q) × ZMod q) → ℝ) :
    (iid (combination φ p) m).ex F = (iid φ m).ex fun f => F fun j => (fun k => ∑ i, f j i * p.1 i k, ∑ i, f j i * p.2 i) := by
  simp only [iid, combination, pi_bind, pi_pure, ex_bind, ex_pure]

theorem ex_newEquations (β : Law (ZMod q)) (F : (m → (r → ZMod q) × ZMod q) → ℝ) :
    (iid (newEquation r β) m).ex F = (unif (m → r → ZMod q)).ex fun a => (iid β m).ex fun b => F fun j => (a j, b j) := by
  simp only [iid, newEquation, joint, pi_bind, pi_pure, pi_unif, ex_bind, ex_pure]

theorem sum_smul_apply (f : M → ℤ) (a : M → r → ZMod q) (k : r) : (∑ i, f i • a i) k = ∑ i, (f i : ZMod q) * a i k := by
  simp [Finset.sum_apply]

/-! ## From a subset sum of the rows without errors

The equations with errors are indexed by `Z`, and the others by `C`. -/

section
variable (s : M ≃ Z ⊕ C) (e : M → ℤ) (clean : ∀ c, e (s.symm (inr c)) = 0) (fits : n ≤ #(Z ⊕ C))

/-- Draw the rows with errors, and add them to the target with the coefficients `g`. -/
def addNoisyRows (g : Z → ℤ) (x : (C → r → ZMod q) × (r → ZMod q)) :
    Law (((M → r → ZMod q) × (M → ZMod q)) × (r → ZMod q) × ZMod q) := do
  let rows ← unif (Z → r → ZMod q)
  pure ((Sum.elim rows x.1 ∘ s, fun i => (e i : ZMod q)), x.2 + fun k => ∑ z, (g z : ZMod q) * rows z k,
    ∑ z, (g z : ZMod q) * (e (s.symm (inl z)) : ZMod q))

include clean

theorem error_of_sum (f : Z ⊕ C → ℤ) :
    ∑ i, (f (s i) : ZMod q) * (e i : ZMod q) = ∑ z, (f (inl z) : ZMod q) * (e (s.symm (inl z)) : ZMod q) := by
  rw [← Equiv.sum_comp s.symm, Fintype.sum_sum_type]
  simp [clean]

include fits

/-- A real subset sum, of the right weight, gives a combination of `n` equations. -/
theorem addNoisyRows_real :
    (ones (Z ⊕ C) n >>= fun f => (knapsack _ (ones C (hammingNorm (f ∘ inr)))).real >>= addNoisyRows s e (f ∘ inl)) =
      joint (oldEquations r (pure fun i => (e i : ZMod q))) (combination (modulo q (ones M n))) := ext_ex fun F => by
  simp only [knapsack, vsUniform, addNoisyRows, joint, oldEquations, combination, modulo, ex_bind, ex_map, ex_pure]
  rw [ex_unif_parts s]
  simp only [ex_comm _ (unif (Z → r → ZMod q))]
  refine ex_congr fun rows => (ex_comm _ _ _).trans (ex_congr fun a => ?_)
  rw [← ex_ones_equiv fits s, ex_ones_split fits fun f => F _]
  refine ex_congr fun f => ex_congr fun g => congrArg (fun y => F (_, y))
    (Prod.ext (funext fun k => ?_) (error_of_sum s e clean (Sum.elim (f ∘ inl) g)).symm)
  refine Eq.trans ?_ (Equiv.sum_comp s fun j => (Sum.elim (f ∘ inl) g j : ℤ) * Sum.elim rows a j k).symm
  rw [Fintype.sum_sum_type, add_comm]
  exact congrArg₂ (· + ·) rfl (sum_smul_apply g a k)

/-- A uniform target gives a new equation. -/
theorem addNoisyRows_random :
    (ones (Z ⊕ C) n >>= fun f => unif _ >>= addNoisyRows s e (f ∘ inl)) =
      joint (oldEquations r (pure fun i => (e i : ZMod q))) fun _ => newEquation r (inRing (ZMod q) ((· ⬝ᵥ e) <$> ones M n)) :=
  ext_ex fun F => by
    simp only [addNoisyRows, joint, oldEquations, newEquation, inRing, ex_bind, ex_map, ex_pure, ex_unif_pair, dotProduct,
      Int.cast_sum, Int.cast_mul]
    rw [ex_unif_parts s]
    simp only [ex_comm _ (unif (Z → r → ZMod q))]
    refine ex_congr fun rows => (ex_comm _ _ _).trans (ex_congr fun a => ?_)
    rw [ex_comm (unif _), ← ex_ones_equiv fits s]
    simp only [error_of_sum s e clean]
    exact ex_congr fun f => ex_unif_add _ fun y => F (_, y, _)

end

/-! ## One sum -/

variable [Subroutines]

/-- **Random advice that is rarely bad.** A mixture of problems is hard if nearly all of them are. -/
theorem ProgramHard.of_most {Ω X : Type} [Layout X] {ρ : Law Ω} {μ ν : Ω → Law X} {bad : Ω → Prop} (two : 2 ≤ K)
    (rare : ρ.pr bad ≤ ((K ^ (a + 1) : ℕ) : ℝ)⁻¹)
    (h : Always ρ fun ω => ¬ bad ω → ProgramHard (Decision.mk (μ ω) (ν ω)).adv (K ^ (a + 1))) :
    ProgramHard (Decision.mk (ρ >>= μ) (ρ >>= ν)).adv (K ^ a) := fun A attack => by
  have le : K ^ a ≤ K ^ (a + 1) := by poly
  calc _ ≤ ρ.ex fun ω => (Decision.mk (μ ω) (ν ω)).adv A :=
        ρ.abs_ex_sub_le (φ := fun ω => (μ ω).ex (acc A)) (ψ := fun ω => (ν ω).ex (acc A)) fun _ => le_rfl
    _ ≤ ρ.ex fun ω => (if bad ω then 1 else 0) + ((K ^ (a + 1) : ℕ) : ℝ)⁻¹ := ex_mono_supp fun ω possible => by
        split_ifs with unlucky
        · exact ((Decision.adv_le_statDist _ A).trans (statDist_le_one _ _)).trans (le_add_of_nonneg_right (by positivity))
        · exact (h ω possible unlucky A (((attackOps_mono le).lift attack).le le)).trans (zero_add _).ge
    _ ≤ (2 : ℕ) * ((K ^ (a + 1) : ℕ) : ℝ)⁻¹ := by rw [ex_add, ex_const, ← Law.pr, Nat.cast_ofNat]; linarith
    _ ≤ _ := mul_inv_le_inv (Nat.pow_pos (by omega)) (by clear le; poly)

variable {D : Law (N → ℤ)}

omit [Subroutines] in
theorem summands_le_card (weight : Always D (HasOnes w)) : w ≤ #N :=
  let ⟨x, possible⟩ := D.support_nonempty
  (always_iff.1 weight x possible).2 ▸ hammingNorm_le_card_fintype

/-- A sum of `2 w` equations with the errors `e` looks like a new equation, if subset sum is hard with `w` summands. -/
theorem oneSum_fixed (h : ProgramHard (knapsack (u → ZMod q) D).adv (K ^ (a + 24))) (weight : Always D (HasOnes w))
    (rows : #r ≤ #u) (two : 2 ≤ K) (hq : q ≤ K) (hr : #r ≤ K) (hM : #M ≤ K) (e : M → ℤ) (room : #N + hammingNorm e + w ≤ #M)
    (tail : ((ones M (2 * w)).pr fun f => w < hammingNorm (f * e)) ≤ ((K ^ (a + 1) : ℕ) : ℝ)⁻¹) :
    ProgramHard (oneSum r (pure fun i => (e i : ZMod q)) (modulo q (ones M (2 * w)))
      (inRing _ ((· ⬝ᵥ e) <$> ones M (2 * w)))).adv (K ^ a) := by
  obtain ⟨Z, C, _, _, s, noisy, clean⟩ : ∃ (Z C : Type) (_ : Fintype Z) (_ : Fintype C) (s : M ≃ Z ⊕ C),
      (∀ z, e (s.symm (inl z)) ≠ 0) ∧ ∀ c, e (s.symm (inr c)) = 0 :=
    ⟨{i // e i ≠ 0}, {i // ¬ e i ≠ 0}, inferInstance, inferInstance, (Equiv.sumCompl _).symm, (·.2), fun c => not_not.1 c.2⟩
  have size : #M = #Z + #C := by simpa using Fintype.card_congr s
  have errors : hammingNorm e = #Z := by
    rw [← hammingNorm_reindex e s.symm, hammingNorm_eq_sum, Fintype.sum_sum_type]; simp [noisy, clean]
  have met (f : M → ℤ) : hammingNorm (f * e) = hammingNorm fun z => f (s.symm (inl z)) := by
    rw [← hammingNorm_reindex (f * e) s.symm, hammingNorm_eq_sum, hammingNorm_eq_sum, Fintype.sum_sum_type]
    simp only [Pi.mul_apply, mul_eq_zero, noisy, clean, or_false, or_true, ite_true, Finset.sum_const_zero, add_zero]
  have fits : 2 * w ≤ #M := by have := summands_le_card weight; omega
  have fits' : 2 * w ≤ #(Z ⊕ C) := Fintype.card_congr s ▸ fits
  -- Fix the summands that have errors. They are rarely more than `w`.
  rw [oneSum, ← addNoisyRows_real s e clean fits', ← addNoisyRows_random s e clean fits']
  refine .of_most (bad := fun f => w < hammingNorm (f ∘ inl)) two (le_trans (le_of_eq ?_) tail) fun f possible few => ?_
  · simp only [met]
    exact (ex_ones_equiv fits s.symm _).symm
  -- The others are at least `w`, so their sum looks uniform.
  have total := (always_hasOnes fits' f possible).2
  rw [← Sum.elim_comp_inl_inr f, hammingNorm_sumElim] at total
  rw [show hammingNorm (f ∘ inr) = w + (w - hammingNorm (f ∘ inl)) by omega]
  have := Gates.arith (L := K ^ (a + 12)) q (by poly) (by poly)
  exact (h.more_summands (a := a + 12) weight rows (by omega) two hq (by poly) (by omega)).tight (c := 5 * (#M + 1) * (#r + 1))
    (.of_maps (f := addNoisyRows s e (f ∘ inl)) (by unfold addNoisyRows; wire; simp only [cells_array, size]; cost) rfl rfl)
    (Nat.pow_pos (by omega)) (by poly)

omit [Subroutines] in
/-- Uniform errors are just one more entry of each row. -/
theorem oneSum_uniform {B : Prims} (D : Law (M → ℤ)) :
    Tight B (knapsack (Option r → ZMod q) D).adv (oneSum r (unif _) (modulo q D) (unif _)).adv (2 * (#M + 1) * (#r + 1)) := by
  let split : (Option r → ZMod q) ≃ (r → ZMod q) × ZMod q := Equiv.piOptionEquivProd.trans (.prodComm _ _)
  have matrix := ex_unif_equiv ((Equiv.piCongrRight fun _ : M => split).trans (.arrowProdEquivProdArrow ..))
  refine .of_maps (f := fun x => pure ((fun i k => x.1 i (some k), fun i => x.1 i none), fun k => x.2 (some k), x.2 none))
    (by wire; cost) (ext_ex fun F => ?_) (ext_ex fun F => ?_) <;> simp only [oneSum, oldEquations, newEquation, joint_unif]
  · simp only [knapsack, vsUniform, joint, combination, modulo, ex_bind, ex_map, ex_pure, sum_smul_apply]
    rw [← matrix]; rfl
  · simp only [knapsack, vsUniform, ex_bind, ex_pure]
    rw [ex_unif_pair, ex_unif_pair, ← matrix]
    exact ex_congr fun h => ex_unif_equiv split fun y => F ((fun i k => h i (some k), fun i => h i none), y)

/-! ## Many sums -/

/-- The combinations are replaced one at a time. -/
theorem manySums_of_oneSum {ζ φ : Law (M → ZMod q)} {β : Law (ZMod q)} (h : ProgramHard (oneSum r ζ φ β).adv (K ^ (a + 10)))
    (two : 2 ≤ K) (hq : q ≤ K) (hr : #r ≤ K) (hM : #M ≤ K) (hm : #m ≤ K) : ProgramHard (manySums r m ζ φ β).adv (K ^ a) :=
  have := Gates.arith (L := K ^ 2) q (by poly) (by poly)
  h.reduces (Reduces.many (B := gates (K ^ 2)) (c := 3 * (#M + 1) * (#r + 1)) (μ := combination φ) m (oldEquations r ζ)
    (by unfold combination; wire; cost) ((Prog.draw (newEquation r β)).le (by cost))) (by poly) (by poly) (by poly)
    (mul_inv_le_inv (Nat.pow_pos (by omega)) (by poly))

variable (h : ProgramHard (knapsack (u → ZMod q) D).adv (K ^ (a + 50))) (weight : Always D (HasOnes w)) (rows : #r < #u)
  (two : 2 ≤ K) (hq : q ≤ K) (hr : #r ≤ K) (hM : #M ≤ K) (hm : #m ≤ K)
include h weight rows two hq hr hM hm

/-- **Sums of equations with sparse errors look like new equations,** if a subset sum with `w` summands is hard. The old errors
are `e` in a random order, and a new error is the inner product of `e` with a random vector of weight `2 w`. -/
theorem manySums_sparse (e : M → ℤ) (room : #N + hammingNorm e + w ≤ #M)
    (tail : ((ones M (2 * w)).pr fun f => w < hammingNorm (f * e)) ≤ ((K ^ (a + 50) : ℕ) : ℝ)⁻¹) :
    ProgramHard (manySums r m (arranged q e) (modulo q (ones M (2 * w))) (inRing _ ((· ⬝ᵥ e) <$> ones M (2 * w)))).adv
      (K ^ a) := by
  have fits : 2 * w ≤ #M := by have := summands_le_card weight; omega
  have each (π : Equiv.Perm M) : ProgramHard (oneSum r (pure fun i => (e (π i) : ZMod q)) (modulo q (ones M (2 * w)))
      (inRing _ ((· ⬝ᵥ e) <$> ones M (2 * w)))).adv (K ^ (a + 10)) := by
    -- The summands are random, so the order of the errors does not affect how many of them are met.
    have sameError : (· ⬝ᵥ e) <$> ones M (2 * w) = (· ⬝ᵥ fun i => e (π i)) <$> ones M (2 * w) := ext_ex fun F =>
      ((ones M (2 * w)).ex_congr fun f => congrArg F (comp_equiv_dotProduct_comp_equiv f e π).symm).trans
        (ex_ones_equiv fits π fun f => F (f ⬝ᵥ fun i => e (π i)))
    have sameTail : ((ones M (2 * w)).pr fun f => w < hammingNorm (f * fun i => e (π i))) =
        (ones M (2 * w)).pr fun f => w < hammingNorm (f * e) :=
      (ex_ones_equiv fits π _).symm.trans (pr_congr (E := fun f : M → ℤ => w < hammingNorm fun i => (f * e) (π i)) fun f => by
        rw [hammingNorm_reindex])
    rw [sameError]
    exact oneSum_fixed (h.mono (Nat.pow_pos (by omega)) (by poly)) weight rows.le two hq hr hM _ (by rwa [hammingNorm_reindex])
      (sameTail.trans_le (tail.trans (inv_le_inv_nat (Nat.pow_pos (by omega)) (by poly))))
  refine manySums_of_oneSum (fun A attack => ?_) two hq hr hM hm
  have average := (unif (Equiv.Perm M)).abs_ex_sub_le_const fun π => (Decision.adv_eq _ A).ge.trans (each π A attack)
  rw [Decision.adv_eq]
  simp only [oneSum, joint, oldEquations, arranged, ex_bind, ex_map, ex_pure] at average ⊢
  rwa [ex_comm _ (unif (Equiv.Perm M)), ex_comm _ (unif (Equiv.Perm M))]

/-- **Sums of uniform equations look uniform.** -/
theorem manySums_uniform (room : #N + w ≤ #M) :
    ProgramHard (manySums r m (unif _) (modulo q (ones M (2 * w))) (unif _)).adv (K ^ a) := by
  have sum := h.more_summands (a := a + 38) (r := Option r) weight (by rwa [Fintype.card_option]) room two hq (by poly) hM
  rw [← two_mul] at sum
  exact manySums_of_oneSum (sum.tight (oneSum_uniform _) (Nat.pow_pos (by omega)) (by poly)) two hq hr hM hm

end DecodingToLWE
