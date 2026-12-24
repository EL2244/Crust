import DecodingToLWE.Preliminaries.Programs.Elimination
import DecodingToLWE.Tools.SearchToDecision

/-! # Pseudorandomness survives conditioning (Lemma 7.4)

Twice the proof builds a pseudorandom law that is the desired subset sum only with some noticeable probability. That is enough.
A distinguisher for the subset sum would find its solution, and a solution can be checked. A uniform instance almost never has
one, so finding one even occasionally would show that the whole law is not uniform. -/

noncomputable section
namespace DecodingToLWE
open Classical Matrix
local prefix:max "#" => Fintype.card
variable {Q J K : ℕ} [NeZero Q] {r l N I V : Type} [Fintype r] [Fintype l] [Fintype N] [Fintype I] [Fintype V] [Nonempty V]

/-- **Lemma 7.4.** Suppose that the real case of a subset sum is dense in a pseudorandom law `Z`, that its solution always passes
an efficient check, and that for a uniform instance hardly anything does. Then the subset sum is pseudorandom. -/
theorem ProgramHard.of_dense_of_check [Subroutines] {D : Law ((N → ℤ) × (r → ZMod Q))} {Z : Law ((N → r → ZMod Q) × (r → ZMod Q))}
    (h : ProgramHard (vsUniform Z).adv (K ^ 50)) (dense : ∀ x, (K : ℝ)⁻¹ * (noisyKnapsack D).real.mass x ≤ Z.mass x)
    {check : ((N → r → ZMod Q) × (r → ZMod Q)) × (N → ZMod 2) → Bool} (efficient : Fn (gates (K ^ 2)) check (K ^ 40))
    (complete : Always (planted D) (check · = true))
    (sound : (unif _).pr (fun x => ∃ z, check (x, z) = true) ≤ ((K ^ 50 : ℕ) : ℝ)⁻¹)
    (power : 2 ^ J = Q) (two : 2 ≤ K) (hQ : Q ≤ K) (hr : #r ≤ K) (hN : #N ≤ K) : ProgramHard (noisyKnapsack D).adv K := by
  have pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  -- Run a solver and check its answer.
  have solveAndCheck : Reduces (gates (K ^ 2)) (vsUniform Z).adv (findSolution D).adv 1 (K ^ 40)
      fun ε => K * (ε + ((K ^ 50 : ℕ) : ℝ)⁻¹) := by
    refine .one (W := fun A x => (fun z => check (x, z)) <$> A x)
      (fun B' _ Ω _ run T solver => by wire [solver, efficient]; omega) fun A ε advantage => ?_
    let passes x := (A x).pr fun z => check (x, z) = true
    replace advantage : Z.ex passes - (unif _).ex passes ≤ ε := (le_abs_self _).trans advantage
    have onUniform : (unif _).ex passes ≤ 0 + (unif _).pr fun x => ∃ z, check (x, z) = true :=
      Law.ex_le_add_pr _ le_rfl (fun _ => pr_le_one _ _) fun x none => (Law.pr_eq_zero _ fun z ok => none ⟨z, ok⟩).le
    have onSubsetSum : (findSolution D).adv A ≤ (noisyKnapsack D).real.ex passes :=
      ex_mono_supp (μ := planted D) (g := fun p => passes p.1) fun p possible =>
        pr_mono (E := (· = p.2)) fun _ found => by rw [found]; exact complete p possible
    have onZ : (K : ℝ)⁻¹ * (noisyKnapsack D).real.ex passes ≤ Z.ex passes := by
      rw [ex_eq_sum_mass, ex_eq_sum_mass, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (dense x) (pr_nonneg _ _))
    exact onSubsetSum.trans ((inv_mul_le_iff₀ pos).1 (by linarith))
  refine ProgramHard.pseudorandom (h.reduces solveAndCheck (by poly) (by poly) (by poly) ?_) power two hQ hr hN
  refine le_trans (le_of_eq ?_) (mul_inv_le_inv (F := K * 2) (L := K ^ 50) (Nat.pow_pos (by omega)) (by poly))
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, two_mul]

/-! ## Regular solutions

In both applications the solution is regular, and it is checked on some rows `exact` that have no errors. -/

/-- On the rows `exact`, the target is the sum of entry `b i` of each list `i`. -/
abbrev Solves (exact : l → r) (x : (I × V → r → ZMod Q) × (r → ZMod Q)) (b : I → V) : Prop :=
  x.2 ∘ exact = (∑ i, x.1 (i, b i)) ∘ exact

omit [Nonempty V] in
/-- By a union bound, a uniform instance rarely has a solution. -/
theorem pr_solvable (exact : l ↪ r) (two : 2 ≤ Q) :
    ((unif ((I × V → r → ZMod Q) × (r → ZMod Q))).pr fun x => ∃ b, Solves exact x b) ≤ (#V ^ #I : ℕ) * 2⁻¹ ^ #l := by
  rw [← Fintype.card_fun]
  refine Law.pr_exists_le_card_mul_const _ fun b => ?_
  rw [pr_unif_prod]
  refine ex_le fun a => (ex_unif_onto (fun y : r → ZMod Q => y ∘ exact) (fun _ _ => rfl) exact.injective.surjective_comp_right
    fun y => @ite _ (y = (∑ i, a (i, b i)) ∘ exact) (propDecidable _) 1 0).trans_le ?_
  rw [← Law.pr, pr_eq, unif_mass, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Nat.cast_pow, ← inv_pow]
  gcongr; exact_mod_cast two

/-- **Lemma 7.4 for regular solutions.** There must be so many rows without errors that a uniform instance has no solution. -/
theorem ProgramHard.of_dense [Subroutines] {D : Law ((I × V → ℤ) × (r → ZMod Q))} {Z : Law ((I × V → r → ZMod Q) × (r → ZMod Q))}
    (h : ProgramHard (vsUniform Z).adv (K ^ 50)) (dense : ∀ x, (K : ℝ)⁻¹ * (noisyKnapsack D).real.mass x ≤ Z.mass x)
    (exact : l ↪ r) (regular : Always D fun p => (∃ b, regularVector b = p.1) ∧ ∀ i, p.2 (exact i) = 0) (power : 2 ^ J = Q)
    (pos : J ≠ 0) (hQ : Q ≤ K) (hr : #r ≤ K) (hN : #I * #V ≤ K) (rare : #V ^ #I * K ^ 50 ≤ 2 ^ #l) :
    ProgramHard (noisyKnapsack D).adv K := by
  have modulus : 2 ≤ Q := power ▸ Nat.one_lt_two_pow pos
  have two : 2 ≤ K := modulus.trans hQ
  have hl : #l ≤ K := (Fintype.card_le_of_embedding exact).trans hr
  have hI : #I ≤ K := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hN
  have := Gates.bits (L := K ^ 2) (by poly)
  have := Gates.arith (L := K ^ 2) Q (by poly) (by poly)
  -- The check looks for a 1 in each block of its candidate.
  obtain ⟨position, search, finds⟩ := Elimination.find_pivot (B := gates (K ^ 2)) (n := V) Finset.univ
  refine h.of_dense_of_check dense (check := fun p => decide (Solves exact p.1 fun i => position fun j => p.2 (i, j)))
    (Prog.le (c := 20 * (#I * #V + 1) * (#I + 1) * (#r + #l + 1)) ?efficient (by poly)) ?complete ?sound power two hQ hr
    (by rwa [Fintype.card_prod])
  case efficient =>
    have positions : Fn (gates (K ^ 2)) (fun (z : I × V → ZMod 2) i => position fun j => z (i, j)) (#I * (8 * #V + 2)) := by
      wire [search]; cost
    have sum := Prog.call₂ (X := ((I × V → r → ZMod Q) × (r → ZMod Q)) × (I × V → ZMod 2))
      ((Adds.vec (gates (K ^ 2)) (ZMod Q) r).chosen I V) Fn.id.fst.fst (Prog.call positions Fn.id.snd)
    exact (Fn.eqVec (Fn.reindex (r := exact) Fn.id.fst.snd) (Fn.reindex (r := exact) sum)).le (by clear * -; cost)
  case complete =>
    refine (always_true _).bind fun a _ => regular.bind fun ⟨x, e⟩ ⟨⟨b, (hb : _ = x)⟩, clean⟩ => Always.pure (decide_eq_true ?_)
    subst hb
    have found (i : I) : (position fun j => (regularVector b (i, j) : ZMod 2)) = b i := by
      have one := finds (fun j => (regularVector b (i, j) : ZMod 2)) ⟨b i, Finset.mem_univ _, by simp [regularVector]⟩
      generalize position _ = j at one ⊢
      exact by_contra fun other => by simp [regularVector, other] at one
    simp only [Solves, found, sum_pick_smul]
    exact funext fun k => by simpa [Finset.sum_apply] using clean k
  case sound =>
    exact le_trans (pr_mono fun x ⟨_, ok⟩ => ⟨_, of_decide_eq_true ok⟩)
      ((pr_solvable exact modulus).trans (mul_half_pow_le (Nat.pow_pos (by omega)) rare))

/-- The case without errors. -/
theorem ProgramHard.subsetSum_of_dense [Subroutines] {Z : Law ((I × V → r → ZMod (2 ^ J)) × (r → ZMod (2 ^ J)))}
    (h : ProgramHard (vsUniform Z).adv (K ^ 50))
    (dense : ∀ x, (K : ℝ)⁻¹ * (subsetSumIn (r → ZMod (2 ^ J)) I V).real.mass x ≤ Z.mass x) (pos : J ≠ 0) (hQ : 2 ^ J ≤ K)
    (hr : #r ≤ K) (hN : #I * #V ≤ K) (rare : #V ^ #I * K ^ 50 ≤ 2 ^ #r) :
    ProgramHard (subsetSumIn (r → ZMod (2 ^ J)) I V).adv K := by
  rw [subsetSumIn, knapsack_eq_noisyKnapsack] at dense ⊢
  exact h.of_dense dense (.refl r) (Always.map (Always.map fun b _ => ⟨⟨b, rfl⟩, fun _ => rfl⟩)) rfl pos hQ hr hN rare

end DecodingToLWE
