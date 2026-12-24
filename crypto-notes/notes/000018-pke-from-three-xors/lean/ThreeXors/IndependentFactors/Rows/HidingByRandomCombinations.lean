import Mathlib
import ThreeXors.IndependentFactors.Rows.CombinationsOfColumns
import Foundations.Prob.Predict

/-! # Testing a guess for the hidden bit

The second half of Proposition 16.22: if the embedded problem is hard, then a random combination of uniform columns
hides a sample. The solver guesses the hidden bit and adds a uniform vector to the main column. A right guess
compensates for this change, and a wrong one makes the result uniform. So a distinguisher tells which guess was
right. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Columns

variable {R M W K : Type} [CommRing R] [Module F2 R] [Finite R] [Bits R] [LinearBits R] [AddCommGroup M]
  [Module F2 M] [Module R M] [IsScalarTower F2 R M] [Finite M] [Bits M] [LinearBits M] [Pointwise R M] [Fintype W]
  {C : Columns R M W} {D : Law M} [Finite K] [Nonempty K] [Bits K] {A : K → R}
  {I Ξ Y Θ : Type} [Finite Ξ] [Nonempty Ξ] [Bits Y] [Finite Θ] [Nonempty Θ] {y : I → Ξ → Y} {x : I → F2}
  {σ Z₀ Z S s : ℕ} {ε η : ℝ}

section Mask
variable [DecidableEq W]

/-- The map Ψ of the solver, applied to columns and a sample. It adds `v` to the column `w`, and adds to the sample the
combination `γ` of the new columns and, if the guess `b` is 1, the vector `v`. -/
private def mask (w : W) (b : F2) (γ : W → R) (v : M) (q : (W → M) × M) : (W → M) × M :=
  (q.1 + Pi.single w v, q.2 + b • v + comb γ (q.1 + Pi.single w v))

omit [Module F2 R] [Finite R] [Bits R] [LinearBits R] [IsScalarTower F2 R M] [Finite M] [Bits M] [LinearBits M]
  [Pointwise R M] in
/-- The map commutes with restriction to a public set. -/
private theorem smul_mask (a : R) (w : W) (b : F2) (γ : W → R) (v : M) (q : (W → M) × M) :
    a • mask w b γ v q = mask w b γ (a • v) (a • q) := by
  have scalar : a • b • v = b • a • v := by rcases F2.eq_zero_or_one b with rfl | rfl <;> simp
  simp only [mask, Prod.smul_mk, smul_add, smul_comb, Prod.smul_fst, Prod.smul_snd, scalar, ← Pi.single_smul']

omit [Finite R] [Bits R] [LinearBits R] [Finite M] [Bits M] [LinearBits M] [Pointwise R M] in
/-- Moving the true values `c` out of the multipliers turns the constant term into the value of the forms, and adds the
hidden bit `x` to the guess. -/
private theorem mask_add {w : W} {c : W → R} {x : F2} (hc : c w = x • (1 : R)) (b : F2) (γ : W → R) (v : M)
    (q : (W → M) × M) : mask w b (γ + c) v q = mask w (x + b) γ v (q.1, q.2 + comb c q.1) := by
  simp only [mask, comb_add_left, comb_add_single c, hc, smul_one_smul, add_smul]
  congr 1
  abel

omit [Module F2 R] [Finite R] [LinearBits R] [IsScalarTower F2 R M] [Finite M] in
/-- The map has a circuit of linear size. -/
private theorem hasCirc_mask (width : Width R M W σ) (w : W) (b : F2) (γ : W → R) :
    HasCirc (fun p : M × (W → M) × M => mask w b γ p.1 p.2) (2 * σ) := by
  have free {β : Type} [Bits β] {f : (M × (W → M) × M) × (W → M) → β} (h : IsProj f) : HasCirc f 0 := h.hasCirc
  have shift : HasCirc (fun p : M × (W → M) × M => p.2.1 + Pi.single w p.1) (0 + 0 + len (W → M)) :=
    (IsProj.hasCirc (by fun_prop)).add (IsProj.hasCirc ((IsProj.const 0).update w IsProj.id.fst))
  have scalar : IsProj fun p : (M × (W → M) × M) × (W → M) => b • p.1.1 := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp only [zero_smul, one_smul] <;> fun_prop
  have := width.add_le
  exact (shift.share ((free IsProj.id.snd).prodMk (((free IsProj.id.fst.snd.snd).add (free scalar)).add
    (hasCirc_const_comb γ IsProj.id.snd)))).mono (by rw [len_fun]; omega)

variable (C D) in
/-- What the solver hands to the distinguisher in the ideal case of uniform columns. Here `b` is 0 for a right guess and
1 for a wrong one. -/
private noncomputable def masked (b : F2) : Law ((W → M) × M) :=
  (unif (C.space × C.coeffs)).bind fun p => ((unifOn C.ranges).prod D).map (mask C.main b p.2.1 p.1.1)

omit [Bits R] [LinearBits R] [IsScalarTower F2 R M] [Bits M] [LinearBits M] [Pointwise R M] in
/-- After `v` is added to one of them, the columns are still uniform, and independent of `v`. -/
private theorem masked_eq (b : F2) : masked C D b = (unifOn C.ranges).bind fun T => D.bind fun d =>
    (unifOn C.coeffs).bind fun γ => (unifOn C.space).map fun v => (T, d + comb γ T + b • v) := by
  have shift (v : C.space) : (Pi.single C.main v : W → M) ∈ C.ranges := fun w _ => by
    by_cases h : w = C.main
    · simp [h, C.range_main]
    · simp [h]
  calc _ = (unif (C.space × C.coeffs)).bind fun p => (unifOn C.ranges).bind fun T =>
          D.map fun d => (T, d + comb p.2.1 T + b • p.1.1) := Law.bind_congr _ fun p => by
        conv_rhs => rw [← unifOn_map_add (shift p.1)]
        simp only [Law.prod, Law.bind_map, Law.map_map, Law.map_bind, mask, add_right_comm _ (b • _)]
    _ = _ := by
        rw [Law.bind_comm]
        refine Law.bind_congr _ fun T => (Law.bind_comm ..).trans (Law.bind_congr _ fun d => ?_)
        exact law_prod' fun p : C.space × C.coeffs => (T, d + comb p.2.1 T + b • p.1.1)

omit [Bits R] [LinearBits R] [IsScalarTower F2 R M] [Bits M] [LinearBits M] [Pointwise R M] in
/-- With a wrong guess the distinguisher sees uniform columns and a uniform sample. -/
private theorem masked_one (mem : D.pr (· ∈ C.space) = 1) :
    masked C D 1 = (unifOn C.ranges).prod (unifOn C.space) := by
  rw [masked_eq]
  refine unifOn_bind_congr fun T hT => (Law.bind_congr_of_pr mem fun d hd => ?_).trans (D.bind_const _)
  refine (unifOn_bind_congr fun γ hγ => ?_).trans (Law.bind_const ..)
  have sum : d + comb γ T ∈ C.space :=
    add_mem hd (sum_mem fun w _ => C.smul_mem w _ (hγ w trivial) _ (hT w trivial))
  conv_rhs => rw [← unifOn_map_add sum]
  simp only [Law.map_map, one_smul, add_comm]

end Mask

omit [LinearBits R] in
/-- **Proposition 16.22,** for any embedded problem. If its bit cannot be predicted, then a sample of `D` plus a random
combination of uniform columns looks uniform given the columns. -/
theorem Embedding.comb (E : C.Embedding D A y x Θ Z₀ S ε) (width : Width R M W σ) (hA : HasCirc A σ)
    (mem : D.pr (· ∈ C.space) = 1) (hard : ¬Predicted y x Z η) (hS : s + 4 * σ ≤ S) (hZ : Z₀ + s + 3 * σ ≤ Z) :
    C.Comb D A s (2 * η + 2 * ε) := by
  classical
  intro test circ
  -- The bit `ς` says which answer of the distinguisher speaks for a right guess.
  obtain ⟨ς, predict⟩ := exists_predict (Ω := (K × Ξ × Θ) × C.space × C.coeffs)
    fun b => (onSet A (masked C D b)).map test
  -- The solver makes a guess `b`, runs the distinguisher on the masked embedding, and keeps or flips the guess.
  let B (b : F2) (k : K) (θ : Θ) (p : C.space × C.coeffs) (u : Y) : F2 :=
    test (k, A k • mask C.main b p.2.1 p.1.1 (E.cols θ u, E.const θ u))
  refine not_lt.1 fun gap => hard ⟨F2 × K × Θ × C.space × C.coeffs, inferInstance, inferInstance,
    fun (b, k, θ, p) u => B b k θ p u + (b + ς), fun (b, k, θ, p) => ?_, fun i => ?_⟩
  -- The size of the solver.
  · have sample := (hasCirc_mask width C.main b p.2.1).comp (((IsProj.const p.1.1).hasCirc (s := 0)).prodMk (E.circ θ))
    have := width.add_le
    exact (((circ.comp_proj ((IsProj.const k).prodMk (isProj_const_smul (A k) .id))).comp sample).op (· + ·)
      ((IsProj.const _).hasCirc (s := 0))).mono (by omega)
  -- Up to `ε`, the distinguisher sees `masked` at the sum of the guess and the hidden bit.
  have near (b : F2) : (law fun ((k, ξ, θ), p) => B b k θ p (y i ξ)) ≈[0, ε]
      (onSet A (masked C D (x i + b))).map test := by
    let Ψ (p : C.space × C.coeffs) (q : K × (W → M) × M) := (q.1, mask C.main (x i + b) p.2.1 (A q.1 • p.1.1) q.2)
    have hΨ (p) : HasCirc (Ψ p) (3 * σ) :=
      ((hA.comp_proj IsProj.id.fst).share ((IsProj.id.fst.fst.hasCirc (s := 0)).prodMk
        ((hasCirc_mask width ..).comp_proj ((isProj_smul_const IsProj.id.snd p.1.1).prodMk IsProj.id.fst.snd)))).mono
        (by omega)
    have close := Indist.bind (unif _) fun p => (E.hidden i).map (s' := s) (hΨ p) (by omega)
    convert close.map circ (Nat.zero_add s).le using 1
    · -- The uniform multipliers absorb the unknown values of the wires.
      let c (q : K × Ξ × Θ) : C.space × C.coeffs := (0, ⟨_, fun w _ => E.value_mem i q.2.1 q.2.2 w⟩)
      rw [← law_comp_snd fun q => law_add_right (c q), law_prod', onSet_law]
      refine Law.bind_congr _ fun p => law_congr fun q => ?_
      simp only [B, Ψ, c, Prod.fst_add, Prod.snd_add, add_zero, Submodule.coe_add]
      rw [mask_add (E.value_main ..), smul_mask]
    · simp only [onSet, masked, Law.bind_map, Law.map_map, Ψ, smul_mask]
      exact Law.bind_comm ..
  -- A right guess gives one side of the claim and a wrong guess the other, so the solver has the advantage `η`.
  have found := predict (x i) _ ε near
  have zero : masked C D 0 = (unifOn C.ranges).bind fun T => D.bind fun d =>
      (unifOn C.coeffs).map fun γ => (T, d + Keys.comb γ T) := by
    simp only [masked_eq, zero_smul, add_zero, Law.map_const]
    rfl
  rw [masked_one mem, zero, abs_sub_comm] at found
  let e : (F2 × K × Θ × C.space × C.coeffs) × Ξ ≃ F2 × (K × Ξ × Θ) × C.space × C.coeffs :=
    ⟨fun ((b, k, θ, p), ξ) => (b, (k, ξ, θ), p), fun (b, (k, ξ, θ), p) => ((b, k, θ, p), ξ), fun _ => rfl, fun _ => rfl⟩
  rw [← law_bijective e.bijective] at found
  exact le_trans (by simp only [Law.pr_map]; linarith) found

end Pke.Keys.Columns
