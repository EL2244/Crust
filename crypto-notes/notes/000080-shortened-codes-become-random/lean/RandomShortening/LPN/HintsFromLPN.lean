import Shared.Cryptography.OneWay.Counting
import Shared.Probability.Fourier.Bias
import RandomShortening.LPN.Attempts
import RandomShortening.LPN.Decoder

/-!
# An LPN solver decodes with hints (Proposition 3.1(a))

The `n = M G` reduced equations make `G = ⌈7 / ε⌉` nearly independent instances of LPN, one of which the solver almost
surely solves. So for most choices of the revealed positions, a single attempt has a noticeable chance. The decoder does
not know the number of errors, and guesses it. The true solution is recognized as the only vector that violates at most a
quarter of the equations, so attempts can be repeated. The paper draws them at random. Here they are wired in, and the
final circuit uses no random bits at all.
-/

noncomputable section

namespace RandomShortening

open Complexity Cryptography Filter Finset Matrix Real

namespace LPN

variable {Ω Ξ α : Type} {b k k₀ L M G S T : ℕ}

/-! ## Most hints are good -/

/-- Disjoint groups of independent samples are independent. -/
theorem ex_prod_groups (ν : Law α) (φ : (Fin M → α) → ℝ) :
    (ν.iid (Fin (M * G))).ex (fun u => ∏ g, φ fun i => u (finProdFinEquiv (i, g))) = (ν.iid (Fin M)).ex φ ^ G := by
  have := congrArg (·.ex fun u : Fin G × Fin M → α => ∏ g, φ fun i => u (g, i))
    ((Law.pi_map_comp (fun _ : Fin (M * G) => ν) (finProdFinEquiv.injective.comp Prod.swap_injective)).trans
      (Law.pi_uncurry _))
  exact this.trans ((Law.ex_pi_prod (fun _ : Fin G => ν.iid (Fin M)) fun _ => φ).trans (by simp))

/-- Draw `ω` and then `ξ`, and suppose that the source `ν ξ` imitates `ν₀` on `G` groups of samples at once. If a test
passes often enough on `ν₀`, then for most `ω` it passes on the source with probability `1 / 2G`. -/
theorem pr_good_of_close (ρ : Law Ω) (σ : Ω → Law Ξ) (ν : Ξ → Law α) (ν₀ : Law α) {φ : (Fin M → α) → ℝ}
    (nonneg : ∀ u, 0 ≤ φ u) (le_one : ∀ u, φ u ≤ 1) (often : 7 ≤ G * (ν₀.iid (Fin M)).ex φ)
    (close : Close (1 / 20) (ρ.bind fun ω => (σ ω).bind fun ξ => (ν ξ).iid (Fin (M * G))) (ν₀.iid (Fin (M * G)))) :
    3 / 5 ≤ ρ.pr fun ω => 1 / 2 ≤ G * (σ ω).ex fun ξ => ((ν ξ).iid (Fin M)).ex φ := by
  have all_fail := (le_abs_self _).trans <| close.abs_ex_sub_le
    (φ := fun u => ∏ g, (1 - φ fun i => u (finProdFinEquiv (i, g))))
    (fun _ => prod_nonneg fun _ _ => sub_nonneg.2 (le_one _))
    (fun _ => prod_le_one₀ (fun _ _ => sub_nonneg.2 (le_one _)) fun _ _ => sub_le_self _ (nonneg _))
  simp only [Law.ex_bind, ex_prod_groups _ fun u => 1 - φ u, Law.ex_sub, Law.ex_const] at all_fail
  have ideal : (1 - (ν₀.iid (Fin M)).ex φ) ^ G ≤ 8⁻¹ :=
    calc _ ≤ _ := one_sub_pow_le_exp_neg_mul (Law.ex_le_const _ le_one) G
      _ ≤ exp (-7) := exp_le_exp.2 (by linarith)
      _ ≤ 8⁻¹ := Real.exp_neg 7 ▸ inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 7])
  have bad : ρ.pr (fun ω => ¬1 / 2 ≤ G * (σ ω).ex fun ξ => ((ν ξ).iid (Fin M)).ex φ) ≤
      ρ.ex fun ω => 2 * (σ ω).ex fun ξ => (1 - ((ν ξ).iid (Fin M)).ex φ) ^ G := by
    refine Law.pr_le_ex _ (fun ω => mul_nonneg zero_le_two (Law.ex_nonneg _ _ fun _ =>
      pow_nonneg (sub_nonneg.2 (Law.ex_le_const _ le_one)) _)) fun ω rare => ?_
    have := (σ ω).ex_mono fun ξ =>
      one_sub_mul_le_one_sub_pow ((((ν ξ).iid (Fin M)).ex_le_const le_one).trans one_le_two) G
    rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul] at this
    linarith [not_le.1 rare]
  rw [Law.pr_not, Law.ex_const_mul] at bad
  linarith

/-! ## The circuit -/

/-- The input of a decoder without random bits. -/
abbrev Input (b k₀ L : ℕ) : Type := System L k₀ × (Fin b → Str L × F2) × Str 0

/-- The vector violates at most a quarter of the equations. -/
abbrev Near (system : System L k₀) (x : Str k₀) : Prop := 4 * hammingDist (system.1 *ᵥ x) system.2 ≤ L

/-- In a balanced system with few errors, only the true solution passes this test. -/
theorem near_iff {A : Matrix (Fin L) (Fin k₀) F2} [NeZero L] (balanced : Balanced A) (two : 2 ≤ k₀) {x x' : Str k₀}
    {y : Str L} (near : (hammingDist (A *ᵥ x) y : ℝ) ≤ 1 / 64 * L) : Near (A, y) x' ↔ x' = x := by
  have pos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  rw [Near, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨fun passes => by_contra fun ne => ?_, fun same => by rw [same]; linarith⟩
  have far := (balanced.le_hammingDist two ne).trans (Nat.cast_le.2 (hammingDist_triangle_right _ _ y))
  rw [Fintype.card_fin, Nat.cast_add] at far
  linarith

theorem hasCirc_near (two : 2 ≤ S) (hk₀ : k₀ ≤ S) (hL : L ≤ S) :
    HasCirc (fun p : Input b k₀ L × Str k₀ => if Near p.1.1 p.2 then (1 : F2) else 0) (11 * S ^ 3) := by
  have residual := ringCirc_F2.subVec (X := Input b k₀ L × Str k₀)
    (ringCirc_F2.mulVec (IsProj.id.fst.fst.fst.hasCirc (s := 0)) (IsProj.id.snd.hasCirc (s := 0)))
    (IsProj.id.fst.fst.snd.hasCirc (s := 0))
  have count := hasCirc_count (b := fun i (e : Str L) => e i) (m := S) (fun i => (IsProj.apply i).hasCirc (s := 0))
    (by simpa using hL) fun w => if 4 * w ≤ L then 1 else 0
  refine ((count.comp residual).congr fun p => ?_).mono ?_
  · simp only [Near, card_ones_eq_hammingNorm, hammingDist_eq_hammingNorm_sub]
  · have power (i : ℕ) (h : i ≤ 3) : S ^ i ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) h
    simp only [Fintype.card_fin]
    linarith [Nat.pow_le_pow_left (by omega : S + 2 ≤ 2 * S) 3, Nat.mul_le_mul hL hk₀, power 1 (by decide),
      power 2 (by decide)]

/-- The rows at the revealed positions, as a circuit reads them from its input. -/
def revealedRows (a : Input b k₀ L) : Matrix (Fin b) (Fin k₀) F2 := (of fun j => (a.2.1 j).1) * a.1.1

theorem revealedRows_hints (A : Matrix (Fin L) (Fin k₀) F2) (y c : Str L) (revealed : Fin b → Fin L) (bits : Str 0) :
    revealedRows ((A, y), hints c revealed, bits) = A.submatrix revealed id :=
  Matrix.ext fun j i => by simp [revealedRows, hints, Matrix.mul_apply, Pi.single_apply]

theorem hasCirc_revealedRows (hb : b ≤ S) (hk₀ : k₀ ≤ S) (hL : L ≤ S) :
    HasCirc (revealedRows : Input b k₀ L → _) (2 * S ^ 3) := by
  have positions : IsProj fun a : Input b k₀ L => of fun j => (a.2.1 j).1 :=
    Noise.isProj_matrix fun j i => show IsProj fun a : Input b k₀ L => (a.2.1 j).1 i by fun_prop
  exact (ringCirc_F2.matrixMul (n := S) (by simpa using hb) (by simpa using hL) (by simpa using hk₀)
    (positions.hasCirc (s := 0)) (IsProj.id.fst.fst.hasCirc (s := 0))).mono (by omega)

/-- A circuit that finds a vector that passes the test, whenever one attempt has a noticeable chance to. -/
theorem exists_decoder {solve : Matrix (Fin M) (Fin k) F2 × Str M → Str k} (size : HasCirc solve T) (hT : 1 ≤ T)
    (large : 1000 ≤ S) (hb : b ≤ S) (hk : k ≤ S) (hk₀ : k₀ ≤ S) (hL : L ≤ S) (hM : M ≤ S)
    (coins : Law (Choices k k₀ L M)) :
    ∃ decode : Input b k₀ L → Str k₀, HasCirc decode (S ^ 12 * T) ∧ ∀ a,
      1 / (S ^ 3 : ℕ) ≤ coins.pr (fun c => Near a.1 (attempt solve c a.1.1 a.1.2 (revealedRows a) fun j => (a.2.1 j).2)) →
      Near a.1 (decode a) := by
  have pos : 0 < S := by omega
  have power (i j : ℕ) (h : i ≤ j) : S ^ i ≤ S ^ j := Nat.pow_le_pow_right pos h
  have each (c : Choices k k₀ L M) := hasCirc_attempt (X := Input b k₀ L) solve size pos hb hk hk₀ hM c
    (w := fun a j => (a.2.1 j).2) IsProj.id.fst.fst IsProj.id.fst.snd (hasCirc_revealedRows hb hk₀ hL) (by fun_prop)
  have check := hasCirc_near (b := b) (by omega) hk₀ hL
  obtain ⟨decode, small, correct⟩ :=
    exists_circuit_of_attempts (valid := fun (a : Input b k₀ L) x => Near a.1 x) coins each check (Nat.pow_pos (n := 3) pos)
  have input : len (Input b k₀ L) + 1 ≤ S * S ^ 2 := by
    simp only [len_prod, len_matrix, len_fun, len_F2, Fintype.card_fin]
    linarith [Nat.mul_le_mul hL hk₀, Nat.mul_le_mul hb hL, power 1 2 (by decide), Nat.mul_le_mul_right (S ^ 2) large]
  have round : 11 * S ^ 3 + 2 * (T + 200 * S ^ 5) + 3 * len (Str k₀) ≤ S * (S ^ 5 * T) := by
    simp only [len_fun, len_F2, Fintype.card_fin]
    linarith [power 1 5 (by decide), power 3 5 (by decide), Nat.mul_le_mul_left (S ^ 5) hT,
      Nat.mul_le_mul_right T (power 0 5 (by decide)), Nat.mul_le_mul_right (S ^ 5 * T) large]
  exact ⟨decode, small.mono ((Nat.mul_le_mul (Nat.mul_le_mul_left _ input) round).trans_eq (by ring)), correct⟩

/-! ## The reduction -/

/-- For each possible number `w` of errors, some extra noise raises the rate from `w / L` to `μ`. -/
theorem exists_extra (M L : ℕ) {μ : ℝ} (half : μ ≤ 1 / 2) (w : ℕ) : ∃ extra : Law (Str M), w / L ≤ μ →
    bernoulliBits (Fin M) μ = extra.bind fun e' => (bernoulliBits (Fin M) (w / L)).map (· + e') := by
  by_cases le : w / L ≤ μ
  · obtain ⟨q, -, -, raises⟩ := exists_bernoulli_add (ι := Fin M) (by positivity) le half
    exact ⟨_, fun _ => raises⟩
  · exact ⟨.pure 0, fun h => (le h).elim⟩

private theorem chance_le {p : ℝ} (hG : G ≤ k₀) (large : 1000 ≤ k₀) (nonneg : 0 ≤ p) (likely : 1 / 8 ≤ G * p) :
    1 / ((L + k₀ : ℕ) : ℝ) ^ 3 ≤ 1 / ((L + 1 : ℕ) : ℝ) * p := by
  have : 8 * G * (L + 1) ≤ (L + k₀) ^ 3 := by
    rw [pow_three']
    gcongr <;> omega
  have : (8 * G * (L + 1 : ℕ) : ℝ) ≤ (L + k₀ : ℕ) ^ 3 := by exact_mod_cast this
  have pos : (0 : ℝ) < (L + 1 : ℕ) := Nat.cast_pos.2 L.succ_pos
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 (by omega)) 3) pos]
  linarith [mul_le_mul_of_nonneg_left this nonneg, mul_le_mul_of_nonneg_left likely pos.le]

/-- The reduction, given that the reduced equations are nearly those of LPN. -/
theorem decodesWithHints_of_close [NeZero L] {μ ε : ℝ} (solver : SolvesLPN k M μ T ε) (hT : 1 ≤ T) (rate : μ ≤ 1 / 64)
    (groups : 7 ≤ G * ε) (large : 1000 ≤ k₀) (hk : k ≤ k₀) (hM : M ≤ k₀) (hG : G ≤ k₀)
    (small : (1 : ℝ) / 2 ^ k ≤ 1 / 100)
    (close : ∀ A : Matrix (Fin L) (Fin k₀) F2, Balanced A → ∀ e : Str L,
      Close (1 / 20) (reducedSample A e k (M * G)) ((unif _).prod (bernoulliBits _ (hammingNorm e / L)))) :
    DecodesWithHints (unif (Str 0)) k k₀ L μ ((L + k₀) ^ 12 * T) := by
  obtain ⟨solve, size, solves⟩ := solver
  choose extra raises using exists_extra M L (by linarith : μ ≤ 1 / 2)
  obtain ⟨decode, size, correct⟩ := exists_decoder (S := L + k₀) (b := k₀ - k) (k₀ := k₀) (L := L) size hT (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) ((unif (Fin (L + 1))).bind fun w => choices (extra w))
  refine ⟨decode, size, fun A y x balanced near => ?_⟩
  have L_pos : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have unique (x') := near_iff balanced (by omega) (x' := x') (near.trans (mul_le_mul_of_nonneg_right rate L_pos.le))
  obtain ⟨e, rfl⟩ : ∃ e, y = A *ᵥ x + e := ⟨y - A *ᵥ x, by abel⟩
  have errors : hammingDist (A *ᵥ x) (A *ᵥ x + e) = hammingNorm e := by simp [hammingDist_eq_hammingNorm_sub]
  rw [errors, ← div_le_iff₀ L_pos] at near
  rw [← ex_success_lpn solve (raises _ near)] at solves
  -- For most hints, the solver has a chance of `1 / 2G` on one group of reduced equations.
  have most := pr_good_of_close (unif (Fin (k₀ - k) → Fin L)) (fun revealed => uniformBasis k (A.submatrix revealed id))
    (reducedEquation A e) _ (success_nonneg solve) (success_le_one solve)
    (groups.trans (mul_le_mul_of_nonneg_left solves G.cast_nonneg)) (close_reducedEquations (close A balanced e))
  have dependent := pr_dependent_le_of_sq_le (n := 10) balanced (by decide) (by omega) (Nat.sub_add_cancel hk).le
  rw [Nat.cast_ofNat] at dependent
  rw [Law.pr_prod']
  refine Law.const_le_ex _ fun bits => ?_
  suffices (3 / 5 : ℝ) ≤ (unif (Fin (k₀ - k) → Fin L)).pr (fun J => ¬LinearIndependent F2 fun j => A (J j)) +
      (unif (Fin (k₀ - k) → Fin L)).pr fun revealed => decode ((A, A *ᵥ x + e), hints (A *ᵥ x) revealed, bits) = x by
    linarith
  -- If such hints have independent rows, then an attempt has a noticeable chance, and so the circuit succeeds.
  refine most.trans (Law.pr_le_add _ fun revealed good => imp_iff_not_or.1 fun independent => ?_)
  refine (unique _).1 (correct ((A, A *ᵥ x + e), hints (A *ᵥ x) revealed, bits) ?_)
  simp only [unique, Law.pr_bind, revealedRows_hints, Nat.cast_pow]
  -- The number of errors is guessed right with probability `1 / (L + 1)`.
  refine le_trans ?_ (Law.mass_mul_le_ex _ (fun _ => Law.pr_nonneg _ _)
    (⟨hammingNorm e, Nat.lt_succ_of_le (by simpa using hammingNorm_le_card_fintype (x := e))⟩ : Fin (L + 1)))
  rw [mass_unif, Fintype.card_fin]
  have attempt := le_pr_attempt solve (extra := extra (hammingNorm e)) (R := A.submatrix revealed id) independent
    (Nat.sub_add_cancel hk) A x e
  exact chance_le hG large (Law.pr_nonneg _ _) ((mul_le_mul_of_nonneg_left attempt G.cast_nonneg).trans' (by linarith))

end LPN

open LPN in
/-- **Proposition 3.1(a).** -/
theorem hintsFromLPN : HintsFromLPN := by
  obtain ⟨n₀, close⟩ := eventually_atTop.1 <|
    (eventually_large.mono randomnessWithoutNoise).and (by growth : ∀ᶠ n : ℕ in atTop, 8 / (n : ℝ) ^ 2 ≤ 1 / 100)
  refine ⟨12, ?_⟩
  filter_upwards [eventually_ge_atTop (n₀ + 1000), (by growth : ∀ᶠ k : ℕ in atTop, (1 : ℝ) / 2 ^ k ≤ 1 / 100)]
    with k large small
  intro μ rate M hM T hT ε ε_pos solver k₀ huge L _
  have groups : 7 ≤ ⌈7 / ε⌉₊ * ε := (div_le_iff₀ ε_pos).1 (Nat.le_ceil _)
  have M_le : M ≤ M * ⌈7 / ε⌉₊ := Nat.le_mul_of_pos_right _ (Nat.ceil_pos.2 (div_pos (by norm_num) ε_pos))
  have G_le : ⌈7 / ε⌉₊ ≤ M * ⌈7 / ε⌉₊ := Nat.le_mul_of_pos_left _ (by omega)
  rw [← Nat.cast_mul] at huge
  have n_le := (Nat.le_mul_self _).trans (sq_le_of_quasiPolynomial (by omega) huge)
  obtain ⟨close, tiny⟩ := close (M * ⌈7 / ε⌉₊) (by omega)
  refine ⟨0, decodesWithHints_of_close solver hT rate.2 groups (by omega) (by omega) (by omega) (by omega) small
    fun A balanced e => statDist_le_iff.1 ?_⟩
  have := (close k (by omega) k₀ huge (Fin L) A balanced e).2
  rw [Fintype.card_fin, div_eq_mul_one_div 4] at this
  exact this.trans (by linarith)

end RandomShortening
