import RefutingSat.Forger.Cipher
import ShallowCiphers.Background.Depth
import Shared.Complexity.Bits.Renaming
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic

/-!
# If refutation is hard, then so is SAT in the worst case

Most formulas have no solution, so a circuit that decides satisfiability refutes. And SAT is a problem with short
witnesses, whose verifier has logarithmic depth.
-/

noncomputable section
namespace RefutingSat
open Complexity Cryptography Finset Filter
open ShallowCiphers (HasDepth ShortWitnessesAreHard)

variable {k n : ℕ} {σ τ : ℝ}

/-! ## Deciding is harder than refuting -/

/-- With enough clauses, at most half of all formulas have a solution. -/
theorem pr_exists_solution [NeZero n] (wide : 2 * k ^ 2 ≤ n) :
    ((unif (Formula k n (2 ^ (k + 1) * (k * n + 1)))).pr fun Φ => ∃ x, PartiteSolves x Φ) ≤ 1 / 2 := by
  refine (Law.pr_exists_le_card_mul_const _ (p := 1 / 2 ^ (k * n + 1)) fun x => ?_).trans_eq ?_
  · have one : (unif (Clause k n)).pr (fun C => Distinct C ∧ PartiteFalsifies x C) = _ := pr_falsifies x Function.Injective
    simp +unfoldPartialApp only [PartiteSolves, ← not_and]
    rw [pr_unif_forall fun C => ¬(Distinct C ∧ PartiteFalsifies x C), Law.pr_not, Fintype.card_fin]
    refine (Real.one_sub_pow_le_exp_neg_mul (Law.pr_le_one _ _) _).trans (exp_neg_le_one_div_two_pow ?_)
    calc _ = ((2 ^ (k + 1) * (k * n + 1) : ℕ) : ℝ) * (1 / 2 / 2 ^ k) := by push_cast; field
      _ ≤ _ := by rw [one]; gcongr; exact half_injective wide
  · simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; field

/-- A circuit that decides SAT on `n' ≥ k n` variables would refute with its output negated. It only has to be given the
list of clauses, which takes size polynomial in `N`. -/
theorem PartiteHard.not_decides [NeZero n] {n' N S : ℕ}
    (hard : PartiteHard k n (2 ^ (k + 1) * (k * n + 1)) (S + budget N 4 + 1)) (wide : 2 * k ^ 2 ≤ n) (room : k * n ≤ n')
    (small : (n * 2) ^ k + k * (n + 1) + 2 ^ (k + 1) * (k * n + 1) + (n' * 2) ^ k ≤ N) {A : (Clause k n' → F2) → F2}
    (circ : HasCirc A S) : ¬∀ Φ, A Φ = 1 ↔ ∃ x, ∀ C, Φ C = 1 → ¬Falsifies x C := by
  intro decides
  obtain ⟨place⟩ : Nonempty (Fin k × Fin n ↪ Fin n') := Function.Embedding.nonempty_of_card_le (by simpa using room)
  let lift (C : Clause k n) : Clause k n' := fun l => (place (l, (C l).1), (C l).2)
  let clauses (Φ : Formula k n (2 ^ (k + 1) * (k * n + 1))) (C : Clause k n') :=
    truth (∃ i, Distinct (Φ i) ∧ lift (Φ i) = C)
  have cheap : Cheap N 4 clauses := by
    have short : len (Clause k n) ≤ k * (n + 1) := by simpa [len_fun] using len_formula_le k n 1
    have card (n) : Fintype.card (Clause k n) = (n * 2) ^ k := by simp
    have clause (i) : Easy N 0 fun Φ : Formula k n (2 ^ (k + 1) * (k * n + 1)) => Φ i :=
      .proj (IsProj.apply i) (by rw [card]; omega) (by omega)
    exact Cheap.pi (by rw [card]; omega) fun C => ((Easy.exists (by rw [Fintype.card_fin]; omega) fun i =>
      (clause i).map fun C' => Distinct C' ∧ lift C' = C).map truth).hasCirc
  have same (Φ) : A (clauses Φ) = 1 ↔ ∃ x, PartiteSolves x Φ := by
    refine (decides _).trans ⟨fun ⟨x, satisfies⟩ => ?_, fun ⟨x, solves⟩ => ?_⟩
    · exact ⟨fun l p => x (place (l, p)), fun i distinct => satisfies _ (truth_eq_one.2 ⟨i, distinct, rfl⟩)⟩
    · refine ⟨Function.extend place x.uncurry 0, fun C listed falsified => ?_⟩
      obtain ⟨i, distinct, rfl⟩ := truth_eq_one.1 listed
      exact solves i distinct fun l => (place.injective.extend_apply x.uncurry 0 (l, _)).symm.trans (falsified l)
  have rare := hard (fun Φ => A (clauses Φ) + 1) ((circ.comp cheap).op (· + ·) ((IsProj.const 1).hasCirc (s := 0)))
    fun Φ x solves accept => F2.add_one_eq_one_iff.1 accept ((same Φ).2 ⟨x, solves⟩)
  simp only [F2.add_one_eq_one_iff, Law.pr_not, same] at rare
  linarith [pr_exists_solution wide]

/-- If refutation is hard at an exponent, then SAT is hard at every smaller one. -/
theorem satIsHard_of_hard (pos : 0 < τ) (lt : τ < σ) (hard : ∀ᶠ v : ℕ in atTop, ∀ S : ℕ,
    S ≤ (2 : ℝ) ^ ((2 : ℝ) ^ v) ^ σ → PartiteHard k (2 ^ v) (2 ^ (k + 1) * (k * 2 ^ v + 1)) S) : SatIsHard k τ := by
  let N (n : ℕ) := (n * 2) ^ k + k * (n + 1) + 2 ^ (k + 1) * (k * n + 1) + (n * 2 * (k + 1) * 2) ^ k
  have listing : Shared.PolyBounded fun n => budget (N n) 4 := by simp only [budget_eq, N]; fun_prop
  have numbers (p : ℕ → ℕ) (hp : Shared.PolyBounded p) : ∀ᶠ n : ℕ in atTop, 2 * k ^ 2 ≤ n ∧
      (⌊(2 : ℝ) ^ ((n * 2 * (k + 1) : ℕ) : ℝ) ^ τ⌋₊ + p n + 1 : ℕ) ≤ (2 : ℝ) ^ (n : ℝ) ^ σ := by growth
  have powers : Tendsto (fun v : ℕ => 2 ^ v) atTop (atTop : Filter ℕ) := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have logs : Tendsto (fun n : ℕ => Nat.log 2 (n / (k + 1))) atTop atTop := by growth
  filter_upwards [logs.eventually (hard.and (powers.eventually (numbers _ listing))), eventually_gt_atTop k]
    with n' ⟨hard, wide, size⟩ large A circ
  -- The parts are as large as fits into `n'` variables.
  have below := (Nat.le_div_iff_mul_le k.succ_pos).1 (Nat.pow_log_le_self 2 (Nat.div_pos large k.succ_pos).ne')
  have above := ((Nat.div_lt_iff_lt_mul k.succ_pos).1 (Nat.lt_pow_succ_log_self one_lt_two (n' / (k + 1)))).le
  simp only [Nat.succ_eq_add_one, pow_succ] at below above
  rw [Nat.cast_pow, Nat.cast_ofNat] at size
  exact (hard _ size).not_decides wide (by nlinarith) (by dsimp only [N]; gcongr) (circ.mono (by gcongr; exact one_le_two))

/-! ## The verifier of SAT is shallow -/

theorem hasDepth_forall {X ι : Type} [Bits X] [Fintype ι] {P : ι → X → Prop} {d e : ℕ} (few : Fintype.card ι ≤ 2 ^ e)
    (h : ∀ i, HasDepth (fun x => truth (P i x)) d) : HasDepth (fun x => truth (∀ i, P i x)) (d + e) :=
  (HasDepth.prod few h).congr fun _ => truth_forall _

theorem hasDepth_satisfies (k n : ℕ) :
    HasDepth (fun z : (Clause k n → F2) × Str n => truth (∀ C, z.1 C = 1 → ¬Falsifies z.2 C))
      (1 + k + 1 + (n.log2 + 2) * k) := by
  have falsified (C : Clause k n) : HasDepth (fun z : (Clause k n → F2) × Str n => truth (Falsifies z.2 C)) (1 + k) :=
    hasDepth_forall (by simpa using Nat.lt_two_pow_self.le) fun l =>
      .gate (fun a b => truth (a = b)) (.of_proj ((IsProj.apply (C l).1).comp IsProj.id.snd)) (.const (C l).2)
  refine hasDepth_forall ?_ fun C => (HasDepth.gate (fun listed wrong => truth (listed = 1 → wrong ≠ 1))
    (.of_proj ((IsProj.apply C).comp IsProj.id.fst)) (falsified C)).congr (by simp)
  rw [pow_mul]
  exact le_of_eq_of_le (by simp) (Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 n.lt_log2_self.le) k)

/-- If SAT is hard at an exponent, then so are short witnesses. -/
theorem SatIsHard.shortWitnesses (hard : SatIsHard k σ) : ShortWitnessesAreHard σ := by
  refine ⟨4 * k + 2, ?_⟩
  filter_upwards [hard, eventually_ge_atTop 2] with n hard two
  obtain ⟨write, free⟩ := exists_isRenaming (Clause k n → F2)
  have log : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 two
  have short : len (Clause k n → F2) ≤ n ^ (4 * k + 2) :=
    calc _ = (n * 2) ^ k := by simp [len_fun]
      _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_left (by nlinarith) k
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨_, short, _, ((hasDepth_satisfies k n).comp_proj (free.proj_symm.prodMap .id)).mono (by nlinarith),
    fun ⟨A, circ, decides⟩ => hard _ ((circ.comp_proj free.proj).mono (Nat.le_floor ?_)) fun Φ => by simp [decides]⟩
  rw [ShallowCiphers.expSize, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le (by positivity))

end RefutingSat
