import ShallowCiphers.CircularSecurity.GeneralizedHints
import ShallowCiphers.Imported.Hints

/-! # The universal hint problem

It is a generalized hint problem of polynomial size. It is also the hardest one, since its solver solves any map of which it
is given a description. -/

noncomputable section
namespace ShallowCiphers
open Complexity Cryptography Filter Function

variable {γ γ' : ℝ}

theorem HintProblemIsHardAt.mono {u L L' : ℕ} (hard : HintProblemIsHardAt u L) (le : L' ≤ L) : HintProblemIsHardAt u L' :=
  fun solved => hard (solved.mono (Nat.pow_le_pow_right two_pos le) (one_div_pow_le_one_div_pow_of_le one_le_two le))

theorem UniversalHintProblemIsHard.mono (hard : UniversalHintProblemIsHard γ) (le : γ' ≤ γ) :
    UniversalHintProblemIsHard γ' := by
  filter_upwards [hard, eventually_ge_atTop 1] with u hard pos
  exact hard.mono (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast pos) le))

/-- For labels of m bits, take the universal map at the next power of two and cut its labels. -/
theorem UniversalHintProblemIsHard.generalized (hard : UniversalHintProblemIsHard γ) (nonneg : 0 ≤ γ) :
    GeneralizedHintProblemIsHard γ := by
  refine ⟨9, ?_⟩
  filter_upwards [((tendsto_add_atTop_nat 1).comp tendsto_log2).eventually hard, eventually_ge_atTop 400]
    with m (hard : HintProblemIsHardAt (m.log2 + 1) _) large
  replace hard := hard.mono (L' := ⌊(m.log2 : ℝ) ^ γ⌋₊) (by gcongr; exact Nat.le_succ _)
  obtain ⟨n, q, below, above, hard⟩ : ∃ n q, m ≤ n ∧ n ≤ 2 * m ∧
      ¬HintSolved (universalMap n) q (expSize γ m.log2) (1 / expSize γ m.log2) :=
    ⟨2 ^ (m.log2 + 1), 0, Nat.lt_log2_self.le, by have := Nat.log2_self_le (n := m) (by omega); omega,
      by rwa [expSize, Nat.cast_pow, Nat.cast_ofNat]⟩
  exact exists_hard_map_on_strings
    (mt (HintSolved.of_cut (by fun_prop) (law_restrict (Fin.castLE_injective below))) hard)
    ((IsProj.comp_circ (g := fun (y : Str (n * n)) (i : Fin n) (j : Fin m) => y (finProdFinEquiv (i, j.castLE below)))
      (by fun_prop) hasCirc_run_description).mono (by monomial_bound large))
    (by rw [ThreeXors.Paper.Description.len_eq]; monomial_bound large) (by rw [Fintype.card_fin]; monomial_bound large)

/-- **Fact 7.2,** for a plain map. Move the wanted bit to the front, and add hidden bits with the label 0. -/
theorem HintSolved.hasSolver {m n Z : ℕ} [NeZero n] (solved : HintSolved (universalMap n) 0 Z (1 / Z)) (few : m ≤ n)
    {φ : Str m → Fin m → Str n} (size : HasCirc φ (n ^ 3)) : HasSolver φ Z := fun q => by
  obtain ⟨e, front⟩ : ∃ e : Fin m ↪ Fin n, e q = 0 := ⟨(Fin.castLEEmb few).setValue q 0, Embedding.setValue_eq ..⟩
  obtain ⟨g, describes⟩ := exists_circuit_description (NeZero.pos n) <| IsProj.comp_circ
    (g := fun (y : Fin m → Str n) (o : Fin (n * n)) => extend e y 0 (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2)
    (.pi fun _ => (IsProj.apply _).comp ((IsProj.apply _).comp (.extend e .id (.const _))))
    (size.comp_proj (f := fun (x : Str n) i => x (e i)) (by fun_prop))
  have labels (hidden : Str m) : universalMap n (g, extend e hidden 0) = extend e (φ hidden) 0 := by
    funext i j
    simp only [universalMap, describes, Equiv.symm_apply_apply, e.injective.extend_apply]
  exact Solved.of_reduction (T := 0) solved (unif _) (fun noise Y => (g, extend e Y (plant 0 0 noise)))
    (fun _ => IsProj.hasCirc (by fun_prop)) (fun hidden => (g, extend e hidden 0))
    (fun _ => front ▸ e.injective.extend_apply ..) fun hidden => by
      simp only [labels, planted_extend _ _ e.injective, Law.bind_map, Law.map_map]

/-- If some map is hard, then so is the universal problem. -/
theorem HintProblemIsHard.universal (hard : HintProblemIsHard γ) : UniversalHintProblemIsHard γ := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two).eventually hard] with u ⟨m, few, φ, size, hard⟩ solved
  rw [Nat.log2_two_pow, expSize] at hard
  exact hard (HintSolved.hasSolver (by rwa [Nat.cast_pow, Nat.cast_ofNat]) few size)

end ShallowCiphers
