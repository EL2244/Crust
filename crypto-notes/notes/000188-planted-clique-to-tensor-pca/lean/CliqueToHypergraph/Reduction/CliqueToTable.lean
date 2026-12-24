import CliqueToHypergraph.Reduction.Attempts
import CliqueToHypergraph.Table.Robust
import CliqueToHypergraph.Clique.Recover

/-!
# From planted clique to planted tables

This is the reduction that both theorems rest on. It has three steps.

1. `lists_of_tableSolvable`: a solver for planted tables also copes with tables whose entries inside the clique are
   merely uncorrelated.
2. `lists_from_view`: with the ladder and the forgery, such a solver finds a rich set in the graph.
3. `findable_of_lists`: a rich set leads to the whole clique.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

theorem Findable.mono {Input : Type} [Bits Input] {n s W W' : ℕ} {hide : Finset (Fin n) → Law Input} {p p' : ℝ}
    (h : Findable n s hide W p) (hW : W ≤ W') (hp : p' ≤ p) : Findable n s hide W' p' :=
  let ⟨find, small, often⟩ := h
  ⟨find, small.mono hW, hp.trans often⟩

namespace Sizes

variable {K c h n N κ : ℕ} {α : ℝ} (S : Sizes K α n N κ) (M : Margins c α h n)
include S M

theorem n_le_N : (n : ℝ) ≤ N := S.room.trans (mul_le_of_le_one_left N.cast_nonneg M.sqrt_le_one)

theorem N_pos : (0 : ℝ) < N := by linarith [S.n_le_N M, M.one_le_root, M.root_le, M.sqrt_le]

theorem κ_le_N : κ ≤ N := by
  have two : 2 ≤ √(√n) := by have := M.wide; simpa using M.le_root 2 0 (by omega) (by omega)
  have := mul_le_mul_of_nonneg_right (two.trans M.root_le) (Real.sqrt_nonneg n)
  rw [Real.mul_self_sqrt n.cast_nonneg] at this
  exact_mod_cast S.sparse.trans (this.trans (S.n_le_N M))

theorem mul_N_le : 2 * α * N ≤ κ * √n := by
  refine le_of_mul_le_mul_right ?_ (show 0 < √n by linarith [M.one_le_root, M.root_le])
  rw [mul_assoc (κ : ℝ), Real.mul_self_sqrt n.cast_nonneg]
  linarith [(le_div_iff₀ (S.N_pos M)).1 S.dense]

theorem N_le : N ≤ √(√n) * n := by
  have h₁ : α * N ≤ n := by
    linarith [S.mul_N_le M, mul_le_mul_of_nonneg_right S.sparse (Real.sqrt_nonneg n), Real.mul_self_sqrt n.cast_nonneg]
  have h₂ : 1 ≤ α * √(√n) := by have := M.wide; simpa using M.le_root' 1 1 (by omega) (by omega)
  linarith [mul_le_mul_of_nonneg_right h₂ N.cast_nonneg, mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg √n)]

/-- The clique is at least `α √N`. -/
theorem N_le_sq : N ≤ 1 / α ^ 2 * κ ^ 2 := by
  have pos := S.pos
  have := pow_le_pow_left₀ (by positivity) (S.mul_N_le M) 2
  rw [mul_pow (κ : ℝ), Real.sq_sqrt n.cast_nonneg] at this
  rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (S.N_pos M)
  linarith [mul_le_mul_of_nonneg_left (S.n_le_N M) (sq_nonneg (κ : ℝ)), sq_nonneg (α * N)]

theorem le_κ : 2 * α * √n ≤ κ :=
  S.dense.trans ((div_le_iff₀ (S.N_pos M)).2 (mul_le_mul_of_nonneg_left (S.n_le_N M) κ.cast_nonneg))

/-- The clique is far larger than `log² N`. -/
theorem log_sq_le {j : ℕ} (hj : 25 * j ≤ c) : j * (1 / α ^ 2) * Real.log N ^ 2 ≤ κ := by
  have pos := S.pos
  have root := M.one_le_root
  have log : Real.log N ≤ 5 * √(√(√n)) :=
    calc _ ≤ Real.log (√(√n) ^ 5) :=
          Real.log_le_log (S.N_pos M) (by rw [pow_succ', sqrt_sqrt_pow_four n.cast_nonneg]; exact S.N_le M)
      _ ≤ _ := by rw [Real.log_pow]; exact mul_le_mul_of_nonneg_left (Real.log_le_sqrt (by linarith)) (by norm_num)
  have log := pow_le_pow_left₀ (Real.log_natCast_nonneg N) log 2
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)] at log
  calc _ ≤ j * (1 / α ^ 2) * (5 ^ 2 * √(√n)) := by gcongr
    _ = (25 * j : ℕ) * (√(√n) / α ^ 2) := by push_cast; ring
    _ ≤ α ^ 3 * √(√n) * (√(√n) / α ^ 2) :=
        mul_le_mul_of_nonneg_right (M.le_root' _ 3 hj (by have := M.wide; omega)) (by positivity)
    _ = α * (√(√n) * √(√n)) := by field_simp
    _ ≤ κ := by
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
        linarith [S.le_κ M, show 0 ≤ α * √n by positivity]

omit M in
theorem card_traceOf_le {t d : ℕ} (place : Part h t d × Fin n ↪ Fin N) {X : Finset (Fin N)} (hX : X.card = κ)
    (part : Part h t d) : (traceOf place X part).card ≤ 2 * √n := by
  rw [card_traceOf]
  exact (Nat.cast_le.2 ((card_le_card inter_subset_left).trans hX.le)).trans S.sparse

/-- A uniform clique is nearly always typical. -/
theorem typical {t d : ℕ} (place : Part h t d × Fin n ↪ Fin N) (few : Fintype.card (Part h t d) ≤ c * h) :
    0.999 ≤ (uniformSubset N κ).pr fun X => (traceOf place X).Typical α := by
  have pos := S.pos
  have share : α ≤ n / N := (le_div_iff₀ (S.N_pos M)).2 <| by
    linarith [S.mul_N_le M, mul_le_mul_of_nonneg_right S.sparse (Real.sqrt_nonneg n), Real.mul_self_sqrt n.cast_nonneg]
  have rare : Real.exp (-((n / N) ^ 2 * κ / 2)) ≤ α / 1000 := by
    have large : 1000 ≤ α ^ 4 * √(√n) := by have := M.wide; exact M.le_root' 1000 4 (by omega) (by omega)
    have := S.le_κ M
    have := M.root_le
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num), one_mul]
    calc _ ≤ α * (α ^ 2 * (2 * α * √(√n)) / 2) := by linarith
      _ ≤ α * (α ^ 2 * (2 * α * √n) / 2) := by gcongr α * (_ * (_ * ?_) / 2)
      _ ≤ α * ((n / N) ^ 2 * κ / 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((n / N) ^ 2 * κ / 2)]) pos.le
  have each (part) : ((uniformSubset N κ).pr fun X => (traceOf place X part).card < α * √n) ≤ α / 1000 := by
    refine le_trans (Law.pr_mono _ fun X poor => ?_) <| (pr_uniformSubset_few (S.κ_le_N M) (placed place part)
      (pos.le.trans share) (by rw [card_placed, div_mul_cancel₀ _ (S.N_pos M).ne'])).trans rare
    rw [← card_traceOf]
    linarith [S.dense, show (κ * n / N : ℝ) = n / N * κ by ring]
  have all := Law.pr_exists_le_card_mul_const _ each
  refine le_trans ?_ <| Law.pr_mono_support (E := fun X => ¬ ∃ part, (traceOf place X part).card < α * √n) _
    fun X hX good part => ⟨not_lt.1 fun poor => good ⟨part, poor⟩,
      S.card_traceOf_le place (card_of_mem_uniformSubset (S.κ_le_N M) hX) part⟩
  rw [Law.pr_not]
  linarith [M.mul_le _ few]

/-- The parts take up at most half of the graph. -/
theorem parts_fit {j : ℕ} (few : 2 * j ≤ c * h) : 2 * (j * n) ≤ N := by
  have := (mul_le_mul_of_nonneg_left S.room (2 * j).cast_nonneg).trans <|
    (mul_assoc _ _ _).ge.trans (mul_le_of_le_one_left N.cast_nonneg (M.mul_sqrt_le _ few))
  rw [← mul_assoc]
  exact_mod_cast this

end Sizes

/-- The reduction, once the number `h` of stages has been chosen. -/
theorem findable_of_margins (d : ℕ) : ∃ c ≥ 10000, ∃ K : ℕ, ∀ (α θ p : ℝ) (K' h n N κ s W : ℕ), Sizes K' α n N κ →
    Margins c α h n → s ≤ α * √n → |θ| ≤ (α ^ h) ^ c → n ≤ W → TableSolvable d n s θ W p →
      Findable N κ withClique (W ^ K) (p - 0.03) := by
  obtain ⟨K₁, robust⟩ := lists_of_tableSolvable d
  obtain ⟨K₂, forge_and_climb⟩ := lists_from_view d
  obtain ⟨K₃, recover⟩ := findable_of_lists
  obtain ⟨c, wide, hc, hc₁, hc₃, hd⟩ : ∃ c, 10000 ≤ c ∧ 80000 * factors d ≤ c ∧ 2 * K₁ ≤ c ∧ 25 * K₃ ≤ c ∧
      6 * factors d + 2 * extra d + 4 ≤ c := by
    simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  refine ⟨c, wide, ?_⟩
  apply Exists.intro
  intro α θ p K' h n N κ s W S M hs hθ hW solvable
  have pos := S.pos
  have hn := M.le_n
  obtain ⟨Γ, B⟩ := M.parameters hc
  -- The solver copes with ideal tables.
  have faint : K₁ * |θ| ≤ leastBias d h α * α ^ extra d := by
    have h₁ := M.mul_pow_le (2 * K₁) (6 * factors d + extra d) (M.le_mul_stages hc₁) (by omega)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos pos h).le M.pow_le (extra d))
      (pow_pos (pow_pos pos (6 * h)) (factors d)).le
    rw [pow_add _ (6 * factors d), pow_mul _ 6, ← pow_mul' α 6, Nat.cast_mul, Nat.cast_ofNat] at h₁
    rw [leastBias, div_mul_eq_mul_div]
    linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hθ K₁.cast_nonneg]
  obtain ⟨win, lists, copes⟩ := robust n s W α (leastBias d h α) θ _ p (by omega) hW pos
    (by unfold leastBias; positivity)
    ((half_le_self (by positivity)).trans (pow_le_one₀ (by positivity) (pow_le_one₀ pos.le M.le_one)))
    faint B.rich solvable
  have solves (Y : Trace h (factors d) d n) (typical : Y.Typical α) : SolvesIdeal (leastBias d h α) (p - 0.001) win Y :=
    fun μ means hμ biased => copes Y.inR _ (Nat.cast_le.1 (hs.trans (typical _).1)) (fun _ => (typical _).1)
      (fun _ => (typical _).2) μ means hμ (by simpa only [verts_subset] using biased)
  -- So a circuit that reads only the parts finds a rich set.
  have few : 2 * Fintype.card (Part h (factors d) d) ≤ c * h := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    generalize factors d = t, extra d = m at hd ⊢
    linarith only [Nat.mul_le_mul_right h hd, Nat.le_mul_of_pos_right (6 * t + 2 * m + 2) M.stages, t.zero_le]
  have fit : 2 * Fintype.card (Part h (factors d) d × Fin n) ≤ N := by
    rw [Fintype.card_prod, Fintype.card_fin]; exact S.parts_fit M few
  obtain ⟨place⟩ : Nonempty (Part h (factors d) d × Fin n ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  obtain ⟨best, listed, often⟩ := forge_and_climb α (p - 0.001) h n Γ (W ^ K₁ + n) B (by omega)
    (by linarith only [solvable.le_one]) win (lists.mono (by omega)) solves ((uniformSubset N κ).map (traceOf place))
    (fun Y hY => by
      obtain ⟨X, hX, rfl⟩ := Law.mem_support_map.1 hY
      exact S.card_traceOf_le place (card_of_mem_uniformSubset (S.κ_le_N M) hX))
    (S.typical M place (by omega))
  -- The other half of the graph leads from there to the clique.
  have hN : n ≤ N := by exact_mod_cast S.n_le_N M
  have rich : K₃ ≤ 1 / α ^ 2 := (le_div_iff₀ (by positivity)).2 <| by
    rw [pow_two, ← mul_assoc]; exact mul_le_one₀ (M.mul_le _ (M.le_mul_stages (by omega))) pos.le M.le_one
  refine (recover N κ ((W ^ K₁ + n) ^ K₂ + N) _ (by omega) (by omega) (S.κ_le_N M) rich (S.N_le_sq M)
    (S.log_sq_le M hc₃) (univ.map place) (by rwa [card_map, card_univ]) _ (edgeOf place) (edgeOf_subset place)
    n _ (place_injective place (.inr (.inr none)))
    (fun _ => mem_map_of_mem _ (mem_univ _)) best _ (listed.mono (by omega))
    (often.trans_eq (Law.ex_congr (uniformSubset N κ) fun X => ?_))).mono ?_ (by linarith only)
  · exact congrArg (Law.ex · _) (withClique_map_edgeOf place X).symm
  · have : N ≤ W ^ 2 := (show N ≤ n * n by
      exact_mod_cast (S.N_le M).trans (mul_le_mul_of_nonneg_right (M.root_le.trans M.sqrt_le) n.cast_nonneg)).trans
      ((Nat.mul_le_mul hW hW).trans_eq (pow_two W).symm)
    poly_size

/-- **The reduction.** A solver for planted tables of order `d`, with a hidden set of size at most `α √n` and a bias at
most `2 ^ (-K lg² (1/α))`, gives a circuit of polynomially larger size that finds planted cliques. -/
theorem findable_of_tableSolvable (d : ℕ) : ∃ K : ℕ, ∀ (α θ p : ℝ) (n N κ s W : ℕ), Sizes K α n N κ →
    s ≤ α * √n → |θ| ≤ fading K α → n ≤ W → TableSolvable d n s θ W p →
      Findable N κ withClique (W ^ K) (p - 0.03) := by
  obtain ⟨c, wide, K, reduce⟩ := findable_of_margins d
  refine ⟨max ((408 * c) ^ 4) K, fun α θ p n N κ s W S hs hθ hW solvable => ?_⟩
  obtain ⟨h, M, fades⟩ := exists_margins wide (le_max_left _ _) S.pos S.small S.large
  exact (reduce α θ p _ h n N κ s W S M hs (hθ.trans fades) hW solvable).mono
    (Nat.pow_le_pow_right (by have := M.le_n; omega) (le_max_right _ _)) le_rfl

end CliqueToHypergraph
