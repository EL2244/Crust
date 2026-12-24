import RefutingSat.Dense.Tests.Failures
import RefutingSat.Dense.Tests.StepCircuits

/-!
# Random layers are certifiably quasirandom (Lemma 10.5)

Let each variable have `d` equations in each layer, and let each leaf have `D` places in the state. Put
`Θ = 2 D d² / n`. Then a variable has on average `Θ ^ κ / d` trees with `κ` leaves. We double `κ` until this number
jumps from below 1 to a power of `n`.
-/

noncomputable section
namespace RefutingSat.Dense
open Complexity Cryptography Finset Filter Trees

variable {J P I T : Type} [Fintype J] [Nonempty J] [Fintype P] [Fintype I] [Fintype T] {n : ℕ} [NeZero n]

/-- All that we know about the trees of a given depth. The constant `c` depends only on the depth. -/
structure Trees.Suitable (W : Trees (Fin n) J P I T) (c D : ℕ) (μ : ℝ) : Prop where
  few_nodes : Fintype.card P ≤ c
  few_slots : Fintype.card I ≤ c * D
  few_trees : Fintype.card T ≤ n ^ c
  reversible : W.Reversible
  mean : W.HasMean μ
  concentrated : W.Concentrated μ c
  absorbs : W.Absorbs μ
  traceable : ∃ d ≤ c, ∀ N, 8 * n ^ 3 ≤ N → W.Traceable N d

/-- The trees with `2 ^ k` leaves are suitable, provided that a variable has on average at most one tree of each smaller
depth. -/
theorem exists_trees (k : ℕ) : ∃ c, 0 < c ∧ ∀ (n d D Θ : ℕ) [NeZero n] [NeZero d], d ≤ n → 2 * D ≤ n → 0 < Θ →
    2 * D * d ^ 2 = Θ * n → (∀ i < k, Θ ^ 2 ^ i ≤ d) →
      ∃ (P I T : Type) (_ : Fintype P) (_ : Nonempty P) (_ : Fintype I) (_ : Fintype T)
        (W : Trees (Fin n) (Fin d) P I T), W.Suitable c D (Θ ^ 2 ^ k / d) := by
  induction k with
  | zero =>
    refine ⟨3, by omega, fun n d D Θ _ _ sparse small pos gain _ => ?_⟩
    have n_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have eq : (Θ ^ 2 ^ 0 / d : ℝ) = Fintype.card (Fin d) * (2 * D / Fintype.card (Fin n)) := by
      have : (2 * D * d ^ 2 : ℝ) = Θ * n := by exact_mod_cast gain
      rw [Fintype.card_fin, Fintype.card_fin, pow_zero, pow_one, ← mul_div_assoc, div_eq_div_iff d_pos.ne' n_pos.ne']
      linarith
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, leaf (Fin n) (Fin d) D, ?_⟩
    rw [eq]
    refine ⟨by simp, by simp; omega, ?_, reversible_leaf D, hasMean_leaf D, ?_, absorbs_leaf D, 1, by omega,
      fun N room => traceable_leaf room D⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith [Nat.mul_le_mul sparse small, Nat.mul_le_mul_left (n * n) (NeZero.pos n)]
    · push_cast
      refine concentrated_leaf (by rwa [Fintype.card_fin]) ?_
      rw [← eq, Fintype.card_fin, mul_div_cancel₀ _ d_pos.ne']
      exact one_le_pow₀ (Nat.one_le_cast.2 pos)
  | succ k ih =>
    obtain ⟨c, c_pos, ih⟩ := ih
    have grows : 2 * c + 2 ≤ 3 * c ^ 2 + 9 * c ^ 2 := by nlinarith
    refine ⟨3 * c ^ 2 + 9 * c ^ 2, by omega, fun n d D Θ _ _ sparse small pos gain rare => ?_⟩
    obtain ⟨P, I, T, _, _, _, _, W, h⟩ := ih n d D Θ sparse small pos gain fun i hi => rare i (by omega)
    obtain ⟨depth, shallow, traceable⟩ := h.traceable
    have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
    have eq : (Θ ^ 2 ^ (k + 1) / d : ℝ) = Fintype.card (Fin d) * (Θ ^ 2 ^ k / d) ^ 2 := by
      rw [Fintype.card_fin, pow_succ 2 k, pow_mul]
      field_simp
    refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, W.join, ?_⟩
    rw [eq]
    refine ⟨?_, ?_, ?_, h.reversible.join, h.mean.join, ?_, h.absorbs.join h.mean (by positivity), depth + 2, by omega,
      fun N room => (traceable N room).join room⟩
    · rw [Fintype.card_option, Fintype.card_sum]
      linarith [h.few_nodes]
    · rw [Fintype.card_sum]
      linarith [h.few_slots, Nat.mul_le_mul_right D grows, D.zero_le]
    · simp only [Fintype.card_prod, Fintype.card_fin]
      refine (Nat.mul_le_mul sparse (Nat.mul_le_mul h.few_trees h.few_trees)).trans ?_
      rw [← pow_add, ← pow_succ']
      exact Nat.pow_le_pow_right (NeZero.pos n) (by omega)
    · push_cast
      refine h.concentrated.join (Nat.one_le_cast.2 c_pos) (by positivity)
        ((div_le_one d_pos).2 (by exact_mod_cast rare k k.lt_succ_self)) (by simpa using sparse) ?_
      rw [← eq, Fintype.card_fin, mul_div_cancel₀ _ d_pos.ne']
      exact one_le_pow₀ (Nat.one_le_cast.2 pos)

/-- If the relative variance of the number of trees is below `ξ³`, then for a suitable `M` steps rarely fail. -/
theorem Trees.Suitable.exists_bound {W : Trees (Fin n) J P I T} {c D : ℕ} {μ ξ : ℝ} (h : W.Suitable c D μ)
    (c_pos : 0 < c) (μ_pos : 0 < μ) (ξ_pos : 0 < ξ) (ξ_le : ξ ≤ 1) (many : 2 * c ≤ ξ ^ 3 * μ)
    (sparse : 2 * c * Fintype.card J ≤ ξ ^ 3 * n) :
    ∃ (M : ℕ) (_ : NeZero M), μ ≤ M ∧ (unif _).ex (W.failure M) ≤ 6 * ξ := by
  have margin : 1 ≤ ξ * μ := by
    have := mul_le_mul_of_nonneg_right (pow_le_of_le_one ξ_pos.le ξ_le three_ne_zero) μ_pos.le
    linarith [(Nat.one_le_cast (α := ℝ)).2 c_pos]
  have above := Nat.le_ceil ((1 + ξ) * μ)
  have below := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1 + ξ) * μ)
  have pos : NeZero ⌈(1 + ξ) * μ⌉₊ := ⟨(Nat.ceil_pos.2 (by positivity)).ne'⟩
  refine ⟨_, pos, by linarith, ex_failure_le h.reversible h.mean (h.concentrated.meanOfSquare_le.trans ?_)
    μ_pos ξ_pos ξ_le above (by linarith)⟩
  have relative := (div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos n))).2 sparse
  rw [mul_div_assoc] at relative
  rw [Fintype.card_fin]
  linarith [mul_le_mul_of_nonneg_left relative (sq_nonneg μ), mul_le_mul_of_nonneg_left many μ_pos.le]

/-- The system `H G` has the equations of the layers `G`, and a small circuit certifies that it is quasirandom for most
`G`. -/
structure Certifiable [Nonempty P] (Λ N d : ℕ) (H : (P → Layer (Fin n) J) → System (Fin n) I) : Prop where
  equation (G a) : (H G).equation a = law fun r : P × J => G r.1 (a, r.2)
  test : ∃ Test, Easy N d Test ∧ (unif _).pr (¬Test ·) ≤ 1 / 10 ∧ ∀ G, Test G → (H G).Quasirandom Λ

/-- The conditions on the numbers, for trees of depth `k + 1`. Here `E` is a large constant, `θ` is the slack of the
spectral test, and `Λ ^ 40` is the inverse of the tolerance. -/
structure Parameters (k E n d D Θ θ Λ : ℕ) : Prop where
  pos : 0 < D ∧ 0 < Θ ∧ 0 < θ ∧ 0 < Λ
  gain : 2 * D * d ^ 2 = Θ * n
  few_subtrees : Θ ^ 2 ^ k ≤ d
  many_trees : E * E * (Λ ^ 40) ^ 3 * d ≤ Θ ^ 2 ^ (k + 1)
  sparse : E * E * (Λ ^ 40) ^ 3 * d ≤ n
  dense : E * θ * (Λ ^ 40) ^ 2 ≤ d
  root : E * E * n ≤ θ ^ 5
  few_slots : E * E * D ≤ Λ
  few_states : n ^ (E * D) ≤ 2 ^ Λ

/-- **Lemma 10.5.** For trees of a fixed depth, the system of a family of layers is explicit, and a small circuit
certifies for most families that it is quasirandom. -/
theorem exists_certifiable (k : ℕ) : ∃ c, ∀ᶠ E in atTop, ∀ {n d D Θ θ Λ N : ℕ} [NeZero n] [NeZero d],
    Parameters k E n d D Θ θ Λ → (8 * n ^ 3) ^ c ≤ N →
      ∃ (P I : Type) (_ : Fintype P) (_ : Nonempty P) (_ : Fintype I)
        (H : (P → Layer (Fin n) (Fin d)) → System (Fin n) I),
        Fintype.card P ≤ E ∧ (∀ N' ≥ N, ∀ c' ≥ c, Explicit N' c' H) ∧ Certifiable Λ N c H := by
  obtain ⟨c, c_pos, trees⟩ := exists_trees (k + 1)
  refine ⟨c + 20, ?_⟩
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop (2 * 600 ^ 3)] with E c_le large n d D Θ θ Λ N _ _ par room
  obtain ⟨⟨D_pos, Θ_pos, θ_pos, Λ_pos⟩, gain, few_subtrees, many_trees, sparse, dense, root,
    few_slots, few_states⟩ := par
  have Λ_le : Λ ≤ Λ ^ 40 := Nat.le_self_pow (by omega) Λ
  have inverse : tolerance Λ = 1 / (Λ ^ 40 : ℕ) := by rw [tolerance, Nat.cast_pow]
  generalize Λ ^ 40 = Γ at *
  have Γ_pos : (0 : ℝ) < Γ := Nat.cast_pos.2 (by omega)
  have d_pos : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have constants : 2 * 600 ^ 3 * c ≤ E * E := Nat.mul_le_mul large c_le
  generalize E * E = E' at *
  -- All the numbers are below `n`, and powers of `n` are below `N`.
  have d_le : d ≤ n := (Nat.le_mul_of_pos_left d (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))).trans sparse
  have Γ_le : 2 * Γ ≤ n := ((Nat.mul_le_mul (by omega) (Nat.le_self_pow three_ne_zero Γ)).trans
    (Nat.le_mul_of_pos_right _ (NeZero.pos d))).trans sparse
  have slots : 3 * (c * D) ≤ Λ := mul_assoc 3 c D ▸ (Nat.mul_le_mul_right D (by omega)).trans few_slots
  have D_le := Nat.le_mul_of_pos_left D c_pos
  have nodes := Nat.le_mul_of_pos_right c D_pos
  have n_le : n ≤ 8 * n ^ 3 := (Nat.le_self_pow three_ne_zero n).trans (by omega)
  have power (e) (small : e ≤ c + 20) : (8 * n ^ 3) ^ e ≤ N := (Nat.pow_le_pow_right (by omega) small).trans room
  have base : 8 * n ^ 3 ≤ N := by simpa using power 1 (by omega)
  obtain ⟨P, I, T, _, _, _, _, W, h⟩ := trees n d D Θ d_le (by omega) Θ_pos gain fun i hi =>
    (Nat.pow_le_pow_right Θ_pos (Nat.pow_le_pow_right two_pos (by omega))).trans few_subtrees
  obtain ⟨depth, shallow, traceable⟩ := h.traceable
  have few_nodes := h.few_nodes
  have few_places := h.few_slots
  have few_trees := (h.few_trees.trans (Nat.pow_le_pow_left n_le c)).trans (power c (by omega))
  have short : len (P → Layer (Fin n) (Fin d)) ≤ N := by
    rw [len_fun, len_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    refine (Nat.mul_le_mul (by omega : _ ≤ n) (Nat.mul_le_mul (Nat.mul_le_mul_left n d_le) len_equation_le)).trans ?_
    nlinarith only [power 2 (by omega), Nat.zero_le (n ^ 6)]
  -- The two tests.
  have variance {y : ℕ} (le : E' * Γ ^ 3 * d ≤ y) : (2 * c * d : ℝ) ≤ (1 / (600 * Γ)) ^ 3 * y := by
    have := (Nat.cast_le (α := ℝ)).2 ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ constants)).trans le)
    push_cast at this
    rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith only [this]
  obtain ⟨M, _, below, rare⟩ := h.exists_bound (ξ := 1 / (600 * Γ)) c_pos
    (div_pos (pow_pos (Nat.cast_pos.2 Θ_pos) _) d_pos)
    (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast (by omega : 1 ≤ 600 * Γ)))
    (by rw [← mul_div_assoc, le_div_iff₀ d_pos, ← Nat.cast_pow Θ]; exact variance many_trees)
    (by rw [Fintype.card_fin]; exact variance sparse)
  obtain ⟨Steps, easy_steps, likely_steps, steps⟩ := (traceable N base).exists_failure_test (M := M) (γ := 1 / Γ) base
    (by omega) few_trees short (by positivity)
    (by rw [one_div_mul_eq_div, le_div_iff₀ Γ_pos]; exact_mod_cast (by omega : 2 * Γ ≤ N))
    (rare.trans_eq (by field_simp; norm_num))
  have c_real : (0 : ℝ) < c := Nat.cast_pos.2 c_pos
  choose Spectrum easy_spectrum likely_spectrum spectrum using exists_expansion_test (n := n) (J := Fin d) (θ := θ)
    (γ := 1 / Γ) (δ := 1 / (100 * c)) (by simpa using d_le) (Nat.cast_pos.2 θ_pos)
    (by
      rw [one_div_mul_eq_div, le_div_iff₀' (by positivity), ← mul_assoc]
      exact_mod_cast (Nat.mul_le_mul_right n (by omega : 100 * c * 2 ≤ E')).trans root)
    (by
      rw [Fintype.card_fin, div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right θ (by omega : 400 ≤ E))).trans dense)
    (power 11 (by omega))
  refine ⟨P, I, inferInstance, inferInstance, inferInstance, W.system M, by omega,
    fun N' wide c' deep => (traceable N' (base.trans wide)).explicit (base.trans wide) (by omega) (few_trees.trans wide)
      (short.trans wide) (by omega), fun _ _ => rfl,
    fun G => (∀ p : P × Bool, Spectrum p.2 (G p.1)) ∧ Steps G, ?_, ?_, fun G passes => ?_⟩
  · exact ((Easy.forall (by simp only [Fintype.card_prod, Fintype.card_bool]; omega) fun p : P × Bool =>
      (easy_spectrum p.2).comp_proj (IsProj.apply (δ := fun _ : P => Layer (Fin n) (Fin d)) p.1)).mono
        (d := c + 19)).map₂ easy_steps.mono And
  · have all := (unif (P → Layer (Fin n) (Fin d))).pr_exists_le_card_mul_const
      (E := fun (p : P × Bool) G => ¬Spectrum p.2 (G p.1)) (p := 1 / (100 * c)) fun p =>
        (pr_unif_comp (law_apply (K := fun _ => Layer (Fin n) (Fin d)) p.1) (¬Spectrum p.2 ·)).trans_le (likely_spectrum p.2)
    have small : Fintype.card (P × Bool) * (1 / (100 * c) : ℝ) ≤ 1 / 50 := by
      rw [mul_one_div, div_le_iff₀ (by positivity), Fintype.card_prod, Fintype.card_bool]
      push_cast
      linarith only [(Nat.cast_le (α := ℝ)).2 few_nodes]
    refine (Law.pr_le_add _ fun G fails => ?_).trans ((add_le_add (all.trans small) likely_steps).trans (by norm_num))
    simpa only [not_and_or, not_forall] using fails
  · rw [← inverse] at spectrum steps
    refine quasirandom h.reversible h.absorbs below (fun p third => spectrum third _ (passes.1 (p, third)))
      (steps G passes.2) (by omega) (by omega) (le_trans ?_ few_states)
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (NeZero.pos n) (few_places.trans (Nat.mul_le_mul_right D c_le))

end RefutingSat.Dense
