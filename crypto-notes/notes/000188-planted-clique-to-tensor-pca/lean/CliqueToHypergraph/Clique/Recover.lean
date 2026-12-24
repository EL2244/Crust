import CliqueToHypergraph.Clique.Rounds
import CliqueToHypergraph.Clique.Unique

/-!
# From a list with a rich set to the whole clique

We run the rounds on every set of the list, and output whichever result is a clique of the right size.
-/

noncomputable section

namespace CliqueToHypergraph

open Complexity Finset

variable {N κ : ℕ}

/-- If recovery works from one rich set, then it works from a list: picking a rich set from it reads no new pair. -/
theorem Recovers.of_list {T δ : ℝ} {U : Finset (Fin N)} {find : Graph N → Finset (Fin N) → Finset (Fin N)}
    (works : Recovers κ T U find δ) {ι : Type} {V : ι → Graph N → Finset (Fin N)} (chosen : ∀ i, ChosenInside U (V i)) :
    ((uniformSubset N κ).ex fun X => (withClique X).pr fun G =>
      (∃ i, Rich T X (V i G)) ∧ ∀ i, find G (V i G) ≠ X) ≤ δ := by
  classical
  let pick (X : Finset (Fin N)) (list : ι → Finset (Fin N)) := if h : ∃ i, Rich T X (list i) then list h.choose else ∅
  refine le_trans (Law.ex_mono _ fun X => Law.pr_mono _ ?_)
    (works (fun X G => pick X (V · G)) fun X =>
      ⟨fun G => ?_, fun G G' agree => congrArg _ (funext fun i => (chosen i).reads agree)⟩)
  · rintro G ⟨rich, wrong⟩
    simp only [pick, dite_eq_left rich]
    exact ⟨rich.choose_spec, wrong _⟩
  · simp only [pick]
    split_ifs
    exacts [(chosen _).subset G, empty_subset _]

/-- A circuit that lists the clique among other sets can be made to output it. -/
theorem findable_of_candidates : ∃ K : ℕ, ∀ (N κ Z : ℕ), 2 ≤ Z → N ≤ Z → κ ≤ N → 1000 * N ≤ 2 ^ (κ / 8) →
    ∀ (ι : Type) [Fintype ι] (S : ι → Graph N → Finset (Fin N)) (p : ℝ), Fintype.card ι ≤ Z →
      (∀ i u, Easy Z fun G => u ∈ S i G) →
      (p + 0.002 ≤ (uniformSubset N κ).ex fun X => (withClique X).pr fun G => ∃ i, S i G = X) →
      Findable N κ withClique (Z ^ K) p := by
  classical
  apply Exists.intro
  intro N κ Z hZ hN hκ large ι _ S p few small listed
  refine ⟨fun G u => ∃ i, u ∈ S i G ∧ (toSimpleGraph G).IsNClique κ (S i G), ?_, ?_⟩
  · apply HasCirc.mono
    · apply HasCirc.pi_const
      intro u
      apply easy_iff.1
      simp only [SimpleGraph.isNClique_iff, isClique_iff_adjacent, ← Nat.cast_inj (R := ℝ), le_antisymm_iff (α := ℝ)]
      easy_rules [small]
    · poly_size
  rw [← le_sub_iff_add_le, ← Law.ex_const (uniformSubset N κ) 0.002, ← Law.ex_sub] at listed
  refine listed.trans (Law.ex_mono_support _ fun X hX => sub_le_iff_le_add.2 ?_)
  obtain rfl := card_of_mem_uniformSubset hκ hX
  refine (Law.pr_mono_support _ ?_).trans <| (Law.pr_or_le _ _ _).trans (add_le_add le_rfl (pr_other_clique_le X large))
  rintro G hG ⟨i, hi⟩
  by_contra! right
  obtain ⟨⟨u, wrong⟩, only⟩ := right
  simp only [decide_eq_true_eq, ne_eq] at wrong
  obtain ⟨⟨j, mem, clique⟩, outside⟩ | ⟨missed, inside⟩ := wrong
  · exact only _ (fun e => outside (e ▸ mem)) clique
  · exact missed ⟨i, by rw [hi]; exact ⟨inside, isNClique_planted hG⟩⟩

private theorem le_two_pow_of_log_le (hN : 1000 ≤ N) (large : 32 * Real.log N + 8 ≤ κ) : 1000 * N ≤ 2 ^ (κ / 8) := by
  have eighth : (κ : ℝ) ≤ 8 * (κ / 8 : ℕ) + 8 := by exact_mod_cast (by omega : κ ≤ 8 * (κ / 8) + 8)
  refine (Nat.mul_le_mul_right N hN).trans (Nat.cast_le (α := ℝ).1 ?_)
  push_cast
  refine Real.le_pow_of_log_le two_pos ?_
  rw [← sq, Real.log_pow, Nat.cast_two]
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (κ / 8).cast_nonneg, Real.log_natCast_nonneg N]

/-- Suppose that a circuit chooses a list of sets inside a set `U` of at most half the vertices. Then a circuit that is
polynomially larger finds the clique nearly whenever one of these sets is rich. -/
theorem findable_of_rich : ∃ K : ℕ, ∀ (N κ Z : ℕ) (T : ℝ), 1000 ≤ N → N ≤ Z → κ ≤ N →
    10000 ≤ T → N ≤ T * κ ^ 2 → 10000 * T * Real.log N ^ 2 ≤ κ → ∀ U : Finset (Fin N), 2 * U.card ≤ N →
    ∀ (ι : Type) [Fintype ι] (V : ι → Graph N → Finset (Fin N)) (p : ℝ), Fintype.card ι ≤ Z →
      (∀ i u, Easy Z fun G => u ∈ V i G) → (∀ i, ChosenInside U (V i)) →
      (p ≤ (uniformSubset N κ).ex fun X => (withClique X).pr fun G => ∃ i, Rich T X (V i G)) →
      Findable N κ withClique (Z ^ K) (p - 0.01) := by
  obtain ⟨K, recover⟩ := exists_recovers
  obtain ⟨K', select⟩ := findable_of_candidates
  apply Exists.intro
  intro N κ Z T hN hZ hκ hT dense large U half ι _ V p few small chosen rich
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have thousand : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have log : 1 ≤ Real.log N := (Real.le_log_iff_exp_le pos).2 (by linarith [Real.exp_one_lt_d9])
  have square : Real.log N ≤ Real.log N ^ 2 := le_self_pow₀ log two_ne_zero
  have logs := mul_le_mul_of_nonneg_right hT (sq_nonneg (Real.log N))
  have bounds : RoundBounds N κ T (1 / 2) := ⟨hκ, hT, by norm_num, by norm_num, by linarith,
    by linarith [mul_le_mul_of_nonneg_left (log.trans square) (by linarith : 0 ≤ T)],
    by linarith [mul_le_mul_of_nonneg_right hT κ.cast_nonneg]⟩
  have fresh : (N : ℝ) ≤ 2 * Uᶜ.card := by
    exact_mod_cast (by rw [card_compl, Fintype.card_fin]; omega : N ≤ 2 * Uᶜ.card)
  obtain ⟨find, cheap, works⟩ := recover N κ Z T _ U (by omega) hZ bounds (by linarith)
  obtain ⟨circuit, size, finds⟩ := select N κ (Z + (2 * Z ^ K + 1) * (Z + 1)) (by omega) (by omega) hκ
    (le_two_pow_of_log_le hN (by linarith)) ι (fun i G => find G (V i G)) (p - 0.01) (by omega)
    (fun i u => (cheap.easy (small i) u).mono (by omega)) <| by
      have fails := (works.of_list chosen).trans (one_div_le_one_div_of_le (by norm_num) hT)
      have split := rich.trans <| Law.ex_mono _ fun X => Law.pr_le_add _ (F := fun G => ∃ i, find G (V i G) = X)
        (G := fun G => (∃ i, Rich T X (V i G)) ∧ ∀ i, find G (V i G) ≠ X) fun G rich => by grind
      rw [Law.ex_add] at split
      linarith
  refine ⟨circuit, size.mono ?_, finds⟩
  · poly_size

theorem Rich.image {n : ℕ} {T : ℝ} {X : Finset (Fin N)} {vertex : Fin n → Fin N} {V : Finset (Fin n)}
    (h : Rich T (univ.filter fun v => vertex v ∈ X) V) (injective : Function.Injective vertex) :
    Rich T X (V.image vertex) := by
  have inside : V.image vertex ∩ X = (V ∩ univ.filter fun v => vertex v ∈ X).image vertex := by grind
  exact ⟨h.1.image _, by simpa only [inside, card_image_of_injective _ injective] using h.2⟩

/-- Suppose that a circuit reads only pairs inside a set `U` of at most half the vertices, and lists subsets of `U`.
Then a circuit that is polynomially larger finds the clique nearly whenever one of these subsets is rich. -/
theorem findable_of_lists : ∃ K : ℕ, ∀ (N κ Z : ℕ) (T : ℝ), K ≤ N → N ≤ Z → κ ≤ N →
    K ≤ T → N ≤ T * κ ^ 2 → K * T * Real.log N ^ 2 ≤ κ →
    ∀ U : Finset (Fin N), 2 * U.card ≤ N →
    ∀ (ι : Type) [Fintype ι] (pair : ι → Edge 2 N), (∀ i, (pair i).1 ⊆ U) →
    ∀ (n : ℕ) (vertex : Fin n → Fin N), Function.Injective vertex → (∀ v, vertex v ∈ U) →
    ∀ (win : (ι → Bool) → Finset (Fin n) → ℝ) (p : ℝ), Lists Z T win →
      (p ≤ (uniformSubset N κ).ex fun X => (withClique X).ex fun G =>
        win (fun i => G (pair i)) (univ.filter fun v => vertex v ∈ X)) →
      Findable N κ withClique (Z ^ K) (p - 0.01) := by
  classical
  obtain ⟨K, findable⟩ := findable_of_rich
  obtain ⟨K', constant, exponent⟩ : ∃ K', 10000 ≤ K' ∧ 3 * K ≤ K' := ⟨10000 + 3 * K, by omega, by omega⟩
  refine ⟨K', ?_⟩
  rintro N κ Z T hN hZ hκ hT dense large U half ι _ pair pairs n vertex injective vertices win p
    ⟨L, _, list, few, random, wins⟩ often
  -- Fix the coins, and regard the listed sets as sets of vertices of the graph.
  obtain ⟨f, small, good⟩ := random.exists_circuit ((uniformSubset N κ).bind fun X => (withClique X).map (X, ·))
    (fun z i => z.2 (pair i))
    fun z V => if ∃ l, Rich T (univ.filter fun v => vertex v ∈ z.1) (marked (V l)) then 1 else 0
  simp only [Law.ex_bind, Law.ex_map, ← Law.pr_eq, ← wins] at good
  have hn : n ≤ N := by simpa using Fintype.card_le_of_injective _ injective
  have cube : Z ≤ Z ^ 3 := Nat.le_self_pow (by omega) _
  have constant' : (10000 : ℝ) ≤ K' := by exact_mod_cast constant
  have easy (l : L) (u : Fin N) :
      Easy (Z ^ 3) fun G : Graph N => u ∈ (marked (f (fun i => G (pair i)) l)).image vertex := by
    have bit (v) := (Easy.bit (localCirc_apply (localCirc_apply small l) v)).rewire
      (f := fun (G : Graph N) i => G (pair i)) (by fun_prop)
    refine ((Easy.any fun v => (bit v).and (.const (vertex v = u))).congr (by simp)).mono ?_
    rw [Fintype.card_fin, pow_three]
    exact Nat.mul_le_mul (by omega) (le_trans (by omega) (Nat.mul_le_mul_right Z (by omega : 2 ≤ Z)))
  obtain ⟨circuit, size, finds⟩ := findable N κ (Z ^ 3) T (by omega) (by omega) hκ (constant'.trans hT) dense
    (le_trans (by gcongr; linarith) large) U half L _ p (by omega) easy
    (fun l => ⟨fun G => image_subset_iff.2 fun v _ => vertices v, fun G G' agree => by simp only [agree _ (pairs _)]⟩)
    ((often.trans good).trans <| Law.ex_mono _ fun X => Law.pr_mono (withClique X) fun G ⟨l, rich⟩ =>
      ⟨l, rich.image injective⟩)
  exact ⟨circuit, size.mono (pow_mul Z 3 K ▸ Nat.pow_le_pow_right (by omega) exponent), finds⟩

end CliqueToHypergraph
