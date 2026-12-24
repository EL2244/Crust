import MonotoneMatching.LowerBound
import MonotoneMatching.Consequences.MatchingToClique
import Shared.LinearAlgebra.Binomial

/-!
# Corollary 5.1: the monotone complexity of `k`-clique is `(n / k) ^ Θ(k)`

In a graph of degree three, a part of `t` left vertices has at most `3 ^ t` matchings. So a circuit for `k`-clique on `n` vertices
decides matching for `l ≈ k log₃ (n / k)` vertices on each side, and needs `2 ^ Ω(l)` gates. The DNF gives the upper bound.
-/

namespace MonotoneMatching

open Finset

variable {n k : ℕ} {C : MonotoneCircuit (Sym2 (Fin n))}

/-! ## The lower bound -/

/-- A single gate computes a variable or a constant, so it does not decide clique. -/
theorem MonotoneCircuit.DecidesClique.two_le_size (decides : C.DecidesClique k) (hk : 2 ≤ k) (hn : k < n) : 2 ≤ C.size := by
  by_contra! single
  have childless (g) : g ∉ (C.gate C.output).children := fun child => by have := C.acyclic _ g child; omega
  have accepted (a : Fin n) : ∃ G : SimpleGraph (Fin n), C.Accepts G.edgeSet ∧ ∀ b, ¬G.Adj a b := by
    obtain ⟨s, avoids, size⟩ := exists_subset_card_eq (s := univ.erase a) (n := k) (by simp; omega)
    refine ⟨{ Adj := fun u w => u ≠ w ∧ u ∈ s ∧ w ∈ s }, (decides _).2 ⟨s, fun u hu w hw ne => ⟨ne, hu, hw⟩, size⟩, ?_⟩
    exact fun b adj => notMem_erase a univ (avoids adj.2.1)
  have rejected : ¬C.Accepts (⊥ : SimpleGraph (Fin n)).edgeSet :=
    mt (decides ⊥).1 (not_exists.2 (SimpleGraph.cliqueFree_bot hk))
  cases h : C.gate C.output with
  | input z =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective z
    obtain ⟨G, accepts, isolated⟩ := accepted a
    exact isolated b (G.mem_edgeSet.1 ((fires_input h).1 accepts))
  | and s => exact rejected (.and h fun g child => (childless g (by rwa [h])).elim)
  | or s =>
    obtain ⟨G, accepts, -⟩ := accepted ⟨k, hn⟩
    obtain ⟨g, child, -⟩ := (fires_or h).1 accepts
    exact childless g (by rwa [h])

/-- The reduction for a graph of degree three, with `m` parts of `t` vertices and `j` empty parts. -/
theorem MonotoneCircuit.DecidesClique.exists_circuit_subcubic {m t j : ℕ} (decides : C.DecidesClique (m + j)) (two : 2 ≤ m + j)
    (room : m * 3 ^ t + j ≤ n) {Γ : BipartiteGraph (Fin (m * t))} (degree : DegreeAtMost Γ 3) :
    ∃ C' : MonotoneCircuit _, C'.DecidesWithin Γ HasPerfectMatching ∧ C'.size ≤ 3 * (m * t) + C.size := by
  let part (u : Fin (m * t)) : Fin m ⊕ Fin j := .inl (finProdFinEquiv.symm u).1
  have full (i) : Nat.card {u // part u = .inl i} ≤ t :=
    (Nat.card_le_card_of_injective (fun u => (finProdFinEquiv.symm u.1).2) fun u u' eq =>
      Subtype.ext (finProdFinEquiv.symm.injective (Prod.ext (Sum.inl.inj (u.2.trans u'.2.symm)) eq))).trans (by simp)
  have few : Nat.card (Piece Γ part) ≤ n := calc
    _ ≤ ∑ i, 3 ^ Nat.card {u // part u = i} := Piece.card_le degree
    _ ≤ ∑ _i : Fin m, 3 ^ t + ∑ _i : Fin j, 1 := by
      rw [Fintype.sum_sum_type]
      exact add_le_add (sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (full i)) (by simp [part])
    _ ≤ n := by simpa using room
  have := Fintype.ofFinite (Piece Γ part)
  obtain ⟨vertex⟩ : Nonempty (Piece Γ part ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, ← Nat.card_eq_fintype_card])
  have parts : Fintype.card (Fin m ⊕ Fin j) = m + j := by simp
  have : Nontrivial (Fin m ⊕ Fin j) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨C', matching, size⟩ := exists_circuit_matching (parts.symm ▸ decides) vertex
  exact ⟨C', matching, size.trans_le (Nat.add_le_add_right degree.ncard_le _)⟩

/-- The parts can be chosen to cover `m t = Ω(k log (n / k))` vertices. If `n ≥ 3 k`, take `k` parts of `⌊log₃ (n / k)⌋` vertices.
Otherwise half of the parts are single vertices and the others are empty. -/
theorem exists_parts (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    ∃ m t j, m + j = k ∧ m * 3 ^ t + j ≤ n ∧ (n / k : ℝ) ^ k ≤ 9 ^ (m * t + 1) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨t, below, above⟩ := exists_nat_pow_near (x := (n / k : ℝ)) (y := 3)
    ((one_le_div pos).2 (by exact_mod_cast (by omega : k ≤ n))) (by norm_num)
  have bound {l : ℕ} (h : (t + 1) * k ≤ 2 * (l + 1)) : (n / k : ℝ) ^ k ≤ 9 ^ (l + 1) := calc
    _ ≤ ((3 : ℝ) ^ (t + 1)) ^ k := by gcongr
    _ ≤ (3 ^ 2) ^ (l + 1) := by rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h
    _ = 9 ^ (l + 1) := by norm_num
  obtain rfl | large := t.eq_zero_or_pos
  · exact ⟨k / 2, 1, k - k / 2, by omega, by omega, bound (by omega)⟩
  · have room : k * 3 ^ t ≤ n := by exact_mod_cast (le_div_iff₀' pos).1 below
    exact ⟨k, t, 0, rfl, room, bound (by linarith [Nat.le_mul_of_pos_right k large])⟩

/-- A size `s ≥ 2` that is at least `2 ^ (c l) - 3 l` if `l` is large is `2 ^ Ω(l + 1)`. -/
theorem exists_le_mul_log {c : ℝ} (hc : 0 < c) (l₀ : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ l s : ℕ, 2 ≤ s →
    (l₀ ≤ l → (2 : ℝ) ^ (c * l) ≤ 3 * l + s) → (l + 1 : ℝ) ≤ D * Real.log s := by
  have log_two : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨b, hb, power⟩ : ∃ b : ℝ, 0 < b ∧ ∀ l : ℕ, (2 : ℝ) ^ (c * l) = Real.exp (b * l) :=
    ⟨Real.log 2 * c, by positivity, fun l => by rw [Real.rpow_def_of_pos two_pos, mul_assoc]⟩
  let l₁ : ℝ := l₀ + 12 / b ^ 2
  refine ⟨(l₁ + 1) / Real.log 2 + 2 / b, by positivity, fun l s two bound => ?_⟩
  replace two : (2 : ℝ) ≤ s := by exact_mod_cast two
  have log_s : Real.log 2 ≤ Real.log s := Real.log_le_log two_pos two
  have constant : l₁ + 1 ≤ (l₁ + 1) / Real.log 2 * Real.log s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ log_two]; gcongr
  have : 0 ≤ 2 / b * Real.log s := mul_nonneg (by positivity) (by linarith)
  have : 0 ≤ l₁ := by positivity
  obtain small | large := le_total (l : ℝ) l₁
  · linarith
  have twelve : 12 ≤ l * b ^ 2 := (div_le_iff₀ (by positivity)).1 ((le_add_of_nonneg_left l₀.cast_nonneg).trans large)
  replace bound := power l ▸ bound (Nat.cast_le.1 ((le_add_of_nonneg_right (by positivity)).trans large))
  -- Now the exponential is at least `6 l`, so it is at most `2 s ≤ s²`.
  have square : Real.exp (b * l) ≤ (s : ℝ) ^ 2 := by
    have nonneg : 0 ≤ b * l := by positivity
    linarith [Real.quadratic_le_exp_of_nonneg nonneg, mul_le_mul_of_nonneg_left twelve l.cast_nonneg,
      mul_le_mul_of_nonneg_left two s.cast_nonneg]
  have linear : l ≤ 2 / b * Real.log s := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hb]
    simpa using (Real.le_log_iff_exp_le (by positivity)).2 square
  linarith

/-- **Every monotone circuit for `k`-clique has size `(n / k) ^ Ω(k)`.** -/
theorem clique_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, 2 ≤ k → 2 * k ≤ n →
    ∀ C : MonotoneCircuit (Sym2 (Fin n)), C.DecidesClique k → (n / k : ℝ) ^ (c * k) ≤ C.size := by
  obtain ⟨Γ, explicit, c, hc, l₀, hard⟩ := degree_three_lower_bound
  obtain ⟨D, hD, logarithm⟩ := exists_le_mul_log hc l₀
  have log_nine : 0 < Real.log 9 := Real.log_pos (by norm_num)
  refine ⟨(D * Real.log 9)⁻¹, by positivity, fun n k hk hn C decides => ?_⟩
  have two := decides.two_le_size hk (by omega)
  -- The circuit decides matching with `m t` vertices on each side, so its size is exponential in `m t`.
  obtain ⟨m, t, j, parts, room, covers⟩ := exists_parts hk hn
  obtain ⟨C', matching, size⟩ := (parts ▸ decides).exists_circuit_subcubic (by omega) room (explicit.degree (m * t))
  have large := logarithm (m * t) C.size two fun hl => (hard _ hl C' matching).trans (by exact_mod_cast size)
  have ratio : (0 : ℝ) < n / k := div_pos (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 (by omega))
  rw [Real.rpow_le_iff_le_log ratio (Nat.cast_pos.2 (by omega)), mul_assoc, inv_mul_le_iff₀ (by positivity)]
  calc k * Real.log (n / k) ≤ ((m * t : ℕ) + 1) * Real.log 9 := by
        simpa only [Real.log_pow, Nat.cast_succ] using Real.log_le_log (by positivity) covers
    _ ≤ D * Real.log C.size * Real.log 9 := by gcongr
    _ = D * Real.log 9 * Real.log C.size := by ring

/-! ## The upper bound -/

/-- The DNF with one term for each set of `k` vertices. -/
theorem exists_circuit_clique (n k : ℕ) :
    ∃ C : MonotoneCircuit (Sym2 (Fin n)), C.DecidesClique k ∧ C.size ≤ n * n + n.choose k + 1 := by
  obtain ⟨C, decides, size⟩ := exists_circuit_dnf fun s : (univ : Finset (Fin n)).powersetCard k =>
    {z | ∃ a ∈ s.1, ∃ b ∈ s.1, a ≠ b ∧ z = s(a, b)}
  refine ⟨C, fun G => (decides _).trans ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨s, present⟩
    exact ⟨s, fun a ha b hb ne => G.mem_edgeSet.1 (present ⟨a, ha, b, hb, ne, rfl⟩), (mem_powersetCard.1 s.2).2⟩
  · rintro ⟨s, clique, size⟩
    exact ⟨⟨s, mem_powersetCard.2 ⟨subset_univ s, size⟩⟩, fun z ⟨a, ha, b, hb, ne, hz⟩ => hz ▸ clique ha hb ne⟩
  · have pairs : Fintype.card (Sym2 (Fin n)) ≤ n * n := (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (by simp)
    rw [size, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    omega

/-- **The DNF has size `(n / k) ^ O(k)`.** -/
theorem clique_upper_bound (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    ∃ C : MonotoneCircuit (Sym2 (Fin n)), C.DecidesClique k ∧ C.size ≤ (n / k : ℝ) ^ (5 * k) := by
  obtain ⟨C, decides, size⟩ := exists_circuit_clique n k
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have ratio : (2 : ℝ) ≤ n / k := (le_div_iff₀ pos).2 (by exact_mod_cast hn)
  obtain ⟨R, hR⟩ : ∃ R, R = (n / k : ℝ) ^ k := ⟨_, rfl⟩
  have ratio_le : (n / k : ℝ) ≤ R := hR ▸ le_self_pow₀ (by linarith) (by omega)
  have k_le : (k : ℝ) ≤ R := calc
    _ ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ R := by rw [hR]; gcongr
  have two : 2 ≤ R := ratio.trans ratio_le
  have vertices : (n : ℝ) ≤ R * R := (div_mul_cancel₀ _ pos.ne').ge.trans (by gcongr)
  have terms : (n.choose k : ℝ) ≤ R ^ 3 := calc
    _ ≤ (Real.exp 1 * (n / k)) ^ k := by rw [← mul_div_assoc]; exact Nat.choose_le_exp_mul_div_pow n k
    _ ≤ ((n / k : ℝ) ^ 2 * (n / k)) ^ k := by
      gcongr
      linarith [Real.exp_one_lt_three, pow_le_pow_left₀ zero_le_two ratio 2]
    _ = R ^ 3 := by rw [hR, ← pow_succ, pow_right_comm]
  refine ⟨C, decides, ?_⟩
  calc (C.size : ℝ) ≤ n * n + n.choose k + 1 := by exact_mod_cast size
    _ ≤ R * R * (R * R) + R ^ 3 + R ^ 3 := by gcongr; exact one_le_pow₀ (by linarith)
    _ ≤ R ^ 5 := by
      have double (i : ℕ) : R ^ i * 2 ≤ R ^ i * R := by gcongr
      linarith [double 3, double 4]
    _ = _ := by rw [hR, pow_mul']

/-- **Corollary 5.1.** -/
theorem clique_complexity : CliqueComplexity := by
  obtain ⟨c, hc, lower⟩ := clique_lower_bound
  refine ⟨c, 5, hc, fun n k hk hn => ⟨lower n k hk hn, ?_⟩⟩
  simpa only [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat] using clique_upper_bound hk hn

end MonotoneMatching
