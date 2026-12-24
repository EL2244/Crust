import RealLDC.Codes.Correctable
import RealLDC.Codes.MatchingVectors

/-!
# Tests of the definitions

The hypotheses of the theorems can be met, codes that should fail the definitions do fail them, the way in which queries
are counted does not matter, and the constants of Theorem 4.1 do give a length above `k²`.
-/

noncomputable section

namespace RealLDC

open Finset Function MeasureTheory Real
open Cryptography (QueryAlg)

variable {𝔽 : Type} [RCLike 𝔽] {k n q : ℕ} {ρ : ℝ}

/-! ## Codes -/

/-- The hypotheses of Theorem 1.2 hold together, for every `q` and all large `k`. -/
theorem exists_isLocallyDecodable (hq : 2 ≤ q) (hk : 16 * q ≤ k) :
    ∃ C : (Fin k → 𝔽) →ₗ[𝔽] Fin (2 ^ k) → 𝔽, IsLocallyDecodable q (1 / 4) C ∧ 4 * q ≤ (1 / 4 : ℝ) * k := by
  obtain ⟨-, C, -, h⟩ := hadamard_code 𝔽 k
  have : (16 * q : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨C, (h _ (by norm_num) (by norm_num)).mono hq le_rfl, by linarith⟩

/-- The title for a real matrix, with none of the definitions above: if after any `ρ n` rows are erased each basis vector is a
combination of `q` of the others, then there are more than `kᵗ` rows. -/
theorem superpolynomial_rows (q t : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K, ∀ k ≥ K, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin k) ℝ),
    (∀ (j : Fin k) (Z : Finset (Fin n)), #Z ≤ ρ * n → ∃ (σ : Finset (Fin n)) (c : Fin n → ℝ), Disjoint σ Z ∧ #σ ≤ q ∧
      ∀ i, ∑ v ∈ σ, c v * A v i = if i = j then 1 else 0) → k ^ t < n := by
  refine (Filter.eventually_atTop.1 (superpolynomial_length q t ρ hρ)).imp fun K hK k hk n A h =>
    hK k hk ℝ n A.mulVecLin (isLocallyDecodable_iff.2 fun j Z hZ => ?_)
  obtain ⟨σ, c, fresh, small, hc⟩ := h j Z hZ
  refine ⟨σ, ⟨fresh, small⟩, (Submodule.mem_span_image_finset_iff_exists_fun ℝ).2 ⟨fun v => c v, funext fun i => ?_⟩⟩
  simpa [Finset.sum_apply, Pi.single_apply, Matrix.row, sum_attach σ fun v => c v * A v i] using hc i

/-- Correctable codes with three queries have every dimension. The positions are the points `P` of a grid of side `t²`, and
`P` stores `f P = P ⬝ x`. Write `P = t u + v` with coordinates below `t`. Then
`f P = t f (a + u) + f (a + v) - (t + 1) f a`, and for most points `a` these three points are in the grid. -/
theorem exists_isLocallyCorrectable (k : ℕ) : ∃ (n : ℕ) (C : Submodule 𝔽 (Fin n → 𝔽)),
    Module.finrank 𝔽 C = k ∧ IsLocallyCorrectable 3 (1 / 10) C := by
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * k + 1 := ⟨_, rfl⟩
  have : NeZero s := ⟨by omega⟩
  let e : (Fin k → Fin ((s + 1) * (s + 1))) ≃ Fin (((s + 1) * (s + 1)) ^ k) := finFunctionFinEquiv
  let enc := (Matrix.of fun i j => ((e.symm i j : ℕ) : 𝔽)).mulVecLin
  have value (x P) : enc x (e P) = ∑ j, ((P j : ℕ) : 𝔽) * x j := by simp [enc, Matrix.mulVec, dotProduct]
  let shift (u : Fin k → Fin (s + 1)) (a : Fin k → Fin ((s + 1) * s)) :=
    e fun j => ⟨a j + u j, by linarith [(a j).2, (u j).2]⟩
  have injective (u) : Injective (shift u) := fun a b h => funext fun j => Fin.ext (by simpa using congrFun (e.injective h) j)
  refine ⟨_, LinearMap.range enc, ?_, 1 / Fintype.card (Fin k → Fin ((s + 1) * s)), by positivity, fun i =>
    ⟨Fin k → Fin ((s + 1) * s), (unif _).toMeasure, fun a =>
      .ask (shift (fun j => (e.symm i j).divNat) a) fun y₁ => .ask (shift (fun j => (e.symm i j).modNat) a) fun y₂ =>
        .ask (shift 0 a) fun y₃ => .ret ((s + 1) * y₁ + y₂ - (s + 2) * y₃), fun _ _ _ _ => by simp⟩, ?_⟩
  · rw [LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
    refine (injective_iff_map_eq_zero _).2 fun x zero => funext fun j => ?_
    have one : 1 < (s + 1) * (s + 1) := by nlinarith [NeZero.pos s]
    simpa [zero, Pi.single_apply, apply_ite Fin.val] using (value x (Pi.single j ⟨1, one⟩)).symm
  rintro _ ⟨x, rfl⟩ i w close
  obtain ⟨P, rfl⟩ := e.surjective i
  -- Each query is spoiled for few points `a`, so some point is spoiled for none.
  let bad (u) : Finset _ := {a | w (shift u a) ≠ enc x (shift u a)}
  have few (u) : (#(bad u) : ℝ) ≤ 1 / 10 * ((s + 1) ^ k * (s + 1) ^ k) := by
    rw [← mul_pow]
    exact_mod_cast le_trans
      (Nat.cast_le.2 (card_le_card_of_injOn (shift u) (fun a ha => by simpa [bad] using ha) (injective u).injOn)) close
  have inner : (1 / 2 : ℝ) * (s + 1) ^ k ≤ s ^ k := by
    have t : (0 : ℝ) < s + 1 := by positivity
    have := mul_le_mul_of_nonneg_right (one_add_mul_le_pow (a := -(1 / (s + 1) : ℝ))
      (by linarith [(div_le_one (a := 1) t).2 (by linarith [s.cast_nonneg (α := ℝ)])]) k) (pow_pos t k).le
    rw [← mul_pow, show (1 + -(1 / (s + 1)) : ℝ) * (s + 1) = s by field_simp; ring] at this
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_pos t k).le) this
    rw [mul_neg, mul_one_div, ← sub_eq_add_neg, le_sub_comm, div_le_iff₀ t, hs]
    push_cast
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a ∉ bad (fun j => (P j).divNat) ∪ bad (fun j => (P j).modNat) ∪ bad 0 := by
    by_contra! all
    have count := (Nat.cast_le (α := ℝ)).2 ((card_le_card fun a (_ : a ∈ univ) => all a).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at count
    push_cast [mul_pow] at count
    have pos : (0 : ℝ) < (s + 1) ^ k := by positivity
    linarith [mul_le_mul_of_nonneg_left inner pos.le, mul_pos pos pos, few fun j => (P j).divNat, few fun j => (P j).modNat,
      few 0]
  simp only [bad, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at ha
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := ha
  refine ⟨{a}, .singleton a, ?_, ?_⟩
  · exact ((pr_unif_eq a).symm.trans ((unif _).toMeasure_real .of_discrete).symm).le
  · rintro _ rfl
    simp only [QueryAlg.run, e.symm_apply_apply, h₁, h₂, h₃, shift, value, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← Nat.div_add_mod (P j) (s + 1)]
    simp only [Fin.coe_divNat, Fin.coe_modNat, Pi.zero_apply, Fin.val_zero]
    push_cast
    ring

/-- A decoder cannot guess: the code that stores nothing fails, with any number of queries and no errors. -/
theorem not_isLocallyDecodable_zero [NeZero k] : ¬IsLocallyDecodable q 0 (0 : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽) := fun h => by
  obtain ⟨σ, -, decodes⟩ := h.exists_decodes 0 (Z := ∅) (by simp)
  obtain ⟨T, -, run⟩ := decodes.exists_tree
  simpa using (run 0 0 fun _ _ => rfl).symm.trans (run 1 0 fun _ _ => rfl)

/-- Errors count: the code that stores each symbol once fails as soon as one position may be corrupted. -/
theorem not_isLocallyDecodable_id [NeZero n] (hρ : 1 ≤ ρ * n) :
    ¬IsLocallyDecodable q ρ (LinearMap.id : (Fin n → 𝔽) →ₗ[𝔽] Fin n → 𝔽) := fun h => by
  obtain ⟨σ, ⟨avoids, -⟩, decodes⟩ := h.exists_decodes 0 (Z := {0}) (by simpa using hρ)
  obtain ⟨T, -, run⟩ := decodes.exists_tree
  have hidden (v) (hv : v ∈ σ) : v ≠ 0 := fun e => disjoint_singleton_right.1 avoids (e ▸ hv)
  simpa using (run 0 0 fun _ _ => rfl).symm.trans (run (Pi.single 0 1) 0 fun v hv => by simp [hidden v hv])

/-- The same for correction. -/
theorem not_isLocallyCorrectable_top [NeZero n] (hρ : 1 ≤ ρ * n) :
    ¬IsLocallyCorrectable q ρ (⊤ : Submodule 𝔽 (Fin n → 𝔽)) := fun ⟨ε, pos, A, hA⟩ =>
  not_isLocallyDecodable_id hρ ⟨ε, pos, A, fun x j w => hA x trivial j w⟩

/-- Queries count: if every position depends on every symbol, as in the Hadamard code, then one query is not enough, even
with no errors. -/
theorem not_isLocallyDecodable_one {C : (Fin (k + 2) → 𝔽) →ₗ[𝔽] Fin n → 𝔽} (full : ∀ j v, C (Pi.single j 1) v ≠ 0) :
    ¬IsLocallyDecodable 1 0 C := fun h => by
  obtain ⟨σ, ⟨-, small⟩, decodes⟩ := h.exists_decodes 0 (Z := ∅) (by simp)
  obtain ⟨v, rfl⟩ := card_eq_one.1 (small.antisymm (card_pos.2 decodes.nonempty))
  rw [Decodes, coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at decodes
  obtain ⟨c, hc⟩ := decodes
  have zero : c = 0 := by simpa [LinearMap.toMatrix'_apply, full] using congrFun hc 1
  simpa [zero] using congrFun hc 0

/-! ## Counting the queries -/

/-- Answer repeated queries from memory, and stop when `b` new entries have been read. -/
private def prune : QueryAlg (Fin n) 𝔽 𝔽 → (Fin n → Option 𝔽) → ℕ → QueryAlg (Fin n) 𝔽 𝔽
  | .ret a, _, _ => .ret a
  | .ask v next, known, b =>
    match known v, b with
    | some r, b => prune (next r) known b
    | none, 0 => .ret 0
    | none, b + 1 => .ask v fun r => prune (next r) (update known v (some r)) b

private theorem prune_atMost (T : QueryAlg (Fin n) 𝔽 𝔽) (known) (b : ℕ) : (prune T known b).AtMost b := by
  induction T generalizing known b with
  | ret a => simp [prune]
  | ask v next ih =>
    unfold prune
    split
    exacts [ih _ _ _, by simp, fun r => ih r _ _]

private theorem run_prune (T : QueryAlg (Fin n) 𝔽 𝔽) {w : Fin n → 𝔽} {known : Fin n → Option 𝔽} {b : ℕ}
    (right : ∀ v r, known v = some r → r = w v) (few : #{v ∈ (T.asked w).toFinset | known v = none} ≤ b) :
    (prune T known b).run w = T.run w := by
  induction T generalizing known b with
  | ret a => rfl
  | ask v next ih =>
    rw [QueryAlg.asked, List.toFinset_cons] at few
    unfold prune
    split
    next r hv =>
      obtain rfl := right v r hv
      exact ih _ right ((card_le_card (filter_subset_filter _ (subset_insert _ _))).trans few)
    next hv => simpa [hv] using (filter_eq_empty_iff.1 (card_eq_zero.1 (Nat.le_zero.1 few))) (mem_insert_self _ _)
    next b hv =>
      refine ih (w v) (fun u r h => ?_) (Nat.le_of_lt_succ (lt_of_lt_of_le (card_lt_card ?_) few))
      · by_cases e : u = v
        · simpa [e, eq_comm] using h
        · exact right u r (by simpa [e] using h)
      · refine ⟨fun u hu => ?_, fun all => by simpa using all (x := v) (by simp [hv])⟩
        by_cases e : u = v <;> simp_all

/-- A `Decoder` keeps to `q` queries on every word. Nothing is lost: it is enough that a decoder reads at most `q` different
entries in the runs that succeed on a corrupted codeword. -/
theorem isLocallyDecodable_of_reads {C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽} {Ω : Type} [MeasurableSpace Ω] (coins : Measure Ω)
    [IsProbabilityMeasure coins] (tree : Fin k → Ω → QueryAlg (Fin n) 𝔽 𝔽) {ε : ℝ} (pos : 0 < ε)
    (h : ∀ x j w, hammingDist w (C x) ≤ ρ * n → ∃ s, MeasurableSet s ∧ ε ≤ coins.real s ∧
      ∀ ω ∈ s, #((tree j ω).asked w).toFinset ≤ q ∧ (tree j ω).run w = x j) : IsLocallyDecodable q ρ C := by
  refine ⟨ε, pos, fun j => ⟨Ω, coins, fun ω => prune (tree j ω) (fun _ => none) q, fun ω => prune_atMost _ _ _⟩,
    fun x j w close => (h x j w close).imp fun s hs => ⟨hs.1, hs.2.1, fun ω hω => ?_⟩⟩
  exact (run_prune _ (by simp) (by simpa using (hs.2.2 ω hω).1)).trans (hs.2.2 ω hω).2

/-! ## Matching vectors -/

/-- The inner products of the family `isMatchingVectorFamily_basis` take two values. -/
theorem basis_values {m d : ℕ} (i j : Fin d) :
    (Pi.single i 1 : Fin d → ZMod m) ⬝ᵥ (1 - Pi.single j 1) ∈ ({0, 1} : Finset (ZMod m)) := by
  by_cases e : i = j <;> simp [e]

/-! ## Hypergraphs -/

/-- The hypotheses of Theorem 4.1 hold together for every `Δ`, with the values `D = 1` and `μ = 0` of a code. -/
theorem exists_targetHypergraph (Δ : ℝ) : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (k : ℕ)
    (_ : TargetHypergraph 𝔽 V E k 2 1 0), 4 ≤ Fintype.card E ∧ Δ ≤ (Fintype.card E : ℝ) / Fintype.card V := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * max Δ 4)
  choose M large disjoint good using hadamard_hasMatchings (𝔽 := 𝔽) (k := k)
  have n1 : (1 : ℝ) ≤ Fintype.card (Fin k → ZMod 2) := Nat.one_le_cast.2 Fintype.card_pos
  have edges : max Δ 4 * Fintype.card (Fin k → ZMod 2) ≤ Fintype.card (Σ j, M j) := by
    have := sum_le_sum fun j (_ : j ∈ univ) => large j
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_two] at this
    rw [show (Fintype.card (Σ j, M j) : ℝ) = ∑ j, (#(M j) : ℝ) by simp]
    nlinarith
  refine ⟨_, _, inferInstance, inferInstance, k, codeHypergraph disjoint good, ?_,
    (le_max_left _ _).trans ((le_div_iff₀ (by linarith)).2 edges)⟩
  have : (4 : ℝ) ≤ Fintype.card (Σ j, M j) := by nlinarith [le_max_right Δ 4]
  exact_mod_cast this

/-! ## When the gain begins -/

/-- In a code of quadratic length with `x = log k ≥ 2⁴⁹`, the walk is short. Here `L = log Δ` and `y = log N`. -/
private theorem sq_walk_length_lt {x L y κ : ℝ} (large : 2 ^ 49 ≤ x) (hL : x ≤ L + 9) (Ly : L ≤ y) (cube : y ≤ 3 * x)
    (hκ : κ⁻¹ = 960 * (y / L)) : 28 * (2 * ⌈10 / κ * logb 2 (y / κ)⌉₊ + 1 : ℝ) ^ 2 < L := by
  obtain ⟨s, s1, rfl⟩ : ∃ s : ℝ, 1 ≤ s ∧ x = 2 ^ 49 * s ^ 2 :=
    ⟨√(x / 2 ^ 49), one_le_sqrt.2 ((one_le_div (by positivity)).2 large), by rw [sq_sqrt (by positivity)]; ring⟩
  obtain ⟨L0, y0⟩ : 0 < L ∧ 0 < y := ⟨by linarith, by linarith⟩
  have inv : κ⁻¹ ≤ 2881 := by linarith [(div_le_iff₀ L0).2 (show y ≤ 3.001 * L by linarith)]
  have inv0 : 0 < κ⁻¹ := by rw [hκ]; positivity
  have inside : y / κ ≤ 2 ^ 63 * s ^ 2 := (mul_le_mul_of_nonneg_left inv y0.le).trans (by nlinarith)
  have log : logb 2 (y / κ) ≤ 63 * s := by
    refine (logb_two_le_logb_two (mul_pos y0 inv0) inside).trans ?_
    rw [logb_mul (by positivity) (by positivity), logb_pow, logb_pow, logb_self_eq_one one_lt_two]
    have : logb 2 s ≤ 2 * (s - 1) := by
      rw [logb, div_le_iff₀ (log_pos one_lt_two)]
      nlinarith [log_le_sub_one_of_pos (show 0 < s by linarith), half_lt_log_two]
    push_cast
    linarith
  have real : 10 / κ * logb 2 (y / κ) ≤ 28810 * (63 * s) :=
    (mul_le_mul_of_nonneg_left log (mul_pos (by norm_num) inv0).le).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have ceil := (Nat.cast_le (α := ℝ).2 (Nat.ceil_mono real)).trans (Nat.ceil_lt_add_one (by positivity)).le
  have := pow_le_pow_left₀ (by positivity) (show (2 * ⌈10 / κ * logb 2 (y / κ)⌉₊ + 1 : ℝ) ≤ 3630063 * s by linarith) 2
  nlinarith

/-- The other side of `no_gain`. Once `log k ≥ 2⁴⁹`, Theorem 4.1 shows that a code with three queries that tolerates 1% of errors
is longer than `k²`. -/
theorem gain {C : (Fin k → 𝔽) →ₗ[𝔽] Fin n → 𝔽} (h : IsLocallyDecodable 3 (1 / 100) C) (large : 2 ^ 49 ≤ logb 2 k) :
    k ^ 2 < n := by
  by_contra! short
  choose M many disjoint good using decoder_gives_matchings 𝔽 k n 3 _ C h
  have big : (2 : ℝ) ^ 20 ≤ k := by
    have k0 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; norm_num at large))
    exact (le_logb_iff_pow_le one_lt_two k0).1 (le_trans (by norm_num) large)
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (h.length_pos (by norm_num) (Nat.cast_pos.1 (show (0 : ℝ) < k by linarith)))
  -- With `Δ = k / 300`, the hypergraph has between `Δ n` and `k³` edges.
  have edges : (Fintype.card (Σ j, M j) : ℝ) = ∑ j, (#(M j) : ℝ) := by simp
  have lower : (k : ℝ) / 300 * n ≤ Fintype.card (Σ j, M j) := by
    rw [edges]; exact le_trans (le_of_eq (by simp; ring)) (sum_le_sum fun j _ => many j)
  have upper : (Fintype.card (Σ j, M j) : ℝ) ≤ k ^ 3 := by
    rw [edges]
    refine (sum_le_sum fun j _ => Nat.cast_le.2 (card_matching_le (disjoint j) fun σ hσ => (good j σ hσ).2.nonempty)).trans ?_
    simpa [pow_succ' (k : ℝ) 2] using mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ k ^ 2 by exact_mod_cast short) k.cast_nonneg
  have ΔN : (k : ℝ) / 300 ≤ Fintype.card (Σ j, M j) := (le_mul_of_one_le_right (by positivity) n1).trans lower
  have bound := hypergraph_bound 𝔽 _ _ k 3 1 0 (k / 300) (codeHypergraph disjoint good) (by norm_num) le_rfl le_rfl
    (by linarith) (by linarith) ((le_div_iff₀ (by simpa using one_pos.trans_le n1)).2 (by simpa using lower))
  have Δ0 : (0 : ℝ) < k / 300 := by linarith
  have degree : logb 2 k ≤ logb 2 (k / 300) + 9 := by
    have := (logb_le_iff_le_pow (k := 9) (x := 300) one_lt_two (by norm_num)).2 (by norm_num)
    rw [logb_div (by linarith) (by norm_num)]
    push_cast at this
    linarith
  generalize (Fintype.card (Σ j, M j) : ℝ) = N at bound ΔN upper
  have walk := sq_walk_length_lt (κ := 1 / (40 * 3 * 2 ^ 3) * (logb 2 (k / 300) / logb 2 N)) large degree
    (logb_two_le_logb_two Δ0 ΔN) (by simpa [logb_pow] using logb_two_le_logb_two (Δ0.trans_le ΔN) upper)
    (by rw [mul_inv, inv_div, inv_div]; norm_num)
  have base := (logb_le_iff_le_pow (k := 14) (x := 64 * 3 * 4 ^ 3 * 1) one_lt_two (by norm_num)).2 (by norm_num)
  push_cast at bound base
  generalize ⌈(_ : ℝ)⌉₊ = ℓ at bound walk
  rw [zero_add, one_div_le_one_div (by positivity) (by positivity), ← logb_le_logb one_lt_two (by positivity) (by positivity),
    logb_sqrt Δ0.le, logb_pow] at bound
  push_cast at bound
  linarith [bound.trans (mul_le_mul_of_nonneg_left base (sq_nonneg _))]

end RealLDC
