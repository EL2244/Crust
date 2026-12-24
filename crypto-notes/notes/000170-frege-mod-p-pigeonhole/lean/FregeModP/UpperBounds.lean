import FregeModP.Statements
import FregeModP.UpperBounds.Translation
import FregeModP.UpperBounds.ModCounter
import FregeModP.UpperBounds.TreeCounter
import Shared.LinearAlgebra.Growth
import Shared.LinearAlgebra.GrowthTactic
/-!
# The short proofs

Three upper bounds that the paper mentions without proof. All three count the true entries of a table in two ways.

We argue in the game of the Prover and the Liar (`UpperBounds/Game.lean`), where a win in h rounds gives a refutation
of size 2^O(h) (`UpperBounds/Translation.lean`). The arguments work with any counter, that is, any way to ask how many
entries of a set are true (`UpperBounds/DoubleCounting.lean`). There are two counters:

* MOD_q gates count modulo `q` in O(log n) rounds, which gives polynomial size;
* a tree of DNFs of depth `d` counts exactly in n^O(1/d) rounds. This takes the place of the paper's reference to
  Buss's proof and its flattening by Filmus, Pitassi and Santhanam.
-/
namespace FregeModP
open ProofSystems Finset Filter

namespace UpperBounds
open Counter
variable {p q m n N k : ℕ}

/-! ## Counting in two ways -/

theorem card_cells_le (hm : m ≤ 2 ^ k) (hn : n ≤ 2 ^ k) : Fintype.card (Cell m n) ≤ 2 ^ (2 * k) := by
  simpa [two_mul, pow_add] using Nat.mul_le_mul hm hn

/-- By rows, at least `n + 1` cells are occupied. By columns, at most `n` are. -/
theorem pigeonhole_by_counting (pos : 0 < n) (few : (n + 1) * n < 2 ^ k) :
    RefutedByCounting (PHP (n + 1) n) id (2 ^ k) k := by
  have cells : Fintype.card (Cell (n + 1) n) ≤ 2 ^ k := by simpa using few.le
  have pigeons : n + 1 ≤ (n + 1) * n := Nat.le_mul_of_pos_right _ pos
  refine ⟨cells, fun enforces c => ?_⟩
  have rows := c.between_univ Prod.fst (Fintype.card_fin _) (by omega) fun i =>
    at_least_one (T := row i) (hi := n) cells enforces (Set.bijOn_id _) (by grind [PHP, mem_forEach])
      (by simpa using card_le_card_of_injOn (s := row i) (t := (univ : Finset (Fin n))) Prod.snd (by simp)
            fun e _ e' _ => by grind [mem_row])
  have columns := c.between_univ Prod.snd (Fintype.card_fin _) (by omega) fun j =>
    at_most_one (T := column j) cells enforces (Set.bijOn_id _) (by grind [PHP, mem_forEach])
  refine (rows.contradiction columns fun x y _ _ _ _ => ?_).mono
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- In a bijection, exactly `m` cells are occupied, and also exactly `n`. -/
theorem onto_by_counting (differ : m % q ≠ n % q) (few : m + n ≤ 2 ^ k) :
    RefutedByCounting (ontoFPHP m n) id q (2 * k) := by
  have cells : Fintype.card (Cell m n) ≤ 2 ^ (2 * k) := card_cells_le (by omega) (by omega)
  have : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right two_pos (by omega)
  refine ⟨cells, fun enforces c => ?_⟩
  have rows := c.between_univ Prod.fst (Fintype.card_fin _) (by omega) fun i =>
    exactly_one (T := row i) cells enforces (Set.bijOn_id _)
      (by grind [ontoFPHP, FPHP, PHP, mem_forEach]) (by grind [ontoFPHP, FPHP, mem_forEach])
  have columns := c.between_univ Prod.snd (Fintype.card_fin _) (by omega) fun j =>
    exactly_one (T := column j) cells enforces (Set.bijOn_id _)
      (by grind [ontoFPHP, mem_forEach]) (by grind [ontoFPHP, FPHP, PHP, mem_forEach])
  refine (rows.contradiction columns fun x y _ _ _ _ => ?_).mono
  rwa [show x = m by omega, show y = n by omega]

/-- A block together with one of its points. -/
abbrev Incidence (q N : ℕ) := {e : Block q N × Fin N // e.2 ∈ e.1.1}

/-- Count the incidences of the chosen blocks. By points there are `N`, and by blocks a multiple of `q`. -/
theorem count_by_counting (indivisible : ¬q ∣ N) (few : N ≤ 2 ^ k) :
    RefutedByCounting (Count q N) (fun e : Incidence q N => e.1.1) q ((q + 1) * k) := by
  have blocks : Fintype.card (Block q N) ≤ 2 ^ (q * k) := by grw [card_blocks_le, few, pow_mul']
  have entries : Fintype.card (Incidence q N) ≤ 2 ^ ((q + 1) * k) := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_prod, Fintype.card_fin, Nat.succ_mul, pow_add]
    exact Nat.mul_le_mul blocks few
  refine ⟨entries, fun enforces c => ?_⟩
  have holds (z : Fin N) : Set.BijOn (fun e : Incidence q N => e.1.1) ({e | e.1.2 = z} : Finset (Incidence q N))
      ({A | z ∈ A.1} : Finset (Block q N)) :=
    ⟨fun e he => by grind, fun e he e' he' eq => by grind, fun A hA => ⟨⟨(A, z), by simpa using hA⟩, by simp⟩⟩
  have size (A : Block q N) : #{e : Incidence q N | e.1.1 = A} = q :=
    (card_bij (fun e _ => e.1.2) (by grind) (by grind) fun z hz => ⟨⟨(A, z), hz⟩, by simp⟩).trans A.2
  have by_points := c.between_univ (·.1.2) (Fintype.card_fin _) (few.trans (Nat.pow_le_pow_right two_pos (by grind)))
    fun z => exactly_one entries enforces (holds z)
      (fun _ h => mem_forEach.2 ⟨z, List.mem_append_left _ h⟩) fun _ h => mem_forEach.2 ⟨z, List.mem_append_right _ h⟩
  have by_blocks := c.between_univ (·.1.1) rfl (blocks.trans (Nat.pow_le_pow_right two_pos (by grind)))
    fun A => copies (v := A) entries (size A) (by simp +contextual)
  refine (by_points.contradiction by_blocks fun x y _ _ _ _ => ?_).mono
  rwa [show x = N by omega, show y = 0 by omega, Nat.zero_mod, Ne, ← Nat.dvd_iff_mod_eq_zero]

/-! ## From counting to refutations -/

/-- With MOD_q gates, counting a table of size `2 ^ k` takes constant depth and size 2^O(k). -/
theorem refutes_with_gates [NeZero q] {F : System q} (hF : F.Complete) :
    ∃ d c, ∀ {V ι : Type} [Fintype ι] [DecidableEq ι] {Φ : CNF V} {X : ι → V} {k}, RefutedByCounting Φ X q k →
      F.RefutesInSize Φ d (2 ^ (c * (k + 1))) := by
  obtain ⟨c, translate⟩ := derivation_of_strategy hF
  refine ⟨24 + c, c * (12000 * q + 48), fun {V ι} _ _ {Φ X k} counting => ?_⟩
  have : k + 1 ≤ q * (k + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_neZero q)
  -- The questions are gates over the entries of the table, and their axioms.
  have win := counting.wins (G := .against Φ True (k + 47) 24)
    (Game.enforces_against (by omega) (by omega) (by linarith))
    (ModCounter.counter ⟨trivial, le_rfl, le_rfl⟩ X counting.few)
  obtain ⟨lines, derivation, mem, depth, -, size⟩ := translate V _ _ _ (.const false) (win.imp nofun le_rfl)
  refine ⟨lines, ⟨derivation, mem, depth⟩, size.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  rw [Nat.mul_assoc c]
  exact Nat.mul_le_mul_left c (by linarith [k.zero_le])

/-- Without them, counting a table of size `L ^ D` takes depth `2 D + O(1)` and size 2^O(L⁴). -/
theorem refutes_without_gates {F : System p} (hF : F.Complete) :
    ∃ c, ∀ {V ι : Type} [Fintype ι] [DecidableEq ι] {Φ : CNF V} {X : ι → V} {L D}, RefutedByCounting Φ X (2 ^ L) L →
      Fintype.card ι ≤ L ^ D → D < L →
      ∃ lines, F.Refutation Φ (2 * D + c) lines ∧ (∀ A ∈ lines, A.ModFree) ∧ proofSize lines ≤ 2 ^ (c * L ^ 4) := by
  obtain ⟨c, translate⟩ := derivation_of_strategy hF
  refine ⟨632 * c + 1, fun {V ι} _ _ {Φ X L D} counting few shallow => ?_⟩
  have linear : L ≤ L ^ 4 := Nat.le_self_pow (by omega) L
  obtain ⟨counter⟩ := TreeCounter.nonempty_counter (G := (.against Φ False (7 * L ^ 4) (2 * D + 1) : Game p V))
    X few shallow le_rfl (Nat.le_succ _)
  have win := counting.wins (Game.enforces_against (by omega) (by omega) (by omega)) counter
  obtain ⟨lines, derivation, mem, depth, modFree, size⟩ := translate V _ _ _ (.const false) (win.imp nofun le_rfl)
  dsimp only at depth modFree size
  refine ⟨lines, ⟨derivation, mem, fun A hA => (depth A hA).trans (by omega)⟩, by simpa using modFree,
    size.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  exact (Nat.mul_le_mul_left c (show _ ≤ 632 * L ^ 4 by omega)).trans (by linarith [Nat.zero_le (L ^ 4)])

/-- If `2 ^ k` is the first power of two above `N`, then 2^O(k) is polynomial in `N`. -/
theorem two_pow_le_polynomial (a b : ℕ) : ∃ c, ∀ N, ∃ k, N ≤ 2 ^ k ∧ 2 ^ (a * (b * k + 1)) ≤ N ^ c + c := by
  obtain ⟨c, bound⟩ : Shared.PolyBounded fun N => ((2 * (N + 1)) ^ b * 2) ^ a := by fun_prop
  refine ⟨c, fun N => ⟨(N + 1).log2 + 1, (Nat.le_succ N).trans Nat.lt_log2_self.le, le_trans ?_ (bound N)⟩⟩
  rw [pow_mul', pow_succ, pow_mul', pow_succ']
  dsimp only
  gcongr
  exact Nat.log2_self_le N.succ_ne_zero

end UpperBounds
open UpperBounds

/-! ## The three bounds -/

/-- **With MOD_q gates, the counting principle modulo `q` has short refutations.** -/
theorem count_upper_bound : CountUpperBound := by
  intro q hq F hF
  have : NeZero q := ⟨by omega⟩
  obtain ⟨d, a, refutes⟩ := refutes_with_gates hF
  obtain ⟨c, polynomial⟩ := two_pow_le_polynomial a (q + 1)
  refine ⟨d, c, fun N indivisible => ?_⟩
  obtain ⟨k, few, bound⟩ := polynomial N
  obtain ⟨lines, refutation, size⟩ := refutes (count_by_counting indivisible few)
  exact ⟨lines, refutation, size.trans bound⟩

/-- **With MOD_p gates, a bijection between sets whose sizes differ modulo `p` has short refutations.** -/
theorem onto_upper_bound : OntoUpperBound := by
  intro p hp F hF
  have : NeZero p := ⟨by omega⟩
  obtain ⟨d, a, refutes⟩ := refutes_with_gates hF
  obtain ⟨c, polynomial⟩ := two_pow_le_polynomial a 2
  refine ⟨d, c, fun m n differ => ?_⟩
  obtain ⟨k, few, bound⟩ := polynomial (m + n)
  obtain ⟨lines, refutation, size⟩ := refutes (onto_by_counting differ few)
  exact ⟨lines, refutation, size.trans bound⟩

/-- **The pigeonhole principle has refutations of size 2^(n^O(1/d)) without counting gates.** The tree has D = d/4
levels, and each node has L = n^(3/D) children. -/
theorem pigeonhole_upper_bound : PigeonholeUpperBound := by
  intro p F hF
  obtain ⟨c, refutes⟩ := refutes_without_gates hF
  refine ⟨120, eventually_atTop.2 ⟨2 * c + 4, fun d deep => ?_⟩⟩
  obtain ⟨D, pos, fits, most⟩ : ∃ D, 0 < D ∧ 2 * D + c ≤ d ∧ d ≤ 8 * D := ⟨d / 4, by omega⟩
  obtain ⟨x, x_pos, root, exponent⟩ : ∃ x : ℝ, 0 < x ∧ x * D = 3 ∧ 5 * x ≤ 120 / d := by
    have d_pos : 0 < d := by omega
    refine ⟨3 / D, by positivity, by field_simp, ?_⟩
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by omega : 5 * 3 * d ≤ 120 * D)
  have large : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ D < ⌈(n : ℝ) ^ x⌉₊ ∧ (n + 1) * n < 2 ^ ⌈(n : ℝ) ^ x⌉₊ ∧
      (c * ⌈(n : ℝ) ^ x⌉₊ ^ 4 : ℝ) ≤ (n : ℝ) ^ (5 * x) := by growth
  filter_upwards [large] with n ⟨two_le, shallow, bits, small⟩
  have leaves : n ^ 3 ≤ ⌈(n : ℝ) ^ x⌉₊ ^ D := by
    have := pow_le_pow_left₀ (by positivity) (Nat.le_ceil ((n : ℝ) ^ x)) D
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg, root] at this
    exact_mod_cast this
  have cells : Fintype.card (Cell (n + 1) n) ≤ n ^ 3 := by
    simpa [pow_succ] using Nat.mul_le_mul_right n (Nat.lt_mul_self_iff.2 two_le)
  obtain ⟨lines, refutation, modFree, size⟩ :=
    refutes (pigeonhole_by_counting (by omega) bits) (cells.trans leaves) shallow
  refine ⟨lines, refutation.mono (List.Subset.refl _) fits, modFree, (Nat.cast_le.2 size).trans ?_⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (small.trans (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) exponent))

/-! ## Refutations of any size -/

/-- A complete system refutes every unsatisfiable CNF, in a depth that does not depend on the CNF. -/
theorem System.Complete.refutes {p : ℕ} {F : System p} (hF : F.Complete) :
    ∃ d, ∀ (V : Type) (Φ : CNF V), ¬Φ.Satisfiable → ∃ lines, F.Refutation Φ d lines := by
  obtain ⟨c, translate⟩ := derivation_of_strategy hF
  refine ⟨1 + c, fun V Φ unsatisfiable => ?_⟩
  obtain ⟨h, win⟩ := Game.proves_of_entails (G := .against Φ False (Φ.size + 3) 1) (Γ := Φ.map (clauseFormula p))
    (A := .const false) id
    (List.forall_mem_cons.2 ⟨.const false, List.forall_mem_map.2 fun C hC =>
      .clauseFormula ((le_sum_map _ hC).trans Nat.lt_two_pow_self.le)⟩)
    (List.forall_mem_map.2 fun C hC => ⟨C, hC, isClause_clauseFormula C⟩)
    fun x holds => (unsatisfiable ⟨x, fun C hC =>
      ((isClause_clauseFormula C).eval_iff x).1 (holds _ (List.mem_map_of_mem hC))⟩).elim
  obtain ⟨lines, derivation, mem, depth, -⟩ := translate V _ h _ (.const false) win
  exact ⟨lines, derivation, mem, depth⟩

end FregeModP
