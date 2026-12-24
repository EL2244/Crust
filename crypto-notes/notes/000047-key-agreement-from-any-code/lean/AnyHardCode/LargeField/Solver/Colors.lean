import AnyHardCode.LargeField.Projectors
import AnyHardCode.LargeField.Solver.Graphs
import AnyHardCode.LargeField.Solver.Polling
import AnyHardCode.LargeField.Solver.Rounding

/-! # Eve draws the graph

The solver colors the pairs of the code `x` and of its copy `x'`. As long as no projector fits the colors, some test tells
two pairs of one color apart, and the solver splits that color. In the end a projector fits, and then every isomorphism
of the two colored graphs unmasks the copy. -/

noncomputable section
namespace AnyHardCode.LargeField
open Complexity Finset

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} {J C : Type}

/-- An edge joins two pairs. -/
abbrev Edge (F : Type) [Field F] (n : ℕ) : Type := Pair F n × Pair F n

/-- The edges inside the colors. -/
def inside [DecidableEq C] (color : Pair F n → C) : Finset (Edge F n) := univ.filter fun e => color e.1 = color e.2

@[simp] theorem mem_inside [DecidableEq C] {color : Pair F n → C} {e : Edge F n} :
    e ∈ inside color ↔ color e.1 = color e.2 := by simp [inside]

variable (test : Finset (Edge F n) → J → Code F n × Pair F n → Law (List Word × F2))

/-- The conclusion of **Lemma 9.3**. For each set of edges there are tests that plant a code with a marked pair in a
transcript. They do not notice a mask. If no projector fits a coloring, then with one of the tests for its inner edges
Eve's success rate differs by `ε` between two pairs of the same color. -/
structure Splits (x : Code F n) (E : Eve) (ε : ℝ) : Prop where
  invariant : ∀ K j (g : Mask F n) y, test K j (g • y) = test K j y
  gap : ∀ color : Pair F n → ℕ, ¬Fits x color → ∃ j γ δ, color γ = color δ ∧
    ε ≤ E.success (test (inside color) j (x, δ)) - E.success (test (inside color) j (x, γ))

variable [Coded F] [Fintype J] [DecidableEq J] [Nonempty J]

/-- A pair of `x` (with `false`) or of `x'` (with `true`). -/
abbrev Place (F : Type) [Field F] (n : ℕ) : Type := Bool × Pair F n

/-- A coloring of the pairs of both codes. -/
abbrev Coloring (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Type :=
  Place F n → Fin (Fintype.card (Place F n))

/-- The colors of one of the two codes. -/
def Coloring.side (c : Coloring F n) (b : Bool) (γ : Pair F n) : ℕ := c (b, γ)

/-- In each phase, run all the tests on all the pairs, and split the colors where the counts have gaps above `2Δ`. -/
def refinement (x x' : Code F n) (Δ : ℕ) : Poll (Coloring F n) (J × Place F n) where
  start := renumber fun u : Place F n => ratio u.2
  probe c i := test (inside (c.side false)) i.1 (cond i.2.1 x' x, i.2.2)
  update c count := renumber fun u => (c u, fun j => cutsAbove (fun w => (count (j, w)).val) (2 * Δ) u)

/-- What holds after `k` phases on the copy `g • x`. -/
structure Refined (x : Code F n) (g : Mask F n) (k : ℕ) (c : Coloring F n) : Prop where
  ratios : ∀ u v, c u = c v → ratio u.2 = ratio v.2
  matched : ∀ γ, c (true, g • γ) = c (false, γ)
  fine : Fits x (c.side false) ∨ #(inside (c.side false)) + k ≤ Fintype.card (Edge F n)

variable {test} {x : Code F n} {g : Mask F n} {E : Eve} {ε : ℝ} {k m Δ : ℕ} {c : Coloring F n}

/-- **Progress.** With accurate counts, a phase keeps the two colorings matched, and it splits a color unless a projector
fits already. -/
theorem Refined.update (h : Refined x g k c) (splits : Splits test x E ε) {count : J × Place F n → ℕ}
    (long : 2 * (Fintype.card (Place F n) + 1) * Δ < m * (ε / Fintype.card (J × Place F n)))
    (accurate : (refinement test x (g • x) Δ).Accurate E m Δ c count) :
    Refined x g (k + 1) ((refinement test x (g • x) Δ).update c fun i => ⟨count i⟩) := by
  have same (u v) : (refinement test x (g • x) Δ).update c (fun i => ⟨count i⟩) u =
        (refinement test x (g • x) Δ).update c (fun i => ⟨count i⟩) v ↔
      c u = c v ∧ ∀ j, cutsAbove (fun w => count (j, w)) (2 * Δ) u = cutsAbove (fun w => count (j, w)) (2 * Δ) v := by
    simp only [refinement, renumber_eq_iff, Prod.mk.injEq, funext_iff]
  generalize (refinement test x (g • x) Δ).update c (fun i => ⟨count i⟩) = c' at same
  have finer {γ δ} (eq : c'.side false γ = c'.side false δ) : c.side false γ = c.side false δ :=
    congrArg Fin.val ((same _ _).1 (Fin.ext eq)).1
  have near (j b γ) : |count (j, b, γ) - m * (E.success (test (inside (c.side false)) j (cond b (g • x) x, γ)) /
    Fintype.card (J × Place F n))| ≤ (Δ : ℝ) := accurate (j, b, γ)
  refine ⟨fun u v eq => h.ratios u v ((same u v).1 eq).1, fun γ => (same _ _).2 ⟨h.matched γ, fun j => ?_⟩, ?_⟩
  · have here := abs_le.1 (near j false γ)
    have there := abs_le.1 (near j true (g • γ))
    rw [show test _ j (cond true (g • x) x, g • γ) = test _ j (cond false (g • x) x, γ) from
      splits.invariant _ j g (x, γ)] at there
    apply cutsAbove_eq <;> rify <;> linarith
  by_cases fits : Fits x (c.side false)
  · exact .inl (fits.imp fun P hP => ⟨hP.1, fun γ δ eq => hP.2 γ δ (finer eq)⟩)
  obtain ⟨j, γ, δ, eq, gap⟩ := splits.gap _ fits
  have split : c'.side false γ ≠ c'.side false δ := fun eq' => by
    have close : (count (j, false, δ) : ℝ) ≤ count (j, false, γ) + Fintype.card (Place F n) * (2 * Δ) :=
      mod_cast le_of_cutsAbove_eq (((same _ _).1 (Fin.ext eq')).2 j)
    have low := (abs_le.1 (near j false γ)).2
    have high := (abs_le.1 (near j false δ)).1
    rw [Bool.cond_false] at low high
    grw [gap, sub_div] at long
    linarith
  have fewer : #(inside (c'.side false)) < #(inside (c.side false)) :=
    card_lt_card ⟨fun e mem => mem_inside.2 (finer (mem_inside.1 mem)),
      fun sub => split (mem_inside.1 (sub (mem_inside (e := (γ, δ)).2 eq)))⟩
  exact .inr (by have := h.fine.resolve_left fits; omega)

omit [Coded F] in
/-- **In the end, every isomorphism of the two graphs unmasks the copy.** -/
theorem Refined.unmasks (h : Refined x g k c) (many : Fintype.card (Edge F n) < k) (two : 2 ≤ n) {v : ℕ}
    (name : Fin v ≃ Vertex (Point F n)) (iso : IsoFinder) : ∃ z : Mask F n, z.toMatrix =
      matrixOf (onPoints name (iso.find (pairGraph name (c.side false)) (pairGraph name (c.side true)))) ∧
      z • x = g • x := by
  have matched (γ) : c.side true (g • γ) = c.side false γ := congrArg Fin.val (h.matched γ)
  have few (b γ) : c.side b γ + 2 < v := by
    have lt : c.side b γ < Fintype.card (Bool × Pair F n) := (c (b, γ)).2
    have count : v = Fintype.card (Point F n ⊕ Pair F n × Bool) := (Fintype.card_fin v).symm.trans (Fintype.card_congr name)
    have points : n ≤ Fintype.card (Point F n) :=
      (Fintype.card_fin n).ge.trans (Fintype.card_le_of_injective (fun i => (i, 1)) fun _ _ => congrArg Prod.fst)
    rw [Fintype.card_prod Bool, Fintype.card_bool] at lt
    rw [Fintype.card_sum, Fintype.card_prod _ Bool, Fintype.card_bool] at count
    omega
  have colors := color_onPoints (few false) (few true) (iso.correct _ _ (exists_isIso name (MulAction.toPerm g) matched))
  generalize onPoints name _ = π at colors
  obtain ⟨z, hz⟩ := exists_mask fun α β => h.ratios _ _ (Fin.ext (colors (α, β)))
  obtain rfl : (fun α => z • α) = π := funext hz
  refine ⟨z, (matrixOf_smul z).symm, inv_smul_eq_iff.1 ?_⟩
  rw [← mul_smul]
  exact (h.fine.resolve_right (by omega)).smul_eq fun γ => by rw [← matched, mul_smul, smul_inv_smul]; exact colors γ

/-! ## Dividing `N` steps among the phases -/

variable (F n J)

/-- The number of steps in a phase. -/
def phaseLength (N : ℕ) : ℕ := N / (Fintype.card (Edge F n) + 1)

/-- A deviation that no count is likely to exceed. -/
def deviation (N : ℕ) : ℕ := Nat.sqrt (8 * Fintype.card (J × Place F n) * N) + 1

/-- This many steps, divided by `ε²`, are enough. -/
def stepsNeeded : ℕ :=
  33 * Fintype.card (J × Place F n) *
    (4 * Fintype.card (J × Place F n) * (Fintype.card (Place F n) + 1) * (Fintype.card (Edge F n) + 1)) ^ 2

variable {F n J}

private theorem long_enough {a b t N : ℕ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (pos : 0 < ε) (le : ε ≤ 1)
    (enough : (33 * a * (4 * a * t * b) ^ 2 : ℕ) ≤ N * ε ^ 2) :
    b ≤ N ∧ 2 * t * (Nat.sqrt (8 * a * N) + 1 : ℕ) < (N / b : ℕ) * (ε / a) := by
  have large : 33 * a * (4 * a * t * b) ^ 2 ≤ N :=
    Nat.cast_le.1 (enough.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) (pow_le_one₀ pos.le le)))
  have hN : b ≤ N := calc
    b ≤ 4 * a * t * b := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ (4 * a * t * b) ^ 2 := Nat.le_self_pow (by omega) _
    _ ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans large
  have N_pos : 0 < N := by omega
  have root : (Nat.sqrt (8 * a * N) + 1) ^ 2 < 33 * a * N := by
    have := Nat.sqrt_le (8 * a * N)
    have := Nat.le_mul_self (Nat.sqrt (8 * a * N))
    nlinarith [Nat.mul_pos ha N_pos]
  have quotient : N ≤ 2 * b * (N / b) := by
    nlinarith [Nat.div_add_mod N b, Nat.mod_lt N hb, Nat.le_mul_of_pos_right b (Nat.div_pos hN hb)]
  generalize Nat.sqrt (8 * a * N) + 1 = Δ at root
  generalize N / b = m at quotient
  replace root : (Δ : ℝ) ^ 2 < 33 * a * N := by exact_mod_cast root
  replace quotient : (N : ℝ) ≤ 2 * b * m := by exact_mod_cast quotient
  push_cast at enough
  have squares : ((4 * a * t * b : ℝ) * Δ) ^ 2 < (2 * b * m * ε) ^ 2 := calc
    _ < (4 * a * t * b : ℝ) ^ 2 * (33 * a * N) := by rw [mul_pow _ (Δ : ℝ)]; gcongr
    _ = N * (33 * a * (4 * a * t * b) ^ 2) := by ring
    _ ≤ N * (N * ε ^ 2) := by gcongr
    _ = (N * ε) ^ 2 := by ring
    _ ≤ _ := by gcongr
  have key := lt_of_pow_lt_pow_left₀ 2 (by positivity) squares
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  exact ⟨hN, lt_of_mul_lt_mul_left (a := (2 * b : ℝ)) (by linarith) (by positivity)⟩

/-- After `N ≥ poly / ε²` steps the coloring is likely to be finished. -/
theorem Splits.pr_refined [NeZero n] (splits : Splits test x E ε) (pos : 0 < ε) (le : ε ≤ 1) {N : ℕ}
    (enough : stepsNeeded F n J ≤ N * ε ^ 2) (g : Mask F n) : ∃ k, Fintype.card (Edge F n) < k ∧
      ((((refinement test x (g • x) (deviation F n J N)).machine (phaseLength F n N)).run E N).pr fun s =>
        ¬Refined x g k s.1) ≤ 1 / 8 := by
  obtain ⟨hN, long⟩ := long_enough Fintype.card_pos (Nat.succ_pos _) (Nat.succ_pos _) pos le enough
  have phase_pos : 0 < phaseLength F n N := Nat.div_pos hN (Nat.succ_pos _)
  have deviation_pos : (0 : ℝ) < deviation F n J N := Nat.cast_pos.2 (Nat.succ_pos _)
  have start : Refined x g 0 (refinement test x (g • x) (deviation F n J N)).start :=
    ⟨fun u v => (renumber_eq_iff (color := fun u : Place F n => ratio u.2) (u := u) (v := v)).1,
      fun γ => by simp only [refinement, renumber_eq_iff, ratio_smul], .inr (card_le_univ _)⟩
  rw [Nat.cast_succ (Fintype.card (Place F n))] at long
  refine ⟨_, (Nat.le_div_iff_mul_le phase_pos).2 (Nat.mul_div_le ..), (Poll.pr_not_good _ E phase_pos deviation_pos
    (Refined x g) start (fun k c count good accurate => good.update splits long accurate) N).trans ?_⟩
  have root : (8 * Fintype.card (J × Place F n) * N : ℝ) ≤ deviation F n J N * deviation F n J N := by
    exact_mod_cast (Nat.lt_succ_sqrt _).le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

end AnyHardCode.LargeField
