import SymmetricActions.Solver.ColorsCost
import SymmetricActions.Solver.SortingCost

/-! # Step 4: a sortable object is not hard

For each shift of the grid the solver colors the tuples. For each list of guesses it then sorts the points, matches the classes,
and searches inside them on the quantum computer. It checks every answer and keeps one that is right. -/

noncomputable section
namespace SymmetricActions
open Equiv Finset Filter Complexity Cryptography MulAction

namespace Solver
variable {Q : QuantumModel} {A : Action} {C : ℕ}

/-- Two stages succeed if the first does, and the second does after it. -/
theorem le_pr_bind {X Y : Type} {μ : Law X} {f : X → Law Y} {E : X → Prop} {F : Y → Prop} {p δ : ℝ} (nonneg : 0 ≤ δ)
    (first : p ≤ μ.pr E) (second : ∀ x, E x → 1 - δ ≤ (f x).pr F) : p - δ ≤ (μ.bind f).pr F := by
  have : μ.pr E ≤ μ.ex fun x => (f x).pr F + δ := μ.ex_mono fun x => by
    split_ifs with h
    exacts [by linarith [second x h], add_nonneg (Law.pr_nonneg _ _) nonneg]
  rw [μ.ex_add, μ.ex_const] at this
  exact sub_le_iff_le_add.2 (first.trans this)

/-- What the solver is built from: the tests, and the quantum search for classes of at most `b` points. -/
structure Parts (Q : QuantumModel) (A : Action) (C : ℕ) extends Probes Q A where
  two_le : 2 ≤ n
  sqrt_lt : Nat.sqrt n < k
  b : ℝ
  nonneg : 0 ≤ b
  le_degree : b ≤ n
  search : (Fin n → Fin n) × A.Object n × A.Object n → Law (Perm (Fin n))
  search_size : Q.Computes search (4 ^ ⌊b⌋₊ * (n : ℝ) ^ (C * Nat.sqrt n))
  search_finds : ∀ color : Fin n → Fin n, (∀ i, #{p | color p = i} ≤ ⌊b⌋₊) → ∀ (x : A.Object n) (g : Perm (Fin n)),
    (∀ p, color (g p) = color p) → 1 - 1 / 2 ^ n ^ 2 ≤ (search (color, x, g • x)).pr fun h => h • x = g • x

namespace Parts
variable (P : Parts Q A C)

/-- The two objects, with the comparison of their colors. -/
abbrev Colored : Type := (A.Object P.n × A.Object P.n) × Comparison P.n P.k

/-- The two objects, with the classes of the points and a matching of the classes. -/
abbrev Sorted : Type := (A.Object P.n × A.Object P.n) × (Fin P.n → Fin P.n) × Perm (Fin P.n)

/-- The work that follows the coloring, for one list of guesses. -/
def finish (guessed : List (Mark P.n)) (p : P.Colored) : Law (Perm (Fin P.n)) :=
  let sorted := sort p.2 (smallSymmetries P.n P.k p.1.1) guessed
  (P.search (sorted.1, p.1.1, sorted.2⁻¹ • p.1.2)).map (sorted.2 * ·)

/-- With correct colors, some list of guesses leads to a solution. -/
theorem exists_finish {x : A.Object P.n} {g : Perm (Fin P.n)} {looksTrue : Claim P.n → Prop} {Color : Type}
    {color : (Fin P.k → Fin P.n) → Color} {same : Comparison P.n P.k} (sortable : Sortable (stabilizer _ x) looksTrue P.k P.b)
    (separate : ∀ (F : Finset (Fin P.n)) (σ : Perm (Fin P.n)),
      (∀ u, (∀ i, u i ∈ F) → color (fun i => σ (u i)) = color u) → looksTrue (agrees σ F))
    (invariant : ∀ h : Perm (Fin P.n), h • x = g • x → ∀ u v, same u (fun i => h (v i)) = true ↔ color v = color u) :
    ∃ l, CostsAtMost l (2 ^ P.b) ∧ 1 - 1 / 2 ^ P.n ^ 2 ≤ (P.finish l ((x, g • x), same)).pr fun h => h • x = g • x := by
  let I : Input P.n P.k Color :=
    { pos := (Nat.zero_le _).trans_lt P.sqrt_lt, K := stabilizer _ x, solution := g, color, same
      same_iff := fun s hs => invariant _ (by rw [mul_smul, show s • x = x from hs])
      symmetries := smallSymmetries P.n P.k x
      symmetries_mem := fun _ hs => by
        simp only [smallSymmetries, mem_filter] at hs
        exact hs.2
      mem_symmetries := fun s hs small => by
        simpa [smallSymmetries] using And.intro (exists_swaps (Nat.two_pos.trans_le P.two_le) small) (show s • x = x from hs) }
  obtain ⟨l, cost, sorted⟩ := I.exists_sorted sortable separate
  obtain ⟨small, s, hs, inside⟩ := sorted.inside_classes P.nonneg
  have found := P.search_finds (sort same (smallSymmetries P.n P.k x) l).1 (fun i => Nat.le_floor (small i)) x
    ((sort same (smallSymmetries P.n P.k x) l).2⁻¹ * (g * s)) inside
  rw [mul_smul, mul_smul, show s • x = x from hs] at found
  refine ⟨l, cost, found.trans ?_⟩
  rw [finish, Law.pr_map]
  exact Law.pr_mono _ fun h eq => by rw [mul_smul, eq, smul_inv_smul]

/-! ## The size -/

/-- The quantities in which a polynomial does not matter. -/
def code : Tree := enc (P.n, P.k, (P.n + 1) ^ P.k, P.tests.length, A.length P.n)

theorem sized : Probes.Sized code (toProbes (Q := Q) (A := A) (C := C)) :=
  have all : PTree (code (Q := Q) (A := A) (C := C)) code := .self
  ⟨all.fst, all.snd.fst, PTime.pbound (n := fun P : Parts Q A C => (P.n + 1) ^ P.k) all.snd.snd.fst, all.snd.snd.snd.fst,
    all.snd.snd.snd.snd⟩

/-- A polynomial in these is at most a power of the number of tests and tuples. -/
theorem exists_exponent (hA : A.IsEfficient) {s : Parts Q A C → ℕ} (hs : PBound code s) :
    ∃ c, ∀ P, s P ≤ (P.tests.length + P.n ^ P.k) ^ c := by
  obtain ⟨c, short⟩ := hA.short
  have le (P : Parts Q A C) : P.n ≤ P.n ^ P.k := Nat.le_self_pow (Nat.ne_zero_of_lt P.sqrt_lt) _
  have total := PTime.pbound (n := fun P : Parts Q A C => P.tests.length + P.n ^ P.k) PTree.self
  have hn := total.of_le (m := fun P => P.n) fun P => (le P).trans (Nat.le_add_left _ _)
  have tuples := (total.mul total).of_le (m := fun P => (P.n + 1) ^ P.k) fun P =>
    ((Nat.pow_le_pow_left (show P.n + 1 ≤ P.n * P.n by nlinarith [P.two_le]) _).trans_eq (mul_pow _ _ _)).trans
      (Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  have hk := tuples.of_le (m := fun P => P.k) fun P => (Nat.lt_pow_self (by linarith [P.two_le])).le
  exact (hs.pull_of_size id (hn.size_enc_nat.pair (hk.size_enc_nat.pair (tuples.size_enc_nat.pair
    ((total.of_le fun _ => Nat.le_add_right _ _).size_enc_nat.pair
      (((hn.pow c).add (.const c)).of_le fun P => short P.n).size_enc_nat))))).exists_le_pow
    fun P => (P.two_le.trans (le P)).trans (Nat.le_add_left _ _)

theorem one_le_rpow {c : ℝ} (nonneg : 0 ≤ c) : (1 : ℝ) ≤ 2 ^ (c * P.b) :=
  Real.one_le_rpow (by norm_num) (mul_nonneg nonneg P.nonneg)

/-- One list of guesses costs about `4 ^ b`, for the quantum search. -/
theorem costs_finish (hA : A.IsEfficient) {α : Type} {e : α → Tree} {P : α → Parts Q A C} {l : ∀ a, List (Mark (P a).n)}
    (h : Probes.Sized e fun a => (P a).toProbes) (hl : PTime e l) :
    Costs Q e (fun a => (P a).finish (l a)) fun a => 2 ^ (2 * (P a).b) := by
  have inputs := (h.objects.prod h.objects).prod h.comparisons
  have colorings := PSpace.arrow (.fin h.n) (pspace_fin h.n)
  have perms := pspace_perm h.n
  have search : Costs Q e (fun a => (P a).search) fun a => 2 ^ (2 * (P a).b) := by
    refine ⟨_, h.tuples.pow C, fun a => ⟨(P a).one_le_rpow (by norm_num), (P a).search_size.mono ?_⟩⟩
    rw [mul_comm]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · rw [mul_comm, pow_mul]
      exact_mod_cast Nat.pow_le_pow_left
        ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (P a).sqrt_lt.le)) C
    · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [Nat.floor_le (P a).nonneg])
  have sorted := (h.objects.prod h.objects).prod (colorings.prod perms)
  have inside := (search.comp (g := fun a (p : (P a).Sorted) => (p.2.1, p.1.1, p.2.2⁻¹ • p.1.2))
    (.of_ptime (by ptime [hA.ptime_smul, h.n]) sorted (colorings.prod (h.objects.prod h.objects)))
    (.of_pspace (colorings.prod (h.objects.prod h.objects)))).map
    (g := fun a (p : (P a).Sorted × Perm (Fin (P a).n)) => p.1.2.2 * p.2)
    (.of_ptime (by ptime [h.n]) (sorted.prod perms) perms) (.of_pspace sorted) (.of_pspace perms) (.of_pspace perms)
  exact inside.comp (g := fun a (p : (P a).Colored) => (p.1, sort p.2 (smallSymmetries (P a).n (P a).k p.1.1) (l a)))
    (.of_ptime (by ptime [ptime_smallSymmetries hA, h.n, h.k, h.listed, listed_claims h.n h.k h.tuples]) inputs sorted)
    (.of_pspace sorted)

open Classical in
/-- One circuit tries all the lists of guesses. -/
theorem exists_guesser (hA : A.IsEfficient) :
    ∃ guesser : ∀ P : Parts Q A C, P.Colored → Law (Perm (Fin P.n)),
      Costs Q code guesser (fun P => 2 ^ (3 * P.b)) ∧ ∀ (P : Parts Q A C) p l, CostsAtMost l (2 ^ P.b) →
        (P.finish l p).pr (fun h => h • p.1.1 = p.1.2) ≤ (guesser P p).pr fun h => h • p.1.1 = p.1.2 := by
  choose G few short covers using fun P : Parts Q A C => exists_guess_lists P.le_degree
  have h := sized (Q := Q) (A := A) (C := C)
  have inputs := (h.objects.prod h.objects).prod h.comparisons
  have marks : Bounded code fun P : Parts Q A C => Mark P.n := by ptime [h.n]
  have lists : Bounded code fun P => G P :=
    (marks.list h.n.pbound).imp fun _ bound => ⟨bound.1, fun P l => bound.2 P ⟨l.1, short P _ l.2⟩⟩
  have each := (costs_finish hA (e := ext code fun P => G P) (P := Sigma.fst) (l := fun p => p.2.1) (h.pull _ ptree_ext)
    PTime.var.subtypeVal).wire_in lists
  obtain ⟨guesser, costs, best⟩ := Costs.best (f := fun P (l : G P) => P.finish l.1) (R := fun P => 2 ^ (2 * P.b))
    (R' := fun P => 2 ^ (3 * P.b)) (good := fun _ p h => h • p.1.1 = p.1.2) each
    (.of_ptime (by ptime [hA.ptime_smul, h.n]) (inputs.prod (pspace_perm h.n)) (.const F2)) (.of_pspace inputs)
    (.of_pspace (pspace_perm h.n)) (.const 2) fun P => ⟨P.one_le_rpow (by norm_num), P.one_le_rpow (by norm_num), by
      rw [Fintype.card_coe, show 3 * P.b = P.b + 2 * P.b by ring, Real.rpow_add (by norm_num), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa using few P) (by positivity)⟩
  exact ⟨guesser, costs, fun P p l cost => best P p ⟨l, covers P l cost⟩⟩

open Classical in
/-- The whole solver. -/
theorem exists_solver (hA : A.IsEfficient) : ∃ solver : ∀ P : Parts Q A C, Solver A P.n,
    Costs Q code solver (fun P => P.S / P.γ ^ 2 + 2 ^ (3 * P.b)) ∧
      ∀ (P : Parts Q A C) x, Sortable (stabilizer _ x) (LooksTrue P.tests P.γ x) P.k P.b →
        ∀ g : Perm (Fin P.n), 1 - 1 / 2 ^ P.n ≤ success (solver P) x (g • x) := by
  have h := sized (Q := Q) (A := A) (C := C)
  have h' := h.pull (Sigma.fst (β := fun P => Fin P.shifts)) .self
  obtain ⟨shuffle, sample, fair⟩ := h.exists_shuffle
  obtain ⟨guesser, guessing, guesses⟩ := exists_guesser (Q := Q) (C := C) hA
  have one (P : Parts Q A C) : 1 ≤ P.S / P.γ ^ 2 + 2 ^ (3 * P.b) := le_add_of_le_of_nonneg P.one_le_div_sq (by positivity)
  obtain ⟨solver, costs, best⟩ := Costs.best (Q := Q) (e := code) (R := fun P => P.S / P.γ ^ 2 + 2 ^ (3 * P.b))
    (f := fun (P : Parts Q A C) (o : Fin P.shifts) p => (P.compare (shuffle P) o p).bind fun same => guesser P (p, same))
    (good := fun _ p h => h • p.1 = p.2)
    (((h'.costs_compare hA (sample.pull Sigma.fst .self) fun p => p.2).mono fun _ => le_add_of_nonneg_right (by positivity)).bind
      ((guessing.reindex Sigma.fst).mono fun p => le_add_of_nonneg_left (zero_le_one.trans p.1.one_le_div_sq))
      (.of_pspace (h'.objects.prod h'.objects)) (.of_pspace h'.comparisons))
    (.of_ptime (by ptime [hA.ptime_smul, h.n]) ((h.objects.prod h.objects).prod (pspace_perm h.n)) (.const F2))
    (.of_pspace (h.objects.prod h.objects)) (.of_pspace (pspace_perm h.n)) h.shifts.pbound
    fun P => ⟨one P, one P, by rw [Fintype.card_fin]⟩
  refine ⟨solver, costs, fun P x sortable g => ?_⟩
  obtain ⟨o, Color, color, separate, invariant⟩ := P.exists_colors (fair P) x
  refine le_trans ?_ (best P (x, g • x) o)
  have tiny : (1 : ℝ) / 2 ^ P.n ^ 2 ≤ 1 / 2 ^ (P.n + 1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by nlinarith [P.two_le]))
  have halves : (1 : ℝ) / 2 ^ P.n = 1 / 2 ^ (P.n + 1) + 1 / 2 ^ (P.n + 1) := by rw [pow_succ]; field_simp; norm_num
  refine le_trans (by linarith) (le_pr_bind (δ := 1 / 2 ^ P.n ^ 2) (by positivity) (invariant g) fun same correct => ?_)
  obtain ⟨l, cost, found⟩ := P.exists_finish sortable separate correct
  exact found.trans (guesses P ((x, g • x), same) l cost)

end Parts
end Solver

theorem sortingSolves_of (smallClasses : SmallClasses) : SortingSolves := by
  intro A hA Q
  obtain ⟨C, searches⟩ := smallClasses A hA Q
  obtain ⟨solver, ⟨s, hs, size⟩, solves⟩ := Solver.Parts.exists_solver (Q := Q) (C := C) hA
  obtain ⟨c, le⟩ := Solver.Parts.exists_exponent hA hs
  refine ⟨c, ?_⟩
  filter_upwards [searches, eventually_ge_atTop 2] with n searches two_le
  intro k sqrt_lt _ tests S γ b one_le wide le_one nonneg le_degree computes
  obtain ⟨search, search_size, search_finds⟩ := searches ⌊b⌋₊
  let P : Solver.Parts Q A C :=
    { n, k, tests, S, γ, one_le, wide, le_one, computes, two_le, sqrt_lt, b, nonneg, le_degree, search, search_size, search_finds }
  exact ⟨solver P, (size P).2.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast le P) (zero_le_one.trans (size P).1)), solves P⟩

end SymmetricActions
