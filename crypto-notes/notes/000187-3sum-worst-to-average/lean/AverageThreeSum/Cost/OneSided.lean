import AverageThreeSum.Cost.Exponents

/-!
# Algorithms that err on one side only

The reduction *clears* parts of its input, which means that it finds them free of solutions. Whatever the solver
answers, a part with a solution is never cleared. So the reduction can be repeated, and it can be run with several
solvers of which only one need work.

Throughout the proof, `good` is the set of the lengths `N` at which the solver works. Costs are bounded at all lengths.
-/

noncomputable section
namespace AverageThreeSum
open MerklePuzzles Filter

variable {good good' : Set ℕ}

/-- The large `good` lengths. -/
abbrev atLarge (good : Set ℕ) : Filter ℕ := atTop ⊓ 𝓟 good

/-- The large `good` lengths fall into finitely many cases, each of which has the property `P`. -/
def ByCases (good : Set ℕ) (P : Set ℕ → Prop) : Prop :=
  ∃ (k : ℕ) (case : Fin (k + 1) → Set ℕ), (∀ᶠ N in atTop, N ∈ good → ∃ i, N ∈ case i) ∧ ∀ i, P (case i)

theorem ByCases.single {P : Set ℕ → Prop} (h : P good) : ByCases good P :=
  ⟨0, fun _ => good, .of_forall fun _ mem => ⟨0, mem⟩, fun _ => h⟩

theorem ByCases.imp {P Q : Set ℕ → Prop} (h : ByCases good P) (imp : ∀ case, P case → Q case) : ByCases good Q :=
  let ⟨k, case, cover, each⟩ := h
  ⟨k, case, cover, fun i => imp _ (each i)⟩

variable [Scale] [Model] {K X Y Ω : ℕ → Type} [∀ N, Stored (X N)] [∀ N, Stored (Y N)] [∀ N, Numbered (K N)]
  {a c s t : ℝ} {yes : ∀ N, X N → K N → Prop}

/-- An algorithm of cost `N ^ (a + o(1))` clears some of the parts `k`. It never clears one for which `yes` holds. At
the `good` lengths it clears any other with probability at least 1/8. -/
structure Clears (good : Set ℕ) (a : ℝ) (yes : ∀ N, X N → K N → Prop) : Prop where
  algorithm : ∃ A : ∀ N, X N → Law (K N → Prop), Samples a A ∧ (∀ N x k, yes N x k → (A N x).pr (· k) = 0) ∧
    ∀ᶠ N in atTop, N ∈ good → ∀ x k, ¬ yes N x k → (A N x).pr (¬ · k) ≤ 7 / 8

namespace Clears

theorem comp {u : ∀ N, Y N → X N} {yes' : ∀ N, Y N → K N → Prop} (h : Clears good a yes) (hu : Fast a u)
    (iff : ∀ N y k, yes N (u N y) k ↔ yes' N y k) : Clears good a yes' :=
  let ⟨_, cost, never, often⟩ := h
  ⟨_, cost.comp hu, fun N y k holds => never N _ k ((iff N y k).2 holds),
    often.mono fun N often mem y k no => often mem _ k (mt (iff N y k).1 no)⟩

theorem subset (h : Clears good a yes) (fewer : ∀ᶠ N in atTop, N ∈ good' → N ∈ good) : Clears good' a yes :=
  let ⟨A, cost, never, often⟩ := h
  ⟨A, cost, never, by filter_upwards [often, fewer] with N often fewer mem using often (fewer mem)⟩

variable [∀ N, Stored (K N)] [Index K]

/-- Run both algorithms, and clear what either clears. -/
theorem union : Clears good a yes → Clears good' a yes → Clears (good ∪ good') a yes
  | ⟨A, cost, never, often⟩, ⟨A', cost', never', often'⟩ => by
    have := cost.input
    have := cost.output
    let both (N x) := (A N x).bind fun first => (A' N x).map fun second k => first k ∨ second k
    have neither (N x k) : (both N x).pr (¬ · k) = (A N x).pr (¬ · k) * (A' N x).pr (¬ · k) := by
      rw [← Law.pr_prod_and, Law.pr_prod]
      simp only [both, Law.pr_bind, Law.pr_map, not_or]
    refine ⟨both, cost.bind ?_, fun N x k holds => ?_, ?_⟩
    · exact (cost'.call fun N (p : X N × (K N → Prop)) => p.1).step fun _ p second k => p.2 k ∨ second k
    · have := neither N x k
      rw [Law.pr_not, Law.pr_not, Law.pr_not, never N x k holds, never' N x k holds] at this
      linarith
    filter_upwards [often, often'] with N often often' mem x k no
    rw [neither]
    rcases mem with mem | mem
    · exact (mul_le_of_le_one_right (Law.pr_nonneg ..) (Law.pr_le_one ..)).trans (often mem x k no)
    · exact (mul_le_of_le_one_left (Law.pr_nonneg ..) (Law.pr_le_one ..)).trans (often' mem x k no)

/-- We need not know which case we are in. -/
theorem of_cases (h : ByCases good (Clears · a yes)) : Clears good a yes := by
  obtain ⟨k, case, cover, each⟩ := h
  have among (s : Finset (Fin (k + 1))) : Clears {N | ∃ i ∈ s, N ∈ case i} a yes := by
    induction s using Finset.induction_on with
    | empty => exact (each 0).subset (by simp)
    | insert i s _ ih => exact ((each i).union ih).subset (.of_forall fun _ mem => by simpa using mem)
  exact (among Finset.univ).subset (by simpa using cover)

/-- After `log² N` rounds, exactly the parts with a solution have never been cleared, except with negligible
probability. -/
theorem repeated (h : Clears good a yes) :
    ∃ (A : ∀ N, X N → Law (K N → Prop)) (ε : ℕ → ℝ), Samples a A ∧ Negligible ε ∧
      (∀ N x k, yes N x k → (A N x).pr (¬ · k) = 0) ∧
      ∀ᶠ N in atTop, N ∈ good → ∀ x, (A N x).pr (· ≠ yes N x) ≤ ε N := by
  obtain ⟨A, cost, never, often⟩ := h
  have := cost.input
  have := cost.output
  have inputs : Fast a fun N (x : X N) (_ : Fin (repetitions N)) => x := .of_local
  have rounds := (Samples.each inputs cost).step fun N _ cleared (k : K N) => ∀ i, ¬ cleared i k
  have always (N x k) : ((Law.pi fun _ : Fin (repetitions N) => A N x).pr fun cleared => ∀ i, ¬ cleared i k) =
      (A N x).pr (¬ · k) ^ repetitions N := by
    rw [Law.pr_iid_forall (A N x) (¬ · k), Fintype.card_fin]
  have sound (N x k) (holds : yes N x k) :
      ((Law.pi fun _ : Fin (repetitions N) => A N x).pr fun cleared => ¬ ∀ i, ¬ cleared i k) = 0 := by
    rw [Law.pr_not, always, Law.pr_not, never N x k holds]
    simp
  have small := (Negligible.pow_repetitions (p := 7 / 8) (by norm_num) (by norm_num)).mul (Index.param (J := K)).poly
  refine ⟨_, _, rounds, small, sound, often.mono fun N often mem x => ?_⟩
  have : Fintype (K N) := Fintype.ofEquiv _ number.symm
  rw [← card_eq_count, Law.pr_map]
  refine (Law.pr_mono _ fun _ => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ fun k => ?_)
  by_cases holds : yes N x k
  · simp only [holds, ne_eq, eq_iff_iff, iff_true]
    exact (sound N x k holds).trans_le (by positivity)
  · simp only [holds, ne_eq, eq_iff_iff, iff_false, not_not]
    exact (always N x k).trans_le (pow_le_pow_left₀ (Law.pr_nonneg ..) (often mem x k holds) _)

theorem computes (h : Clears good a yes) : Computes (atLarge good) a yes :=
  let ⟨A, ε, cost, small, _, right⟩ := h.repeated
  ⟨A, ε, cost, small, eventually_inf_principal.2 right⟩

end Clears

/-- Is some entry of a table true? -/
theorem fast_exists (K : ℕ → Type) [∀ N, Stored (K N)] [∀ N, Numbered (K N)] [Index K] [Count K c]
    (le : c ≤ a := by exponents) : Fast a fun N (p : K N → Prop) => ∃ k, p k := by
  classical
  have (N : ℕ) : Fintype (K N) := Fintype.ofEquiv _ number.symm
  have := Count.nonneg K
  refine ((Fast.countTrue (a := a) K fun N (p : K N → Prop) k => p k).step fun _ _ total => 0 < total).of_eq ?_
  simp [Finset.card_pos, Finset.filter_nonempty_iff]

/-- The whole input is cleared if all its parts are. -/
theorem Clears.whole [∀ N, Stored (K N)] [Index K] [Count K c] (h : Clears good a yes) (le : c ≤ a := by exponents) :
    Clears good a fun N x (_ : Unit) => ∃ k, yes N x k := by
  obtain ⟨A, ε, cost, small, sound, right⟩ := h.repeated
  have := cost.input
  have := cost.nonneg
  refine ⟨_, cost.map (g := fun N _ remains (_ : Unit) => ¬ ∃ k, remains k)
    (((fast_exists K le).call fun N (p : X N × (K N → Prop)) => p.2).step fun _ _ some (_ : Unit) => ¬ some),
    fun N x _ ⟨k, holds⟩ => ?_, ?_⟩
  · rw [Law.pr_map]
    exact le_antisymm ((Law.pr_mono _ fun _ none => not_exists.1 none k).trans_eq (sound N x k holds))
      (Law.pr_nonneg ..)
  filter_upwards [right, small.eventually_le (p := 7 / 8) (by norm_num)] with N right small mem x _ no
  rw [Law.pr_map]
  exact ((Law.pr_mono _ fun _ some eq => some (by rwa [eq])).trans (right mem x)).trans small

/-- A random test that passes only on yes-instances, and on these with constant probability, decides the problem. -/
theorem computes_of_test [∀ N, Stored (Ω N)] [∀ N, Finite (Ω N)] [∀ N, Nonempty (Ω N)] [coins : Drawable Ω t]
    [Sized X s] {yes : ∀ N, X N → Prop} {test : ∀ N, X N × Ω N → Prop} (h : Computes (atLarge good) a test)
    {p : ℝ} (pos : 0 < p) (lt : p < 1) (sound : ∀ᶠ N in atTop, ∀ x ω, test N (x, ω) → yes N x)
    (complete : ∀ᶠ N in atTop, ∀ x, yes N x → ((unif (Ω N)).pr fun ω => ¬ test N (x, ω)) ≤ p)
    (le : max s t ≤ a := by exponents) : Computes (atLarge good) a yes := by
  have := coins.samples.output
  have := coins.samples.nonneg
  have each : Fast a fun N (p : X N × (Fin (repetitions N) → Ω N)) i => (p.1, p.2 i) := Fast.of_local
  refine Computes.of_random ((Computes.each each h).step fun _ _ passed => ∃ i, passed i) (.pow_repetitions pos lt)
    (.filter_mono inf_le_left ?_)
  filter_upwards [sound, complete] with N sound complete x
  by_cases holds : yes N x
  · simp only [holds, ne_eq, eq_iff_iff, iff_true, not_exists]
    rw [pr_unif_forall fun ω => ¬ test N (x, ω), Fintype.card_fin]
    exact pow_le_pow_left₀ (Law.pr_nonneg ..) (complete x holds) _
  · refine (Law.pr_eq_zero _ fun ω wrong => wrong ?_).trans_le (by positivity)
    exact propext (iff_of_false (fun ⟨_, passed⟩ => holds (sound x _ passed)) holds)

end AverageThreeSum
