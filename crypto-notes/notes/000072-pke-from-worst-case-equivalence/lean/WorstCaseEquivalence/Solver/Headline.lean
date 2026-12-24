import WorstCaseEquivalence.Solver.Machine
import WorstCaseEquivalence.Circuits.Regimes

/-!
# The sentence on the front page

Run the uniform solver on the whole symmetric group, with `u = n ^ c`. This is done only if `q > n ^ (34 n)`, where there is
nothing to search.
-/

noncomputable section
namespace WorstCaseEquivalence
open Complexity Cryptography Equiv Filter Shared

/-- A randomized machine can be called on inputs for which its time is polynomial. -/
theorem RandomizedTimeIn.call {α X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] {T : X → ℕ} {f : ∀ x, Law (Y x)}
    {e : α → Tree} {x : α → X} (h : RandomizedTimeIn T f) (hx : PTime e x) (fast : PBound e fun a => T (x a)) :
    PSample e fun a => f (x a) :=
  let ⟨_, _, coins, run, eq⟩ := h
  ⟨_, _, coins.ptime hx fast, run.call hx.weaken .var, fun a => eq (x a)⟩

/-- A branch has to be fast only where it is taken. -/
private theorem psample_ite {α : Type} {e : α → Tree} {Y : α → Type} [∀ a, Coded (Y a)] {c : α → Prop} [DecidablePred c]
    {μ : ∀ a, Law (Y a)} {y : ∀ a, Y a} (hc : PDec e c) (hμ : PSample (sub e c) fun p => μ p.1) (hy : PTime e y) :
    PSample e fun a => if c a then μ a else .pure (y a) := by
  obtain ⟨r, g, hr, hg, eq⟩ := hμ
  obtain ⟨R, hR, fits⟩ : ∃ R : α → ℕ, PTime e R ∧ ∀ p, r p ≤ R p.1 :=
    ⟨fun a => if h : c a then r ⟨a, h⟩ else 0, .dite hc hr (.const 0), fun p => by simp [p.2]⟩
  refine ⟨R, fun a ρ => if h : c a then g ⟨a, h⟩ fun i => ρ (i.castLE (fits ⟨a, h⟩)) else y a, hR,
    .dite hc.weaken ?_ hy.weaken.restrict, fun a => ?_⟩
  · have cut : PTime (ext (sub e c) fun p => Str (R p.1)) fun p (i : Fin (r p.1)) => p.2 (i.castLE (fits p.1)) := by ptime
    have run := hg.pull (fun p : Σ p : Subtype c, Str (R p.1) => ⟨p.1, _⟩) (ptree_ext.node cut)
    exact run.pull (fun p : {p : Σ a, Str (R a) // c p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) ptree_sub_ext
  · by_cases h : c a <;> simp only [h, ite_true, ite_false, dite_true, dite_false, law_const]
    exact (eq ⟨a, h⟩).trans (law_comp (law_coordinates (Fin.castLE_injective _)) _).symm

theorem SolverMachine.headline (machine : SolverMachine) : Headline := fun babai A choose guess c => by
  obtain ⟨T, n₀, ⟨d, bound⟩, machine⟩ := machine babai
  obtain ⟨solver, runs, correct⟩ := machine (fun p => A p.1) (by efficient [choose.call]) (by efficient [guess.call])
  let swaps (n : ℕ) : List (Perm (Fin n)) := (allOf (Fin n × Fin n)).map fun p => swap p.1 p.2
  have top (n) : Subgroup.closure {g | g ∈ swaps n} = ⊤ := by
    refine eq_top_mono (Subgroup.closure_mono ?_) Perm.closure_isSwap
    rintro _ ⟨i, j, -, rfl⟩
    exact List.mem_map.2 ⟨(i, j), mem_allOf _, rfl⟩
  refine ⟨fun n => 2 ^ (Nat.log 2 n ^ d + d),
    fun x => if x.1 ^ (34 * x.1) < x.2.1.q then solver ⟨x.1, x.2.1, x.2.2, swaps x.1, x.1 ^ c, []⟩ else .pure none,
    ⟨d, fun _ => le_rfl⟩, randomizedTimeIn_of_padded (by polytime) ?_, ?_⟩
  · have input := PTime.paddedBy_self (T := fun x : Σ (n : ℕ) (K : GivenField), TwoCodes K n => 2 ^ (Nat.log 2 x.1 ^ d + d))
    have length := input.sigmaFst
    have field := input.sigmaSnd.sigmaFst
    have characteristic := btime_characteristic field
    have rest := input.sigmaSnd.sigmaSnd.pair (g := fun x => (swaps x.1, x.1 ^ c, ([] : List Bool))) (by polytime)
    have question : PTime _ fun x : Σ (n : ℕ) (K : GivenField), TwoCodes K n =>
      (⟨x.1, x.2.1, x.2.2, swaps x.1, x.1 ^ c, []⟩ : SolverInput) := PTree.node length (PTree.node field rest)
    refine psample_ite (by polytime) (runs.call question.restrict ?_) .none
    refine ((PTime.paddedBy_bound _).restrict.pbound.add (.const 1)).of_le fun ⟨⟨n, K, _⟩, huge⟩ => ?_
    exact Nat.add_le_add (bound n) (searchSize_eq_one Fact.out huge).le
  · have few : ∀ᶠ n : ℕ in atTop, n ^ c ≤ 2 ^ n := by growth
    filter_upwards [few, eventually_ge_atTop n₀, eventually_ge_atTop 2] with n few large two breaks K huge I
    have right := correct n (n ^ c) K [] large ((Nat.le_self_pow (by omega) n).trans_lt huge) few
      (by rwa [Nat.cast_pow, ← div_le_iff₀' (by positivity)]) I (swaps n)
    rw [top] at right
    dsimp only
    rw [ite_eq_left huge]
    linarith [one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (one_le_two (α := ℝ)) two)]

end WorstCaseEquivalence
