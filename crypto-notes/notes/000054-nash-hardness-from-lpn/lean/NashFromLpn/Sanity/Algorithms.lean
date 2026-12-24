import NashFromLpn.Search.Reductions
import NashFromLpn.Statements

/-!
# What is hard for circuits is hard for algorithms

Once its coins are fixed, an algorithm that runs in polynomial time is a circuit of the kind that `HardToSolve` rules out.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography Filter

theorem hard_for_algorithms : HardForAlgorithms := by
  intro X _ Y _ Solves μ sampler hard A algorithm
  -- The instances that can be drawn have length at most `b n`, and `r n` coins serve for all of them.
  obtain ⟨b, hb, fits⟩ := exists_bound_on_samples sampler PTime.self.codeLength
  let Drawn (n : ℕ) := {x : X // x ∈ (μ n).support}
  obtain ⟨r, run, hr, hrun, eq⟩ := PSample.common (e := enc) (X := Drawn) (f := fun n x => A (n, x.1))
    (algorithm.call (n := fun p : Σ n, Drawn n => (p.1, p.2.1)) PTree.self)
    ⟨b, hb.pbound, fun n x => (codeLength_eq x.1).ge.trans (fits n _ x.2)⟩
  -- A circuit reads the instance and the coins, and writes the answer.
  let input (n : ℕ) (ω : Drawn n × Str (r n)) := (padded (b n) ω.1.1, ω.2)
  have given : PTime (told enc input) fun q => input q.1 q.2 := PTree.self.snd
  obtain ⟨s, hs, short, circuits⟩ := exists_writing_circuit (input := input) (output := fun n ω => run n ω.1 ω.2)
    ((PSpace.arrow (.fin hb) (.const Bool)).prod (.cube hr))
    (hrun.pull (fun q : Σ n, Drawn n × Str (r n) => ⟨⟨q.1, q.2.1⟩, q.2.2⟩) <|
      (PTree.self.fst.node (ptime_of_prefix given.fst fun q => prefix_padded (fits _ _ q.2.1.2))).node given.snd)
  refine negligible_iff.2 (hard.of_reduces (.intro_poly (fun _ _ _ _ _ => HardToSolve.mono) (monotonic_le _)
    (polyBounded_of_pbound hs) 1 (.of_forall fun n S _ large hard => ?_)))
  rw [pow_one, pow_one] at hard
  obtain ⟨C, small, writes⟩ := circuits n S
  calc |(μ n).ex fun x => (A (n, x)).pr (Solves n x)|
    _ = (μ n).ex fun x => (A (n, x)).pr (Solves n x) := abs_of_nonneg (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)
    _ ≤ (μ n).ex fun x => (unif _).pr fun coins => ∃ h, Solves n x (run n ⟨x, h⟩ coins) :=
      Law.ex_mono_support _ fun x h => eq n ⟨x, h⟩ ▸ (unif _).pr_mono fun _ solves => ⟨h, solves⟩
    _ = (unif _).ex fun coins => (μ n).pr fun x => ∃ h, Solves n x (run n ⟨x, h⟩ coins) := Law.ex_comm ..
    _ ≤ 1 / S := Law.ex_le_const _ fun coins =>
      hard.pr_le ((small.comp_proj (IsProj.id.prodMk (.const coins))).mono large) fun x _ ⟨h, solves⟩ =>
        ⟨_, solves, (short n (⟨x, h⟩, coins)).trans large, writes (⟨x, h⟩, coins)⟩

/-- In particular, a problem that some algorithm always solves is not hard. -/
theorem not_hard_of_algorithm {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] {Solves : ℕ → ∀ x, Y x → Prop}
    {μ : ℕ → Law X} (sampler : Samplable μ) {find : ∀ p : ℕ × X, Y p.2} (efficient : PTime enc find)
    (solves : ∀ {n}, 0 < n → ∀ x, Solves n x (find (n, x))) : ¬Polynomially fun n => HardToSolve (Solves n) (μ n) := by
  intro hard
  have rarely := hard_for_algorithms X Y Solves μ sampler hard (fun p => .pure (find p)) (samplable_iff.2 (.pure efficient))
  obtain ⟨n, rare, two⟩ := ((rarely.abs_le_inv_pow 1).and (eventually_gt_atTop 1)).exists
  have always (x : X) : (Law.pure (find (n, x))).pr (Solves n x) = 1 := ite_eq_left (solves (by omega) x)
  simp only [always, Law.ex_const, abs_one, pow_one] at rare
  exact rare.not_gt (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast (α := ℝ).2 two))

/-- More precisely, one circuit of polynomial size solves all the instances that can be drawn. -/
theorem always_solved_of_algorithm {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)] {Solves : ∀ x, Y x → Prop}
    {μ : ℕ → Law X} (sampler : Samplable μ) {find : ∀ x, Y x} (efficient : PTime enc find) (solves : ∀ x, Solves x (find x)) :
    ∃ c : ℕ, ∀ᶠ n in atTop, ∀ ε < 1, ¬HardToSolve Solves (μ n) (n ^ c) ε := by
  obtain ⟨b, hb, fits⟩ := exists_bound_on_samples sampler PTime.self.codeLength
  let Drawn (n : ℕ) := {x : X // x ∈ (μ n).support}
  let input (n : ℕ) (x : Drawn n) := padded (b n) x.1
  have given : PTime (told enc input) fun q => input q.1 q.2 := PTree.self.snd
  obtain ⟨s, hs, short, circuits⟩ := exists_writing_circuit (input := input) (output := fun _ x => find x.1)
    (PSpace.arrow (.fin hb) (.const Bool))
    (efficient.pull (fun q : Σ n, Drawn n => q.2.1) (ptime_of_prefix given fun q => prefix_padded (fits _ _ q.2.2)))
  obtain ⟨c, polynomial⟩ := Shared.polyBounded_iff_eventually.1 (polyBounded_of_pbound hs)
  refine ⟨c, polynomial.mono fun n large ε below hard => below.not_ge ?_⟩
  obtain ⟨C, small, writes⟩ := circuits n (n ^ c)
  exact (μ n).pr_true.ge.trans <| hard.pr_le (small.mono large) fun x possible _ =>
    ⟨_, solves x, (short n ⟨x, possible⟩).trans large, writes ⟨x, possible⟩⟩

end NashFromLpn
