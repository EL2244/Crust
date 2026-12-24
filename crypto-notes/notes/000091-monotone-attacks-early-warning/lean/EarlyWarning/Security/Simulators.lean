import EarlyWarning.Correctness.Attempts
import EarlyWarning.Programs.Hashes

/-!
# Simulators

The reductions use an attacker only through a simulator, which shows them its queries to `F` and runs it with a matrix of
their own. A program has a simulator, and it still has one when some values of the hash functions are built into it.
-/

noncomputable section
namespace EarlyWarning
open scoped Classical

variable {ops : Set (ℕ → ℕ → ℕ)} {α β γ : Type} [Words α] [Words β] [Words γ] {A : Hashes → α → Law β} {Q T : ℝ}

/-- Given an input, a matrix for the seed and a point, run an algorithm that logs its queries to `F`, with hash functions that
are otherwise random. Return its output, and whether it has asked for the point. -/
def runAndWatch (logged : Hashes → α → Law (β × Finset HashInput)) (seed : Seed) (z : α × Square × HashInput) : Law (β × Bool) :=
  (unif Hashes).bind fun O => (logged (O.withMatrix seed z.2.1) z.1).map fun r => (r.1, decide (z.2.2 ∈ r.2))

/-- `A` makes at most `Q` queries to `F`, and a reduction can run it in time `T`. -/
structure Simulator (ops : Set (ℕ → ℕ → ℕ)) (A : Hashes → α → Law β) (Q T : ℝ) where
  /-- The output of `A`, with the set of its queries to `F`. -/
  logged : Hashes → α → Law (β × Finset HashInput)
  output : ∀ O x, A O x = (logged O x).map Prod.fst
  few : ∀ O x, ∀ r ∈ (logged O x).support, r.2.card ≤ Q
  /-- The value of `F` at `p` makes no difference until `p` is asked. -/
  until_asked : ∀ (O : Hashes) p hash x (E : β → Prop),
    ((logged (O.withHash p hash) x).pr fun r => E r.1 ∧ p ∉ r.2) = (logged O x).pr fun r => E r.1 ∧ p ∉ r.2
  samples : ∀ seed, Samples ops (runAndWatch logged seed) T

theorem Hashes.withMatrix_fix (O O₀ : Hashes) (seeds points seed) (B : Square) : (O.withMatrix seed B).fix O₀ seeds points =
    (O.fix O₀ seeds points).withMatrix seed (if seed ∈ seeds then O₀.G seed else B) := by
  refine Prod.ext (funext fun ⟨seed', i, j⟩ => ?_) rfl
  by_cases same : seed' = seed
  · by_cases fixed : seed ∈ seeds <;> simp [Hashes.fix, Hashes.withMatrix, Hashes.G, same, fixed]
  · simp [Hashes.fix, Hashes.withMatrix, same]

/-- The simulator of a program, with the hash values of `m` attempts built in, and its input supplied by a wiring. -/
theorem RunsWithHashes.simulator [Residues β] (time : RunsWithHashes ops A T) {wire : γ → α} (wiring : IsWiring wire)
    (O₀ : Hashes) {seeds : Finset Seed} {points : Finset HashInput} {m : ℕ}
    (few_seeds : seeds.card ≤ m) (few_points : points.card ≤ m) :
    Nonempty (Simulator ops (fun O x => A (O.fix O₀ seeds points) (wire x)) (T + m) (T + size β + 43 * 2 ^ 30 * (m + 1))) := by
  obtain ⟨W, watched, output⟩ := time.exists_watched
  refine ⟨fun O x => (W (O.fix O₀ seeds points) (wire x)).map fun r => (r.1, points ∪ r.2), fun _ _ => output _ _,
    fun O x r hr => ?_, fun O p hash x E => ?_, fun seed => ?_⟩
  · obtain ⟨r, possible, rfl⟩ := Law.mem_support_map.1 hr
    have : ((points ∪ r.2).card : ℝ) ≤ m + r.2.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right few_points _)
    linarith [watched.few _ _ r possible]
  · simp only [Law.pr_map, Finset.mem_union, not_or, ← and_assoc]
    exact watched.until_asked ((O.withHash p hash).fix O₀ seeds points) (O.fix O₀ seeds points) p rfl
      (fun p' ne => congrArg (ite _ _) (O.withHash_of_ne ne hash)) _ fun b => E b ∧ p ∉ points
  · have input : IsWiring fun z : γ × Square × HashInput => (wire z.1, if seed ∈ seeds then O₀.G seed else z.2.1, z.2.2) :=
      (wiring.comp IsWiring.id.fst).prodMk ((IsWiring.ite _ (.const _) IsWiring.id.snd.fst).prodMk IsWiring.id.snd.snd)
    refine ((watched.simulation m O₀ seeds points seed few_seeds few_points).comp_wiring _ input).congr fun z => ?_
    simp only [runAndWatch, Hashes.withMatrix_fix, Law.map_map, Finset.mem_union]

/-! ## Identical until the point is asked -/

namespace Simulator

variable (S : Simulator ops A Q T) (O : Hashes) (p : HashInput) (hash hash' : Tag × Key) (x : α) (E : β → Prop)

theorem le_pr : ((S.logged O x).pr fun r => E r.1 ∧ p ∉ r.2) ≤ (A (O.withHash p hash) x).pr E := by
  rw [← S.until_asked O p hash, S.output, Law.pr_map]
  exact Law.pr_mono _ fun _ h => h.1

theorem pr_le : (A (O.withHash p hash) x).pr E ≤ (S.logged O x).pr fun r => E r.1 ∨ p ∈ r.2 := by
  have := S.le_pr O p hash x fun b => ¬E b
  simp only [← not_or, Law.pr_not] at this
  linarith

theorem abs_sub_le : |(A (O.withHash p hash) x).pr E - (A (O.withHash p hash') x).pr E| ≤ (S.logged O x).pr (p ∈ ·.2) := by
  have := (S.logged O x).pr_le_add (E := fun r => E r.1 ∨ p ∈ r.2) (F := fun r => E r.1 ∧ p ∉ r.2) (G := (p ∈ ·.2))
    fun _ => by tauto
  rw [abs_le]
  constructor <;> linarith [S.le_pr O p hash x E, S.pr_le O p hash x E, S.le_pr O p hash' x E, S.pr_le O p hash' x E]

end Simulator

/-- The tag and the key of an attempt can be drawn after the rest of the hash functions. -/
theorem AttemptCoins.ex_hash_last (c : AttemptCoins) (φ : Hashes → HashInput → Tag × Key → ℝ) :
    ((unif Hashes).ex fun O => φ O (c.point O) (O.F (c.point O))) =
      (unif Hashes).ex fun O => (unif (Tag × Key)).ex fun hash => φ (O.withHash (c.point O) hash) (c.point O) hash := by
  have same (O : Hashes) (p hash) : c.point (O.withHash p hash) = c.point O := rfl
  conv_lhs => rw [unif_hashes_eq_withHash c.point same]
  simp only [Law.ex_bind, ex_law, same, Hashes.withHash_self]

end EarlyWarning
