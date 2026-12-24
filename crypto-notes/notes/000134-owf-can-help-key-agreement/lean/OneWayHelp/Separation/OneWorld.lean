import OneWayHelp.Separation.Efficient
import OneWayHelp.Separation.StableAttack

/-!
# One world in which the puzzles are solved and the helper is secure

Both separations of Section 13 come from the theorem `exists_world`. It takes a family of puzzles that are made with the
helper. It gives an implementation of the helper, and a table that solves every one of the puzzles but does not let any
efficient adversary break the helper.
-/

noncomputable section
namespace OneWayHelp
open Cryptography Filter

variable {J : Type} {s : J → ℕ}

/-- An answer to every instance `y` of every puzzle `j`. The strings of the puzzle `j` have length `s j`. -/
abbrev Answers (s : J → ℕ) : Type := ∀ p : Σ j, Str (s j), Str (s p.1)

/-- The answers are independent, and the answer to `y` in the puzzle `j` has the law `ν j Z y`. -/
abbrev randomAnswers (ν : ∀ j, World → Str (s j) → Law (Str (s j))) :
    ℕ × Finset (Σ j, Str (s j)) → Law (World × Answers s) :=
  randomOracles fun p Z => ν p.1 Z p.2

/-- Eventually all the answers for one puzzle are drawn. -/
theorem ex_randomAnswers (ν : ∀ j, World → Str (s j) → Law (Str (s j))) (j : J)
    (φ : World → (Str (s j) → Str (s j)) → ℝ) :
    ∀ᶠ part in atTop, ((randomAnswers ν part).ex fun ω => φ ω.1 fun y => ω.2 ⟨j, y⟩) =
      (randomWorld part.1).ex fun Z => (Law.pi (ν j Z)).ex (φ Z) := by
  filter_upwards [eventually_all.2 fun y => eventually_entry (⟨j, y⟩ : Σ j, Str (s j))] with part drawn
  refine (Law.ex_bind _ _ _).trans (Law.ex_congr _ fun Z => ?_)
  have some := Law.pi_map_comp (fun p : part.2 => ν p.1.1 Z p.1.2) (e := fun y => ⟨⟨j, y⟩, drawn y⟩)
    fun y y' h => by simpa using h
  refine Eq.trans ?_ (congrArg (·.ex (φ Z)) some)
  simp only [Law.ex_map, fillIn_of_mem _ (drawn _)]

/-- The puzzle `μ j` has size `s j`, and there are at most `n` puzzles of size `n`. The adversary may be given any one
of countably many oracles `Φ i` that are made cheaply from the helper and the table. -/
theorem exists_world_for_all (μ : ∀ j, (∀ κ, Helper κ) → Law (Str (s j) × Str (s j))) (small : ∀ j, HasSize (s j) (μ j))
    (few : ∀ n, ∃ F : Finset J, F.card ≤ n ∧ ∀ j, s j = n → j ∈ F) {I : Type} [Countable I] {Ω : I → Type}
    [∀ i, Oracle (Ω i)] (Φ : ∀ i, World → Answers s → Ω i) (cheap : ∀ i, Cheap (fun p => s p.1) (Φ i)) :
    ∃ (Z : World) (t : Answers s), (∀ κ, (Z κ).Accurate) ∧
      (∀ j, Solves (1 / (s j + 2)) (μ j Z.toHelper) fun y => t ⟨j, y⟩) ∧
      ∀ i, helper.SecureRelativeTo (Φ i Z t) Z.toHelper := by
  classical
  obtain ⟨b, poly, mono, attack⟩ := exists_stable_attack
  choose ν stable solves using fun j => attack (s j) (μ j) (small j)
  have solved : HoldsExcept (randomAnswers ν) (1 / 4) fun ω =>
      ∀ j, Solves (1 / (s j + 2)) (μ j (World.toHelper ω.1)) fun y => ω.2 ⟨j, y⟩ := by
    refine .of_family s few (fun j => ⟨isOpen_iff_mem_nhds.2 fun ω fails => ?_⟩) fun j => ?_
    · filter_upwards [(eventually_all_finset (Param.upTo (s j))).2 fun κ _ => eventually_same_layer ω κ,
        eventually_all.2 fun y => eventually_same_entry ω ⟨j, y⟩] with ω' layers table
      have same : μ j (World.toHelper ω'.1) = μ j (World.toHelper ω.1) :=
        (small j).congr fun κ hκ => congrArg Layer.toHelper (layers κ (Param.mem_upTo.2 hκ))
      simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, same, table] using fails
    · filter_upwards [eventually_layer (s j),
        ex_randomAnswers ν j fun Z g => if ¬Solves (1 / (s j + 2)) (μ j Z.toHelper) g then 1 else 0]
        with part drawn same
      simp only [← Law.pr_eq] at same
      exact same.trans_le (solves j _ drawn)
  have (i : I) := countable_adversaries (Ω := Ω i) (Θ := fun n => Attack (.ceil n)) fun _ => ask_injective_attack
  have secure := mostly_unbroken (ν := fun p Z => ν p.1 Z p.2) poly mono (fun κ p => stable p.1 κ p.2)
    fun A : Σ i, {A : Ω i → ∀ n, Law (Attack (.ceil n)) // BlackBoxPPT A} => (cheap A.1).frugal A.2.2
  obtain ⟨⟨Z, t⟩, accurate, solved, secure⟩ := ((mostly_accurate _).and (solved.and secure)).exists (by norm_num)
  exact ⟨Z, t, accurate, solved, fun i A hA => secure ⟨i, A, hA⟩⟩

/-- **The world of the separations,** with one such oracle. -/
theorem exists_world (μ : ∀ j, (∀ κ, Helper κ) → Law (Str (s j) × Str (s j))) (small : ∀ j, HasSize (s j) (μ j))
    (few : ∀ n, ∃ F : Finset J, F.card ≤ n ∧ ∀ j, s j = n → j ∈ F) {Ω : Type} [Oracle Ω] (Φ : World → Answers s → Ω)
    (cheap : Cheap (fun p => s p.1) Φ) :
    ∃ (Z : World) (t : Answers s), (∀ κ, (Z κ).Accurate) ∧
      (∀ j, Solves (1 / (s j + 2)) (μ j Z.toHelper) fun y => t ⟨j, y⟩) ∧
      helper.SecureRelativeTo (Φ Z t) Z.toHelper :=
  let ⟨Z, t, accurate, solved, secure⟩ := exists_world_for_all μ small few (fun _ : Unit => Φ) fun _ => cheap
  ⟨Z, t, accurate, solved, secure ()⟩

end OneWayHelp
