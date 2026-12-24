import OTCombiners.Statements
import OTCombiners.Converse.Sharing
import OTCombiners.Converse.Hybrid
/-!
# What can be combined (Proposition 7.4 and Section 3)

Alice shares her bits among groups of runs, and Bob shares his choice within each group. The paper feeds the shares to
the candidates. Here the candidates are run on random inputs first, and two more messages turn these inputs into shares.
The gain is that a run may go in either direction, so one theorem, `exists_sharing`, serves for both results.

1. `Scheme`, `Sharing`: the two last messages, and the flips that leave them unchanged.
2. `Protocol`, `Execution`, `Efficiency`: the whole protocol, its views and its running time.
3. `Simulation`, `Hybrid`: the reductions.
-/
noncomputable section
namespace OTCombiners
open Converse

variable {m g n : ℕ} {s : Shape}

/-- **Sharing among groups.** The combined protocol never errs. To attack it, Alice has to break every run of some
group, and Bob has to break some run of every group. -/
theorem exists_sharing [Nonempty (Fin m)] (hs : s.IsPolyTime) (candidate : Grid g n (Fin m))
    (reversed : Grid g n Bool) :
    ∃ (C : Construction (Call m)) (ℛ : Set (UniformReduction (Call m ⊕ View))), C.IsPolyTime ∧ ℛ.Finite ∧
      ∀ candidates : Fin m → OT s, (∀ j, (candidates j).IsCorrect) → (C.run (call candidates)).IsCorrect ∧ ∀ Z,
        ((C.run (call candidates)).BrokenOnAverage .alice Z →
          ∃ G, ∀ j, BrokenAs ℛ candidates Z (candidate G j) (role (reversed G j) .alice)) ∧
        ((C.run (call candidates)).BrokenOnAverage .bob Z →
          ∀ G, ∃ j, BrokenAs ℛ candidates Z (candidate G j) (role (reversed G j) .bob)) := by
  have works := sharing_isCorrect candidate reversed
  obtain ⟨next, output, fast, run⟩ := (sharing candidate reversed).exists_construction hs
  obtain ⟨ℛ, finite, reduce⟩ := (sharing candidate reversed).exists_reductions hs works
  refine ⟨_, ℛ, fast, finite, fun candidates correct => ?_⟩
  rw [run]
  refine ⟨Scheme.protocol_isCorrect _ correct works, fun Z => ⟨fun attack => ?_, fun attack G => ?_⟩⟩
  · by_contra! secure
    choose pick secure using secure
    obtain ⟨r, mem, h⟩ := reduce _ _ correct _ _ (sharing_protects_choice _ _ pick) attack
    obtain ⟨G, -, rfl⟩ := Finset.mem_image.1 mem
    exact secure G (by simpa only [sharing, Equiv.symm_apply_apply] using h)
  · obtain ⟨r, mem, h⟩ := reduce _ _ correct _ _ (sharing_protects_other_bit _ _ G) attack
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 mem
    exact ⟨j, by simpa only [sharing, Equiv.symm_apply_apply] using h⟩

/-- **Proposition 7.4,** with a combiner that never errs. The groups are the complements of the sets in `ℬ`. Each
group is filled up to `m` runs by repeating one of its candidates. -/
theorem exists_correct_combiner {𝒜 ℬ : Set (Finset (Fin m))} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (h : ¬ Cover 𝒜 ℬ)
    (hs : s.IsPolyTime) : ∃ C ℛ, IsUniformCombiner 𝒜 ℬ s C ℛ ∧
      ∀ candidates : Fin m → OT s, (∀ j, (candidates j).IsCorrect) → (C.run (call candidates)).IsCorrect := by
  have leftOver {A B} (hA : A ∈ 𝒜) (hB : B ∈ ℬ) : ∃ j, j ∉ A ∧ j ∉ B := by
    by_contra! all
    exact h ⟨A, hA, B, hB, Finset.eq_univ_of_forall fun j => Finset.mem_union.2 (or_iff_not_imp_left.2 (all j))⟩
  obtain ⟨A, hA⟩ := h𝒜
  choose member _ outside using fun B : ℬ => leftOver hA B.2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.2 (hℬ.elim fun B hB => (member ⟨B, hB⟩).pos)
  obtain ⟨g, ⟨number⟩⟩ := Finite.exists_equiv_fin ℬ
  obtain ⟨C, ℛ, fast, finite, sharing⟩ := exists_sharing hs
    (fun G j => if j ∈ (number.symm G).1 then member (number.symm G) else j) fun _ _ => false
  refine ⟨C, ℛ, ⟨fast, finite, fun candidates correct Z => ⟨fun attack tolerated => ?_, fun attack tolerated => ?_⟩⟩,
    fun candidates correct => (sharing candidates correct).1⟩
  · -- Every group contains a candidate that is not broken.
    obtain ⟨G, all⟩ := ((sharing candidates correct).2 Z).1 attack
    obtain ⟨j, secure, inGroup⟩ := leftOver tolerated (number.symm G).2
    exact secure (by simpa only [ite_eq_right inGroup] using (all j).mem_brokenBy)
  · -- The candidates that are not broken form a group.
    obtain ⟨j, one⟩ := ((sharing candidates correct).2 Z).2 attack (number ⟨_, tolerated⟩)
    have mem := one.mem_brokenBy
    rw [Equiv.symm_apply_apply] at mem
    split_ifs at mem with hj
    exacts [outside ⟨_, tolerated⟩ mem, hj mem]

theorem uniform_reductions_suffice : UniformReductionsSuffice := fun _ _ _ h𝒜 hℬ h _ hs =>
  let ⟨C, ℛ, combiner, _⟩ := exists_correct_combiner h𝒜.nonempty hℬ.nonempty h hs
  ⟨C, ℛ, combiner⟩

theorem combiner_of_not_cover {𝒜 ℬ : Set (Finset (Fin m))} (h𝒜 : IsAdversaryStructure 𝒜)
    (hℬ : IsAdversaryStructure ℬ) (h : ¬ Cover 𝒜 ℬ) : CombinerExists 𝒜 ℬ := fun s hs =>
  let ⟨C, _, combiner⟩ := uniform_reductions_suffice m 𝒜 ℬ h𝒜 hℬ h s hs
  ⟨C, combiner.isCombiner h𝒜 hℬ⟩

/-- Two minorities leave some candidate over. -/
theorem majority_suffices : MajoritySuffices := by
  intro k m _ majority
  have closed : IsAdversaryStructure (allBut k m) :=
    ⟨⟨∅, Nat.zero_le _⟩, fun _ _ sub hS => (Finset.card_le_card sub).trans hS⟩
  refine combiner_of_not_cover closed closed ?_
  rintro ⟨A, hA : A.card ≤ m - k, B, hB : B.card ≤ m - k, cover⟩
  have := Finset.card_union_le A B
  rw [cover, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The first candidate, the first candidate reversed and the second candidate are three protocols. The groups are the
three pairs of them. -/
theorem one_unconditional_guarantee_suffices : OneUnconditionalGuaranteeSuffices := by
  intro s hs
  obtain ⟨C, ℛ, fast, finite, sharing⟩ :=
    exists_sharing (m := 2) hs ![![0, 0], ![0, 1], ![0, 1]] ![![false, true], ![false, false], ![true, false]]
  refine ⟨C, ℛ, fast, finite, fun candidates correct q Z attack => ?_⟩
  obtain ⟨alice, bob⟩ := (sharing candidates correct).2 Z
  have mem (j) (h : BrokenAs ℛ candidates Z j .alice ∨ BrokenAs ℛ candidates Z j .bob) : j ∈ brokenBy ℛ candidates Z :=
    h.elim BrokenAs.mem_brokenBy BrokenAs.mem_brokenBy
  simp [Fin.forall_fin_succ, Fin.exists_fin_succ, role, Party.other] at alice bob
  refine ⟨mem 0 (by cases q <;> grind), fun ⟨p, guarantee⟩ => mem 1 ?_⟩
  have safe : ¬ BrokenAs ℛ candidates Z 0 p := fun ⟨_, _, h⟩ => h.exists_brokenBy.elim guarantee
  cases p <;> cases q <;> grind

end OTCombiners
