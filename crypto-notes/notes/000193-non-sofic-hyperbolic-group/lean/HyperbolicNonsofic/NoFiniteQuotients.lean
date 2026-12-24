import HyperbolicNonsofic.NoFiniteQuotients.Amalgam

/-!
# An infinite hyperbolic group with no finite quotients

Kapovich and Wise, and Ol'shanskii, showed that such a group exists if some hyperbolic group `E` is not residually
finite. The paper quotes this, and here is a self-contained proof.

Let `z ≠ 1` vanish in every finite quotient of `E`. Take two free products of many copies of `E`. For each generator `s`
of each copy, impose a relation `s z₁ z₂ z₃ z₄ = z₅ z₆ z₇ z₈ z₉`, where each `zₖ` is the `z` of some copy. The left side
is in the free product that contains `s`, and the right side is in the other. In a finite quotient every `zₖ` vanishes,
and then so does every `s`. If the copies are chosen so that the words hardly overlap, then the group is infinite,
because it contains `E`, and it is hyperbolic:

* `SmallCancellation` shows that the words on each side are a basis of a free group, so that the group is an amalgam;
* `LinearArea` and `Divergence` show that hyperbolicity is equivalent to a linear isoperimetric inequality;
* `Amalgam` carries that inequality from `E` to the amalgam.
-/

namespace HyperbolicNonsofic

/-- With enough factors, a word of each kind in `D` can start in each of them, while no two factors are neighbours
twice. Let the factors be the points of a torus, and let each kind of word move along its own axis in steps of 1, 3, 5
and 7. These steps and their negatives are distinct modulo 15. -/
theorem exists_words (E D : Type) [Group E] [Finite D] : ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι),
    ∀ letter : D → ℕ → E, (∀ d k, letter d k ≠ 1) →
      ∃ w : Words E ι (D × ι), ∀ j, w.factor j 0 = j.2 ∧ w.letter j = letter j.1 := by
  classical
  let factor (j : D × (D → ZMod 15)) (k : ℕ) : D → ZMod 15 := j.2 + Pi.single j.1 ((k : ZMod 15) ^ 2)
  have step (j k d) : factor j (k + 1) d - factor j k d = if d = j.1 then 2 * (k : ZMod 15) + 1 else 0 := by
    simp only [factor, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  have odd : ∀ k < 4, ∀ k' < 4, let a : ZMod 15 := 2 * (k : ℕ) + 1; let a' : ZMod 15 := 2 * (k' : ℕ) + 1
      a ≠ 0 ∧ a ≠ -a' ∧ (a = a' → k = k') := by decide
  refine ⟨D → ZMod 15, inferInstance, inferInstance, fun letter ne =>
    ⟨⟨factor, (letter ·.1), fun _ => ne _, fun {j j'} k hk k' hk' e e' => ?_, fun {j j'} k hk k' hk' e e' => ?_⟩,
      by simp [factor]⟩⟩
  all_goals obtain ⟨nonzero, not_opposite, distinct⟩ := odd k hk k' hk'; have := step j k j.1
  · rw [e, e', step, ite_eq_left rfl] at this
    split_ifs at this with same
    · obtain rfl := distinct this.symm
      exact ⟨Prod.ext same (by simpa [factor, same] using e), rfl⟩
    · exact (nonzero this.symm).elim
  · rw [e, e', ← neg_sub, step, ite_eq_left rfl] at this
    split_ifs at this
    exacts [not_opposite this.symm, nonzero this.symm]

/-- **The theorem of Kapovich–Wise and Ol'shanskii.** -/
theorem exists_no_finite_quotients {E : Type} [Group E] (hyperbolic : WordHyperbolic E)
    (h : ¬ Group.ResiduallyFinite E) : ∃ (Γ : Type) (_ : Group Γ), WordHyperbolic Γ ∧ Infinite Γ ∧
      ∀ (F : Type) [Group F] [Finite F] (f : Γ →* F), f = 1 := by
  classical
  have : Infinite E := not_finite_iff_infinite.1 fun _ => h inferInstance
  obtain ⟨z, vanishes, ne⟩ : ∃ z : E, (∀ (H : Subgroup E) [H.FiniteIndex], z ∈ H) ∧ z ≠ 1 := by
    simpa [Group.residuallyFinite_iff_forall_finiteIndex] using h
  obtain ⟨S, generates, hz, one⟩ : ∃ S : Finset E, Subgroup.closure (S : Set E) = ⊤ ∧ z ∈ S ∧ 1 ∉ S := by
    obtain ⟨S, generates, -⟩ := hyperbolic
    refine ⟨(insert z S).erase 1, ?_, by simpa, by simp⟩
    rw [Finset.coe_erase, Subgroup.closure_sdiff_one]
    exact eq_top_mono (Subgroup.closure_mono (by simp)) generates
  -- The relation `(b, s, i)` is the one for the generator `s` of the copy `i` on the side `b`.
  let letter (side : Bool) (d : Bool × S) (k : ℕ) : E := if k = 0 ∧ side = d.1 then d.2 else z
  have mem (b d k) : letter b d k ∈ S := by simp only [letter]; split_ifs <;> simp [hz]
  obtain ⟨ι, _, ⟨i⟩, words⟩ := exists_words E (Bool × S)
  choose w start letters using fun b => words (letter b) fun d k => ne_of_mem_of_not_mem (mem b d k) one
  have : Nonempty ι := ⟨i⟩
  have : Nonempty S := ⟨⟨z, hz⟩⟩
  refine ⟨Amalgam w, inferInstance,
    Amalgam.wordHyperbolic w (hyperbolic.isHyperbolic S generates) (by simp [letters, mem]),
    .of_injective _ (Amalgam.copy_injective w true i), fun F _ _ f => ?_⟩
  -- A finite quotient kills every copy of `z`, and then each relation kills its generator.
  have dies (b i) : f (Amalgam.side w b (FreePower.of i z)) = 1 := vanishes (f.comp (Amalgam.copy w b i)).ker
  refine f.ker_eq_top_iff.1 (Amalgam.eq_top generates fun b i s hs => ?_)
  simpa [Words.word, Words.initial, start, letters, letter, dies] using
    congrArg f (Amalgam.side_word w b (!b) ((b, ⟨s, hs⟩), i))

end HyperbolicNonsofic
