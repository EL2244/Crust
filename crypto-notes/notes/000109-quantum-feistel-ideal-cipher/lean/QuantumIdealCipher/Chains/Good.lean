import QuantumIdealCipher.Chains.Subspaces

/-! # Databases without coincidences

The bound on the size of a closure, for a Feistel network, has to exclude some coincidences among the outputs of the
round functions. A database without them is good. If the real table is good, then so is every finite set of entries, so
a query never creates a coincidence.

We ask a little less than Definition 9.5 does: an output is not compared with its own input. The order may have ties,
which changes nothing, since tied entries count as earlier than each other. -/

noncomputable section
namespace QuantumIdealCipher
variable {net : Network} {V : Type} [AddCommGroup V] {D D' : Set (net.Round V)} {time : net.Round V → ℕ}
  {w : net.Round V}

/-- Zero, and the words of the other entries that come no later than `w`. -/
def earlier (D : Set (net.Round V)) (time : net.Round V → ℕ) (w : net.Round V) : Set V :=
  {v | v = 0 ∨ ∃ w' ∈ D, w' ≠ w ∧ time w' ≤ time w ∧ ∃ b, w'.sideWord b = v}

/-- In the order given by `time`, no output is a sum of at most three words of earlier entries. -/
def GoodOrder (D : Set (net.Round V)) (time : net.Round V → ℕ) : Prop :=
  ∀ w ∈ D, ∀ a ∈ earlier D time w, ∀ b ∈ earlier D time w, ∀ c ∈ earlier D time w, w.sideWord true ≠ a + b + c

/-- The entries have a good order. Nothing is asked for Even–Mansour. -/
def Good (D : Set (net.Round V)) : Prop := net.d = 2 → ∃ time, GoodOrder D time

theorem earlier_mono (sub : D ⊆ D') : earlier D time w ⊆ earlier D' time w :=
  fun _ => Or.imp_right fun ⟨w', hw', h⟩ => ⟨w', sub hw', h⟩

theorem Good.mono (h : Good D') (sub : D ⊆ D') : Good D := by
  refine fun d => (h d).imp fun time good w hw a ha b hb c hc => ?_
  exact good w (sub hw) a (earlier_mono sub ha) b (earlier_mono sub hb) c (earlier_mono sub hc)

variable [Module F2 V] {F : Oracle net.roundShape V} {K : Submodule F2 V}

/-- The output of a useless entry is no sum of words of other entries. -/
theorem Useless.output_ne (useless : Useless K D w) (d : net.d = 2) {a b c : V} (ha : a ∈ earlier D time w)
    (hb : b ∈ earlier D time w) (hc : c ∈ earlier D time w) : w.sideWord true ≠ a + b + c := by
  obtain ⟨back, free⟩ := useless
  obtain ⟨f, -, one, zero⟩ := free 0
  have output : f (w.sideWord true) = 1 := by simpa [Shape.answered, d] using one
  have others : ∀ v ∈ earlier D time w, f v = 0 := by
    rintro _ (rfl | ⟨w', hw', other, -, side, rfl⟩)
    exacts [f.map_zero, zero w' hw' _ fun same => other (congrArg Prod.fst same)]
  intro sum
  simp [sum, others a ha, others b hb, others c hc] at output

/-- So a useless entry can be put last. -/
theorem Good.of_useless (h : Good (D \ {w})) (finite : D.Finite) (useless : Useless K D w) : Good D := by
  classical
  intro d
  obtain ⟨time, good⟩ := h d
  obtain ⟨last, latest⟩ : ∃ last, ∀ w' ∈ D, time w' < last :=
    ⟨finite.toFinset.sup time + 1, fun w' hw' => Nat.lt_succ_of_le (Finset.le_sup (finite.mem_toFinset.2 hw'))⟩
  refine ⟨Function.update time w last, fun w' hw' a ha b hb c hc => ?_⟩
  obtain rfl | other := eq_or_ne w' w
  · exact useless.output_ne d ha hb hc
  have same : earlier D (Function.update time w last) w' ⊆ earlier (D \ {w}) time w' := by
    refine fun _ => Or.imp_right fun ⟨w₁, h₁, ne, le, word⟩ => ?_
    have notLast : w₁ ≠ w := by
      rintro rfl
      exact (latest w' hw').not_ge (by simpa [other] using le)
    exact ⟨w₁, ⟨h₁, notLast⟩, ne, by simpa [other, notLast] using le, word⟩
  exact good w' ⟨hw', other⟩ a (same ha) b (same hb) c (same hc)

/-- If the real table is good, so is every finite set of entries. Removing useless entries leads from it to a part of
the real table. -/
theorem Good.of_held (h : Good (F.held K)) (sub : D ⊆ F.entries) (finite : D.Finite) : Good D := by
  induction size : D.ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    by_cases reduced : Reduced K D
    · exact h.mono (Oracle.subset_held sub finite reduced)
    obtain ⟨w, hw, useless⟩ : ∃ w ∈ D, Useless K D w := by simpa [Reduced] using reduced
    have fewer : (D \ {w}).ncard < n := size ▸ Set.ncard_sdiff_singleton_lt_of_mem hw finite
    exact (ih _ fewer (fun _ h => sub h.1) finite.sdiff rfl).of_useless finite useless

end QuantumIdealCipher
