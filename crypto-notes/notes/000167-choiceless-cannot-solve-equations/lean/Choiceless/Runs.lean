import Choiceless.Runs.Counting
import Choiceless.Runs.Invariance
import Choiceless.Runs.States
/-!
# From the pebble game to the runs

This is Section 8. It concerns an arbitrary program and arbitrary inputs, and it is the only part of the proof that uses
the syntax of programs.

The paper describes one step of the program by formulas of counting logic (Lemma 8.3), whose truth a winning strategy
preserves (Lemma 8.4). Here the strategy is applied directly to terms and rules, by induction on them, so no formulas
are needed. The rules for doing so are in `Runs/Matching.lean`, and the induction is in `Runs/Expressions.lean`.
-/
namespace Choiceless
open HF WinningStrategy

variable {τ : Vocabulary} (P : Program τ)

/-! ## The objects used in a step

In the course of step `i`, a program computes intermediate values that need not be active. These, the active objects
and everything nested inside them make up `P.used 𝔄 i`, which is defined in `Runs/Used.lean`. -/

private theorem one_lt_ncard_active {δ : Vocabulary} {A : Type} {S : State δ A} (finite : (active S).Finite) :
    1 < (active S).ncard :=
  (Set.ncard_pair zero_ne_one).ge.trans
    (Set.ncard_le_ncard (fun _ hx => subset_tc (critical S) (.inl (.inr hx))) finite)

private theorem Program.small_closure : ∃ d ≥ 1, ∀ 𝔄 S, (active S).Finite →
    SmallClosure (active S).ncard d (critical S ∪ P.rule.values 𝔄 S Fin.elim0) := by
  obtain ⟨d, small⟩ := PolySize.critical.union P.rule.polySize 1
  refine ⟨d + 1, by omega, fun 𝔄 S finite => ?_⟩
  have := Fact.mk (one_lt_ncard_active finite)
  exact (small (active S).ncard 𝔄 S _ (.of_finite finite) fun i => i.elim0).mono d.le_succ

/-- Every reachable state has finitely many active objects. -/
theorem Program.isDomain_active (𝔄 : FinStructure τ) (i : ℕ) : HF.IsDomain (active (P.state 𝔄 i)) := by
  refine ⟨?_, isTransitive_tc _, fun a => subset_tc _ (atom_mem_critical a), subset_tc _ one_mem_critical⟩
  obtain ⟨d, -, small⟩ := P.small_closure
  induction i with
  | zero =>
    refine ((Set.finite_range atom).union ((Set.finite_singleton 1).insert 0)).subset (tc_subset ?_ ?_)
    · rintro _ (⟨a, rfl⟩ | rfl | rfl) <;> simp
    · exact Set.union_subset subset_rfl fun _ ⟨_, nonzero, _⟩ => (nonzero rfl).elim
  | succ i ih => exact (small 𝔄 _ ih).tc_finite.subset (P.active_succ_subset 𝔄 i)

theorem Program.isDomain_used (𝔄 : FinStructure τ) (i : ℕ) : HF.IsDomain (P.used 𝔄 i) where
  finite := let ⟨_, _, small⟩ := P.small_closure; (small 𝔄 _ (P.isDomain_active 𝔄 i).finite).tc_finite
  transitive := isTransitive_tc _
  atom a := subset_tc _ (.inl (atom_mem_critical a))
  one := subset_tc _ (.inl one_mem_critical)

/-- **Lemma 8.2(a).** The number of objects used in a step is polynomial in the number of active objects. -/
theorem Program.few_used : ∃ d ≥ 1, ∀ 𝔄 i, (P.used 𝔄 i).ncard ≤ (active (P.state 𝔄 i)).ncard ^ d :=
  let ⟨d, positive, small⟩ := P.small_closure
  ⟨d, positive, fun 𝔄 i => (small 𝔄 _ (P.isDomain_active 𝔄 i).finite).ncard_tc⟩

/-- **Lemma 8.2(b).** A program that uses an object uses its whole orbit. More generally, an isomorphism takes used
objects to used objects. -/
theorem Program.used_invariant {𝔄 𝔅 : FinStructure τ} (g : Iso 𝔄 𝔅) {i : ℕ} {x : HF 𝔄.Elem}
    (hx : x ∈ P.used 𝔄 i) : x.map g ∈ P.used 𝔅 i := by
  have values := g.map_rule_values (g.mapsState P i) P.rule Fin.elim0
  rw [Subsingleton.elim (HF.map g ∘ Fin.elim0) Fin.elim0] at values
  refine hx {x | x.map g ∈ P.used 𝔅 i} (fun y hy w hw => isTransitive_tc _ _ hy _ ?_) fun y hy => subset_tc _ ?_
  · rw [elems_map]; exact Finset.mem_image_of_mem _ hw
  · rw [values]; exact hy.imp (fun h => (g.mapsState P i).critical h) (Set.mem_image_of_mem _)

/-- A program gives the same answer on isomorphic inputs. -/
theorem Program.closedUnderIso : ClosedUnderIso {𝔄 | P.Accepts 𝔄} := by
  intro 𝔄 𝔅 g accepts
  show P.Accepts 𝔅
  simp only [Accepts, HaltsAt, InRun, g.isTrue_iff]
  exact accepts

/-! ## Comparing two runs -/

/-- Enough pebbles for a program: some for an entry of the state, and some to find two updates that clash. -/
noncomputable def Program.pebbles : ℕ := P.dynamic.pebbles + 2 * P.rule.pebbles + 5

/-- **A winning strategy on the inputs is a winning strategy on the states**, for as long as the objects used in the
first run lie in its domain. -/
theorem Program.states_correspond {𝔄 𝔄' : FinStructure τ} {D D'} (G : WinningStrategy 𝔄 𝔄' D D' P.pebbles) {n : ℕ}
    (used : ∀ i < n, P.used 𝔄 i ⊆ D) : G.Corresponds P.rule.pebbles (P.state 𝔄 n) (P.state 𝔄' n) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    have states := ih fun i lt => used i (by omega)
    -- Corresponding states produce matching updates, and so their successors correspond.
    have updates := Respects.rule (h := ∅) states.respects P.rule (α' := Fin.elim0) (fun i => i.elim0)
      fun _ hx => used n n.lt_succ_self (subset_tc _ (.inr hx))
    have := P.finite
    exact states.successor updates (Nat.le_add_right ..)

/-- The objects that are active in one of the states `0, …, n`. -/
def Program.activeUpTo (𝔄 : FinStructure τ) (n : ℕ) : Set (HF 𝔄.Elem) := ⋃ i ≤ n, active (P.state 𝔄 i)

/-- After `n` steps the same nullary symbols are true, and equally many objects have been active. -/
structure Program.AgreesAt (𝔄 𝔄' : FinStructure τ) (n : ℕ) : Prop where
  isTrue : ∀ F, P.IsTrue 𝔄 F n ↔ P.IsTrue 𝔄' F n
  active : (P.activeUpTo 𝔄 n).ncard = (P.activeUpTo 𝔄' n).ncard

/-- **Proposition 8.5.** If the second player wins the game with enough pebbles on `𝔄[D]` and `𝔄'[D']`, then the two
runs agree for as long as `D` contains the objects used in the first. -/
theorem Program.runs_agree : ∃ k ≥ 3, ∀ (𝔄 𝔄' : FinStructure τ) D D' n, HF.IsDomain D → HF.IsDomain D' →
    BackAndForth 𝔄 𝔄' D D' k → (∀ i < n, P.used 𝔄 i ⊆ D) → P.AgreesAt 𝔄 𝔄' n := by
  have enough : P.rule.pebbles + 5 ≤ P.pebbles := by rw [pebbles]; omega
  refine ⟨P.pebbles, by omega, fun 𝔄 𝔄' D D' n domain domain' game used => ?_⟩
  have G : WinningStrategy 𝔄 𝔄' D D' P.pebbles := ⟨game, domain, domain', by omega⟩
  have states (i) (le : i ≤ n) := P.states_correspond G (n := i) fun j lt => used j (by omega)
  refine ⟨Respects.isTrue (states n le_rfl).respects, ?_⟩
  -- The bijection of the first round of the game matches the active objects of every state.
  exact Matches.ncard_eq (.iUnion fun i => .iUnion fun le => (states i le).active (by omega))
    (spare_empty (by omega))

end Choiceless
