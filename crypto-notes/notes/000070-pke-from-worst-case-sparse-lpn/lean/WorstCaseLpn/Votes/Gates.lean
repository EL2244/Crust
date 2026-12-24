import WorstCaseLpn.Votes.Circuit
import Shared.Complexity.Bits.Projection

/-! # Building a circuit of votes

We think of a wire as a function of a public string and a seed. `Yields` counts the votes that lead from some wires to others, and
`Yields.add_gates` turns such a count into a circuit. So the constructions that follow never have to number their gates.

The public string acts on the wiring in only one way: one of its bits may switch off all the voters of a gate. -/

noncomputable section
namespace WorstCaseLpn.Votes
open Complexity Finset
open Submodule (span subset_span span_mono)

variable {X W I K : Type} [Bits X] {r m n B : ℕ} {S S' U U' : Set (X × W → F2)}

/-! ## Counting votes -/

/-- From the wires `S`, sums and `n` votes lead to the wires `U`. A vote has one voter for each element of `K`, and on every input
fewer than `r` of them dissent from the result. -/
inductive Yields (K : Type) [Fintype K] (r : ℕ) : Set (X × W → F2) → ℕ → Set (X × W → F2) → Prop
  | sums {S U : Set (X × W → F2)} {n : ℕ} : U ⊆ span F2 S → Yields K r S n U
  | vote {S : Set (X × W → F2)} {result : X × W → F2} (switch : X → F2) (voter : K → X × W → F2) : IsProj switch →
      (∀ t, voter t ∈ S) → (∀ x, #{t | switch x.1 * voter t x ≠ result x} < r) → Yields K r S 1 {result}
  | trans {S U V : Set (X × W → F2)} {m n : ℕ} : Yields K r S m U → Yields K r U n V → Yields K r S (m + n) V
  | union {S U V : Set (X × W → F2)} {m n : ℕ} : Yields K r S m U → Yields K r S n V → Yields K r S (m + n) (U ∪ V)

namespace Yields
variable [Fintype K]

theorem of_subset (known : U ⊆ S) : Yields K r S n U := .sums (known.trans subset_span)

theorem more_wires (h : Yields K r S n U) (more : S ⊆ S') : Yields K r S' n U :=
  zero_add n ▸ (of_subset more).trans h

theorem more_votes (h : Yields K r S m U) (more : m ≤ n) : Yields K r S n U :=
  Nat.add_sub_cancel' more ▸ h.trans (of_subset subset_rfl)

theorem then_sums (h : Yields K r S n U) (free : U' ⊆ span F2 U) : Yields K r S n U' := h.trans (.sums (n := 0) free)

theorem fewer_results (h : Yields K r S n U) (fewer : U' ⊆ U) : Yields K r S n U' := h.then_sums (fewer.trans subset_span)

theorem iUnion {J : Type} [Fintype J] {U : J → Set (X × W → F2)} (each : ∀ j, Yields K r S n (U j)) :
    Yields K r S (Fintype.card J * n) (⋃ j, U j) := by
  classical
  have subfamily (s : Finset J) : Yields K r S (#s * n) (⋃ j ∈ s, U j) := by
    induction s using Finset.induction_on with
    | empty => exact of_subset (by simp)
    | insert j s new ih =>
      rw [card_insert_of_notMem new, set_biUnion_insert, add_one_mul, add_comm]
      exact (each j).union ih
  simpa using subfamily univ

end Yields

/-- A linear combination of wires is free. -/
theorem mem_span_of_sum {A J : Type} [Fintype J] {S : Set (A → F2)} {f : A → F2} (c : J → F2) (wire : J → A → F2)
    (known : ∀ j, wire j ∈ S) (sum : ∀ x, f x = ∑ j, c j * wire j x) : f ∈ span F2 S := by
  rw [show f = ∑ j, c j • wire j from funext fun x => by simp [sum]]
  exact Submodule.sum_smul_mem _ c fun j _ => subset_span (known j)

/-! ## Adding a gate -/

/-- The same sum of wires, in a circuit with one more gate. -/
def widen (sum : Wire I B → F2) : Wire I (B + 1) → F2 :=
  Sum.elim (fun o => sum (.inl o)) (Fin.snoc (α := fun _ => F2) (fun g => sum (.inr g)) 0)

/-- The circuit `C`, followed by a gate with the given voters. -/
def addGate (C : VoteCircuit I K B) (voters : K → Wire I B → F2) : VoteCircuit I K (B + 1) :=
  fun g t => widen (Fin.snoc (α := fun _ => K → Wire I B → F2) C voters g t)

theorem acyclic_addGate {C : VoteCircuit I K B} (acyclic : Acyclic C) (voters : K → Wire I B → F2) :
    Acyclic (addGate C voters) := by
  intro g t g' later
  induction g' using Fin.lastCases with
  | last => simp [addGate, widen]
  | cast g' =>
    induction g using Fin.lastCases with
    | last => exact absurd later (Fin.castSucc_lt_last g').not_ge
    | cast g => simpa [addGate, widen] using acyclic g t g' later

variable [Fintype I]

theorem widen_dotProduct (sum : Wire I B → F2) (input : I → F2) (gates : Fin B → F2) (b : F2) :
    widen sum ⬝ᵥ Sum.elim input (Fin.snoc (α := fun _ => F2) gates b) = sum ⬝ᵥ Sum.elim input gates := by
  simp [widen, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_castSucc]

variable [Fintype K]

theorem unanimous_addGate {C : VoteCircuit I K B} {voters : K → Wire I B → F2} {input : I → F2} {gates : Fin B → F2} {b : F2}
    (old : Unanimous r C (Sum.elim input gates)) (new : #{t | voters t ⬝ᵥ Sum.elim input gates ≠ b} < r) :
    Unanimous r (addGate C voters) (Sum.elim input (Fin.snoc (α := fun _ => F2) gates b)) := by
  intro g
  induction g using Fin.lastCases with
  | last => simpa [addGate, widen_dotProduct] using new
  | cast g =>
    simp only [addGate, Fin.snoc_castSucc, widen_dotProduct, Sum.elim_inr]
    exact old g

theorem isProj_addGate {C : X → VoteCircuit I K B} {voters : X → K → Wire I B → F2} (old : IsProj C) (new : IsProj voters) :
    IsProj fun χ => addGate (C χ) (voters χ) :=
  IsProj.comp (g := fun (sums : Fin (B + 1) → K → Wire I B → F2) g t => widen (sums g t))
    (.pi fun _ => .pi fun _ => .sumElim (by fun_prop) (.snoc (by fun_prop) (.const 0))) (old.snoc new)

/-! ## From a count to a circuit -/

/-- Some circuit of `B` gates, whose wiring is read off the public string, is `r`-unanimous on the encoding of every seed and
has each member of `S` as a sum of its wires. -/
def InCircuit (K : Type) [Fintype K] (r : ℕ) (encode : W → I → F2) (B : ℕ) (S : Set (X × W → F2)) : Prop :=
  ∃ (C : X → VoteCircuit I K B) (gates : X × W → Fin B → F2), IsProj C ∧ (∀ χ, Acyclic (C χ)) ∧
    (∀ x, Unanimous r (C x.1) (Sum.elim (encode x.2) (gates x))) ∧
    ∀ f ∈ S, ∃ sum, ∀ x, sum ⬝ᵥ Sum.elim (encode x.2) (gates x) = f x

variable {encode : W → I → F2}

namespace InCircuit

theorem inputs : InCircuit K r encode 0 (Set.range fun o (x : X × W) => encode x.2 o) := by
  classical
  refine ⟨fun _ g => g.elim0, fun _ g => g.elim0, .const _, fun _ g => g.elim0, fun _ g => g.elim0, ?_⟩
  rintro _ ⟨o, rfl⟩
  exact ⟨Pi.single (.inl o) 1, fun x => by simp⟩

theorem sums (h : InCircuit K r encode B S) (free : U ⊆ span F2 S) : InCircuit K r encode B U := by
  obtain ⟨C, gates, wiring, acyclic, unanimous, wires⟩ := h
  refine ⟨C, gates, wiring, acyclic, unanimous, fun f mem => ?_⟩
  replace mem : f ∈ span F2 S := free mem
  induction mem using Submodule.span_induction with
  | mem f mem => exact wires f mem
  | zero => exact ⟨0, fun x => zero_dotProduct _⟩
  | add f g _ _ hf hg => exact hf.elim fun s hs => hg.elim fun t ht => ⟨s + t, fun x => by simp [hs, ht]⟩
  | smul c f _ hf => exact hf.elim fun s hs => ⟨c • s, fun x => by simp [hs]⟩

theorem vote {result : X × W → F2} (h : InCircuit K r encode B S) {switch : X → F2} {voter : K → X × W → F2}
    (public_bit : IsProj switch) (known : ∀ t, voter t ∈ S) (few : ∀ x, #{t | switch x.1 * voter t x ≠ result x} < r) :
    InCircuit K r encode (B + 1) (S ∪ {result}) := by
  classical
  obtain ⟨C, gates, wiring, acyclic, unanimous, wires⟩ := h
  choose sum value using fun t => wires _ (known t)
  refine ⟨fun χ => addGate (C χ) fun t => switch χ • sum t, fun x => Fin.snoc (α := fun _ => F2) (gates x) (result x),
    isProj_addGate wiring (.pi fun t => .pi fun o => by simpa [mul_comm] using public_bit.const_mul (sum t o)),
    fun χ => acyclic_addGate (acyclic χ) _, fun x => unanimous_addGate (unanimous x) (by simpa [value] using few x), ?_⟩
  rintro f (old | rfl)
  · exact (wires f old).elim fun s hs => ⟨widen s, fun x => (widen_dotProduct ..).trans (hs x)⟩
  · exact ⟨Pi.single (.inr (Fin.last B)) 1, fun x => by simp⟩

/-- Idle gates vote on empty sums. -/
theorem pad (h : InCircuit K r encode B S) (pos : 0 < r) : ∀ n, InCircuit K r encode (B + n) S
  | 0 => h
  | n + 1 =>
    have empty : InCircuit K r encode (B + n) (insert 0 S) := (h.pad pos n).sums (Set.insert_subset (zero_mem _) subset_span)
    (empty.vote (result := 0) (.const 1) (fun _ => Set.mem_insert 0 S) fun _ => by simpa using pos).sums
      fun _ old => subset_span (.inl (.inr old))

end InCircuit

/-- If `n` votes lead from `U` to `U'`, then `n` more gates add the wires `U'` to any circuit that has the wires `U`. -/
theorem Yields.add_gates (h : Yields K r U n U') (pos : 0 < r) (circuit : InCircuit K r encode B S) (known : U ⊆ S) :
    InCircuit K r encode (B + n) (S ∪ U') := by
  induction h generalizing B S with
  | sums free => exact (circuit.pad pos _).sums (Set.union_subset subset_span fun _ mem => span_mono known (free mem))
  | vote _ _ public_bit voters few => exact circuit.vote public_bit (fun t => known (voters t)) few
  | trans _ _ first second =>
    rw [← add_assoc]
    exact (second (first circuit known) Set.subset_union_right).sums fun _ mem => subset_span (Or.imp_left .inl mem)
  | union _ _ first second =>
    rw [← add_assoc, ← Set.union_assoc]
    exact second (first circuit known) (known.trans Set.subset_union_left)

end WorstCaseLpn.Votes
