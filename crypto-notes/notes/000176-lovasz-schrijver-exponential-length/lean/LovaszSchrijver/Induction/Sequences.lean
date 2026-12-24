import LovaszSchrijver.Nodes
import Shared.ProofSystems.Derivation.Basic

/-!
# A sequence of nodes, with its summands written out

The argument prepares for every function of the column that occurs in a derivation. So we number the nodes, and record the
summands of each.
-/

noncomputable section

namespace LSLowerBound
open Finset ProofSystems
variable {V X Y Y' : Type}

/-- Numbered nodes, each of which is a leaf, a union node, or a conical node with the given summands. -/
structure Sequence (violates : V → X → Y → Prop) where
  length : ℕ
  node : ℕ → Node X Y
  summands : ℕ → List (Summand X Y)
  justified : ∀ i < length,
    (∃ u, ∀ x y, (node i).Fails x y → violates u x y) ∨
    (∃ p < i, ∃ q < i, ∀ x y, (node i).Fails x y → (node p).Fails x y ∨ (node q).Fails x y) ∨
    (∀ j ∈ summands i, ∀ g ∈ [j.left, j.right], g = .one ∨ ∃ p < i, node p = g) ∧
      ∀ x y, (node i).Fails x y → (node i).slack x y = ((summands i).map (·.value x y)).sum

namespace Sequence
open scoped Classical
variable {violates : V → X → Y → Prop} (Γ : Sequence violates) {i : ℕ} {j : Summand X Y}

/-- The functions of the column that occur in the sequence. -/
def data : Finset (Y → ℝ) := insert 1 <| (range Γ.length).biUnion fun i =>
  ((Γ.node i).b :: ((Γ.summands i).map (·.β) ++ (Γ.summands i).map (·.squared.b))).toFinset

/-- The numbers `ξ` for which a square `(ψ - ξ)²` occurs in some row. -/
def centers [Fintype X] : Finset ℝ := (range Γ.length).biUnion fun i =>
  (Γ.summands i).toFinset.biUnion fun j => univ.image j.squared.a

theorem one_mem_data : 1 ∈ Γ.data := mem_insert_self ..

theorem b_mem_data (hi : i < Γ.length) : (Γ.node i).b ∈ Γ.data :=
  mem_insert_of_mem (mem_biUnion.2 ⟨i, mem_range.2 hi, List.mem_toFinset.2 (.head _)⟩)

theorem β_mem_data (hi : i < Γ.length) (hj : j ∈ Γ.summands i) : j.β ∈ Γ.data :=
  mem_insert_of_mem (mem_biUnion.2 ⟨i, mem_range.2 hi,
    List.mem_toFinset.2 (.tail _ (List.mem_append_left _ (List.mem_map_of_mem hj)))⟩)

theorem squared_mem_data (hi : i < Γ.length) (hj : j ∈ Γ.summands i) : j.squared.b ∈ Γ.data :=
  mem_insert_of_mem (mem_biUnion.2 ⟨i, mem_range.2 hi,
    List.mem_toFinset.2 (.tail _ (List.mem_append_right _ (List.mem_map.2 ⟨j, hj, rfl⟩)))⟩)

theorem squared_mem_centers [Fintype X] (hi : i < Γ.length) (hj : j ∈ Γ.summands i) (x : X) : j.squared.a x ∈ Γ.centers :=
  mem_biUnion.2 ⟨i, mem_range.2 hi, mem_biUnion.2 ⟨j, List.mem_toFinset.2 hj, mem_image_of_mem _ (mem_univ x)⟩⟩

theorem card_data_le {m : ℕ} (h : ∀ i < Γ.length, (Γ.summands i).length ≤ m) : #Γ.data ≤ Γ.length * (2 * m + 1) + 1 := by
  refine (card_insert_le ..).trans (Nat.succ_le_succ (card_biUnion_le.trans ?_))
  refine (sum_le_card_nsmul _ _ (2 * m + 1) fun i hi => (List.toFinset_card_le _).trans ?_).trans (by simp)
  have := h i (mem_range.1 hi)
  simp only [List.length_cons, List.length_append, List.length_map]
  omega

end Sequence

/-- The node on the columns `col y`. -/
def Node.restrict (col : Y' → Y) (g : Node X Y) : Node X Y' := ⟨g.a, fun y => g.b (col y)⟩

def Summand.restrict (col : Y' → Y) (j : Summand X Y) : Summand X Y' :=
  ⟨j.α, fun y => j.β (col y), j.α_nonneg, fun _ => j.β_nonneg _, j.left.restrict col, j.right.restrict col,
    j.squared.restrict col⟩

/-- A derivation gives a sequence on any set of columns. -/
theorem exists_sequence {violates : V → X → Y → Prop} {m : ℕ} {nodes : List (Node X Y)}
    (derivation : Derivation (Node.Infers violates m) nodes) (col : Y' → Y) :
    ∃ Γ : Sequence fun u x y => violates u x (col y), Γ.length = nodes.length ∧
      (∀ i < Γ.length, (Γ.summands i).length ≤ m) ∧ ∀ g ∈ nodes, ∃ i < Γ.length, Γ.node i = g.restrict col := by
  obtain ⟨node, mem, step⟩ := derivation.exists_numbering
  have (i) (hi : i < nodes.length) : ∃ summands : List (Summand X Y), summands.length ≤ m ∧
      ((∃ u, ∀ x y, (node i).Fails x y → violates u x y) ∨
      (∃ p < i, ∃ q < i, ∀ x y, (node i).Fails x y → (node p).Fails x y ∨ (node q).Fails x y) ∨
      (∀ j ∈ summands, ∀ g ∈ [j.left, j.right], g = .one ∨ ∃ p < i, node p = g) ∧
        ∀ x y, (node i).Fails x y → (node i).slack x y = (summands.map (·.value x y)).sum) := by
    obtain ⟨premises, rule, earlier⟩ := step i hi
    cases rule with
    | leaf u h => exact ⟨[], Nat.zero_le _, .inl ⟨u, h⟩⟩
    | union left right h =>
      obtain ⟨p, hp, rfl⟩ := earlier _ left
      obtain ⟨q, hq, rfl⟩ := earlier _ right
      exact ⟨[], Nat.zero_le _, .inr (.inl ⟨p, hp, q, hq, h⟩)⟩
    | conical summands few factors h =>
      refine ⟨summands, few, .inr (.inr ⟨fun j hj g hg => (List.mem_cons.1 ?_).imp_right (earlier g), h⟩)⟩
      rcases List.mem_pair.1 hg with rfl | rfl
      exacts [(factors j hj).1, (factors j hj).2]
  choose! summands few justified using this
  refine ⟨⟨nodes.length, fun i => (node i).restrict col, fun i => (summands i).map (.restrict col), fun i hi => ?_⟩, rfl,
    fun i hi => (List.length_map _).trans_le (few i hi),
    fun g hg => ((mem g).1 hg).imp fun i h => ⟨h.1, congrArg (Node.restrict col) h.2⟩⟩
  obtain ⟨u, h⟩ | ⟨p, hp, q, hq, h⟩ | ⟨factors, h⟩ := justified i hi
  · exact .inl ⟨u, fun x y => h x (col y)⟩
  · exact .inr (.inl ⟨p, hp, q, hq, fun x y => h x (col y)⟩)
  · refine .inr (.inr ⟨List.forall_mem_map.2 fun j hj => ?_, fun x y fails => ?_⟩)
    · refine (List.forall_mem_map (f := Node.restrict col) (l := [j.left, j.right])).2 fun g hg => ?_
      obtain rfl | ⟨p, hp, rfl⟩ := factors j hj g hg
      exacts [.inl rfl, .inr ⟨p, hp, rfl⟩]
    · rw [List.map_map]
      exact h x (col y) fails

end LSLowerBound
