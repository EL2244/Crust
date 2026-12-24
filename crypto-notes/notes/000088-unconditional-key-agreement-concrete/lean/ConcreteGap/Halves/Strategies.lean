import ConcreteGap.Halves.Boxes

/-!
# A box has few strategies

The output depends on the inputs of a box only through the function by which the box answers. With at most three links
there are at most 16 such functions. If two links enter the box, they meet in a gate at once, and the rest of the box
has only four.
-/

noncomputable section
namespace ConcreteGap.Boxes
open Complexity Finset Classical

variable {X : Type} [Fintype X] {N : Network X} (B : Boxes N) (P : N.Program)

/-- The vertices of the box `b` that are read from outside. -/
def exits (b : X) : Finset X := image Prod.fst {e ∈ B.links | B.box e.1 = b}

/-- A part of the box `b` that contains its inputs, reads only the `entries`, and is read only at the exits. -/
structure Core (b : X) where
  (vertices entries : Finset X)
  box_eq : ∀ v ∈ vertices, B.box v = b
  input_mem : ∀ v ∈ N.inputs, B.box v = b → v ∈ vertices
  reads : ∀ w ∈ vertices, ∀ u ∈ N.args w, u ∉ vertices → u ∈ entries
  read_at : ∀ w ∉ vertices, ∀ u ∈ N.args w, u ∈ vertices → u ∈ B.exits b
  few : #entries ≤ min (B.graph.inDegree b) 1

theorem mem_exits {u w : X} (reads : u ∈ N.args w) (ne : B.box u ≠ B.box w) : u ∈ B.exits (B.box u) :=
  mem_image.2 ⟨(u, w), mem_filter.2 ⟨B.inside w u reads ne, rfl⟩, rfl⟩

instance (b : X) : Nonempty (B.Core b) := by
  obtain ⟨entries, mem⟩ : ∃ s : Finset X, ∀ u, u ∈ s ↔ B.box u ≠ b ∧ ∃ w, B.box w = b ∧ u ∈ N.args w :=
    ⟨univ.filter _, fun _ => mem_filter.trans (and_iff_right (mem_univ _))⟩
  have links : #entries ≤ B.graph.inDegree b := card_le_card_of_surjOn Prod.fst fun u hu => by
    obtain ⟨outside, w, rfl, reads⟩ := (mem u).1 hu
    exact ⟨(u, w), mem_filter.2 ⟨B.inside w u reads outside, rfl⟩, rfl⟩
  have exit {u w} := B.mem_exits (u := u) (w := w)
  by_cases one : #entries ≤ 1
  · exact ⟨({v | B.box v = b} : Finset X), entries, by simp, by simp, by grind, by grind, by omega⟩
  -- Two links meet in the gate `m`. We leave it out.
  obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < #entries)
  obtain ⟨outside, m, rfl, reads⟩ := (mem u).1 hu
  have entrance {u' w} (reads' : u' ∈ N.args w) (hw : B.box w = B.box m) (hu' : B.box u' ≠ B.box m) : w = m :=
    B.one_entrance _ (B.inside w u' reads' (hw ▸ hu')) _ (B.inside m u reads outside) hw
  have args : entries = N.args m := eq_of_subset_of_card_le (fun u' hu' => by grind) (by have := N.card_args m; omega)
  refine ⟨({v | B.box v = B.box m ∧ v ≠ m} : Finset X), {m}, by grind, fun v input box => ?_, by grind, by grind,
    by rw [card_singleton]; omega⟩
  exact mem_filter.2 ⟨mem_univ _, box, by rintro rfl; simp [N.mem_inputs.1 input] at reads⟩

/-- The part of a box that its inputs affect. -/
def core (b : X) : B.Core b := Classical.arbitrary _

/-- What the box `b` sends, as a function of what its core receives. -/
def strategy (b : X) (x : X → F2) (z : (B.core b).entries → F2) (u : B.exits b) : F2 :=
  P.respond (B.core b).vertices ((B.core b).vertices \ N.inputs) x (fun v => if h : v ∈ (B.core b).entries then z ⟨v, h⟩ else 0) u

theorem card_strategies_le (b : X) : Nat.card (((B.core b).entries → F2) → B.exits b → F2) ≤ 2 ^ B.graph.capacity b := by
  have exits : #(B.exits b) ≤ B.graph.outDegree b := card_image_le
  have shape : IsBox (B.graph.inDegree b) (B.graph.outDegree b) _ _ := B.valid.isBox b
  have table : ∀ i ≤ 2, ∀ o ≤ 3 - i, ∀ e ≤ min i 1, (2 ^ o) ^ 2 ^ e ≤ 2 ^ if i = 2 then 2 else 4 := by decide +kernel
  unfold IsBox at shape
  refine le_trans (by simp) (table (B.graph.inDegree b) (by omega) #(B.exits b) (by omega) _ (B.core b).few)

variable {B P} {x y : X → F2}

theorem strategy_congr {b : X} (h : ∀ v ∈ N.inputs, B.box v = b → x v = y v) : B.strategy P b x = B.strategy P b y := by
  unfold strategy
  rw [P.respond_congr (y := y) fun v hv idle => ?_]
  have input : v ∈ N.inputs := by grind
  rw [P.value_input input, P.value_input input, h v input ((B.core b).box_eq v hv)]

/-- **The output depends on the inputs of a box only through its strategy.** -/
theorem output_congr {H : Finset X} (output : B.box N.output ∉ H) (others : ∀ v ∈ N.inputs, B.box v ∉ H → x v = y v)
    (same : ∀ b ∈ H, B.strategy P b x = B.strategy P b y) : P.value x N.output = P.value y N.output := by
  suffices ∀ v, (∀ b ∈ H, v ∈ (B.core b).vertices → v ∈ B.exits b) → P.value x v = P.value y v from
    this _ fun b hb mem => absurd ((B.core b).box_eq _ mem ▸ hb) output
  refine N.induction fun v ih visible => ?_
  by_cases inCore : ∃ b ∈ H, v ∈ (B.core b).vertices
  · obtain ⟨b, hb, mem⟩ := inCore
    have true_value (x' : X → F2) (h : ∀ w ∈ (B.core b).vertices, ∀ u ∈ N.args w, u ∉ (B.core b).vertices →
        N.time u < N.time v → P.value x u = P.value x' u) :
        B.strategy P b x' (P.value x ·) ⟨v, visible b hb mem⟩ = P.value x' v :=
      P.respond_eq_value (by simp) mem fun w hw u reads outside lt =>
        (dite_eq_left ((B.core b).reads w (mem_sdiff.1 hw).1 u reads outside)).trans (h w (mem_sdiff.1 hw).1 u reads outside lt)
    rw [← true_value x fun _ _ _ _ _ _ => rfl, same b hb]
    refine true_value y fun w hw u reads outside lt => ih u lt fun b' _ mem' => (B.core b').read_at w (fun hw' => ?_) u reads mem'
    obtain rfl := ((B.core b).box_eq w hw).symm.trans ((B.core b').box_eq w hw')
    exact outside mem'
  · refine P.value_congr (fun input => others v input fun hb => inCore ⟨_, hb, (B.core _).input_mem v input rfl⟩)
      fun u reads => ?_
    exact ih u (N.time_lt v u reads) fun b hb => (B.core b).read_at v (fun mem => inCore ⟨b, hb, mem⟩) u reads

end ConcreteGap.Boxes
