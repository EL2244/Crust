import TwoSource.Condenser.BadLabels

/-!
# The elections on several inputs, as one circuit (Section 11.4)

We run the elections on all the sources and on a few second inputs `y ∈ Y` at once. Vertices that have the same
position, source and label have the same value, and become one node. The trees are cut off at the bad labels.
-/

noncomputable section

namespace TwoSource.Elections

/-- A node of the circuit, apart from its height. -/
@[ext] structure Node (ι Label : Type) where
  source : ι
  pos : ℕ
  label : Label

section

variable {ι α Label Seed Advice β : Type} (E : Elections α Label Seed Advice β)

/-- Child number `a` of a node of height `i + 1`. -/
def child (i : ℕ) (v : Node ι Label) (a : ℕ) : Node ι Label :=
  ⟨v.source, v.pos * E.W + a, E.childLabel i (v.pos * E.W + a) v.label⟩

/-- The node lies in one of the `m` trees, and one of the inputs gives it its label. -/
def Occurs (m : ℕ) (Y : Finset Label) (i : ℕ) (v : Node ι Label) : Prop :=
  (v.pos + 1) * E.W ^ i ≤ m * E.W ^ (2 * E.h + 1) ∧ ∃ y ∈ Y, v.label = E.label y i v.pos

/-- Some input gives the vertex `pos` of height `2 j + 2` a label other than `f` that has the same symbol number `c`. -/
def Collision (Y : Finset Label) (j pos : ℕ) (f : Label) (c : ℕ) : Prop :=
  ∃ y ∈ Y, E.label y (2 * j + 2) pos ≠ f ∧ E.symbol j (E.label y (2 * j + 2) pos) c = E.symbol j f c

variable {E} {m i a : ℕ} {Y : Finset Label} {v : Node ι Label}

theorem Occurs.child (h : E.Occurs m Y (i + 1) v) (ha : a < E.W) : E.Occurs m Y i (E.child i v a) := by
  obtain ⟨inside, y, hy, label⟩ := h
  refine ⟨le_trans ?_ inside, y, hy, by simp only [Elections.child, label_child ha, label]⟩
  rw [pow_succ', ← mul_assoc]
  exact Nat.mul_le_mul_right _ (child_lt v.pos.lt_succ_self ha)

theorem Occurs.pos_lt (h : E.Occurs m Y i v) (W_pos : 0 < E.W) : v.pos < m * E.W ^ (2 * E.h + 1) :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos W_pos)).trans h.1

end

namespace Guarantees

variable {Ω ι α Label Seed Advice β : Type} [Fintype Seed] [Nonempty Seed] [Fintype Advice] [Fintype β] [Nonempty β]
  {E : Elections α Label Seed Advice β} {m u L : ℕ} (G : E.Guarantees m u L)

/-- The bad inputs: a voter with two bad seeds or with a collision, and a vertex below the roots with a bad label. -/
def BadInput (B₀ : Seed → Prop) (Y : Finset Label) : ℕ → Node ι Label → Prop
  | 0, v =>
    (∀ second, B₀ (E.seedOf v.pos v.label second)) ∨ E.Collision Y 0 (v.pos / E.W / E.W) v.label (v.pos % (E.W * E.W))
  | i + 1, v => i < 2 * E.h ∧ G.BadLabel B₀ (i / 2 + 1) v.label

open Classical in
/-- The circuit `𝒞`. -/
def circuit (B₀ : Seed → Prop) (X : ι → Ω → α) (Y : Finset Label) : NorCircuit (Node ι Label) Ω where
  good i := {v | E.Occurs m Y i v ∧ ¬G.BadInput B₀ Y i v}
  children i v := (Finset.range (E.arity i)).image (E.child i v)
  value i v ω := E.value (X v.source ω) i v.pos v.label
  nor i v _ ω := by simp [value, child]

variable {G} {B₀ : Seed → Prop} {X : ι → Ω → α} {Y : Finset Label} {i j a : ℕ} {v c : Node ι Label}

theorem mem_children : c ∈ (G.circuit B₀ X Y).children i v ↔ ∃ a < E.arity i, E.child i v a = c := by
  simp [circuit]

theorem card_children : ((G.circuit B₀ X Y).children i v).card = E.arity i := by
  classical
  exact (Finset.card_image_of_injective _ fun _ _ same => Nat.add_left_cancel (congrArg Node.pos same)).trans
    (Finset.card_range _)

theorem badInput_odd (hj : j < E.h) : G.BadInput B₀ Y (2 * j + 1) v ↔ G.BadLabel B₀ (j + 1) v.label := by
  rw [BadInput, and_iff_right (by omega), show 2 * j / 2 = j by omega]

theorem badInput_even (hj : j < E.h) : G.BadInput B₀ Y (2 * j + 2) v ↔ G.BadLabel B₀ (j + 1) v.label := by
  rw [BadInput, and_iff_right (by omega), show (2 * j + 1) / 2 = j by omega]

/-- The roots are the outputs of the circuit. -/
theorem root_good (source : ι) (r : Fin m) {y : Label} (hy : y ∈ Y) :
    ⟨source, r, y⟩ ∈ (G.circuit B₀ X Y).good (2 * E.h + 1) :=
  ⟨⟨Nat.mul_le_mul_right _ r.2, y, hy, (label_top (by omega)).symm⟩, fun bad => lt_irrefl _ bad.1⟩

/-- A child is shared only if another input gives its parent another label, and the child the same one. -/
theorem of_isShared (ha : a < E.W) (shared : (G.circuit B₀ X Y).IsShared i (E.child i v a)) :
    ∃ y ∈ Y, E.label y (i + 1) v.pos ≠ v.label ∧
      E.childLabel i (v.pos * E.W + a) (E.label y (i + 1) v.pos) = E.childLabel i (v.pos * E.W + a) v.label := by
  obtain ⟨w, ⟨⟨-, y, hy, label⟩, -⟩, other, parent⟩ :
      ∃ w ∈ (G.circuit B₀ X Y).good (i + 1), w ≠ v ∧ E.child i v a ∈ (G.circuit B₀ X Y).children i w := by
    obtain ⟨w, hw, w', hw', ne, parent, parent'⟩ := shared
    by_cases h : w = v
    exacts [⟨w', hw', h ▸ ne.symm, parent'⟩, ⟨w, hw, h, parent⟩]
  obtain ⟨b, hb, same⟩ := mem_children.1 parent
  obtain ⟨source, pos, symbol⟩ := Node.mk.inj same
  have same_pos : w.pos = v.pos := by
    simpa only [child_div ha, child_div (hb.trans_le (G.arity_le i))] using congrArg (· / E.W) pos
  rw [same_pos] at label
  rw [pos] at symbol
  exact ⟨y, hy, label ▸ ⟨fun h => other (Node.ext source same_pos h), symbol⟩⟩

/-- Where the label is passed on unchanged, nothing is shared. -/
theorem not_isShared (ha : a < E.W) (unchanged : ∀ pos f, E.childLabel i pos f = f) :
    ¬(G.circuit B₀ X Y).IsShared i (E.child i v a) := fun shared =>
  let ⟨_, _, ne, same⟩ := of_isShared ha shared
  ne (by rwa [unchanged, unchanged] at same)

/-- A gate of even height has no exceptional child. This is why the labels change only at every second layer. -/
theorem not_exceptional_odd (hj : j < E.h) (hv : v ∈ (G.circuit B₀ X Y).good (2 * j + 2)) (ha : a < E.W) :
    ¬(G.circuit B₀ X Y).Exceptional (2 * j + 1) (E.child (2 * j + 1) v a) := by
  refine not_or.2 ⟨not_not.2 ⟨hv.1.child ha, fun bad => hv.2 ?_⟩, not_isShared ha fun _ _ => childLabel_odd⟩
  simpa only [badInput_odd hj, badInput_even hj, child, childLabel_odd] using bad

theorem intact_even (hj : j < E.h) (hv : v ∈ (G.circuit B₀ X Y).good (2 * j + 2)) :
    (G.circuit B₀ X Y).Intact (2 * j + 2) v := fun c hc => by
  obtain ⟨a, ha, rfl⟩ := mem_children.1 hc
  exact not_exceptional_odd hj hv (ha.trans_le (G.arity_le _))

/-- If the label of a root is not bad, then no exceptional node lies within two layers of it. -/
theorem clean_below_root (hv : v ∈ (G.circuit B₀ X Y).good (2 * E.h + 1)) (good : ¬G.BadLabel B₀ E.h v.label)
    (hc : c ∈ (G.circuit B₀ X Y).children (2 * E.h) v) : (G.circuit B₀ X Y).Clean (2 * E.h) c := by
  obtain ⟨a, ha, rfl⟩ := mem_children.1 hc
  replace ha := ha.trans_le (G.arity_le _)
  obtain ⟨j, top⟩ : ∃ j, E.h = j + 1 := Nat.exists_eq_add_one.2 G.h_pos
  have height : 2 * E.h = 2 * j + 2 := by omega
  have occurs := hv.1.child ha
  have label : (E.child (2 * E.h) v a).label = v.label := childLabel_top le_rfl
  have alone : ¬(G.circuit B₀ X Y).IsShared (2 * E.h) (E.child (2 * E.h) v a) :=
    not_isShared ha fun _ _ => childLabel_top le_rfl
  generalize E.child (2 * E.h) v a = c at *
  rw [height] at occurs alone ⊢
  have gate : c ∈ (G.circuit B₀ X Y).good (2 * j + 2) := ⟨occurs, by rwa [badInput_even (by omega), label, ← top]⟩
  exact ⟨not_or.2 ⟨not_not.2 gate, alone⟩, intact_even (by omega) gate⟩

end Guarantees

end TwoSource.Elections
