import DecodingToLWE.LongLists.GarbledProgram.Tree

/-! # The lists of the garbled program (Section 9.4)

The program makes the passes 0 to `n` over the key, one segment in each step, and then starts again. Its state is a product of
three things:
* for each leaf of the tree, the state of a branching program that decrypts the label of that leaf in the tree of pass 0;
* a level of the tree that is being *built* for the next pass;
* a level of the tree of the present pass, which is being *used* up.

A step goes one level down in the second and one level up in the third, so the state does not grow. A pass is one round of each
branching program. After the last pass these have recovered the leaves of the tree of pass 0, and the loop can begin again.

The paper treats the first and the last pass specially. Here all passes are alike. The last one builds a tree too, and its leaves
start the branching programs afresh. -/

noncomputable section
namespace DecodingToLWE.Garbling
open Classical
local prefix:max "#" => Fintype.card
local notation "𝔽" => ZMod 2
variable {n g : ℕ} {H V Ω Seg Ct G : Type}

/-! ## The state -/

variable (n g H V Ω) in
/-- One of the many small parts of the state before a step. It has one element from each of the three factors. -/
structure Part where
  pass : Fin (n + 1)
  step : Fin g
  leaf : Vertex g H
  state : Ω
  /-- The answer to the query of this pass, once its segment has been read. -/
  answer : 𝔽
  built : Node g H V
  used : Node g H V

def Part.equiv : Part n g H V Ω ≃ Fin (n + 1) × Fin g × Vertex g H × Ω × 𝔽 × Node g H V × Node g H V where
  toFun y := (y.pass, y.step, y.leaf, y.state, y.answer, y.built, y.used)
  invFun := fun (t, j, π, ω, b, β, a) => ⟨t, j, π, ω, b, β, a⟩

instance [Fintype H] [Fintype V] [Fintype Ω] : Fintype (Part n g H V Ω) := .ofEquiv _ Part.equiv.symm

/-! ## The seeds -/

variable (n g H V Seg) in
/-- There is a seed for each value of a segment, each pass, each level and each node. -/
abbrev Address := Seg × Fin (n + 2) × Fin g × Node g H V

variable (n g H V Seg) in
abbrev Seeds := Address n g H V Seg → H → V

/-- The segment whose value chooses the table for level `k` in pass `t`. Consecutive passes take the segments in opposite orders,
so that one step can use up a level and build another with the same segment. -/
def segmentAt (t : ℕ) (k : Fin g) : Fin g := if t % 2 = 0 then k else k.rev

theorem segmentAt_succ (t : ℕ) (k : Fin g) : segmentAt (t + 1) k = segmentAt t k.rev := by
  unfold segmentAt
  split_ifs <;> first | omega | simp

/-- The tables of pass `t` that the key `x` chooses. -/
def tables (T : Seeds n g H V Seg) (x : Fin g → Seg) (t : Fin (n + 2)) : Tables g H V :=
  fun k a => T (x (segmentAt t k), t, k, a)

namespace Part
variable (y : Part n g H V Ω) (v : Seg)

/-- The segment that the step reads. -/
def segment : Fin g := segmentAt y.pass y.step.rev

/-- The seed of the node that is used up, if that segment has the value `v`. -/
def usedSeed : Address n g H V Seg := (v, y.pass.castSucc, y.step.rev, y.used)

/-- The seed of the node that is built on. -/
def builtSeed : Address n g H V Seg := (v, y.pass.succ, y.step, y.built)

end Part

/-! ## One transition -/

section
variable [Layout Ct] [AddCommGroup G] (P : Vertex g H → BranchingProgram (Fin g) Seg Ct Ω V)

/-- The answer that a part holds after its step has read the value `v`. -/
def listen (ct : Ct) (v : Seg) (y : Part n g H V Ω) : 𝔽 :=
  let query := (P y.leaf).query y.pass y.state
  if query.segment = y.segment then query.bit v ct else y.answer

/-- A transition takes away the parts that hold the children of `y.used`. This is the sum of their masks `μ`. -/
def oldMask [Fintype H] (μ : Part n g H V Ω → G) (seed : H → V) (y : Part n g H V Ω) : G :=
  ∑ o, μ { y with used := child y.step.rev seed y.used o }

variable [Nonempty V]

/-- A pass can end only at the root of its tree. -/
def Part.Stuck (y : Part n g H V Ω) : Prop := ¬ y.step.val + 1 < g ∧ y.used ≠ root

variable [NeZero g]

/-- On to the next step. At the end of a pass the branching program makes its move, and the tree that was built becomes the one to
use up. At the end of the last pass, that role goes to the tree that was decrypted. -/
def advance (y : Part n g H V Ω) : Part n g H V Ω :=
  if h : y.step.val + 1 < g then { y with step := ⟨y.step.val + 1, h⟩ }
  else if h : y.pass.val + 1 < n + 1 then
    { pass := ⟨y.pass.val + 1, h⟩, step := 0, leaf := y.leaf, state := (P y.leaf).next y.pass y.state y.answer, answer := 0,
      built := root, used := y.built }
  else
    { pass := 0, step := 0, leaf := y.built.1, state := (P y.built.1).start, answer := 0,
      built := root, used := (y.leaf, (P y.leaf).output y.state y.answer) }

/-- A transition adds the parts that hold the children of `y.built` and the answer `b`. -/
def Part.grow (y : Part n g H V Ω) (seed : H → V) (b : 𝔽) (o : Option H) : Part n g H V Ω :=
  { y with answer := b, built := child y.step seed y.built o }

/-- This is the sum of their masks. -/
def newMask [Fintype H] (μ : Part n g H V Ω → G) (seed : H → V) (b : 𝔽) (y : Part n g H V Ω) : G :=
  if y.Stuck then 0 else ∑ o, μ (advance P (y.grow seed b o))

/-- **Equation (9.1),** without the noise: the mask of the old parts minus the mask of the new ones. -/
def entry [Fintype H] (μ : Part n g H V Ω → G) (T : Seeds n g H V Seg) (ct : Ct) (v : Seg) (y : Part n g H V Ω) : G :=
  oldMask μ (T (y.usedSeed v)) y - newMask P μ (T (y.builtSeed v)) (listen P ct v y) y

end

/-! ## The masks -/

section
variable [Nonempty V]

/-- Parts that differ only in the node that is used up take their pads from the same family of lists. -/
def Part.family (y : Part n g H V Ω) : Part n g H V Ω := { y with used := root }

/-- **Definition 9.4.** If the node that is used up is a child `none`, then its mask is a free value. If it is a child `h`,
then its label chooses a vector from the public list `h`. -/
def mask (free : Part n g H V Ω → G) (γ : Part n g H V Ω × H × V → G) (y : Part n g H V Ω) : G :=
  (y.used.1 y.step.rev).elim (free y) fun h => γ (y.family, h, y.used.2)

/-- So the old mask of a transition is a free value plus a pad. -/
theorem oldMask_eq [Fintype H] [AddCommGroup G] {y : Part n g H V Ω} (listed : y.used.1 ∈ level g H y.step.rev)
    (free : Part n g H V Ω → G) (γ : Part n g H V Ω × H × V → G) (seed : H → V) :
    oldMask (mask free γ) seed y = free y + ∑ h, γ (y.family, h, seed h) := by
  rw [oldMask, Fintype.sum_option]
  simp only [mask, child, Function.update_self, Option.elim]
  rw [update_level listed]
  rfl

end

/-! ## The lists -/

variable (n g H) in
/-- A list is named by a step and by the three vertices of a part. -/
abbrev ListName := Σ _ : Fin (n + 1) × Fin g, Vertex g H × Vertex g H × Vertex g H

variable (V Ω Seg) in
/-- The key is unknown, so a list offers every value of the segment, every state, every answer and every pair of labels. -/
abbrev Choice := Seg × Ω × 𝔽 × V × V

/-- The part that belongs to a choice in a list. -/
def partAt (i : ListName n g H) (c : Choice V Ω Seg) : Part n g H V Ω :=
  let ⟨(t, j), π, β, a⟩ := i
  let (_, ω, b, z, z') := c
  ⟨t, j, π, ω, b, (β, z), (a, z')⟩

variable [Fintype H]

variable (n g H) in
/-- The lists that occur. In step `j`, the tree that is being built has reached level `j`, and the other is left with `j` levels
fewer. -/
def listNames : Finset (ListName n g H) := Finset.univ.sigma fun i => Finset.univ ×ˢ level g H i.2 ×ˢ level g H i.2.rev

variable (n g H V Ω Seg) in
/-- A place in one of the lists. -/
abbrev Place := listNames n g H × Choice V Ω Seg

/-- The value of the segment that the entry in this place is for. -/
def Place.value (r : Place n g H V Ω Seg) : Seg := r.2.1

def Place.part (r : Place n g H V Ω Seg) : Part n g H V Ω := partAt r.1.1 r.2

/-- The list to which the target is added. -/
def firstList [NeZero g] : listNames n g H :=
  ⟨⟨(0, 0), leftmost, leftmost, leftmost⟩, by simp [listNames, mem_level, leftmost]⟩

/-- The number of lists is exponential only in the number of segments. -/
theorem card_listNames : #(listNames n g H) ≤ (n + 1) * g * #(Vertex g H) ^ 3 := by
  rw [Fintype.card_coe, listNames, Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => Finset.card_le_univ _).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

theorem Place.listed (r : Place n g H V Ω Seg) : r.part.used.1 ∈ level g H r.part.step.rev :=
  (Finset.mem_product.1 (Finset.mem_product.1 (Finset.mem_sigma.1 r.1.2).2).2).2

omit [Fintype H] in
theorem partAt_injective {i i' : ListName n g H} {c c' : Choice V Ω Seg} (value : c.1 = c'.1) (part : partAt i c = partAt i' c') :
    i = i' ∧ c = c' := by
  obtain ⟨⟨_, _⟩, _, _, _⟩ := i
  obtain ⟨⟨_, _⟩, _, _, _⟩ := i'
  obtain ⟨_, _, _, _, _⟩ := c
  obtain ⟨_, _, _, _, _⟩ := c'
  cases value
  cases part
  exact ⟨rfl, rfl⟩

/-- No transition is listed twice. -/
theorem Place.ext {r r' : Place n g H V Ω Seg} (value : r.value = r'.value) (part : r.part = r'.part) : r = r' :=
  Prod.ext (Subtype.ext (partAt_injective value part).1) (partAt_injective value part).2

end DecodingToLWE.Garbling
