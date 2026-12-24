import RandomWiring.Plaintexts.Colouring
import RandomWiring.Plaintexts.KeyWords
import RandomWiring.Plaintexts.Steering

/-!
# The choices that the attacker makes from the wiring alone

Almost every node of the first round is *usable*: the attacker picks an accessible wire and two injection wires for it
(Section 13.2). It colours the nodes so that those of one colour can share their plaintexts. The set `reserved` holds
the plaintext words that are needed for the lower gadget, and is empty if only the upper gadget is used.
-/

noncomputable section
namespace RandomWiring
open Finset

variable {a h : ℕ}

/-- The levels come in the order of Figure 5, in a cipher of `r` rounds. -/
structure Windows.Ordered (P : Windows) (r : ℕ) : Prop where
  L_pos : 0 < P.L
  L_le : P.L + 2 ≤ P.J
  J_le : P.J ≤ P.ℓ₁
  lower_lt : P.ℓ₁ + P.H₁ < P.ℓ₂
  upper_le : P.ℓ₂ + P.H₂ ≤ r

/-- The attacker's choices for the upper gadget. -/
structure Layout (W : Wiring a h) (P : Windows) (U₁ U₂ : Bottom a h) (reserved : Finset (Position a h)) where
  controls : Controls W (P.ℓ₂ - P.L) U₂
  controls_clear : ∀ v x, W.Below P.L x (controls.control v) → ∀ v' ∈ U₁.wires, ¬W.Below P.ℓ₁ x v'
  /-- The nodes of the first round whose key words have to be guessed. -/
  unusable : Finset (Fin h)
  card_unusable : unusable.card ≤ a ^ (P.J + 5 * P.H₁) + reserved.card * (a ^ P.J * a ^ P.J)
  /-- The accessible wire of a usable node. -/
  wire : Fin h → Position a h
  wire_clear : ∀ ν, ν ∉ unusable → ∀ u ∈ reserved, ¬W.Below P.J u (wire ν)
  /-- The two injection wires of a usable node. -/
  injection : Fin h → Bool → Position a h
  isInjection : ∀ ν, ν ∉ unusable → ∀ b, W.IsInjection P U₁ U₂ (injection ν b)
  approach : ∀ ν, ν ∉ unusable → W.Approach P.L P.J P.ℓ₂ U₂.target ν (wire ν) (injection ν false) (injection ν true)
  /-- The injection wires of all usable nodes. -/
  injections : Finset (Position a h)
  injection_mem : ∀ ν, ν ∉ unusable → ∀ b, injection ν b ∈ injections
  card_injections : injections.card ≤ a ^ (P.ℓ₂ - P.J + 2)
  /-- Each node is the only one of its colour below its wire. -/
  colour : Fin h → Fin (a ^ P.J)
  alone : ∀ ν v, W.Below P.J v (wire ν) → colour (W.symm v).1 = colour ν → (W.symm v).1 = ν

namespace Wiring
variable {W : Wiring a h} {P : Windows} {U₁ U₂ : Bottom a h} {r : ℕ}

/-- If `pick` finds an injection wire below every wire that has one, then it gives each covered node its two. -/
theorem Covered.exists_approach {ν : Fin h} (covered : W.Covered P U₁ U₂ ν) (two_le : 2 ≤ a) (ordered : P.Ordered r)
    {pick : Position a h → Position a h}
    (picks : ∀ x, (∃ v, W.IsInjection P U₁ U₂ v ∧ W.Below (P.J - 2 - P.L) v x) →
      W.IsInjection P U₁ U₂ (pick x) ∧ W.Below (P.J - 2 - P.L) (pick x) x) :
    ∃ (w : Position a h) (x : Bool → Position a h),
      W.Approach P.L P.J P.ℓ₂ U₂.target ν w (pick (x false)) (pick (x true)) ∧
      ∀ b, W.IsInjection P U₁ U₂ (pick (x b)) ∧ W.Below (P.ℓ₂ - P.J + 2) (x b) U₂.target := by
  obtain ⟨L_pos, L_le, J_le, lower_lt, -⟩ := ordered
  obtain ⟨w, ⟨stem, accessible⟩, ω, ⟨length, column⟩, unique⟩ := covered
  obtain _ | ⟨i, _ | ⟨j, ρ⟩⟩ := ω
  · simp at length; omega
  · simp at length; omega
  obtain ⟨i', i_ne⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [Fintype.card_fin]) i
  obtain ⟨j', j_ne⟩ := Fintype.exists_ne_of_one_lt_card (by rwa [Fintype.card_fin]) j
  have picked (i) := picks _ (accessible i j')
  refine ⟨w, fun b => W.down w [cond b i' i, j'], ⟨by omega, stem, (picked i).1.1.1, (picked i').1.1.1,
    i, j, i', j', ρ, i_ne, j_ne, by simp at length; omega, fun ω long => ?_, (picked i).2, (picked i').2⟩,
    fun b => ⟨(picked _).1, (W.below_down w [cond b i' i, j']).trans stem⟩⟩
  exact ⟨fun same => unique ω ⟨long, same⟩, fun same => same ▸ column⟩

/-- The nodes can be coloured so that each is alone in its colour below a given wire. -/
theorem exists_colour (W : Wiring a h) (three_le : 3 ≤ a) {J : ℕ} (J_pos : 0 < J) (wire : Fin h → Position a h) :
    ∃ colour : Fin h → Fin (a ^ J), ∀ ν v, W.Below J v (wire ν) →
      colour (W.symm v).1 = colour ν → (W.symm v).1 = ν := by
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_one.2 J_pos
  have enough : 2 * a ^ J < a ^ (J + 1) := by rw [pow_succ']; gcongr; omega
  obtain ⟨colour⟩ := (colorable_of_outDegree_le (fun ν => (W.below J (wire ν)).image Prod.fst)
    fun _ => card_image_le.trans card_below_le).mono enough
  refine ⟨colour, fun ν v ⟨ω, length, ends⟩ same => by_contra fun ne => colour.valid ⟨ne, .inr ?_⟩ same⟩
  obtain rfl | ⟨ω, j, rfl⟩ := List.eq_nil_or_concat ω
  · simp at length
  exact mem_image.2 ⟨W.down (wire ν) ω, mem_below.2 ⟨ω, by simpa using length, rfl⟩, by simp [← ends, down_append]⟩

/-- A good wiring has a layout. -/
theorem HasControls.nonempty_layout (good : W.HasControls P U₁ U₂) (three_le : 3 ≤ a) (ordered : P.Ordered r)
    (reserved : Finset (Position a h)) : Nonempty (Layout W P U₁ U₂ reserved) := by
  have : Nonempty (Position a h) := ⟨U₂.target⟩
  choose control isControl clear using fun v : U₂.sides => good.upper v v.2
  obtain ⟨exceptions, few, covered⟩ := good.covered
  let pick (x : Position a h) := Classical.epsilon fun v => W.IsInjection P U₁ U₂ v ∧ W.Below (P.J - 2 - P.L) v x
  have approaches (ν) (usual : ν ∉ exceptions) :=
    (covered ν usual).exists_approach (pick := pick) (by omega) ordered fun _ => Classical.epsilon_spec
  choose! wire x approach injection using approaches
  obtain ⟨colour, alone⟩ := W.exists_colour three_le (J := P.J) (by have := ordered.L_le; omega) wire
  -- A node is also unusable if it shares a wire at level `J` with a reserved word.
  let near := reserved.biUnion fun u => (W.above P.J u).biUnion fun w => (W.below P.J w).image fun v => (W.symm v).1
  have card_near : near.card ≤ reserved.card * (a ^ P.J * a ^ P.J) :=
    card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans card_below_le).trans
        (Nat.mul_le_mul_right _ card_above_le)
  have usual {ν} (usable : ν ∉ exceptions ∪ near) : ν ∉ exceptions := fun mem => usable (mem_union_left _ mem)
  exact ⟨{
    controls := ⟨control, isControl⟩
    controls_clear := clear
    unusable := exceptions ∪ near
    card_unusable := (card_union_le _ _).trans (Nat.add_le_add few card_near)
    wire := wire
    wire_clear := fun ν usable u mem below => usable <| mem_union_right _ <| mem_biUnion.2 ⟨u, mem,
      mem_biUnion.2 ⟨wire ν, mem_above.2 below,
        mem_image.2 ⟨_, mem_below.2 ((approach ν (usual usable)).input_below u.2), by simp⟩⟩⟩
    injection := fun ν b => pick (x ν b)
    isInjection := fun ν usable b => (injection ν (usual usable) b).1
    approach := fun ν usable => approach ν (usual usable)
    injections := (W.below (P.ℓ₂ - P.J + 2) U₂.target).image pick
    injection_mem := fun ν usable b => mem_image_of_mem _ (mem_below.2 (injection ν (usual usable) b).2)
    card_injections := card_image_le.trans card_below_le
    colour := colour
    alone := alone }⟩

end Wiring
end RandomWiring
