import RandomWiring.Wiring.SideWires

/-!
# Injection wires

This is Lemma 12.7. Reveal everything below the lower gadget, and everything below the upper gadget down to level
`L + 1`. Many observable nodes of round `L` then have a free output, and many nodes of round `L + 1` below a given wire
have a free input. Some wire joins the two sets, and that is an injection wire. The paper reveals most of the upper
search only afterwards, in its Step 3. By revealing it first, we know already that the path is unique.
-/

namespace RandomWiring.Exploration
open Finset Address

variable {a h d g k t : ℕ} {P : Windows} {B : Seed a h} {W W' W₀ : Wiring a h}

/-- Below the gadget a search only goes straight on. -/
theorem BottomAddresses.turn_notMem {H : ℕ} (E : BottomAddresses B H) {α : Address a h} (long : 2 * H ≤ α.length)
    (i : Fin (a - 1)) : α.step (.inr i) ∉ E.below t := by
  intro mem
  obtain mem | mem := mem_union.1 mem
  · have : α.length + 1 ≤ 2 * H := (Seed.mem_ball.1 mem).2
    omega
  obtain ⟨β, mem, ω, -, same⟩ := mem_onward.1 mem
  obtain rfl | ⟨ω, j, rfl⟩ := ω.eq_nil_or_concat'
  · obtain rfl : β = _ := same
    have : α.length + 1 ≤ 2 * H := (Seed.mem_ball.1 (E.subset_ball mem)).2
    omega
  · rw [straight_concat] at same
    cases (step.inj same).2

theorem BottomAddresses.straight_notMem {H : ℕ} (E : BottomAddresses B H) {ω : List (Fin a)}
    (long : 2 * H < ω.length ∧ t < ω.length) : E.target.straight ω ∉ E.below t := by
  intro mem
  obtain mem | mem := mem_union.1 mem
  · have short := (Seed.mem_ball.1 mem).2
    rw [length_straight] at short
    omega
  · obtain ⟨α, mem, ω', short, same⟩ := mem_onward.1 mem
    have := E.level α mem ω ω' same.symm
    omega

/-- Addresses for the bottom wires of both gadgets. -/
structure Bottoms (B : Seed a h) (P : Windows) where
  lower : BottomAddresses B P.H₁
  upper : BottomAddresses B P.H₂

namespace Bottoms
variable (E : Bottoms B P)

/-- Everything below the lower gadget, and `t` levels below the upper gadget. -/
def below (t : ℕ) : Finset (Address a h) := E.lower.below P.ℓ₁ ∪ E.upper.below t

theorem isSearch_below (t : ℕ) : B.IsSearch (E.below t) := (E.lower.isSearch_below _).union (E.upper.isSearch_below t)

theorem upper_mem_below {ω : List (Fin a)} (short : ω.length ≤ t) : E.upper.target.straight ω ∈ E.below t :=
  mem_union_right _ (E.upper.straight_mem_below E.upper.target_mem short)

theorem lower_mem_below {ξ : List (Fin a)} (short : ξ.length ≤ P.ℓ₁) : E.lower.target.straight ξ ∈ E.below t :=
  mem_union_left _ (E.lower.straight_mem_below E.lower.target_mem short)

/-! ## The definitions of the paper in terms of addresses -/

/-- The sequence `ξ` leads from the lower target to an observable node. -/
def Observes (W : Wiring a h) (ξ : List (Fin a)) : Prop :=
  ∀ ρ ∈ sequences a P.L, B.Isolated (E.lower.below P.ℓ₁) W (E.lower.target.straight (ξ ++ ρ))

/-- The sequence `ω`, followed by `j`, leads from the upper target to an injection wire. -/
structure Injects (W : Wiring a h) (ω : List (Fin a)) (j : Fin a) : Prop where
  length : ω.length + 1 + P.L = P.ℓ₂
  isolated : B.Isolated (E.upper.below ω.length) W (E.upper.target.straight ω)
  observable : ∃ ξ : List (Fin a), ξ.length + P.L = P.ℓ₁ ∧ E.Observes W ξ ∧
    (E.upper.target.straight (ω ++ [j])).column W = (E.lower.target.straight ξ).column W

/-- The sequence `ω` leads from the upper target to an accessible wire. -/
def Accesses (W : Wiring a h) (ω : List (Fin a)) : Prop :=
  ∀ fork ∈ sequences a 2, ∃ ω' j, E.Injects W (ω ++ fork ++ ω') j

variable {E} {ω ξ : List (Fin a)} {j : Fin a} {U₁ U₂ : Bottom a h}

theorem Injects.isInjection (injects : E.Injects W ω j) (names₁ : E.lower.Names W U₁) (names₂ : E.upper.Names W U₂) :
    W.IsInjection P U₁ U₂ (W.down U₂.target (ω ++ [j])) := by
  obtain ⟨length, isolated, ξ, length', observes, same⟩ := injects
  rw [column_straight names₂.target, column_straight names₁.target] at same
  rw [Wiring.IsInjection, same, show P.ℓ₂ - P.L = ω.length + 1 by omega]
  refine ⟨names₂.isControl_input U₂.target_mem names₂.target rfl isolated j, (W.down U₁.target ξ).2,
    ⟨ξ, by omega, rfl⟩, ?_⟩
  rintro u ⟨ρ, length'', rfl⟩
  rw [Prod.eta, ← W.down_append]
  exact names₁.isControl U₁.target_mem names₁.target (by rw [List.length_append]; omega)
    (observes ρ (mem_sequences.2 length''))

theorem Accesses.accessible (accesses : E.Accesses W ω) (length : ω.length + P.J = P.ℓ₂)
    (names₁ : E.lower.Names W U₁) (names₂ : E.upper.Names W U₂) : W.Accessible P U₁ U₂ (W.down U₂.target ω) := by
  refine ⟨⟨ω, by omega, rfl⟩, fun i j => ?_⟩
  obtain ⟨ω', j', injects⟩ := accesses [i, j] (mem_sequences.2 rfl)
  refine ⟨_, injects.isInjection names₁ names₂, ω' ++ [j'], ?_, by simp only [W.down_append]⟩
  have total := injects.length
  simp only [List.length_append, List.length_cons, List.length_nil] at total ⊢
  omega

theorem Observes.of_sameOn (observes : E.Observes W ξ) (length : ξ.length + P.L = P.ℓ₁)
    (same : SameOn (E.below t) W W') : E.Observes W' ξ := fun ρ mem =>
  (observes ρ mem).of_sameOn same subset_union_left
    (E.lower_mem_below (by rw [List.length_append, mem_sequences.1 mem, length]))

theorem Injects.of_sameOn (injects : E.Injects W ω j) (same : SameOn (E.below (P.ℓ₂ - P.L)) W W') :
    E.Injects W' ω j := by
  obtain ⟨length, isolated, ξ, length', observes, meet⟩ := injects
  refine ⟨length, isolated.of_sameOn same ((E.upper.below_mono (by omega)).trans subset_union_right)
    (E.upper_mem_below (by omega)), ξ, length', observes.of_sameOn length' same, ?_⟩
  have upper : E.upper.target.straight (ω ++ [j]) ∈ E.below (P.ℓ₂ - P.L) :=
    E.upper_mem_below (by rw [List.length_append, List.length_singleton]; omega)
  have lower : E.lower.target.straight ξ ∈ E.below (P.ℓ₂ - P.L) := E.lower_mem_below (by omega)
  rw [same.column_eq upper, same.column_eq lower, meet]

theorem Accesses.of_sameOn (accesses : E.Accesses W ω) (same : SameOn (E.below (P.ℓ₂ - P.L)) W W') :
    E.Accesses W' ω := fun fork mem =>
  let ⟨ω', j, injects⟩ := accesses fork mem
  ⟨ω', j, injects.of_sameOn same⟩

end Bottoms

/-! ## Most wires at level J are accessible -/

namespace Setting
variable (X : Setting B W₀ P d g) (E : Bottoms B P) {ω : List (Fin a)}
include X

theorem card_both_le (le : t ≤ P.ℓ₂ - P.L) : #(E.below t) ≤ a ^ (d - 3 * P.H₂) :=
  have := X.levels
  (card_union_le _ _).trans (add_le_pow X.two_le (X.card_below_le E.lower (by omega) _)
    (X.card_below_le E.upper (by omega) t) (by omega))

theorem isolated_both {α : Address a h} (short : α ∈ B.ball (2 * d)) (le : t ≤ P.ℓ₂ - P.L ∧ k ≤ P.H₂) :
    Rare a (given B.ports W₀) k fun W => ¬B.Isolated (E.below t) W α :=
  have := X.levels
  X.isolated short (union_subset (E.lower.below_subset_ball (by omega)) (E.upper.below_subset_ball (by omega)))
    (X.card_both_le E le.1) (by omega)

/-- The search does not go more than `t` levels below the upper target. -/
theorem step_notMem (length : ω.length = t) (deep : P.ℓ₂ - P.L - 1 ≤ t) (j : Fin a) :
    (E.upper.target.straight ω).step (.inl j) ∉ E.below t := by
  have := X.levels
  have length' : (ω ++ [j]).length = t + 1 := by simpa using length
  rw [← straight_concat, Bottoms.below, mem_union, not_or]
  refine ⟨fun mem => ?_, E.upper.straight_notMem (by omega)⟩
  have short := E.lower.length_le mem
  rw [length_straight] at short
  omega

/-- Many nodes of round `L` below the lower target are observable, and have their other outputs free. -/
theorem many_observable : Rare a (given B.ports W₀) (3 * g + 2) fun W =>
    ¬∃ I ⊆ sequences a (P.ℓ₁ - P.L), #I = a ^ (P.ℓ₁ - P.L - 1) ∧
      ∀ ξ ∈ I, E.Observes W ξ ∧ B.Isolated (E.below (P.ℓ₂ - P.L - 1)) W (E.lower.target.straight ξ) := by
  have := X.levels
  refine .many_occur X.two_le (card_sequences _ _) (by omega) fun ξ length => ?_
  rw [mem_sequences] at length
  refine .and X.two_le (Rare.all X.two_le (card_sequences a P.L).le fun ρ length' => ?_)
    (X.isolated_both E (E.lower.straight_mem_ball E.lower.target_mem (by omega)) (by omega))
  rw [mem_sequences] at length'
  exact X.isolated_below E.lower (E.lower.straight_mem_ball E.lower.target_mem (by rw [List.length_append]; omega))
    (by omega)

/-- Many nodes of round `L + 1` below a given wire at level `J - 2` have only one path to the upper gadget, and have
their inputs free. -/
theorem many_isolated (length : ω.length + P.J = P.ℓ₂ + 2) : Rare a (given B.ports W₀) (3 * g + 2) fun W =>
    ¬∃ I ⊆ sequences a (P.J - P.L - 3), #I = a ^ (P.J - P.L - 3 - 1) ∧
      ∀ ω' ∈ I, B.Isolated (E.below (P.ℓ₂ - P.L - 1)) W ((E.upper.target.straight ω).straight ω') := by
  have := X.levels
  refine .many_occur X.two_le (card_sequences _ _) (by omega) fun ω' length' => X.isolated_both E ?_ (by omega)
  rw [mem_sequences] at length'
  rw [← straight_append]
  exact E.upper.straight_mem_ball E.upper.target_mem (by rw [List.length_append]; omega)

/-- **Lemma 12.7.** A given wire at level `J - 2` below the upper target is likely to be above an injection wire. -/
theorem above_injection (length : ω.length + P.J = P.ℓ₂ + 2) :
    Rare a (given B.ports W₀) (3 * g) fun W => ¬∃ ω' j, E.Injects W (ω ++ ω') j := by
  have := X.levels
  have two_le := X.two_le
  have search := E.isSearch_below (P.ℓ₂ - P.L - 1)
  refine X.meet search (by omega) ((X.many_isolated E length).and two_le (X.many_observable E)) ?_
  rintro W₁ ⟨⟨I₂, subset₂, card₂, isolated₂⟩, I₁, subset₁, card₁, observes⟩ -
  have length₂ (ω') (mem : ω' ∈ I₂) : (ω ++ ω').length = P.ℓ₂ - P.L - 1 := by
    rw [List.length_append, mem_sequences.1 (subset₂ mem)]
    omega
  have length₁ (ξ) (mem : ξ ∈ I₁) : ξ.length + P.L = P.ℓ₁ := by
    rw [mem_sequences.1 (subset₁ mem)]
    omega
  have mem₂ (ω') (mem : ω' ∈ I₂) : (E.upper.target.straight ω).straight ω' ∈ E.below (P.ℓ₂ - P.L - 1) := by
    rw [← straight_append]
    exact E.upper_mem_below (length₂ ω' mem).le
  have mem₁ (ξ) (mem : ξ ∈ I₁) : E.lower.target.straight ξ ∈ E.below (P.ℓ₂ - P.L - 1) :=
    E.lower_mem_below (Nat.le.intro (length₁ ξ mem))
  have isolated₁ (ξ) (mem : ξ ∈ I₁) := (observes ξ mem).2
  -- Take one input of each of the upper nodes, and one further output of each of the observable nodes.
  have j : Fin a := ⟨0, by omega⟩
  have i : Fin (a - 1) := ⟨0, by omega⟩
  refine ⟨exits W₁ (E.upper.target.straight ω) (.inl j) I₂, exits W₁ E.lower.target (.inr i) I₁,
    ?inputs_free, ?outputs_free, ?many, ?joined⟩
  case inputs_free =>
    refine exits_free search isolated₂ (fun ω' mem => ?_) (by simp [descends, E.upper.descends _ E.upper.target_mem])
    rw [← straight_append]
    exact X.step_notMem E (length₂ ω' mem) le_rfl j
  case outputs_free =>
    refine exits_free search isolated₁ (fun ξ mem => ?_) (by simp [descends, E.lower.descends _ E.lower.target_mem])
    have := length₁ ξ mem
    rw [Bottoms.below, mem_union, not_or]
    constructor <;> exact BottomAddresses.turn_notMem _ (by rw [length_straight]; omega) i
  case many =>
    rw [card_exits mem₂ isolated₂, card_exits mem₁ isolated₁, card₂, card₁, ← pow_add]
    exact Nat.pow_le_pow_of_le two_le (by omega)
  case joined =>
    -- A wire from one of these outputs to one of these inputs is an injection wire.
    intro W same x inputs outputs
    obtain ⟨ω', in₂, rfl⟩ := mem_image.1 inputs
    obtain ⟨ξ, in₁, wire⟩ := mem_image.1 outputs
    rw [← same.departure_eq (mem₂ ω' in₂), ← same.departure_eq (mem₁ ξ in₁)] at wire
    refine not_not.2 ⟨ω', j, by rw [length₂ ω' in₂]; omega, ?_, ξ, length₁ ξ in₁,
      (observes ξ in₁).1.of_sameOn (length₁ ξ in₁) same, ?_⟩
    · rw [length₂ ω' in₂, straight_append]
      exact ((isolated₂ ω' in₂).of_sameOn same subset_rfl (mem₂ ω' in₂)).mono subset_union_right
    · rw [straight_concat, straight_append]
      exact (congrArg Prod.fst wire).symm

/-- Hence a given wire at level `J` below the upper target is likely to be accessible. -/
theorem accesses (length : ω.length + P.J = P.ℓ₂) :
    Rare a (given B.ports W₀) (2 * g + 8) fun W => ¬E.Accesses W ω :=
  have := X.levels
  Rare.all X.two_le (card_sequences a 2).le fun fork mem =>
    (X.above_injection E (ω := ω ++ fork) (by rw [List.length_append, mem_sequences.1 mem]; omega)).mono X.two_le
      (by omega)

end Setting
end RandomWiring.Exploration
