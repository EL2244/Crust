import RandomWiring.Wiring.Setting

/-!
# The side wires have controls

This is Lemma 12.6. Go down from a side wire along any fixed sequence of inputs. A second path from the wire so reached
to the gadget would be a second address with the same column, and the addresses below a gadget are too few for that.
-/

namespace RandomWiring.Exploration
open Finset Address

variable {a h d g k H t : ℕ} {P : Windows} {B : Seed a h} {W W₀ : Wiring a h}

/-- Addresses that will lead to all bottom wires of a gadget of height `H`, and perhaps to further wires at that level.
They do not depend on the wiring. -/
structure BottomAddresses (B : Seed a h) (H : ℕ) where
  addresses : Finset (Address a h)
  target : Address a h
  target_mem : target ∈ addresses
  subset_ball : addresses ⊆ B.ball (2 * H)
  descends : ∀ α ∈ addresses, α.descends = true
  /-- They all end at the same level. -/
  level : ∀ α ∈ addresses, ∀ ω ω', target.straight ω = α.straight ω' → ω.length = ω'.length

namespace BottomAddresses
variable (E : BottomAddresses B H) {α : Address a h} {ω : List (Fin a)}

/-- The neighbourhood of the seed, and everything up to `t` levels below the gadget. -/
def below (t : ℕ) : Finset (Address a h) := B.ball (2 * H) ∪ onward E.addresses t

/-- In the wiring `W`, each wire of `U` has one of these addresses, and the target has the address `target`. -/
structure Names (W : Wiring a h) (U : Bottom a h) : Prop where
  target : E.target.arrival W = output U.target
  wires : ∀ v ∈ U.wires, ∃ α ∈ E.addresses, α.arrival W = output v

theorem isSearch_below (t : ℕ) : B.IsSearch (E.below t) := (B.isSearch_ball _).union_onward E.subset_ball t

theorem straight_mem_below (mem : α ∈ E.addresses) (short : ω.length ≤ t) : α.straight ω ∈ E.below t :=
  mem_union_right _ (mem_onward.2 ⟨α, mem, ω, short, rfl⟩)

theorem below_mono {t' : ℕ} (le : t ≤ t') : E.below t ⊆ E.below t' := by
  refine union_subset subset_union_left fun β mem => ?_
  obtain ⟨α, base, ω, short, rfl⟩ := mem_onward.1 mem
  exact E.straight_mem_below base (short.trans le)

theorem below_subset_ball {R : ℕ} (le : 2 * H + t ≤ R) : E.below t ⊆ B.ball R := by
  refine union_subset (fun β mem => ?_) fun β mem => ?_
  · exact Seed.mem_ball.2 ((Seed.mem_ball.1 mem).imp_right fun _ => by omega)
  · obtain ⟨α, base, ω, short, rfl⟩ := mem_onward.1 mem
    obtain ⟨starts, length⟩ := Seed.mem_ball.1 (E.subset_ball base)
    exact Seed.mem_ball.2 ⟨starts.straight ω, by rw [length_straight]; omega⟩

theorem straight_mem_ball {R : ℕ} (mem : α ∈ E.addresses) (le : 2 * H + ω.length ≤ R) : α.straight ω ∈ B.ball R :=
  E.below_subset_ball le (E.straight_mem_below mem le_rfl)

theorem length_le (mem : α ∈ E.below t) : α.length ≤ 2 * H + t := (Seed.mem_ball.1 (E.below_subset_ball le_rfl mem)).2

variable {E} {U : Bottom a h} {v : Position a h}

/-- If an address below the gadget is isolated, then only one path leads from its node to the gadget. -/
theorem Names.unique (names : E.Names W U) (reaches : α.arrival W = output v) (short : ω.length ≤ t)
    (isolated : B.Isolated (E.below t) W (α.straight ω)) {v' : Position a h} (mem : v' ∈ U.wires) {ω' : List (Fin a)}
    (length : ω'.length = ω.length) (same : (W.down v' ω').1 = (W.down v ω).1) : v' = v ∧ ω' = ω := by
  obtain ⟨β, mem, reaches'⟩ := names.wires v' mem
  obtain ⟨rfl, rfl⟩ := straight_inj length (isolated.2 _ (E.straight_mem_below mem (length.trans_le short))
    (by rw [column_straight reaches', column_straight reaches, same]))
  exact ⟨output_injective (reaches'.symm.trans reaches), rfl⟩

theorem isControl_of_unique (mem : v ∈ U.wires) (length : ω.length = t)
    (unique : ∀ v' ∈ U.wires, ∀ ω', ω'.length = t → W.down v' ω' = W.down v ω → v' = v ∧ ω' = ω) :
    W.IsControl t U.wires (W.down v ω) v :=
  ⟨⟨ω, ⟨length, rfl⟩, fun ω' path => (unique v mem ω' path.1 path.2).2⟩,
    fun v' mem ⟨ω', length, same⟩ => (unique v' mem ω' length same).1⟩

/-- So its wire is a control, ... -/
theorem Names.isControl (names : E.Names W U) (mem : v ∈ U.wires) (reaches : α.arrival W = output v)
    (length : ω.length = t) (isolated : B.Isolated (E.below t) W (α.straight ω)) :
    W.IsControl t U.wires (W.down v ω) v :=
  isControl_of_unique mem length fun _ mem _ length' same =>
    names.unique reaches length.le isolated mem (length'.trans length.symm) (congrArg Prod.fst same)

/-- ... and so are the wires that its node reads. -/
theorem Names.isControl_input (names : E.Names W U) (mem : v ∈ U.wires) (reaches : α.arrival W = output v)
    (length : ω.length = t) (isolated : B.Isolated (E.below t) W (α.straight ω)) (j : Fin a) :
    W.IsControl (t + 1) U.wires (W.down v (ω ++ [j])) v := by
  refine isControl_of_unique mem (by simpa using length) fun v' mem ω' length' same => ?_
  obtain rfl | ⟨ω', j', rfl⟩ := ω'.eq_nil_or_concat'
  · cases length'
  rw [W.down_append, W.down_append] at same
  obtain ⟨columns, rfl⟩ := Prod.mk.inj (W.injective same)
  obtain ⟨rfl, rfl⟩ := names.unique reaches length.le isolated mem (by simpa [length] using length') columns
  exact ⟨rfl, rfl⟩

end BottomAddresses

namespace Setting
variable (X : Setting B W₀ P d g) (E₁ : BottomAddresses B P.H₁) (E₂ : BottomAddresses B P.H₂)
include X

theorem card_below_le (E : BottomAddresses B H) (tall : g ≤ H) (t : ℕ) : #(E.below t) ≤ a ^ (3 * H + t + 2) :=
  (card_union_le _ _).trans (add_le_pow X.two_le (X.card_ball_le tall)
    (card_onward_le X.two_le ((card_le_card E.subset_ball).trans (X.card_ball_le tall)) t) (by omega))

theorem isolated_below (E : BottomAddresses B H) {α : Address a h} (short : α ∈ B.ball (2 * d))
    (le : g ≤ H ∧ 3 * H + t + 3 + g + k ≤ d) : Rare a (given B.ports W₀) k fun W => ¬B.Isolated (E.below t) W α :=
  X.isolated short (E.below_subset_ball (by omega)) (X.card_below_le E le.1 t) (by omega)

theorem exists_sequence (n : ℕ) : ∃ ω : List (Fin a), ω.length = n :=
  ⟨List.replicate n ⟨0, by have := X.two_le; omega⟩, List.length_replicate⟩

/-- Part (a) of Definition 12.2. -/
theorem lower_controls : Rare a (given B.ports W₀) (2 * g) fun W =>
    ¬∀ U₁, E₁.Names W U₁ → ∀ v ∈ U₁.sides, ∃ u, W.IsControl P.ℓ₁ U₁.wires u v := by
  have := X.levels
  obtain ⟨ω, length⟩ := X.exists_sequence P.ℓ₁
  have likely : Rare a (given B.ports W₀) (2 * g) fun W =>
      ¬∀ α ∈ E₁.addresses, B.Isolated (E₁.below P.ℓ₁) W (α.straight ω) :=
    .all X.two_le ((card_le_card E₁.subset_ball).trans (X.card_ball_le (by omega))) fun α mem =>
      X.isolated_below E₁ (E₁.straight_mem_ball mem (by omega)) (by omega)
  refine likely.imp fun W => mt fun isolated U₁ names v side => ?_
  obtain ⟨α, mem, reaches⟩ := names.wires v (mem_of_mem_erase side)
  exact ⟨_, names.isControl (mem_of_mem_erase side) reaches length (isolated α mem)⟩

/-- Part (b) of Definition 12.2. -/
theorem upper_controls : Rare a (given B.ports W₀) (2 * g) fun W =>
    ¬∀ U₁ U₂, E₁.Names W U₁ → E₂.Names W U₂ → ∀ v ∈ U₂.sides, ∃ u, W.IsControl (P.ℓ₂ - P.L) U₂.wires u v ∧
      ∀ x, W.Below P.L x u → ∀ v' ∈ U₁.wires, ¬W.Below P.ℓ₁ x v' := by
  have := X.levels
  obtain ⟨ω, length⟩ := X.exists_sequence (P.ℓ₂ - P.L)
  have likely : Rare a (given B.ports W₀) (2 * g) fun W =>
      ¬∀ α ∈ E₂.addresses, B.Isolated (E₂.below (P.ℓ₂ - P.L)) W (α.straight ω) ∧
        ∀ ρ ∈ sequences a P.L, B.Isolated (E₁.below P.ℓ₁) W (α.straight (ω ++ ρ)) := by
    refine .all X.two_le ((card_le_card E₂.subset_ball).trans (X.card_ball_le (by omega))) fun α mem =>
      .and X.two_le (X.isolated_below E₂ (E₂.straight_mem_ball mem (by omega)) (by omega))
        (.all X.two_le (card_sequences a P.L).le fun ρ length' => ?_)
    rw [mem_sequences] at length'
    exact X.isolated_below E₁ (E₂.straight_mem_ball mem (by rw [List.length_append]; omega)) (by omega)
  refine likely.imp fun W => mt fun isolated U₁ U₂ names₁ names₂ v side => ?_
  obtain ⟨α, mem, reaches⟩ := names₂.wires v (mem_of_mem_erase side)
  refine ⟨_, names₂.isControl (mem_of_mem_erase side) reaches length (isolated α mem).1, ?_⟩
  rintro x ⟨ρ, length', rfl⟩ v' mem' ⟨ξ, length'', same⟩
  obtain ⟨β, mem', reaches'⟩ := names₁.wires v' mem'
  -- The two addresses of the same plaintext word would be equal, but the one from the upper gadget is longer.
  have equal := ((isolated α mem).2 ρ (mem_sequences.2 length')).2 _ (E₁.straight_mem_below mem' length''.le)
    (by rw [column_straight reaches', column_straight reaches, same, W.down_append])
  have short := E₁.length_le (equal ▸ E₁.straight_mem_below mem' length''.le)
  rw [length_straight, List.length_append] at short
  omega

end Setting
end RandomWiring.Exploration
