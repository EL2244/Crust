import ThresholdCircuits.Tower.Sorting
import ThresholdCircuits.Tower.Walks
import Shared.Probability.Part

/-!
# A network on the cube is a tiling

Each translation of the cube is a walk in the tower. A vertex keeps, for each final part of each of these walks, a copy
of the state at the other end, and it compares these copies with those of its neighbours. The vertices outside the cube
only pass copies on.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset
open Complexity.Batcher (partner)

variable (𝒯 : Tower)

/-- The positions of the cube in the graph `V n`. -/
abbrev Position (n : ℕ) : Type := Fin (2 ^ (𝒯.growth * n))

/-- Tokens can be renamed. -/
theorem tiling_equiv {n : ℕ} {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (T : 𝒯.V n → B → (𝒯.Gen → B) → ℤ) :
    𝒯.tiling (fun v z nb => T v (e z) fun g => e (nb g)) = 𝒯.tiling T :=
  Fintype.sum_equiv (.piCongrRight fun _ => e) _ _ fun _ => rfl

/-- A way to lay out, on `V n`, the networks on the cube in which the position `x` sees the states of the positions
`x ^^^ mask j`. A token has a few registers, each of which holds one state. -/
structure Layout (n : ℕ) {J : Type} (mask : J → ℕ) where
  Register : Type
  [fintype : Fintype Register] [decidableEq : DecidableEq Register]
  /-- The register with the vertex's own state. -/
  home : Register
  /-- The register in which the state of `x ^^^ mask j` arrives. -/
  port : J → Register
  /-- `link w g w'` says that the register `w` is a copy of the register `w'` of the neighbour `g`. -/
  link : Register → 𝒯.Gen → Register → Bool
  position : 𝒯.V n → Option (𝒯.Position n)
  position_unique : ∀ x, ∃! v, position v = some x
  /-- The tiling that checks the links has the value of the network. -/
  tiling_eq (S : Type) [Fintype S] [DecidableEq S] (s₀ : S) (F : 𝒯.Position n → S → (J → S) → ℤ) :
    (𝒯.tiling fun v (z : Register → S) nb => if ∀ w g w', link w g w' = true → z w = nb g w' then
      (position v).elim (if z home = s₀ then 1 else 0) fun x => F x (z home) fun j => z (port j) else 0) =
    ∑ u : 𝒯.Position n → S, ∏ x, F x (u x) fun j => u (partner (mask j) x)

attribute [instance] Layout.fintype Layout.decidableEq

/-- A few short words have few final parts. -/
theorem exists_suffixes {J A : Type} [Fintype J] [DecidableEq A] {ℓ : ℕ} (word : J → List A)
    (short : ∀ j, (word j).length ≤ ℓ) : ∃ words : Finset (List A), #words ≤ Fintype.card J * (ℓ + 1) + 1 ∧
      [] ∈ words ∧ (∀ j, word j ∈ words) ∧ ∀ g w, g :: w ∈ words → w ∈ words := by
  refine ⟨insert [] (univ.biUnion fun j => (word j).tails.toFinset), ?_, by simp, fun j => ?_, fun g w h => ?_⟩
  · refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_biUnion_le_card_mul _ _ _ fun j _ => ?_))
    exact (List.toFinset_card_le _).trans (by simpa using short j)
  · simpa using .inr ⟨j, List.suffix_rfl⟩
  · obtain ⟨j, hj⟩ : ∃ j, g :: w <:+ word j := by simpa using h
    simpa using .inr ⟨j, (List.suffix_cons g w).trans hj⟩

/-- **There is a layout** with `O(n)` registers for each mask. The register of a word holds the state at the end of the
walk that follows it. -/
theorem exists_layout : ∃ C : ℕ, ∀ (n : ℕ) (J : Type) [Fintype J] (mask : J → ℕ), (∀ j, mask j < 2 ^ (𝒯.growth * n)) →
    ∃ L : 𝒯.Layout n mask, Fintype.card L.Register ≤ Fintype.card J * (C * (n + 1) + 1) + 1 := by
  obtain ⟨C, hC⟩ := 𝒯.cube
  refine ⟨C, fun n J _ mask small => ?_⟩
  obtain ⟨cube, inj, h⟩ := hC n
  choose word short moves using h
  obtain ⟨words, few, nil, mem, tail⟩ := exists_suffixes (fun j => word (mask j)) fun _ => short _
  obtain ⟨position, hpos⟩ : ∃ position : 𝒯.V n → Option (𝒯.Position n), ∀ x v, position v = some x ↔ cube x = v :=
    ⟨_, Function.Injective.isPartialInv (f := fun x : 𝒯.Position n => cube x) fun x y e => Fin.ext (inj x.2 y.2 e)⟩
  have at_cube (x : 𝒯.Position n) : position (cube x) = some x := (hpos _ _).2 rfl
  refine ⟨{
    Register := words, home := ⟨_, nil⟩, port j := ⟨_, mem j⟩, link w g w' := w.1 = g :: w'.1, position
    position_unique x := ⟨cube x, at_cube x, fun v h => ((hpos _ _).1 h).symm⟩
    tiling_eq S _ _ s₀ F := ?_ }, by simpa using few⟩
  -- The tokens that pass all checks are exactly those that come from states on the cube.
  refine (Fintype.sum_of_injective (fun u v (w : words) => (position (walk 𝒯.act w.1 v)).elim s₀ u)
    (fun u u' e => funext fun x => by simpa [at_cube] using congrFun₂ e (cube x) ⟨_, nil⟩) _ _
    (fun z hz => ?_) fun u => ?_).symm
  · by_contra ne
    have pass (v) := prod_ne_zero_iff.1 ne v (mem_univ v)
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at pass
    refine hz ⟨fun x => z (cube x) ⟨_, nil⟩, funext₂ fun v ⟨w, hw⟩ => ?_⟩
    induction w generalizing v with
    | nil =>
      have := (pass v).2
      rcases e : position v with _ | x
      · simpa [e, eq_comm] using this
      · simp [e, (hpos _ _).1 e]
    | cons g w ih => exact (ih _ (tail g w hw)).trans ((pass v).1 ⟨_, hw⟩ g ⟨w, tail g w hw⟩ (by simp)).symm
  · refine Eq.trans ?_ (prod_congr rfl fun v _ => (ite_eq_left fun w g w' e => by simp [of_decide_eq_true e]).symm)
    refine Fintype.prod_of_injective (fun x : 𝒯.Position n => cube x) (fun x y e => Fin.ext (inj x.2 y.2 e)) _ _
      (fun v hv => ?_) fun x => ?_
    · rcases e : position v with _ | x
      · simp [e]
      · exact absurd ⟨x, (hpos _ _).1 e⟩ hv
    · have (j : J) : position (cube (x ^^^ mask j)) = some (partner (mask j) x) :=
        (hpos _ _).2 (congrArg cube (Sorting.val_partner (small j) x))
      simp [at_cube, moves, this]

/-- A cube of dimension `k + t` is a cube of dimension `k` with `2 ^ t` slots at each position. -/
theorem exists_slots (k t : ℕ) : ∃ e : Fin (2 ^ k) × Fin (2 ^ t) ≃ Fin (2 ^ (k + t)),
    (∀ x τ, Nat.testBit (e (x, τ)) = fun j => if j < t then Nat.testBit τ j else Nat.testBit x (j - t)) ∧
    ∀ mask < 2 ^ (k + t), ∀ x τ, partner mask (e (x, τ)) = e (partner (mask / 2 ^ t) x, partner (mask % 2 ^ t) τ) := by
  obtain ⟨e, he⟩ : ∃ e : Fin (2 ^ k) × Fin (2 ^ t) ≃ Fin (2 ^ (k + t)), ∀ x τ, (e (x, τ) : ℕ) = 2 ^ t * x + τ :=
    ⟨finProdFinEquiv.trans (finCongr (pow_add 2 k t).symm), fun _ _ => Nat.add_comm _ _⟩
  have bits (x τ) : Nat.testBit (e (x, τ)) = fun j => if j < t then Nat.testBit τ j else Nat.testBit x (j - t) :=
    funext fun j => by rw [he, Nat.testBit_two_pow_mul_add _ τ.2]
  refine ⟨e, bits, fun mask small x τ => Fin.ext (Nat.eq_of_testBit_eq fun j => ?_)⟩
  have high : mask / 2 ^ t < 2 ^ k := by rwa [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), ← pow_add]
  have low := Nat.mod_lt mask (Nat.two_pow_pos t)
  simp only [bits, Sorting.val_partner, small, high, low, Nat.testBit_xor, Nat.testBit_div_two_pow]
  split_ifs with hj
  · simp [hj]
  · rw [Nat.sub_add_cancel (not_lt.1 hj)]

/-- Guessing messages that agree with a memory is the same as guessing addresses and reading. Each unused slot gives a
constant factor. -/
theorem sum_messages {α β Slot T : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Slot]
    [DecidableEq Slot] [Fintype T] [DecidableEq T] (used : Slot ↪ T) (z : (α → Bool) → β → Bool)
    (Φ : (Slot → α → Bool) → (Slot → β → Bool) → ℝ) :
    (∑ m : T → α ⊕ β → Bool, if ∀ τ, z (m τ ∘ .inl) = m τ ∘ .inr then
      Φ (fun s => m (used s) ∘ .inl) fun s => m (used s) ∘ .inr else 0) =
    2 ^ (Fintype.card α * (Fintype.card T - Fintype.card Slot)) * ∑ a, Φ a fun s => z (a s) := by
  calc _ = ∑ a : T → α → Bool, Φ (fun s => a (used s)) fun s => z (a (used s)) := by
        refine (Fintype.sum_of_injective (fun a τ => Sum.elim (a τ) (z (a τ)))
          (fun a b e => funext₂ fun τ i => congrFun₂ e τ (.inl i)) _ _ (fun m hm => ite_eq_right fun h => hm ?_)
          (by simp)).symm
        exact ⟨fun τ => m τ ∘ .inl, funext fun τ => by simp [h τ]⟩
    _ = _ := by
        rw [sum_eq_card_mul_ex_unif, sum_eq_card_mul_ex_unif,
          ex_unif_comp (law_restrict used.injective) fun a => Φ a fun s => z (a s), ← mul_assoc]
        congr 1
        simp only [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← pow_add,
          Nat.sub_add_cancel (Fintype.card_le_of_embedding used)]

end ThresholdCircuits.Tower
