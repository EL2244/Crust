import ThresholdCircuits.Tower.Checker
import ThresholdCircuits.Tower.Layout
import ThresholdCircuits.Formulas.Easy

/-!
# A tiling can read a shared memory

Put a processor at each position of the cube. It guesses some addresses, reads a uniformly random shared memory there,
and contributes a factor. The expectation of the product of these factors is, up to a power of 2, the value of a tiling:
the processors put their reads into a sorting network, which checks them.
-/

noncomputable section

namespace ThresholdCircuits.Tower

open Finset Sorting
open Complexity.Batcher (masks partner lt_of_mem_masks length_masks_le)

variable (𝒯 : Tower) (α β Slot : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype Slot]
  [DecidableEq Slot]

/-- A shared memory on `V n`, with at most `2 ^ t` reads for each processor. The bits of an address are indexed by `α`,
those of a value by `β`, and the reads of a processor by `Slot`. -/
structure Memory (n t overhead : ℕ) where
  /-- The number of bits of a token. -/
  bits : ℕ
  le_bits : 2 ^ t * (Fintype.card α + Fintype.card β) ≤ bits
  bits_le : bits ≤ 2 ^ t * (Fintype.card α + Fintype.card β) * overhead ^ 2
  position : 𝒯.V n → Option (𝒯.Position n)
  position_unique : ∀ x, ∃! v, position v = some x
  /-- Where the token holds the address and the value of each read. -/
  slot : Slot → α ⊕ β → Fin bits
  /-- The part of an entry that checks the reads. It is told whether the vertex has a processor, and the digits of its
  position. -/
  check : Bool → (ℕ → Bool) → Bits bits → (𝒯.Gen → Bits bits) → ℤ
  abs_check : ∀ active x z nb, |check active x z nb| ≤ 2 ^ (Fintype.card β * 2 ^ t)
  cheap_check {Ω ι : Type} {cells : Ω → ι → ℕ} {m : ℕ} {active : Ω → Bool} {x z nb} :
    overhead ≤ m → Fintype.card α + Fintype.card β ≤ m → (∀ d, Easy cells m (d + 1) (active · = true)) →
    (∀ d, EasyWord cells m (d + 1) x) → (∀ d, EasyWord cells m (d + 1) z) →
    (∀ d g, EasyWord cells m (d + 1) ((nb : Ω → 𝒯.Gen → Bits bits) · g)) →
    Cheap cells (2 ^ t * (m + 8) ^ 60 + 1) (2 ^ t * (m + 8) ^ 60 + 1) fun ω => check (active ω) (x ω) (z ω) (nb ω)
  exponent : ℕ
  exponent_le : exponent ≤ 2 ^ t * (Fintype.card α + Fintype.card β) * 2 ^ (𝒯.growth * n)
  value : ∀ Φ : 𝒯.Position n → (Slot → α → Bool) → (Slot → β → Bool) → ℤ,
    (𝒯.tiling fun v z nb =>
      ((position v).elim 1 fun x => Φ x (fun s i => z (slot s (.inl i))) fun s i => z (slot s (.inr i))) *
        check (position v).isSome (Nat.testBit ((position v).elim 0 Fin.val)) z nb) =
    (2 : ℝ) ^ exponent * (unif ((α → Bool) → β → Bool)).ex fun z => ∏ x, ∑ a, (Φ x a fun s => z (a s) : ℝ)

variable {α β Slot}

/-- The checker for messages that are strings of bits. -/
abbrev bitChecker (d : ℕ) := checker d (fun m : α ⊕ β → Bool => m ∘ .inl) (fun m => m ∘ .inr) wordKey

theorem abs_bitChecker (d x own other) : |bitChecker (α := α) (β := β) d x own other| ≤ 2 ^ Fintype.card β := by
  unfold bitChecker checker
  split_ifs <;> simp [one_le_pow₀]

/-- The checker is a test of bounded depth on the bits of the histories. -/
theorem shallow_bitChecker {Ω ι : Type} {cells : Ω → ι → ℕ} {m d k : ℕ} {x : Ω → ℕ → Bool}
    {own : Ω → History d (α ⊕ β → Bool)} {other : Ω → Fin (masks d).length → History d (α ⊕ β → Bool)}
    (layers : Fintype.card (Fin (masks d).length) ≤ m) (small : Fintype.card α + Fintype.card β ≤ m)
    (hx : ∀ k, EasyWord cells m (k + 1) x) (hown : ∀ k l, EasyWord cells m (k + 1) (own · l))
    (hother : ∀ k j l, EasyWord cells m (k + 1) (other · j l)) :
    Shallow cells m (k + 45) fun ω => bitChecker d (x ω) (own ω) (other ω) := by
  have hα : Fintype.card α ≤ m := by omega
  have hβ : Fintype.card β ≤ m := by omega
  have same (k l) : Easy cells m (k + 8) fun ω => other ω l (.last _) ∘ .inl = own ω (.last _) ∘ .inl :=
    EasyWord.eq hα (fun i => hother _ _ _ (.inl i)) fun i => hown _ _ (.inl i)
  refine .ite (.all layers fun l => EasyWord.eq (by simpa) (hown _ _) (.ite (.or ?_ ?_) (hother _ _ _) (hown _ _)))
    (.ite (.all layers fun l => .imp (same _ l) ?_)
      (.ite (.ex layers fun l => .and (hx _ _) (same _ l)) ?_ .const) .const) .const
  · exact .and (hx _ _) (EasyWord.lt hα (fun i => hown _ _ (.inl i)) fun i => hother _ _ _ (.inl i))
  · exact .and (.not (hx _ _)) (EasyWord.lt hα (fun i => hother _ _ _ (.inl i)) fun i => hown _ _ (.inl i))
  · exact EasyWord.eq hβ (fun i => hother _ _ _ (.inr i)) fun i => hown _ _ (.inr i)
  · exact .congr (.prod hβ fun _ => .const (c := 2)) fun _ => by simp

/-- The sorting network, with `2 ^ t` of its positions at each processor. -/
theorem sum_bitChecker {k t : ℕ} (used : Slot ↪ Fin (2 ^ t))
    (Φ : Fin (2 ^ k) → (Slot → α → Bool) → (Slot → β → Bool) → ℝ) :
    (∑ u : Fin (2 ^ k) → Fin (2 ^ t) → History (k + t) (α ⊕ β → Bool), ∏ x,
      Φ x (fun s => u x (used s) 0 ∘ .inl) (fun s => u x (used s) 0 ∘ .inr) *
      ∏ τ : Fin (2 ^ t), (bitChecker (k + t) (fun j => if j < t then Nat.testBit τ j else Nat.testBit x (j - t)) (u x τ)
        fun l => u (partner ((masks (k + t))[l] / 2 ^ t) x) (partner ((masks (k + t))[l] % 2 ^ t) τ) : ℝ)) =
    2 ^ ((Fintype.card β * 2 ^ t + Fintype.card α * (2 ^ t - Fintype.card Slot)) * 2 ^ k) *
      (unif ((α → Bool) → β → Bool)).ex fun z => ∏ x, ∑ a, Φ x a fun s => z (a s) := by
  obtain ⟨e, bits, moves⟩ := exists_slots k t
  replace moves (l : Fin (masks (k + t)).length) := moves (masks (k + t))[l] (lt_of_mem_masks _ (List.getElem_mem _))
  let regroup (A : Type) : (Fin (2 ^ (k + t)) → A) ≃ (Fin (2 ^ k) → Fin (2 ^ t) → A) :=
    (e.symm.arrowCongr (.refl A)).trans (.curry ..)
  refine Eq.trans (Eq.symm ?_) ((sum_checker (fun m : α ⊕ β → Bool => m ∘ .inl) (fun m => m ∘ .inr) wordKey_injective
    fun m => ∏ x, Φ x (fun s => m (e (x, used s)) ∘ .inl) fun s => m (e (x, used s)) ∘ .inr).trans ?_)
  · refine Fintype.sum_equiv (regroup _) _ _ fun u => ?_
    rw [prod_mul_distrib, ← e.prod_comp, Fintype.prod_prod_type]
    simp only [bits, moves]
    rfl
  · simp only [Law.pr_eq, ← Law.ex_const_mul, ← Law.ex_sum]
    refine Law.ex_congr _ fun z => ?_
    have := prod_congr (s₁ := univ) rfl fun x _ => sum_messages used z (Φ x)
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.prod_sum] at this
    rw [add_mul, pow_add (2 : ℝ), mul_assoc _ _ (∏ _, _), pow_mul (2 : ℝ) (Fintype.card α * _), ← this, mul_sum]
    refine Fintype.sum_equiv (regroup _) _ _ fun m => ?_
    have power : (Fintype.card (β → Bool) : ℝ) ^ 2 ^ (k + t) = 2 ^ (Fintype.card β * 2 ^ t * 2 ^ k) := by
      rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rw [← pow_mul]; congr 1; ring
    rw [power, mul_left_comm]
    refine congrArg _ ?_
    by_cases agree : ∀ p, z (m p ∘ .inl) = m p ∘ .inr
    · rw [ite_eq_left agree, mul_one]
      exact prod_congr rfl fun x _ => by split_ifs with h; exacts [rfl, absurd (fun τ => agree _) h]
    · obtain ⟨p, hp⟩ := e.surjective.exists.1 (not_forall.1 agree)
      rw [ite_eq_right agree, mul_zero]
      exact (prod_eq_zero (mem_univ p.1) (by split_ifs with h; exacts [absurd (h p.2) hp, rfl])).symm

/-! ## The sorting network, laid out on the tower -/

/-- A layout for the sorting network that has `2 ^ t` of its positions at each processor. -/
abbrev SortingLayout (n t : ℕ) : Type 1 :=
  𝒯.Layout n fun l : Fin (masks (𝒯.growth * n + t)).length => (masks (𝒯.growth * n + t))[l] / 2 ^ t

namespace SortingLayout

variable {𝒯} {n t m : ℕ} (L : 𝒯.SortingLayout n t)

/-- The numbers of registers, of layers and of generators are at most `m`. -/
structure Fits (m : ℕ) : Prop where
  registers : Fintype.card L.Register ≤ m
  layers : (masks (𝒯.growth * n + t)).length + 1 ≤ m
  generators : Fintype.card 𝒯.Gen ≤ m

variable (α β) in
/-- Each register of a token holds the histories of `2 ^ t` positions. -/
abbrev Token : Type := L.Register → Fin (2 ^ t) → History (𝒯.growth * n + t) (α ⊕ β → Bool)

/-- A vertex checks its copies. If it has a processor, whose position has the digits `x`, it also runs the checker for
each of its `2 ^ t` positions. -/
def check (active : Bool) (x : ℕ → Bool) (z : L.Token α β) (nb : 𝒯.Gen → L.Token α β) : ℤ :=
  ∏ τ : Fin (2 ^ t),
    if ∀ w g w', L.link w g w' = true → ∀ l, z w τ l = nb g w' τ l then
      if active = true then bitChecker _ (fun j => if j < t then Nat.testBit τ j else x (j - t)) (z L.home τ)
        fun l => z (L.port l) (partner ((masks (𝒯.growth * n + t))[l] % 2 ^ t) τ)
      else if ∀ l, z L.home τ l = fun _ => false then 1 else 0
    else 0

theorem abs_check (active x) (z : L.Token α β) (nb) : |L.check active x z nb| ≤ 2 ^ (Fintype.card β * 2 ^ t) := by
  rw [check, abs_prod, pow_mul]
  refine (prod_le_prod₀ (g := fun _ => 2 ^ Fintype.card β) (fun _ _ => abs_nonneg _) fun τ _ => ?_).trans (by simp)
  split_ifs
  exacts [abs_bitChecker _ _ _ _, by simp [one_le_pow₀], by simp, by simp]

/-- The check is a product of `2 ^ t` tests of bounded depth. -/
theorem cheap_check {Ω ι : Type} {cells : Ω → ι → ℕ} {active : Ω → Bool} {x : Ω → ℕ → Bool} {z : Ω → L.Token α β}
    {nb : Ω → 𝒯.Gen → L.Token α β} (fits : L.Fits m) (small : Fintype.card α + Fintype.card β ≤ m)
    (hactive : ∀ d, Easy cells m (d + 1) (active · = true)) (hx : ∀ d, EasyWord cells m (d + 1) x)
    (hz : ∀ d w τ l, EasyWord cells m (d + 1) (z · w τ l))
    (hnb : ∀ d g w τ l, EasyWord cells m (d + 1) (nb · g w τ l)) :
    Cheap cells (2 ^ t * (m + 8) ^ 60 + 1) (2 ^ t * (m + 8) ^ 60 + 1)
      fun ω => L.check (active ω) (x ω) (z ω) (nb ω) := by
  obtain ⟨registers, layers, generators⟩ := fits
  have hL : Fintype.card (Fin ((masks (𝒯.growth * n + t)).length + 1)) ≤ m := by rwa [Fintype.card_fin]
  have hM : Fintype.card (α ⊕ β) ≤ m := by simpa
  refine (Cheap.prod_univ fun τ => Shallow.cheap (n := m) (d := 60) ?_).mono (by simp) (by simp)
  refine .ite ?copies (.ite (hactive _) ?checker (.ite ?idle .const .const)) .const
  case copies =>
    exact .all registers fun w => .all generators fun g => .all registers fun w' =>
      .imp .const (.all hL fun l => EasyWord.eq hM (hz _ w τ l) (hnb _ g w' τ l))
  case idle => exact .all hL fun l => EasyWord.eq hM (hz _ L.home τ l) .const
  case checker =>
    refine shallow_bitChecker (by rw [Fintype.card_fin]; omega) small (fun k j => ?_) (fun k l => hz _ _ _ _)
      fun k j l => hz _ _ _ _
    by_cases hj : j < t
    · simp only [ite_eq_left hj]; exact .const
    · simp only [ite_eq_right hj]; exact hx _ _

/-- With the check, the reads in the slots `used` behave like reads from a uniformly random memory. -/
theorem tiling_check (used : Slot ↪ Fin (2 ^ t)) (Φ : 𝒯.Position n → (Slot → α → Bool) → (Slot → β → Bool) → ℤ) :
    (𝒯.tiling fun v (z : L.Token α β) nb =>
      ((L.position v).elim 1 fun x => Φ x (fun s => z L.home (used s) 0 ∘ .inl) fun s => z L.home (used s) 0 ∘ .inr) *
        L.check (L.position v).isSome (Nat.testBit ((L.position v).elim 0 Fin.val)) z nb) =
    (2 : ℝ) ^ ((Fintype.card β * 2 ^ t + Fintype.card α * (2 ^ t - Fintype.card Slot)) * 2 ^ (𝒯.growth * n)) *
      (unif ((α → Bool) → β → Bool)).ex fun z => ∏ x, ∑ a, (Φ x a fun s => z (a s) : ℝ) := by
  have network := L.tiling_eq _ (fun (_ : Fin (2 ^ t)) (_ : Fin _) (_ : α ⊕ β) => false) fun x own other =>
    Φ x (fun s => own (used s) 0 ∘ .inl) (fun s => own (used s) 0 ∘ .inr) * ∏ τ : Fin (2 ^ t),
      bitChecker (𝒯.growth * n + t) (fun j => if j < t then Nat.testBit τ j else Nat.testBit x (j - t)) (own τ)
        fun l => other l (partner ((masks (𝒯.growth * n + t))[l] % 2 ^ t) τ)
  refine Eq.trans (congrArg Int.cast (Eq.trans (congrArg 𝒯.tiling ?_) network)) ?_
  · funext v z nb
    rw [check, Fintype.prod_ite_zero, mul_ite, mul_zero]
    by_cases passed : ∀ w g w', L.link w g w' = true → z w = nb g w'
    · rw [ite_eq_left passed, ite_eq_left fun τ w g w' e l => by rw [passed w g w' e]]
      cases L.position v
      · simp [Fintype.prod_boole, funext_iff]
      · rfl
    · rw [ite_eq_right passed, ite_eq_right]
      exact fun h => passed fun w g w' e => funext fun τ => funext (h τ w g w' e)
  · simp only [Int.cast_sum, Int.cast_prod, Int.cast_mul]
    exact sum_bitChecker used fun x a c => Φ x a c

/-- Writing the tokens as strings of bits gives a memory. -/
theorem nonempty_memory (fits : L.Fits m) (used : Slot ↪ Fin (2 ^ t)) : Nonempty (𝒯.Memory α β Slot n t m) := by
  obtain ⟨bits, hbits⟩ : ∃ bits, bits = 2 ^ t * (Fintype.card α + Fintype.card β) *
    (Fintype.card L.Register * ((masks (𝒯.growth * n + t)).length + 1)) := ⟨_, rfl⟩
  have index : L.Register × Fin (2 ^ t) × Fin ((masks (𝒯.growth * n + t)).length + 1) × (α ⊕ β) ≃ Fin bits :=
    Fintype.equivFinOfCardEq (by simp only [hbits, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum]; ring)
  let decode : Bits bits ≃ L.Token α β :=
    ⟨fun z w τ l i => z (index (w, τ, l, i)), fun z j => let p := index.symm j; z p.1 p.2.1 p.2.2.1 p.2.2.2,
      fun z => by simp, fun z => by simp⟩
  exact ⟨{
    bits
    le_bits := hbits ▸ Nat.le_mul_of_pos_right _ (Nat.mul_pos (Fintype.card_pos_iff.2 ⟨L.home⟩) (Nat.succ_pos _))
    bits_le := by rw [hbits, sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul fits.registers fits.layers)
    position := L.position
    position_unique := L.position_unique
    slot s i := index (L.home, used s, 0, i)
    check active x z nb := L.check active x (decode z) fun g => decode (nb g)
    abs_check _ _ _ _ := L.abs_check ..
    cheap_check large small hactive hx hz hnb :=
      L.cheap_check ⟨fits.registers.trans large, fits.layers.trans large, fits.generators.trans large⟩ small hactive hx
        (fun d _ _ _ _ => hz d _) fun d g _ _ _ _ => hnb d g _
    exponent := (Fintype.card β * 2 ^ t + Fintype.card α * (2 ^ t - Fintype.card Slot)) * 2 ^ (𝒯.growth * n)
    exponent_le := Nat.mul_le_mul_right _ (by
      linarith [Nat.mul_le_mul_left (Fintype.card α) (Nat.sub_le (2 ^ t) (Fintype.card Slot))])
    value Φ := by rw [← L.tiling_check used Φ, ← 𝒯.tiling_equiv decode]; exact congrArg Int.cast rfl }⟩

end SortingLayout

/-- The sorting network has `O((n + t)²)` layers, and each needs `O(n)` registers. -/
theorem exists_sortingLayout : ∃ C : ℕ, ∀ n t, ∃ L : 𝒯.SortingLayout n t, L.Fits (C * (n + t + 1) ^ 3) := by
  obtain ⟨C, hC⟩ := 𝒯.exists_layout
  refine ⟨𝒯.growth ^ 2 * (C + 1) + 1 + Fintype.card 𝒯.Gen, fun n t => ?_⟩
  obtain ⟨L, registers⟩ :=
    hC n (Fin (masks (𝒯.growth * n + t)).length) (fun l => (masks (𝒯.growth * n + t))[l] / 2 ^ t) fun l => by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), ← pow_add]
      exact lt_of_mem_masks _ (List.getElem_mem _)
  rw [Fintype.card_fin] at registers
  have layers : (masks (𝒯.growth * n + t)).length ≤ (𝒯.growth * (n + t + 1)) ^ 2 :=
    (length_masks_le _).trans (Nat.pow_le_pow_left (by nlinarith only [𝒯.growth_pos]) 2)
  have product : (masks (𝒯.growth * n + t)).length * (C * (n + 1) + 1) ≤ 𝒯.growth ^ 2 * (C + 1) * (n + t + 1) ^ 3 :=
    (Nat.mul_le_mul layers (by nlinarith only [] : _ ≤ (C + 1) * (n + t + 1))).trans_eq (by ring)
  have one : 1 ≤ (n + t + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_le_mul_left (Fintype.card 𝒯.Gen) one
  have := Nat.le_mul_of_pos_right (masks (𝒯.growth * n + t)).length (Nat.add_one_pos (C * (n + 1)))
  rw [add_mul, add_mul]
  exact ⟨L, by omega, by omega, by omega⟩

/-- **Every graph of the tower has a shared memory,** whose overhead is polynomial in `n` and `t`. -/
theorem exists_memory : ∃ C : ℕ, ∀ (α β Slot : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype Slot] [DecidableEq Slot] (n t : ℕ), Fintype.card Slot ≤ 2 ^ t →
      Nonempty (𝒯.Memory α β Slot n t (C * (n + t + 1) ^ 3)) := by
  obtain ⟨C, hC⟩ := 𝒯.exists_sortingLayout
  refine ⟨C, fun α β Slot _ _ _ _ _ _ n t few => ?_⟩
  obtain ⟨used⟩ : Nonempty (Slot ↪ Fin (2 ^ t)) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨L, fits⟩ := hC n t
  exact L.nonempty_memory fits used

end ThresholdCircuits.Tower
