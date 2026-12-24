import ThresholdCircuits.Statements
import Shared.Complexity.Boolean.GateSets
import Shared.LinearAlgebra.Growth

/-!
# Textbook facts about the communication classes

A quantifier over `ℓ` bits is a gate with `2 ^ ℓ` arguments, so the polynomial hierarchy consists of the problems with
small circuits of constant depth. A parity of `2 ^ d` conditions is a tree of depth `O(d)`, so ⊕P lies in polynomial
space. Inner product is the parity of `n` rectangles.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Complexity Shared

variable {n ℓ k s h : ℕ} {α : Type} {P P' : Bits n → Bits n → Prop} {Q : α → Bits n → Bits n → Prop}
  {f : Bits n → Bits n → Bool}

/-! ## Rules for quantifiers -/

namespace HasQuantifiers

theorem congr (h : HasQuantifiers ℓ k P) (e : ∀ x y, P' x y ↔ P x y) : HasQuantifiers ℓ k P' :=
  (funext fun x => funext fun y => propext (e x y) : P' = P) ▸ h

theorem alice (A : Bits n → Prop) : HasQuantifiers ℓ k fun x _ => A x := by
  induction k generalizing A with
  | zero => exact ⟨A, fun _ => False, by simp⟩
  | succ k ih => exact ⟨_, fun _ => ih (¬A ·), by simp⟩

theorem bob (B : Bits n → Prop) : HasQuantifiers ℓ k fun _ y => B y := by
  induction k generalizing B with
  | zero => exact ⟨fun _ => False, B, by simp⟩
  | succ k ih => exact ⟨_, fun _ => ih (¬B ·), by simp⟩

theorem not (h : HasQuantifiers ℓ k P) : HasQuantifiers ℓ (k + 1) fun x y => ¬P x y := ⟨_, fun _ => h, by simp⟩

/-- A quantifier may range over any set of at most `2 ^ ℓ` elements. -/
theorem exists_not {S : Finset α} (few : #S ≤ 2 ^ ℓ) (h : ∀ a ∈ S, HasQuantifiers ℓ k (Q a)) :
    HasQuantifiers ℓ (k + 1) fun x y => ∃ a ∈ S, ¬Q a x y := by
  obtain rfl | ⟨a, ha⟩ := S.eq_empty_or_nonempty
  · exact (alice fun _ => False).congr (by simp)
  have : Nonempty S := ⟨⟨a, ha⟩⟩
  obtain ⟨code⟩ : Nonempty (S ↪ Bits ℓ) := Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨decode, inverse⟩ : ∃ decode : Bits ℓ → S, ∀ a, decode (code a) = a := code.injective.hasLeftInverse
  exact ⟨fun u => Q (decode u), fun u => h _ (decode u).2, fun x y =>
    ⟨fun ⟨a, ha, no⟩ => ⟨code ⟨a, ha⟩, by simpa only [inverse]⟩, fun ⟨u, no⟩ => ⟨_, (decode u).2, no⟩⟩⟩

/-- Each level of the hierarchy is contained in the next. -/
theorem succ (h : HasQuantifiers (ℓ + 1) k P) : HasQuantifiers (ℓ + 1) (k + 1) P := by
  induction k generalizing P with
  | zero =>
    obtain ⟨A, B, e⟩ := h
    refine ⟨fun u x y => u 0 ∧ ¬A x ∨ ¬u 0 ∧ ¬B y, fun u => ⟨_, _, fun _ _ => .rfl⟩, fun x y => (e x y).trans ⟨?_, ?_⟩⟩
    · rintro (yes | yes)
      exacts [⟨fun _ => true, by simpa⟩, ⟨fun _ => false, by simpa⟩]
    · rintro ⟨u, no⟩
      cases hu : u 0 <;> simp_all
  | succ k ih =>
    obtain ⟨Q, inner, e⟩ := h
    exact ⟨Q, fun u => ih (inner u), e⟩

end HasQuantifiers

/-- Both `P` and its negation can be written with `k` quantifiers over `ℓ + 1` bits. -/
structure InDelta (ℓ k : ℕ) (P : Bits n → Bits n → Prop) : Prop where
  yes : HasQuantifiers (ℓ + 1) k P
  no : HasQuantifiers (ℓ + 1) k fun x y => ¬P x y

namespace InDelta

theorem congr (h : InDelta ℓ k P) (e : ∀ x y, P' x y ↔ P x y) : InDelta ℓ k P' :=
  ⟨h.yes.congr e, h.no.congr fun x y => not_congr (e x y)⟩

theorem alice (A : Bits n → Prop) : InDelta ℓ k fun x _ => A x := ⟨.alice _, .alice _⟩

theorem bob (B : Bits n → Prop) : InDelta ℓ k fun _ y => B y := ⟨.bob _, .bob _⟩

theorem not (h : InDelta ℓ k P) : InDelta ℓ k fun x y => ¬P x y := ⟨h.no, h.yes.congr (by simp)⟩

/-- An AND gate costs two quantifiers. -/
theorem all {S : Finset α} (few : #S ≤ 2 ^ (ℓ + 1)) (h : ∀ a ∈ S, InDelta ℓ k (Q a)) :
    InDelta ℓ (k + 2) fun x y => ∀ a ∈ S, Q a x y :=
  have fails := HasQuantifiers.exists_not few fun a ha => (h a ha).yes
  ⟨fails.not.congr (by simp), fails.succ.congr (by simp)⟩

theorem and (h : InDelta ℓ k P) (h' : InDelta ℓ k P') : InDelta ℓ (k + 2) fun x y => P x y ∧ P' x y := by
  have few : #(univ : Finset Bool) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right two_pos (Nat.le_add_left 1 ℓ)
  exact (all (Q := fun b => bif b then P' else P) few fun b _ => by cases b <;> assumption).congr (by simp)

/-- The parity of `2 ^ d` conditions, by halving. -/
theorem odd [∀ a x y, Decidable (Q a x y)] (h : ∀ a, InDelta ℓ k (Q a)) (d : ℕ) {S : Finset α} (few : #S ≤ 2 ^ d) :
    InDelta ℓ (k + 4 * d) fun x y => Odd #{a ∈ S | Q a x y} := by
  classical
  induction d generalizing S with
  | zero =>
    obtain rfl | nonempty := S.eq_empty_or_nonempty
    · exact (alice fun _ => False).congr (by simp)
    obtain ⟨a, rfl⟩ := card_eq_one.1 (le_antisymm few nonempty.card_pos)
    exact (h a).congr fun x y => by by_cases holds : Q a x y <;> simp [filter_singleton, holds]
  | succ d ih =>
    obtain ⟨T, sub, half⟩ := exists_subset_card_eq (Nat.div_le_self #S 2)
    have sizes := card_sdiff_add_card_eq_card sub
    have left := ih (S := S \ T) (by omega)
    have right := ih (S := T) (by omega)
    refine ((left.and right).not.and (left.not.and right.not).not).congr fun x y => ?_
    rw [card_filter, ← sum_sdiff sub, ← card_filter, ← card_filter]
    simp only [Nat.odd_iff]
    omega

end InDelta

/-! ## Quantifiers and circuits -/

/-- A circuit unfolds into quantifiers, since a gate has at most `2 (3 s + 2)` different arguments. -/
theorem HasCircuitAfterPreprocessing.inDelta (circuit : HasCircuitAfterPreprocessing f s h) (room : 3 * s + 2 ≤ 2 ^ ℓ) :
    InDelta ℓ (2 * h) fun x y => f x y := by
  classical
  obtain ⟨alice, bob, g, circuit, computes⟩ := circuit
  obtain ⟨gates, few, network⟩ := inSizeDepth_iff_network.1 circuit
  let wires := gates ∪ univ.image (Sum.elim (fun (i : Fin s ⊕ Fin s) z => z i) fun (b : Bool) _ => b)
  have card_wires : #wires ≤ 2 ^ ℓ :=
    (card_union_le ..).trans ((Nat.add_le_add few card_image_le).trans (by simp; omega))
  have mem_wires {d g} : InNetwork .andOr ↑gates d g → g ∈ wires
    | .input _ i => mem_union_right _ (mem_image.2 ⟨.inl i, mem_univ _, rfl⟩)
    | .const _ b => mem_union_right _ (mem_image.2 ⟨.inr b, mem_univ _, rfl⟩)
    | .gate _ _ mem => mem_union_left _ mem
  simp only [computes]
  clear computes circuit
  induction network with
  | input _ i =>
    rcases i with i | i
    exacts [.alice (alice · i), .bob (bob · i)]
  | const _ b => exact .alice fun _ => b
  | @gate d gate arg kind below _ ih =>
    obtain ⟨wanted, negated, value⟩ := GateSet.andOr_iff.1 kind
    have few : #(univ.image fun a => (arg a, wanted a)) ≤ 2 ^ (ℓ + 1) :=
      calc _ ≤ #(wires ×ˢ (univ : Finset Bool)) :=
            card_le_card (image_subset_iff.2 fun a _ => mem_product.2 ⟨mem_wires (below a), mem_univ _⟩)
        _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_right 2 card_wires
    have all := InDelta.all (k := 2 * d) (Q := fun p x y => p.1 (Sum.elim (alice x) (bob y)) = p.2) few fun p hp => by
      obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      cases wanted a
      exacts [(ih a).not.congr (by simp), ih a]
    cases negated
    exacts [all.congr (by simp [value, forall_mem_image, -Prod.forall]),
      all.not.congr (by simp [value, forall_mem_image, -Prod.forall])]

/-- The bits that Alice and Bob compute may have any names. -/
theorem HasCircuitAfterPreprocessing.of_card_le [Fintype α] (alice bob : Bits n → α → Bool) {g}
    (few : Fintype.card α ≤ s) (circuit : InSizeDepth .andOr g s h)
    (computes : ∀ x y, f x y = g (Sum.elim (alice x) (bob y))) : HasCircuitAfterPreprocessing f s h := by
  obtain ⟨e⟩ : Nonempty (α ↪ Fin s) := Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨fun x => Function.extend e (alice x) default, fun y => Function.extend e (bob y) default, _,
    circuit.rename (Sum.map e e), fun x y => (computes x y).trans (congrArg g (funext ?_))⟩
  rintro (i | i)
  exacts [(e.injective.extend_apply (alice x) _ i).symm, (e.injective.extend_apply (bob y) _ i).symm]

/-- Each quantifier becomes a level of gates. -/
theorem HasQuantifiers.circuit (h : HasQuantifiers ℓ k fun x y => f x y) :
    HasCircuitAfterPreprocessing f ((2 ^ ℓ + 1) ^ k) (k + 1) := by
  classical
  induction k generalizing f with
  | zero =>
    obtain ⟨A, B, e⟩ := h
    exact .of_card_le (α := Unit) (fun x _ => A x) (fun y _ => B y) le_rfl (inSizeDepth_exists fun _ => true)
      fun x y => Bool.eq_iff_iff.2 (by simpa using e x y)
  | succ k ih =>
    obtain ⟨Q, inner, e⟩ := h
    choose alice bob g circuit computes using fun u => ih (f := fun x y => Q u x y) ((inner u).congr (by simp))
    have below := MapInSizeDepth.pi fun u => (circuit u).rename (Sum.map (u, ·) (u, ·))
    refine .of_card_le (fun x p => alice p.1 x p.2) (fun y p => bob p.1 y p.2) ?_
      (((inSizeDepth_exists fun _ => false).comp below).mono ?_ le_rfl) fun x y => Bool.eq_iff_iff.2 ?_
    · simp [pow_succ', add_mul]
    · simpa [pow_succ', add_mul] using Nat.one_le_pow' k (2 ^ ℓ)
    · rw [decide_eq_true_eq]
      refine (e x y).trans (exists_congr fun u => ?_)
      rw [← decide_eq_false_iff_not]
      exact Eq.congr_left ((computes u x y).trans (congrArg (g u) (funext (by rintro (i | i) <;> rfl))))

namespace LowerBounds

theorem hierarchyIsConstantDepth : HierarchyIsConstantDepth := fun _ =>
  ⟨fun ⟨ℓ, k, small, h⟩ => ⟨fun n => (2 ^ ℓ n + 1) ^ k, k + 1, by fun_prop, fun n => (h n).circuit⟩,
    fun ⟨s, h, small, circuit⟩ => ⟨fun n => Nat.clog 2 (3 * s n + 2) + 1, 2 * h, by fun_prop,
      fun n => ((circuit n).inDelta (Nat.le_pow_clog one_lt_two _)).yes⟩⟩

/-! ## The inclusions -/

theorem PHcc_subset_PSPACEcc : PHcc ⊆ PSPACEcc := fun _ ⟨ℓ, k, small, h⟩ => ⟨ℓ, _, small, .const k, h⟩

theorem ParityPcc_subset_PSPACEcc : ParityPcc ⊆ PSPACEcc := by
  rintro f ⟨s, small, parity⟩
  refine ⟨fun _ => 1, fun n => 2 + 4 * Nat.clog 2 (s n), .const 1, by fun_prop, fun n => ?_⟩
  obtain ⟨A, B, e⟩ := parity n
  have rectangle (i) : InDelta 0 2 fun x y => x ∈ A i ∧ y ∈ B i := .and (.alice _) (.bob _)
  exact (InDelta.odd rectangle _ (by simpa using Nat.le_pow_clog one_lt_two (s n))).yes.congr e

theorem innerProduct_mem_ParityPcc : @innerProduct ∈ ParityPcc :=
  ⟨_, .id, fun _ => ⟨fun i => {x | x i}, fun i => {y | y i}, fun x y => by simp [innerProduct, Nat.odd_iff]⟩⟩

end LowerBounds

end ThresholdCircuits
