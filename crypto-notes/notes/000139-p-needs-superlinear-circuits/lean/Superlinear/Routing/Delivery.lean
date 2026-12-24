import Superlinear.Routing.Envelopes
import Superlinear.Routing.Transport

/-! # Delivering most words of one array (Lemma 17.7, before Step 3)

A position consists of a cell in `Γ` and an index of `n` bits. Three hops take the words to the cells that their labels
name, and one more pass delivers them within the cells. The exceptional words and those that overflow are handed back as
letters. -/

noncomputable section
namespace Superlinear.Recursion
open Complexity Finset
set_option synthInstance.maxSize 4096
variable {O : Oracle} {Γ Ξ Υ ι A J S ω : Type} [Fintype J] [Fintype S] {N n κ w v : ℕ} {ε : ℝ}

/-! ## Partial deliveries -/

section
variable [DecidableEq A] {label : A → A} {word received : A → Word v} {left : J → Letter A v}

/-- Each position `i` has sent `word i` to the position `label i`. Some words are in the array `received`, and others
are still among the letters `left`. -/
structure PartialDelivery (label : A → A) (word received : A → Word v) (left : J → Letter A v) : Prop where
  /-- Nothing has come or will come to a position unless some label names it. -/
  sound : ∀ p, received p ≠ bin v 0 ∨ inbox left p ≠ 0 → ∃ i, label i = p
  /-- If the labels are distinct, every word has arrived, or else its destination is empty and the word is waiting. -/
  complete : Function.Injective label → ∀ i,
    received (label i) = word i ∨ received (label i) = bin v 0 ∧ inbox left (label i) = num (word i)

/-- If no letter is left, the delivery is complete. -/
theorem PartialDelivery.full (h : PartialDelivery label word received left) (empty : numItems left = 0) :
    FullDelivery label word received where
  sound p filled := h.sound p (.inl filled)
  complete distinct i := (h.complete distinct i).elim id fun ⟨blank, waiting⟩ => by
    rw [blank, ← Complexity.bin_num (word i), ← waiting, inbox, total_of_no_items empty]

/-- The letters have been divided into two lists, and the first list is delivered. -/
theorem PartialDelivery.of_totals [Fintype A] {arrived : S → Letter A v}
    (no_copies : ∀ ψ, total arrived ψ + total left ψ ≤ ∑ i, ψ (label i, word i))
    (no_loss : Function.Injective label → ∀ ψ, total arrived ψ + total left ψ = ∑ i, ψ (label i, word i)) :
    PartialDelivery label word (fun p => bin v (inbox arrived p)) left where
  sound p filled := by
    by_contra nobody
    have empty : inbox arrived p + inbox left p ≤ 0 :=
      (no_copies _).trans_eq (sum_eq_zero fun i _ => ite_eq_right fun same => nobody ⟨i, same⟩)
    exact filled.elim (fun h => h (congrArg _ (by omega))) (by omega)
  complete distinct i := by
    -- Exactly one letter has this destination, so one of the two lists has none.
    have one (f : Word v → ℕ) : total arrived (fun a => if a.1 = label i then f a.2 else 0) +
        total left (fun a => if a.1 = label i then f a.2 else 0) = f (word i) := by
      simp [no_loss distinct, distinct.eq_iff]
    have words : inbox arrived (label i) + inbox left (label i) = num (word i) := one num
    have letters := one fun _ => 1
    have empty {I : Type} [Fintype I] (x : I → Letter A v) (h : total x (fun a => if a.1 = label i then 1 else 0) = 0) :
        inbox x (label i) = 0 :=
      total_eq_zero.2 fun j present => ite_eq_right (by simpa using total_eq_zero.1 h j present)
    rcases Nat.eq_zero_or_pos (total left fun a => if a.1 = label i then 1 else 0) with none | some
    · exact .inl (by rw [← Complexity.bin_num (word i), ← words, empty left none, add_zero])
    · have none := empty arrived (by omega)
      exact .inr ⟨congrArg _ none, by omega⟩

end

/-! ## The input -/

/-- The input of Lemma 17.7. Each position in `ι` has an exception bit, a direction in `Ξ`, a label in `A` and a word in
`ω`. -/
abbrev RoutingInput (ι Ξ A ω : Type) : Type := (ι → Bool) × (ι → Ξ) × (ι → A) × (ι → ω)

/-- The items that make the hops. Each consists of a direction, a label and a word. -/
def travelers : RoutingInput ι Ξ A ω → ι → Bool × Ξ × A × ω
  | (exceptional, direction, label, word), i => (decide ¬exceptional i, direction i, label i, word i)

/-- The exceptional items, as letters. -/
def exceptionalLetters : RoutingInput ι Ξ A (Word v) → ι → Letter A v
  | (exceptional, _, label, word), i => (exceptional i, label i, word i)

variable [Fintype Γ] [DecidableEq Γ]

/-- One pass delivers letters that are already in the cells of their destinations. -/
theorem deliver_in_cells [Strings Γ] (M : Multiprefix O N (n + 2) κ w) (wide : w ≤ v) :
    ComputesOn O N (fun x : Γ × Word (n + 1) → Letter (Γ × Word n) v => ∀ i, (x i).1 → (x i).2.1.1 = i.1)
      (fun x p => bin v (inbox x p)) (50 * (κ * (Fintype.card Γ * 2 ^ n) * v)) := by
  have room := Nat.pow_add 2 n 2
  have oneCell := M.deliver (ι := Word (n + 1)) (ι' := Word n) (K := Word n) (wide := wide)
  -- Only the index within the cell serves as the key.
  have inboxes := (oneCell.each Γ).on
    (fun x : Γ × Word (n + 1) → Letter (Γ × Word n) v => ∀ i, (x i).1 → (x i).2.1.1 = i.1)
    fun x u => (mapItems (fun ((_, index), word) => (index, word)) fun s => x (u, s), fun index => index)
  have program := inboxes.map fun (_, received) (p : Γ × Word n) => received p.1 p.2
  refine program.finish (fun x home => funext fun p => congrArg (bin v) ?value) ?cost
  case value =>
    refine ((Fintype.sum_prod_type _).trans (Fintype.sum_eq_single p.1 fun u other => ?_)).trans ?_
    · exact sum_eq_zero fun s _ => ite_eq_right_iff.2 fun present =>
        ite_eq_right fun same => other ((home _ present).symm.trans (congrArg Prod.fst same))
    · refine sum_congr rfl fun s _ => ite_congr rfl (fun present => if_congr ?_ rfl rfl) fun _ => rfl
      exact Prod.ext_iff.trans (and_iff_right (home _ present))
  case cost =>
    lengths
    rw [room]
    linarith [M.units wide (Fintype.card Γ * 2 ^ n), Nat.mul_pos (Fintype.card_pos (α := Γ)) (Nat.two_pow_pos n)]

variable [AddCommGroup Γ]

/-- The paper's promise for one array: the label of an item that is not exceptional lies one step away, in its
direction. -/
def OneStepAway (step : Ξ → Γ) : RoutingInput (Γ × Word n) Ξ (Γ × Word n) ω → Prop
  | (exceptional, direction, label, _) => ∀ i, ¬exceptional i → (label i).1 = i.1 + step (direction i)

/-! ## After the hops -/

section
variable {step : Ξ → Γ} {x : RoutingInput (Γ × Word n) Ξ (Γ × Word n) (Word v)}
  {arrived : Γ × S → Bool × Ξ × (Γ × Word n) × Word v} {left : J → Bool × Ξ × (Γ × Word n) × Word v}

/-- Every item that has arrived is in the cell that its label names. -/
theorem Transports.at_home (h : Transports (fun u a => u + step a.1) (2 ^ n) (travelers x) arrived left)
    (promise : OneStepAway step x) (i : Γ × S) (present : (arrived i).1) : (arrived i).2.2.1.1 = i.1 := by
  have noneAstray : cellTotal arrived (fun u (_, label, _) => if label.1 = u then 0 else 1) ≤ 0 :=
    (h.home _).trans_eq <| sum_eq_zero fun j _ => ite_eq_right_iff.2 fun travels =>
      ite_eq_left (promise j (of_decide_eq_true travels))
  simpa [present] using sum_eq_zero_iff.1 (Nat.le_zero.1 noneAstray) i (mem_univ i)

/-- Delivering the items that have arrived is a partial delivery. The overflowing and the exceptional items remain. -/
theorem Transports.partialDelivery {exceptional direction label word}
    (h : Transports (fun u a => u + step a.1) (2 ^ n) (travelers (exceptional, direction, label, word)) arrived left)
    (promise : OneStepAway step (exceptional, direction, label, word)) :
    PartialDelivery label word (fun p => bin v (inbox (mapItems Prod.snd arrived) p))
      (Sum.elim (mapItems Prod.snd left) (exceptionalLetters (exceptional, direction, label, word))) := by
  -- Every item either travels or is exceptional.
  have everyItem (ψ : (Γ × Word n) × Word v → ℕ) : ∑ i, ψ (label i, word i) =
      total (travelers (exceptional, direction, label, word)) (fun a => ψ a.2) +
        total (exceptionalLetters (exceptional, direction, label, word)) ψ := by
    refine (sum_congr rfl fun i _ => ?_).trans sum_add_distrib
    by_cases h : exceptional i <;> simp [travelers, exceptionalLetters, h]
  refine .of_totals (fun ψ => ?_) fun distinct ψ => ?_ <;> rw [total_sumElim, ← add_assoc, everyItem]
  · exact Nat.add_le_add_right (h.no_copies fun a => ψ a.2) _
  -- The items for one cell have labels with distinct indices, so they are at most `2 ^ n`.
  refine congrArg (· + _) (h.no_loss (fun u => ?_) fun a => ψ a.2)
  refine (numWith_le_card _ (fun i => (label i).2) fun i j hi hj same => distinct (Prod.ext ?_ same)).trans_eq
    (card_word n)
  exact ((promise i (of_decide_eq_true hi.1)).trans hi.2).trans ((promise j (of_decide_eq_true hj.1)).trans hj.2).symm

end

/-! ## The program -/

variable [AddCommGroup Ξ] [Strings Γ] [Strings Ξ] [Strings Υ] [LinearBits Ξ] [Fintype Ξ] [Fintype Υ] [DecidableEq Ξ]
  [DecidableEq Υ]

/-- **Lemma 17.7 for one array, without Step 3.** A constant number of passes delivers all words but the exceptional
ones and a fraction `ε * |Ξ|`. The program returns the array of the words that it has delivered, and the list of the
others. -/
theorem exists_partial_routing (M : Multiprefix O N (n + 2) κ w) (D : Directions Γ Ξ Υ ε)
    (few : 2 * len Ξ + len Υ ≤ n) (wide : w ≤ v) (addresses : len Γ ≤ v) :
    ∃ route : RoutingInput (Γ × Word n) Ξ (Γ × Word n) (Word v) →
        (Γ × Word n → Word v) × (Γ × Word (n + 1) ⊕ Γ × Word n → Letter (Γ × Word n) v),
      ComputesOn O N (OneStepAway D.step) route (3000 * (κ * (Fintype.card Γ * 2 ^ n) * v)) ∧
      ∀ exceptional direction label word, OneStepAway D.step (exceptional, direction, label, word) →
        let result := route (exceptional, direction, label, word)
        PartialDelivery label word result.1 result.2 ∧ (numItems result.2 : ℝ) ≤
          ε * Fintype.card Ξ * (Fintype.card Γ * (2 ^ n : ℕ)) + (univ.filter fun i => exceptional i).card := by
  have short : 2 * n + 5 ≤ v := by have := M.wide; omega
  -- An item with its direction, its label and its route takes up three words.
  obtain ⟨arrived, left, hops, transports⟩ := exists_transport (v := 3 * v) M D
    (Circ.fst (Circ.id (α := Ξ × (Γ × Word n) × Word v))) few (by lengths; omega) (by omega)
  have afterHops := hops.on (s := Fintype.card Γ * 2 ^ n) (OneStepAway D.step) travelers
    (circuit := by unfold travelers; gates)
  -- Deliver the letters that have arrived, and pass on the others.
  have lastPass := ((deliver_in_cells (Γ := Γ) M wide).on _
    (Prod.fst (β := Γ × Word (n + 1) ⊕ Γ × Word n → Letter (Γ × Word n) v)) fun _ home => home).map
    fun ((_, undelivered), received) => (received, undelivered)
  have program := afterHops.call (s := 0) lastPass
    (fun (x, arrived, left) => (mapItems Prod.snd arrived, Sum.elim (mapItems Prod.snd left) (exceptionalLetters x)))
    (fun x promise => (transports _).1.at_home promise) (by unfold exceptionalLetters; gates)
  refine ⟨_, program.le ?cost, fun exceptional direction label word promise =>
    ⟨(transports _).1.partialDelivery promise, ?undelivered⟩⟩
  case undelivered =>
    have exceptions := numItems_eq_card (exceptionalLetters (exceptional, direction, label, word))
    refine (congrArg Nat.cast ((total_sumElim _ _ _).trans (congrArg _ exceptions))).trans_le ?_
    rw [Nat.cast_add]
    exact add_le_add (transports _).2 le_rfl
  case cost =>
    have item : len Γ + n + 1 ≤ 2 * v := by omega
    lengths
    rw [Nat.pow_succ]
    linarith [M.units wide (Fintype.card Γ * 2 ^ n), Nat.mul_le_mul_left (Fintype.card Γ * 2 ^ n) item,
      Nat.mul_pos (Fintype.card_pos (α := Γ)) (Nat.two_pow_pos n)]

end Superlinear.Recursion
