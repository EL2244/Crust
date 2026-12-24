import Shared.Complexity.PolyTime

/-!
# Bipartite matching in polynomial time

The left vertices bid for the right ones. The price of a right vertex is the number of bids on it, and the latest bidder
holds it. A left vertex that holds nothing bids for its cheapest neighbour. If all left vertices can be matched, no
price exceeds their number, so the bidding soon stops, and then every left vertex holds something.
-/

noncomputable section

namespace BraidConjugacy.Auction

open Complexity Finset

variable {α β : Type} [DecidableEq α] [DecidableEq β] {E bids : List (α × β)} {e e' : α × β} {m : α → β}

/-- The number of bids on `b`. -/
def price (bids : List (α × β)) (b : β) : ℕ := bids.countP (·.2 = b)

/-- `e` is the latest bid on its right vertex. The bids are listed latest first. -/
def Holds (bids : List (α × β)) (e : α × β) : Prop := bids.find? (·.2 = e.2) = some e

instance : Decidable (Holds bids e) := inferInstanceAs (Decidable (_ = _))

/-- The next bid, if there is one. -/
def nextBid (E bids : List (α × β)) : Option (α × β) :=
  E.find? fun e => ∀ e' ∈ E, e'.1 = e.1 → ¬ Holds bids e' ∧ price bids e.2 ≤ price bids e'.2

/-- The bids after `k` rounds. -/
def history (E : List (α × β)) (k : ℕ) : List (α × β) := (fun bids => (nextBid E bids).toList ++ bids)^[k] []

/-- A matching of all left vertices within the edges `E`, if there is one. -/
def matching (E : List (α × β)) : List (α × β) := E.filter fun e => Holds (history E (E.length * E.length + 1)) e

theorem history_succ (k : ℕ) : history E (k + 1) = (nextBid E (history E k)).toList ++ history E k :=
  Function.iterate_succ_apply' ..

omit [DecidableEq α] in
theorem holds_cons : Holds (e' :: bids) e ↔ e' = e ∨ e'.2 ≠ e.2 ∧ Holds bids e := by
  by_cases h : e'.2 = e.2
  · simp [Holds, h]
  · simp [Holds, h, show e' ≠ e from fun eq => h (eq ▸ rfl)]

omit [DecidableEq α] in
theorem price_cons (b : β) : price (e :: bids) b = price bids b + if e.2 = b then 1 else 0 := by
  simp [price, List.countP_cons]

/-- Nobody holds two things, and what a bidder holds is nearly its cheapest neighbour. -/
structure Fair (E bids : List (α × β)) : Prop where
  subset : ∀ e ∈ bids, e ∈ E
  single : ∀ e e', Holds bids e → Holds bids e' → e.1 = e'.1 → e = e'
  cheap : ∀ e, Holds bids e → ∀ e' ∈ E, e'.1 = e.1 → price bids e.2 ≤ price bids e'.2 + 1

/-- The auction stays fair, and each round brings a new bid until there is none to be made. -/
theorem fair_history (E : List (α × β)) (k : ℕ) : Fair E (history E k) ∧ (history E k).length ≤ k ∧
    ((history E k).length < k → nextBid E (history E k) = none) := by
  induction k with
  | zero => exact ⟨⟨by simp [history], by simp [history, Holds], by simp [history, Holds]⟩, le_rfl, by simp⟩
  | succ k ih =>
    rw [history_succ]
    generalize history E k = bids at ih
    obtain ⟨fair, le, stuck⟩ := ih
    cases found : nextBid E bids with
    | none => exact ⟨fair, Nat.le_succ_of_le le, fun _ => found⟩
    | some e =>
      have new := of_decide_eq_true (List.find?_some found :)
      have free (x) (h : Holds bids x) : x.1 ≠ e.1 := fun eq =>
        (new x (fair.subset x (List.mem_of_find?_eq_some h)) eq).1 h
      refine ⟨⟨List.forall_mem_cons.2 ⟨List.mem_of_find?_eq_some found, fair.subset⟩, fun x y hx hy eq => ?_,
        fun x hx y hy eq => ?_⟩, Nat.succ_le_succ le, fun lt => by simp [stuck (Nat.lt_of_succ_lt_succ lt)] at found⟩
      · rcases holds_cons.1 hx with rfl | ⟨-, hx⟩ <;> rcases holds_cons.1 hy with rfl | ⟨-, hy⟩
        exacts [rfl, (free y hy eq.symm).elim, (free x hx eq).elim, fair.single x y hx hy eq]
      · show price (e :: bids) x.2 ≤ price (e :: bids) y.2 + 1
        rw [price_cons, price_cons]
        rcases holds_cons.1 hx with rfl | ⟨ne, hx⟩
        · have := (new y hy eq).2; rw [ite_eq_left rfl]; omega
        · have := fair.cheap x hx y hy eq; rw [ite_eq_right ne]; omega

/-- The partner of a free bidder, in a matching `m`, is cheap. Go on to the partner of its holder, and so on: the price
falls by at most one at each step, and reaches zero. -/
theorem Fair.price_lt (fair : Fair E bids) (S : Finset α) (edge : ∀ a ∈ S, (a, m a) ∈ E) (inj : Set.InjOn m S) {a : α}
    (ha : a ∈ S) (held : ∀ s ∈ S, ∀ x, Holds bids (x, m s) → x ∈ S.erase a) : price bids (m a) < #S := by
  induction S using Finset.strongInduction generalizing a with | H S ih => ?_
  rw [← card_erase_add_one ha]
  cases found : bids.find? (·.2 = m a) with
  | none => rw [price, List.countP_eq_zero.2 (List.find?_eq_none.1 found)]; omega
  | some e =>
    obtain ⟨x, b⟩ := e
    obtain rfl : b = m a := by simpa using List.find?_some found
    have hx := held a ha x found
    have := fair.cheap (x, m a) found _ (edge x (mem_of_mem_erase hx)) rfl
    have := ih _ (erase_ssubset ha) (fun s h => edge s (mem_of_mem_erase h)) (inj.mono (erase_subset a S)) hx
      fun s hs y hy => mem_erase.2 ⟨fun eq => (mem_erase.1 hs).1 <| inj (mem_of_mem_erase hs) ha <|
        congrArg Prod.snd (fair.single _ (x, m a) hy found eq), held s (mem_of_mem_erase hs) y hy⟩
    dsimp only at *
    omega

section
variable (edge : ∀ e ∈ E, (e.1, m e.1) ∈ E) (inj : ∀ e ∈ E, ∀ e' ∈ E, m e.1 = m e'.1 → e.1 = e'.1)
include edge inj

theorem price_history_le (k : ℕ) (b : β) : price (history E k) b ≤ E.length := by
  induction k with
  | zero => simp [history, price]
  | succ k ih =>
    have fair := (fair_history E k).1
    rw [history_succ]
    cases found : nextBid E (history E k) with
    | none => exact ih
    | some e =>
      have new := of_decide_eq_true (List.find?_some found :)
      have mem := List.mem_of_find?_eq_some found
      have left {x} (h : x ∈ E) : x.1 ∈ E.toFinset.image (·.1) := mem_image_of_mem _ (List.mem_toFinset.2 h)
      have lt := fair.price_lt (m := m) (E.toFinset.image (·.1))
        (forall_mem_image.2 fun x h => edge x (List.mem_toFinset.1 h))
        (forall_mem_image.2 fun x h => forall_mem_image.2 fun y h' =>
          inj x (List.mem_toFinset.1 h) y (List.mem_toFinset.1 h'))
        (left mem) fun s _ x h =>
          have hx := fair.subset _ (List.mem_of_find?_eq_some h)
          mem_erase.2 ⟨fun eq => (new _ hx eq).1 h, left hx⟩
      refine (price_cons b).trans_le ?_
      split_ifs with eq
      · exact eq ▸ (new _ (edge e mem) rfl).2.trans_lt (lt.trans_le (card_image_le.trans E.toFinset_card_le))
      · exact ih

/-- If the left vertices have distinct partners `m`, then the auction matches them all. -/
theorem exists_mem_matching (he : e ∈ E) : ∃ e' ∈ matching E, e'.1 = e.1 := by
  obtain ⟨fair, -, stuck⟩ := fair_history E (E.length * E.length + 1)
  have prices := price_history_le edge inj (E.length * E.length + 1)
  simp only [matching, List.mem_filter, decide_eq_true_eq]
  generalize history E (E.length * E.length + 1) = bids at *
  -- The prices add up to at least the number of bids, so the bidding has stopped.
  have count (l : List (α × β)) (h : ∀ e ∈ l, e ∈ E) : l.length ≤ ∑ e ∈ E.toFinset, price l e.2 := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons x l ih =>
      obtain ⟨hx, h⟩ := List.forall_mem_cons.1 h
      exact (ih h).trans_lt (sum_lt_sum (by simp [price_cons]) ⟨x, List.mem_toFinset.2 hx, by simp [price_cons]⟩)
  have none := stuck <| Nat.lt_succ_of_le <| (count bids fair.subset).trans <|
    (sum_le_card_nsmul _ _ _ fun e _ => prices e.2).trans (Nat.mul_le_mul_right _ E.toFinset_card_le)
  -- A left vertex that held nothing could still bid.
  obtain ⟨x, hx, cheapest⟩ := exists_min_image (E.toFinset.filter (·.1 = e.1)) (price bids ·.2) ⟨e, by simpa⟩
  simp only [mem_filter, List.mem_toFinset] at hx cheapest
  by_contra free
  exact List.find?_eq_none.1 none x hx.1 <| decide_eq_true fun y hy eq =>
    ⟨fun h => free ⟨y, ⟨hy, h⟩, eq.trans hx.2⟩, cheapest y ⟨hy, eq.trans hx.2⟩⟩

end

theorem mem_of_mem_matching (h : e ∈ matching E) : e ∈ E := (List.mem_filter.1 h).1

/-- No right vertex is matched twice. -/
theorem eq_of_mem_matching (h : e ∈ matching E) (h' : e' ∈ matching E) (eq : e.2 = e'.2) : e = e' := by
  have h : Holds _ e := of_decide_eq_true (List.mem_filter.1 h).2
  have h' : Holds _ e' := of_decide_eq_true (List.mem_filter.1 h').2
  rw [Holds, eq] at h
  exact Option.some.inj (h.symm.trans h')

theorem polyTime_matching [Coded α] [Coded β] : PolyTime (matching (α := α) (β := β)) := by
  have : PolyTime fun E : List (α × β) => history E (E.length * E.length + 1) :=
    PTime.polyTime <| .iterate_of_invariant (.list (n := fun E => E.length * E.length + 1) (by polytime) (.mem .self))
      (fun E i le => ⟨(fair_history E i).2.1.trans le, (fair_history E i).1.subset⟩)
      (by polytime) (by polytime) (.const [])
  unfold matching
  polytime

end BraidConjugacy.Auction
