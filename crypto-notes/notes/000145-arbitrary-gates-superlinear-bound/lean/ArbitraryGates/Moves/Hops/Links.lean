import ArbitraryGates.Moves.Hops.Deal

/-! # Hopping along the links (Lemma 10.7, Step 2)

Each cell has one outgoing *link* for each direction `ξ`. A link consists of *seats*, which are wired to the cell at its
other end, so crossing it takes no gates. The work is to put the items on the seats, and this happens within a cell.

An item may find no seat, but only if its link is wanted by more items than it has seats. Such an item is left behind.
(The paper leaves items behind only in the fifth hop, and rejects in the others.) -/

noncomputable section
namespace ArbitraryGates.Hops
open Complexity Finset Function Superlinear
set_option synthInstance.maxSize 4096
variable {O : Oracle} {G N b w u : ℕ} {α Γ Ξ : Type} [Strings α] [Strings Ξ] [Fintype Ξ]

/-- Each item names a place of its group. It moves there, or else it stays and has a rival that named the same place. -/
theorem claim_places (S : Sorter O G b w u) (I : Type) [Strings I] [Fintype I] (room : len I < b) (fits : len α ≤ w) :
    Solves O G (fun _ => True) (fun ((x, wish) : Items I α × (I → I)) ((y, left) : Items I α × Items I α) =>
      Splits x y left ∧ (∀ p, (y p).1 → ∃ i, x i = y p ∧ wish i = p) ∧
        ∀ i, (left i).1 → left i = x i ∧ ∃ j ≠ i, (x j).1 ∧ wish j = wish i) (4100 * (2 ^ b * u)) := by
  classical
  have ⟨_, _, _, _, _⟩ := S
  have twice : Fintype.card I + Fintype.card I ≤ 2 ^ b := by rw [card_strings, ← mul_two]; exact two_pow_le room
  have once : Fintype.card I ≤ 2 ^ b := by omega
  -- Each place receives one of the items that named it, and then each item looks up who has won its place.
  have received := (S.sendReceive I I I (I × α) 2 two_pos twice (by omega) (by lengths; omega)).start (s := 0)
    fun x : Items I α × (I → I) => (fun i => ((x.1 i).1, x.2 i, i, (x.1 i).2), fun p => p)
  have winners := received.also (s := 0) (S.lookup I I I twice (by omega)) fun z => (fun p => (z.2 p).2.1, z.1.2)
  refine winners.output (fun z => (fun p => ((z.2.1 p).1, (z.2.1 p).2.2),
    fun i => (decide ((z.1.1 i).1 ∧ z.2.2 i ≠ i), (z.1.1 i).2))) ?_
  rintro ⟨x, wish⟩ ⟨z, won⟩ ⟨receives, (rfl : won = fun i => (z (wish i)).2.1)⟩
  have winner (p) (flag : (z p).1) : x (z p).2.1 = (true, (z p).2.2) ∧ wish (z p).2.1 = p := by
    obtain ⟨j, sent⟩ := (ite_eq_left flag).mp (receives p)
    grind
  have taken (i) (flag : (x i).1) : (z (wish i)).1 :=
    by_contra fun empty => (ite_eq_right empty).mp (receives (wish i)) i _ (Prod.ext flag rfl)
  refine ⟨fun P => ?_, fun p flag => ⟨(z p).2.1, by grind⟩, fun i flag => ⟨by grind, (z (wish i)).2.1, by grind⟩⟩
  have seated : ∑ p, ∑ i, 𝟙[i = (z p).2.1] * 𝟙[(z p).1 ∧ P (z p).2.2] =
      ∑ i, ∑ p, 𝟙[p = wish i] * 𝟙[(x i).1 ∧ (z (wish i)).2.1 = i ∧ P (x i).2] :=
    sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun p _ => by
      rw [← ind_and, ← ind_and]
      exact ind_congr (by grind))
  simp only [sum_ind_eq] at seated
  simp only [count, seated, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by by_cases won : (z (wish i)).2.1 = i <;> simp [won]

/-- The items of a cell take seats on the links of their directions. -/
theorem take_seats (S : Sorter O G b w u) (Seat : Type) [Strings Seat] [Fintype Seat] (room : len Ξ + len Seat < b)
    (fits : len α ≤ w) {direction : α → Ξ} (circuit : HasCirc direction (2 * b)) :
    Solves O G (fun _ => True) (fun (x : Items (Ξ × Seat) α) ((y, left) : Items (Ξ × Seat) α × Items (Ξ × Seat) α) =>
      Splits x y left ∧ Located direction y ∧
        ∀ i, (left i).1 → Fintype.card Seat < count x (direction · = direction (left i).2)) (5200 * (2 ^ b * u)) := by
  classical
  have ⟨_, _, _, _, _⟩ := S
  have places : Fintype.card Ξ * Fintype.card Seat ≤ 2 ^ b := by
    rw [card_strings, card_strings, ← pow_add]; exact two_pow_le
  refine (((deal S (Ξ × Seat) Ξ Seat (by simpa using places) (by omega) (by omega)).start
      fun (x : Items (Ξ × Seat) α) i => ((x i).1, direction (x i).2)).next
    (claim_places S (Ξ × Seat) (by simpa using room) fits) fun z => (z.1, fun i => (direction (z.1 i).2, z.2 i))).output
    (fun z => z.2) ?_
  rintro x ⟨y, left⟩ ⟨seat, even, splits, moved, stayed⟩
  refine ⟨splits, fun p flag => by have := moved p flag; grind, fun i flag => ?_⟩
  -- Two items were dealt the same seat, so the deal went round more than once.
  obtain ⟨same, j, other, flag', rival⟩ := stayed i flag
  have two : 2 ≤ count (fun i => ((x i).1, direction (x i).2, seat i)) (· = (direction (x i).2, seat i)) := by
    rw [count_eq_card]
    norm_cast
    exact one_lt_card.2 ⟨j, mem_filter.2 ⟨mem_univ j, flag', rival⟩, i, by simp_all, other⟩
  have crowded : _ < count x (direction · = direction (x i).2) + _ := even (direction (x i).2) (seat i)
  rw [same]
  linarith [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (Fintype.card Seat))]

variable [AddCommGroup Γ] [Fintype Γ] {φ : Ξ → Γ}

/-- Among the items `x`, more than `seats` leave the same cell as `a` in the same direction. -/
def Crowded {I : Type} [Fintype I] (seats : ℕ) (cell : α → Γ) (direction : α → Ξ) (x : Items I α) (a : α) : Prop :=
  seats < count x fun a' => cell a' = cell a ∧ direction a' = direction a

/-- In every cell the items take their seats, and the wires carry them to the next cell. -/
theorem one_hop (S : Sorter O G b w u) (batch : G ∣ N * Fintype.card Γ) (Seat : Type) [Strings Seat] [Fintype Seat]
    (room : len Ξ + len Seat < b) (fits : len α ≤ w) (φ : Ξ → Γ) (cell : α → Γ) {direction : α → Ξ}
    (circuit : HasCirc direction (2 * b)) :
    Solves O N (fun _ => True)
      (fun (x : Items (Γ × Ξ × Seat) α) ((y, left) : Items (Γ × Ξ × Seat) α × Items (Γ × Ξ × Seat) α) =>
        Located cell x → Splits x y left ∧ Located (fun a => cell a + φ (direction a)) y ∧
          ∀ p, (left p).1 → Crowded (Fintype.card Seat) cell direction x (left p).2)
      (5300 * (Fintype.card Γ * (2 ^ b * u))) := by
  have ⟨_, _, _, _, _⟩ := S
  have places : Fintype.card Ξ * Fintype.card Seat ≤ 2 ^ b := by
    rw [card_strings, card_strings, ← pow_add]; exact two_pow_le
  refine (((take_seats S Seat room fits circuit).each Γ batch).start
    fun (x : Items (Γ × Ξ × Seat) α) v i => x (v, i)).output
    (fun z => (fun p => (z.2 (p.1 - φ p.2.1)).1 p.2, fun p => (z.2 p.1).2 p.2)) fun x z seated located => ?_
  refine ⟨fun P => ?_, fun (v, i) flag => ?_, fun (v, i) flag => ?_⟩
  · have wires : Bijective fun p : Γ × Ξ × Seat => (p.1 - φ p.2.1, p.2) :=
      bijective_iff_has_inverse.2 ⟨fun p => (p.1 + φ p.2.1, p.2), fun _ => by simp, fun _ => by simp⟩
    refine Eq.trans (b := count (fun p : Γ × _ => (z p.1).1 p.2) P + _) ?_ (congrArg (· + _) (wires.sum_comp _).symm)
    rw [count_prod, count_prod, count_prod, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => (seated v).1 P
  · obtain ⟨j, source⟩ := ((seated (v - φ i.1)).1.holds_iff _).2 (.inl ⟨i, Prod.ext flag rfl⟩)
    have before := located (v - φ i.1, j)
    simp only [source, forall_const] at before
    simp only [before, (seated _).2.1 i flag, sub_add_cancel]
  · obtain ⟨j, source⟩ := ((seated v).1.holds_iff _).2 (.inr ⟨i, Prod.ext flag rfl⟩)
    have before := located (v, j)
    simp only [source, forall_const] at before
    simpa only [Crowded, before, located.count_cell] using (seated v).2.2 i flag

/-- The items make `n` hops, each along its own path. Those that are left behind are collected in `n` lists. -/
theorem many_hops (S : Sorter O G b w u) (batch : G ∣ N * Fintype.card Γ) (Seat : Type) [Strings Seat] [Fintype Seat]
    (room : len Ξ + len Seat < b) (fits : len α ≤ w) {cell : ℕ → α → Γ} {direction : ℕ → α → Ξ}
    (path : ∀ s a, cell (s + 1) a = cell s a + φ (direction s a)) (circuit : ∀ s, HasCirc (direction s) (2 * b))
    (n : ℕ) (few : n ≤ 7) :
    Solves O N (fun _ => True)
      (fun (x : Items (Γ × Ξ × Seat) α) ((y, left) : Items (Γ × Ξ × Seat) α × Items (Fin n × Γ × Ξ × Seat) α) =>
        Located (cell 0) x → Splits x y left ∧ Located (cell n) y ∧
          ∀ p, (left p).1 → ∃ s < n, Crowded (Fintype.card Seat) (cell s) (direction s) x (left p).2)
      ((n + 1) * (5450 * (Fintype.card Γ * (2 ^ b * u)))) := by
  have ⟨_, _, _, _, _⟩ := S
  have places : Fintype.card Ξ * Fintype.card Seat ≤ 2 ^ b := by
    rw [card_strings, card_strings, ← pow_add]; exact two_pow_le
  induction n with
  | zero =>
    refine ((Solves.of_gates (s := 0) fun x => (x, fun _ => blank _)).weaken ?_ fun _ h => h).le
    rintro x _ rfl located
    exact ⟨fun P => by simp [count], located, fun p => p.1.elim0⟩
  | succ n earlier =>
    replace few : n ≤ 7 := by omega
    refine ((earlier few).also (s := 0) (one_hop S batch Seat room fits φ (cell n) (circuit n))
      fun z => z.2.1).output
      (fun z => (z.2.2.1, fun p => Fin.cons (α := fun _ => Items _ α) z.2.2.2 (fun s i => z.2.1.2 (s, i)) p.1 p.2)) ?_
      (cheap := by rw [Nat.succ_mul (n + 1), add_assoc]; exact Nat.add_le_add_left (by cost) _)
    rintro x ⟨⟨y, left⟩, y', left'⟩ ⟨before, last⟩ located
    obtain ⟨splits, located, crowded⟩ := before located
    obtain ⟨splits', located', crowded'⟩ := last located
    refine ⟨fun P => ?_, funext (path n) ▸ located', Prod.forall.2 (Fin.cases (fun i flag => ?_) fun s i flag => ?_)⟩
    · rw [splits P, splits' P, add_assoc, count_prod (Γ := Fin (n + 1)), Fin.sum_univ_succ, count_prod left]
      rfl
    · exact ⟨n, n.lt_succ_self, (crowded' i flag).trans_le splits.left_le⟩
    · exact (crowded (s, i) flag).imp fun _ h => ⟨by omega, h.2⟩

end ArbitraryGates.Hops
