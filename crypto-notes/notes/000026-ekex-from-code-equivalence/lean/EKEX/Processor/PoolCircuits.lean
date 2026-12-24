import EKEX.Processor.Pool

/-! # Gate counts for the pool -/

noncomputable section
namespace EKEX.Unrolling.Pool
open Complexity Function Matrix
open Fintype (card)
variable {k m n p L L₁ L₂ : ℕ}

theorem hasCirc_less (k : ℕ) : HasCirc (fun x : Address k × Address k => decide (Nat.ofBits x.1 < Nat.ofBits x.2)) (64 * k) := by
  obtain ⟨sub, circuit, right⟩ := exists_subtraction k
  refine (Circuit.first (circuit.comp_proj ((IsProj.const false).prodMk (IsProj.id.snd.prodMk IsProj.id.fst)))).congr fun ⟨a, b⟩ => ?_
  have sum := right false b a
  have := Nat.ofBits_lt_two_pow (sub (false, b, a)).2
  cases h : (sub (false, b, a)).1 <;> simp [h] at sum ⊢ <;> omega

/-- From the length and the start of a bank, a small circuit finds its cell at a given address. -/
theorem exists_search (short : k ≤ 260) (cells : L < 2 ^ 58) :
    ∃ search : Address 58 × Option (Address k) × Address k → Offset, HasCirc search (2 ^ 22) ∧ ∀ length start a offset,
      search (length, start, a) = (true, offset) ↔
        ∃ i : Fin L, offset = lowDigits 58 i ∧ i < Nat.ofBits length ∧ ∃ s, start = some s ∧ Nat.ofBits a = Nat.ofBits s + i := by
  obtain ⟨offset, cheap, offsets⟩ := exists_offset short
  obtain ⟨less, compares, compared⟩ : ∃ less : Address 58 × Address 58 → Bool, HasCirc less (64 * 58) ∧
    ∀ a b, less (a, b) ↔ Nat.ofBits a < Nat.ofBits b := ⟨_, hasCirc_less 58, fun _ _ => decide_eq_true_iff⟩
  have check : HasCirc (fun y : (Address 58 × Option (Address k) × Address k) × Offset =>
    (decide (y.1.2.1.isSome ∧ y.2.1 ∧ less (y.2.2, y.1.1) ∧ less (y.2.2, lowDigits 58 L)), y.2.2)) (2 ^ 21) := by circuit
  refine ⟨_, Circuit.share (fun x => offset (x.2.1.getD x.2.2, x.2.2)) _ (s := 2 ^ 21) (by circuit) check, ?_⟩
  rintro length (_ | s) a digits
  · simp
  simp only [Option.getD_some, Option.isSome_some, true_and, Option.some.injEq, exists_eq_left', Prod.mk.injEq, decide_eq_true_eq, compared,
    ofBits_lowDigits cells]
  constructor
  · rintro ⟨⟨near, inside, lt⟩, rfl⟩
    have same := ofBits_injective (ofBits_lowDigits (Nat.ofBits_lt_two_pow (offset (s, a)).2)).symm
    exact ⟨⟨_, lt⟩, same, inside, (offsets s a _ (lt.trans cells)).1 (Prod.ext near same)⟩
  · rintro ⟨i, rfl, inside, e⟩
    simp [(offsets s a i (i.2.trans cells)).2 e, ofBits_lowDigits (i.2.trans cells), inside]

/-- The machine's address, from the results of the searches in all banks. -/
def choose (found : Fin n → Offset) (latest : Fin n → Bool) (a : Address (m + 58)) : Address (m + 58 + 1) :=
  if ∃ j, latest j then fun b => decide (∃ j, latest j ∧ slotAddress m j (found j).2 b) else vecCons false a

theorem choose_eq {present : Fin n × Fin L → Bool} {starts : Starts n (m + 58)} {a : Address (m + 58)} {found : Fin n → Offset}
    (right : ∀ j offset, found j = (true, offset) ↔ ∃ i : Fin L, offset = lowDigits 58 i ∧ Hit present starts a (j, i)) :
    place (home present starts a) = choose found (fun j => decide ((found j).1 ∧ ∀ j', (found j').1 → j' ≤ j)) a := by
  have hit (j) : (found j).1 ↔ ∃ i, Hit present starts a (j, i) :=
    ⟨fun h => ((right j _).1 (Prod.ext h rfl)).imp fun _ => And.right, fun ⟨i, h⟩ => congrArg Prod.fst ((right j _).2 ⟨i, rfl, h⟩)⟩
  have latest (j) : ((found j).1 ∧ ∀ j', (found j').1 → j' ≤ j) ↔ ∃ i, home present starts a = .inr (j, i) := by
    simp only [hit, home_eq_inr, Latest, forall_exists_index, Prod.forall, exists_and_right]
  simp only [choose, decide_eq_true_eq, latest]
  rcases at' : home present starts a with b | ⟨j, i⟩
  · simp [place, (home_eq_inl.1 at').1]
  · simp [place, (right j _).2 ⟨i, rfl, (home_eq_inr.1 at').1⟩]

variable (sizes : Sizes m n p L L₁ L₂)
include sizes

theorem Sizes.finds :
    HasCirc (fun y : Catalogue n p × Starts n (m + 58) × Address (m + 58) => place (home (present (L := L) y.1) y.2.1 y.2.2)) (2 ^ 68 - 2 ^ 20) := by
  obtain ⟨⟨-, _⟩, _, -, cells, -⟩ := sizes
  obtain ⟨search, cheap, right⟩ := exists_search (k := m + 58) (by omega) cells
  have searches : HasCirc (fun y : Catalogue n p × Starts n (m + 58) × Address (m + 58) =>
    (fun j => search (y.1.1 j, y.2.1 j, y.2.2), y.2.2)) (2 ^ 60) := by circuit
  have latest : HasCirc (fun (y : (Fin n → Offset) × Address (m + 58)) j => decide ((y.1 j).1 ∧ ∀ j', (y.1 j').1 → j' ≤ j)) (15 * 2 ^ 64) := by
    circuit
  have slot (j : ℕ) (b) : HasCirc (fun offset => slotAddress m j offset b) 0 :=
    Circuit.entry (f := slotAddress m j) (by unfold slotAddress; circuit) b
  have chooses : HasCirc (fun y : ((Fin n → Offset) × Address (m + 58)) × (Fin n → Bool) => choose y.1.1 y.2 y.1.2) (2 ^ 60) := by
    circuit [choose]
  exact ((Circuit.after (Circuit.share _ _ latest chooses) _ searches).mono (by decide)).congr fun y =>
    choose_eq fun j offset => by simp only [right, Hit, present, decide_eq_true_eq]

/-- One gate for each cell, from its row and its column. -/
theorem Sizes.marks : HasCirc (fun y : Catalogue n p × Address (m + 58 + 1) => marks (L₁ := L₁) (L₂ := L₂) y.1 y.2)
    (card (Shelf n p L₁ L₂) + 2 ^ 62) := by
  obtain ⟨⟨-, _⟩, _, _, -, _⟩ := sizes
  have : L₁ ≤ 2 ^ 39 := by omega
  have : L₂ ≤ 2 ^ 39 := by omega
  have rows : HasCirc (fun (y : Catalogue n p × Address (m + 58 + 1)) (j : Fin n) => decide (sessionOf y.2 = (true, lowDigits m j))) (2 ^ 61) := by
    circuit [sessionOf]
  have lines : HasCirc (fun y : (Catalogue n p × Address (m + 58 + 1)) × (Fin n → Bool) =>
      ((y.2, fun i : Fin L₁ => decide (offsetOf y.1.2 = lowDigits 58 i)),
        fun s => decide (∃ j, y.2 j ∧ y.1.1.2 s j), fun i : Fin L₂ => decide (offsetOf y.1.2 = lowDigits 58 (L₁ + i)))) (2 ^ 61) := by
    unfold offsetOf; circuit
  have cross := Circuit.table (s := 0 + 0 + 1) (fun (x : ((Fin n → Bool) × (Fin L₁ → Bool)) × (Fin p → Bool) × (Fin L₂ → Bool)) =>
    Sum.elim (fun y : Fin n × Fin L₁ => x.1.1 y.1 && x.1.2 y.2) fun y : Fin p × Fin L₂ => x.2.1 y.1 && x.2.2 y.2) le_rfl
    (by rintro (y | y) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> refine HasCirc.boolOp (s := 0) (t := 0) and ?_ ?_ <;>
      exact IsProj.hasCirc (by fun_prop))
  exact ((Circuit.after cross _ (Circuit.share _ _ rows lines)).mono (by unfold Shelf; omega)).congr fun y => by
    simp only [Pool.marks, decide_eq_true_eq]

theorem Sizes.cheap : sizes.archive.Cheap := by
  have ⟨⟨_, _⟩, _, _, _, _⟩ := sizes
  refine ⟨?_, sizes.marks, by circuit, by omega⟩
  rw [show ⇑sizes.archive.place = place from rfl, show sizes.archive.present = present by rw [Sizes.archive]]
  exact sizes.finds

theorem Sizes.loads : sizes.archive.keeper.Loads (2 ^ 113) := by
  have ⟨_, _, _, _, _⟩ := sizes
  have : L₁ ≤ 2 ^ 39 := by omega
  have : L₂ ≤ 2 ^ 39 := by omega
  have cell (i) : HasCirc (fun d : Delivery L => cellOf d i) 0 := by circuit [cellOf]
  have ranks : HasCirc (fun (long : Fin n → Bool) j => lowDigits 33 (rank long j)) (2 ^ 111) := by circuit [rank]
  have compare : HasCirc (fun (y : (Fin n → Bool) × (Fin n → Fin 33 → Bool)) (s : Fin p) j => decide (y.1 j ∧ y.2 j = lowDigits 33 s)) (2 ^ 111) := by
    circuit
  have owner : HasCirc (fun long : Fin n → Bool => owners p long) (2 ^ 111 + 2 ^ 111) := (Circuit.share _ _ ranks compare).congr fun long =>
    funext₂ fun s j => by
      have : rank long j ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin n).le
      simp only [owners, lowDigits_inj (m := 33) (x := rank long j) (y := s) (by omega) (by omega)]
  have first : HasCirc (fun d : Fin n → Delivery L => fun j => (cellOf (d j) L₁).isSome) 0 := by circuit
  have bits (i b) : HasCirc (fun d : Delivery L => (cellOf d i).getD (fun _ => false) b) 128 :=
    Circuit.entry (f := fun d : Delivery L => (cellOf d i).getD fun _ => false) (by circuit) b
  have rest : HasCirc (fun y : (Fin n → Delivery L) × (Fin p → Fin n → Bool) =>
      ((fun j b => lengthOf (L₁ + L₂) (y.1 j) b, y.2), fun x => shelve (L₁ := L₁) (L₂ := L₂) y.1 y.2 x)) (2 ^ 112) := by
    circuit [lengthOf, shelve]
  exact fun _ => Circuit.share _ _ (Circuit.after owner _ first) rest

end EKEX.Unrolling.Pool
