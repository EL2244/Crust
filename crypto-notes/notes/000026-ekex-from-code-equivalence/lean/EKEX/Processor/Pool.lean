import EKEX.Processor.Archive

/-! # An archive with a pool for long sessions

A session may have eight batches, but nearly all have one. So the archive has `L₁` cells for each session, and a pool of `p` places with `L₂`
more cells each. The long sessions take these places in their order. The catalogue has the length of each session, and the owner of each place. -/

noncomputable section
namespace EKEX.Unrolling.Pool
open Complexity Function Matrix Finset
variable {m n p L L₁ L₂ : ℕ}

abbrev Catalogue (n p : ℕ) : Type := (Fin n → Fin 58 → Bool) × (Fin p → Fin n → Bool)

abbrev Shelf (n p L₁ L₂ : ℕ) : Type := Fin n × Fin L₁ ⊕ Fin p × Fin L₂

/-- The processor's addresses have `m + 58` bits, and a format has `L` cells. -/
structure Sizes (m n p L L₁ L₂ : ℕ) : Prop where
  bits : 33 ≤ m ∧ m ≤ 202
  sessions : n ≤ 2 ^ 32
  places : p ≤ 2 ^ 25
  cells : L < 2 ^ 58
  length : L₁ + L₂ ≤ 2 ^ 39

/-! ## Addresses -/

/-- The machine's address for the cell of bank `j` at a given offset. -/
def slotAddress (m j : ℕ) (offset : Fin 58 → Bool) : Address (m + 58 + 1) := vecCons true (Fin.append (lowDigits m j) offset)

def sessionOf (a : Address (m + 58 + 1)) : Bool × (Fin m → Bool) := (a 0, fun b => a (Fin.castAdd 58 b).succ)

def offsetOf (a : Address (m + 58 + 1)) : Fin 58 → Bool := fun b => a (Fin.natAdd m b).succ

@[simp] theorem sessionOf_slot (j offset) : sessionOf (slotAddress m j offset) = (true, lowDigits m j) := by
  simp only [sessionOf, slotAddress, cons_val_zero, cons_val_succ, Fin.append_left]

@[simp] theorem offsetOf_slot (j offset) : offsetOf (slotAddress m j offset) = offset := by
  unfold offsetOf; simp only [slotAddress, cons_val_succ, Fin.append_right]

def place : Address (m + 58) ⊕ Fin n × Fin L → Address (m + 58 + 1) :=
  Sum.elim (vecCons false) fun x => slotAddress m x.1 (lowDigits 58 x.2)

def marks (γ : Catalogue n p) (a : Address (m + 58 + 1)) : Shelf n p L₁ L₂ → Bool :=
  Sum.elim (fun y => decide (sessionOf a = (true, lowDigits m y.1)) && decide (offsetOf a = lowDigits 58 y.2))
    fun y => decide (∃ j : Fin n, sessionOf a = (true, lowDigits m j) ∧ γ.2 y.1 j) && decide (offsetOf a = lowDigits 58 (L₁ + y.2))

def present (γ : Catalogue n p) (x : Fin n × Fin L) : Bool := decide (x.2 < Nat.ofBits (γ.1 x.1))

/-! ## Filing the sessions -/

def cellOf (d : Delivery L) (i : ℕ) : Option Cell := if h : i < L then d ⟨i, h⟩ else none

/-- The digits of the place where the written cells end. -/
def lengthOf (most : ℕ) (d : Delivery L) (b : Fin 58) : Bool :=
  decide (∃ i : Fin most, (cellOf d i).isSome ∧ ¬(cellOf d (i + 1)).isSome ∧ (i.val + 1).testBit b)

def rank (long : Fin n → Bool) (j : Fin n) : ℕ := #{j' | j' < j ∧ long j'}

def owners (p : ℕ) (long : Fin n → Bool) (s : Fin p) (j : Fin n) : Bool := decide (long j ∧ rank long j = s)

def shelve (d : Fin n → Delivery L) (owner : Fin p → Fin n → Bool) : Shelf n p L₁ L₂ → Cell :=
  Sum.elim (fun y => (cellOf (d y.1) y.2).getD fun _ => false)
    fun y b => decide (∃ j, owner y.1 j ∧ (cellOf (d j) (L₁ + y.2)).getD (fun _ => false) b)

def file (d : Fin n → Delivery L) : Catalogue n p × (Shelf n p L₁ L₂ → Cell) :=
  let owner := owners p fun j => (cellOf (d j) L₁).isSome
  ((fun j => lengthOf (L₁ + L₂) (d j), owner), shelve d owner)

theorem Sizes.session_inj (sizes : Sizes m n p L L₁ L₂) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : lowDigits m i = lowDigits m j ↔ i = j :=
  have := Nat.pow_le_pow_right two_pos sizes.bits.1
  have := sizes.sessions
  lowDigits_inj (by omega) (by omega)

def Sizes.archive (sizes : Sizes m n p L L₁ L₂) : Archive n (m + 58) L (m + 58 + 1) (Catalogue n p) (Shelf n p L₁ L₂) where
  file := file
  present := present
  place := ⟨place, by
    have := sizes.cells
    rintro (a | x) (a' | x') e
    · exact congrArg _ (funext fun i => by simpa [place] using congrFun e i.succ)
    · cases congrFun e 0
    · cases congrFun e 0
    · have session := congrArg sessionOf e
      have offset := congrArg offsetOf e
      simp only [place, Sum.elim_inr, sessionOf_slot, offsetOf_slot] at session offset
      exact congrArg _ (Prod.ext (Fin.ext ((sizes.session_inj x.1.2.le x'.1.2.le).1 (congrArg Prod.snd session)))
        (Fin.ext ((lowDigits_inj (by omega) (by omega)).1 offset)))⟩
  marks := marks
  marks_inl γ a := by rintro (y | y) <;> simp [marks, sessionOf, place]
  unused := slotAddress m n fun _ => false
  unused_ne := by
    rintro (a | x) e
    · cases congrFun e 0
    · have session := congrArg (fun a => (sessionOf a).2) e
      simp only [Embedding.coeFn_mk, place, Sum.elim_inr, sessionOf_slot] at session
      exact x.1.2.ne ((sizes.session_inj x.1.2.le le_rfl).1 session)
  marks_unused γ := by
    have other (j : Fin n) : lowDigits m n ≠ lowDigits m j := fun e => j.2.ne' ((sizes.session_inj le_rfl j.2.le).1 e)
    rintro (y | y) <;> simp [marks, other]

/-! ## Nothing is lost unless the pool overflows -/

theorem lengthOf_eq {most used : ℕ} {d : Delivery L} (le : used ≤ most) (written : ∀ i, (cellOf d i).isSome ↔ i < used) :
    lengthOf most d = lowDigits 58 used := funext fun b => Bool.eq_iff_iff.2 <| by
  simp only [lengthOf, lowDigits, decide_eq_true_eq, written]
  refine ⟨fun ⟨i, _, _, set⟩ => (by omega : i.val + 1 = used) ▸ set, fun set => ?_⟩
  obtain _ | last := used
  · simp at set
  · exact ⟨⟨last, le⟩, last.lt_succ_self, lt_irrefl _, set⟩

/-- Each long session owns one place, and shares it with no other. -/
theorem exists_owned {long : Fin n → Bool} (few : #{j | long j} ≤ p) {j : Fin n} (hj : long j) :
    ∃ s, (∀ s', owners p long s' j ↔ s' = s) ∧ ∀ j', owners p long s j' ↔ j' = j := by
  have less {j} (hj : long j) (T : Finset (Fin n)) (h : ∀ j', j' ≤ j → long j' → j' ∈ T) : rank long j < #T :=
    card_lt_card ⟨fun j' mem => h j' (mem_filter.1 mem).2.1.le (mem_filter.1 mem).2.2,
      fun sub => lt_irrefl _ (mem_filter.1 (sub (h j le_rfl hj))).2.1⟩
  have rises {j j'} (hj : long j) (lt : j < j') : rank long j < rank long j' :=
    less hj _ fun _ le h => mem_filter.2 ⟨mem_univ _, le.trans_lt lt, h⟩
  refine ⟨⟨rank long j, (less hj _ (by simp +contextual)).trans_le few⟩, fun s => ?_, fun j' => ?_⟩ <;> rw [owners, decide_eq_true_eq]
  · rw [and_iff_right hj, Fin.ext_iff, eq_comm]
  · exact ⟨fun ⟨h, same⟩ => le_antisymm (not_lt.1 fun lt => (rises hj lt).ne' same) (not_lt.1 fun lt => (rises h lt).ne same),
      by rintro rfl; exact ⟨hj, rfl⟩⟩

/-- The archive holds all sessions if at most `p` of them are long. -/
theorem Sizes.holds (sizes : Sizes m n p L L₁ L₂) {d : Fin n → Delivery L}
    (consecutive : ∀ j, ∃ used ≤ L₁ + L₂, ∀ i, (cellOf (d j) i).isSome ↔ i < used) (few : #{j | (cellOf (d j) L₁).isSome} ≤ p) :
    sizes.archive.keeper.Holds d := by
  intro j i
  obtain ⟨used, le, written⟩ := consecutive j
  have := sizes.cells
  have := sizes.length
  have cell : d j i = cellOf (d j) i := by rw [cellOf, dite_eq_left i.2]
  simp only [Archive.lookup, Sizes.archive, present, file, place, Embedding.coeFn_mk, Sum.elim_inr]
  simp only [lengthOf_eq le written, ofBits_lowDigits (show used < 2 ^ 58 by omega), decide_eq_true_eq, cell]
  rcases value : cellOf (d j) i with _ | v
  · exact (ite_eq_right fun lt => by simpa [value] using (written i).2 lt).symm
  have inside : i < used := (written i).1 (by rw [value]; rfl)
  have session (j' : Fin n) : lowDigits m j = lowDigits m j' ↔ j = j' := (sizes.session_inj j.2.le j'.2.le).trans Fin.val_inj
  have first (i' : Fin L₁) : lowDigits 58 i = lowDigits 58 i' ↔ i.val = i' := lowDigits_inj (by omega) (by omega)
  have later (i' : Fin L₂) : lowDigits 58 i = lowDigits 58 (L₁ + i') ↔ i = L₁ + i' := lowDigits_inj (by omega) (by omega)
  rw [ite_eq_left inside]
  by_cases early : i < L₁
  · rw [readMarked_single (.inl (j, ⟨i, early⟩))]
    · simp [shelve, value]
    · rintro (⟨j', i'⟩ | ⟨s, i'⟩) <;> simp [marks, session, first, later, Fin.ext_iff] <;> omega
  obtain ⟨s, one, alone⟩ := exists_owned (long := fun j => (cellOf (d j) L₁).isSome) few ((written L₁).2 (by omega))
  rw [readMarked_single (.inr (s, ⟨i - L₁, by omega⟩))]
  · simp [shelve, alone, Nat.add_sub_cancel' (not_lt.1 early), value]
  · rintro (⟨j', i'⟩ | ⟨s', i'⟩) <;> simp [marks, session, first, later, one] <;> simp only [Fin.ext_iff] <;> omega

end EKEX.Unrolling.Pool
