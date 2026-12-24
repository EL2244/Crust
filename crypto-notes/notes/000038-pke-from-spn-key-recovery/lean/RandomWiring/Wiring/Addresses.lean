import RandomWiring.Wiring.LazySampling

/-!
# Addresses

An address describes a walk from column to column that never goes straight back along the wire by which it came. It is
meaningful before the wiring is known, so that we can take union bounds over addresses. Distinct addresses usually lead
to distinct columns, and every property of the wiring that we need is a statement about which of them do not.
-/

noncomputable section
namespace RandomWiring.Exploration
open Finset

variable {a h : ℕ}

/-! ## Steps -/

/-- A way to leave a column: straight on through a port of the other kind (`inl`), or by turning round through one of
the other ports of the kind by which the walk arrived (`inr`). -/
abbrev Step (a : ℕ) : Type := Fin a ⊕ Fin (a - 1)

/-- A numbering of the ports of one kind other than number `i`. -/
def others (i : Fin a) : Fin (a - 1) ≃ {j // j ≠ i} := Fintype.equivOfCardEq (by simp)

/-- The port by which a step leaves a column that was entered at `q`. -/
def leave (q : Port a) : Step a → Port a
  | .inl j => opposite q j
  | .inr k => q.map (others · k) (others · k)

theorem leave_ne (q : Port a) (s : Step a) : leave q s ≠ q := by
  obtain i | i := q <;> cases s <;> simp [leave, opposite, (others i _).2]

theorem leave_inj {q : Port a} {s s' : Step a} : leave q s = leave q s' ↔ s = s' := by
  cases q <;> cases s <;> cases s' <;> simp [leave, opposite, Subtype.val_inj]

theorem exists_leave {q q' : Port a} (ne : q' ≠ q) : ∃ s, leave q s = q' := by
  obtain i | i := q <;> obtain j | j := q'
  case inl.inr | inr.inl => exact ⟨.inl j, rfl⟩
  all_goals exact ⟨.inr ((others i).symm ⟨j, by simpa using ne⟩), by simp [leave]⟩

/-! ## Addresses -/

/-- A port to start from, and some further steps. -/
inductive Address (a h : ℕ) : Type
  | root (x : Socket a h)
  | step (α : Address a h) (s : Step a)
  deriving DecidableEq

namespace Address

def start : Address a h → Socket a h
  | root x => x
  | step α _ => α.start

def length : Address a h → ℕ
  | root _ => 0
  | step α _ => α.length + 1

/-- The last wire is followed downwards, towards the plaintext. -/
def descends : Address a h → Bool
  | root x => x.2.isLeft
  | step α (.inl _) => α.descends
  | step α (.inr _) => !α.descends

/-- The port at which the walk enters its last wire. -/
def departure (W : Wiring a h) : Address a h → Socket a h
  | root x => x
  | step α s => ((W.mate (departure W α)).1, leave (W.mate (departure W α)).2 s)

/-- The port at which the walk ends. -/
def arrival (W : Wiring a h) (α : Address a h) : Socket a h := W.mate (α.departure W)

/-- The column at which the walk ends. -/
def column (W : Wiring a h) (α : Address a h) : Fin h := (α.arrival W).1

/-- Continue in the same direction through the given ports. -/
def straight : Address a h → List (Fin a) → Address a h
  | α, [] => α
  | α, j :: ω => straight (α.step (.inl j)) ω

variable {W : Wiring a h} {α β : Address a h} {ω ω' : List (Fin a)} {u v : Position a h}

theorem departure_step (s : Step a) : (α.step s).departure W = (α.column W, leave (α.arrival W).2 s) := rfl

theorem isLeft_departure (W : Wiring a h) (α : Address a h) : (α.departure W).2.isLeft = α.descends := by
  induction α with
  | root x => rfl
  | step α s ih =>
    have kind : α.descends = !(α.arrival W).2.isLeft := by rw [arrival, isLeft_mate, ih, Bool.not_not]
    rw [departure_step]
    cases s <;> rw [descends, kind] <;> cases (α.arrival W).2 <;> rfl

theorem isLeft_arrival (W : Wiring a h) (α : Address a h) : (α.arrival W).2.isLeft = !α.descends := by
  rw [arrival, isLeft_mate, isLeft_departure]

theorem straight_append (α : Address a h) (ω ω' : List (Fin a)) :
    α.straight (ω ++ ω') = (α.straight ω).straight ω' := by
  induction ω generalizing α with
  | nil => rfl
  | cons j ω ih => exact ih _

theorem straight_concat (α : Address a h) (ω : List (Fin a)) (j : Fin a) :
    α.straight (ω ++ [j]) = (α.straight ω).step (.inl j) :=
  straight_append α ω [j]

@[simp] theorem start_straight (α : Address a h) (ω : List (Fin a)) : (α.straight ω).start = α.start := by
  induction ω generalizing α with
  | nil => rfl
  | cons j ω ih => exact ih _

@[simp] theorem descends_straight (α : Address a h) (ω : List (Fin a)) : (α.straight ω).descends = α.descends := by
  induction ω generalizing α with
  | nil => rfl
  | cons j ω ih => exact ih _

@[simp] theorem length_straight (α : Address a h) (ω : List (Fin a)) :
    (α.straight ω).length = α.length + ω.length := by
  induction ω generalizing α with
  | nil => rfl
  | cons j ω ih =>
    rw [straight, ih, length, List.length_cons]
    omega

theorem straight_inj (length : ω.length = ω'.length) (same : α.straight ω = β.straight ω') : α = β ∧ ω = ω' := by
  induction ω generalizing α β ω' with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero length.symm
    exact ⟨same, rfl⟩
  | cons j ω ih =>
    obtain _ | ⟨j', ω'⟩ := ω'
    · cases length
    obtain ⟨first, rfl⟩ := ih (Nat.succ.inj length) same
    cases first
    exact ⟨rfl, rfl⟩

theorem straight_injective (α : Address a h) : Function.Injective α.straight := fun ω ω' same =>
  (straight_inj (by simpa using congrArg length same) same).2

/-- Going straight down from the wire `v` leads to the wire `v · ω`. -/
theorem arrival_straight (reaches : α.arrival W = output v) (ω : List (Fin a)) :
    (α.straight ω).arrival W = output (W.down v ω) := by
  induction ω generalizing α v with
  | nil => exact reaches
  | cons j ω ih =>
    refine ih (α := α.step (.inl j)) ?_
    rw [arrival, departure_step, column, reaches]
    rfl

theorem column_straight (reaches : α.arrival W = output v) (ω : List (Fin a)) :
    (α.straight ω).column W = (W.down v ω).1 :=
  congrArg Prod.fst (arrival_straight reaches ω)

/-- Going straight up from the wire `u` leads to a wire above it. -/
theorem departure_straight (leaves : α.departure W = output u) (ρ : List (Fin a)) :
    ∃ v, (α.straight ρ).departure W = output v ∧ W.Below ρ.length u v := by
  induction ρ generalizing α u with
  | nil => exact ⟨u, leaves, [], rfl, rfl⟩
  | cons i ρ ih =>
    obtain ⟨v, top, below⟩ := ih (α := α.step (.inl i)) (u := ((W.symm u).1, i)) (by
      rw [departure_step, column, arrival, leaves]
      rfl)
    have first : W.Below 1 u ((W.symm u).1, i) := ⟨[(W.symm u).2], rfl, W.apply_symm_apply u⟩
    exact ⟨v, top, first.trans below⟩

end Address

/-! ## Sets of addresses -/

/-- All sequences of `n` ports. -/
def sequences (a n : ℕ) : Finset (List (Fin a)) := univ.image (List.Vector.toList (n := n))

@[simp] theorem mem_sequences {n : ℕ} {ω : List (Fin a)} : ω ∈ sequences a n ↔ ω.length = n :=
  mem_image.trans ⟨fun ⟨v, _, same⟩ => same ▸ v.toList_length, fun length => ⟨⟨ω, length⟩, mem_univ _, rfl⟩⟩

theorem card_sequences (a n : ℕ) : #(sequences a n) = a ^ n := by
  simp [sequences, card_image_of_injective _ List.Vector.toList_injective]

/-- The addresses that extend a member of `A` by at most `t` of the given steps. -/
def grow (steps : Finset (Step a)) (A : Finset (Address a h)) : ℕ → Finset (Address a h)
  | 0 => A
  | t + 1 => A ∪ (grow steps A t).biUnion fun α => steps.image α.step

theorem card_grow_le {steps : Finset (Step a)} {b : ℕ} (few : #steps ≤ b) (two_le : 2 ≤ b) (A : Finset (Address a h))
    (t : ℕ) : #(grow steps A t) ≤ 2 * #A * b ^ t := by
  refine le_trans (Nat.le_add_right _ #A) ?_
  induction t with
  | zero => simp [grow, two_mul]
  | succ t ih =>
    have children := card_biUnion_le_card_mul (grow steps A t) (fun α => steps.image α.step) b fun _ _ =>
      card_image_le.trans few
    have union := card_union_le A ((grow steps A t).biUnion fun α => steps.image α.step)
    calc #(grow steps A (t + 1)) + #A ≤ #(grow steps A t) * b + #A * 2 := by rw [grow]; omega
      _ ≤ (#(grow steps A t) + #A) * b := by rw [add_mul]; gcongr
      _ ≤ 2 * #A * b ^ (t + 1) := by rw [pow_succ, ← mul_assoc]; gcongr

/-- The addresses that continue a member of `A` straight on for at most `t` steps. -/
def onward (A : Finset (Address a h)) (t : ℕ) : Finset (Address a h) := grow (univ.image Sum.inl) A t

theorem card_onward_le (two_le : 2 ≤ a) {A : Finset (Address a h)} {c : ℕ} (few : #A ≤ a ^ c) (t : ℕ) :
    #(onward A t) ≤ a ^ (1 + c + t) := by
  refine (card_grow_le (card_image_le.trans (by simp)) two_le A t).trans ?_
  rw [pow_add, pow_add, pow_one]
  gcongr

theorem mem_onward {A : Finset (Address a h)} {t : ℕ} {β : Address a h} :
    β ∈ onward A t ↔ ∃ α ∈ A, ∃ ω : List (Fin a), ω.length ≤ t ∧ α.straight ω = β := by
  induction t generalizing β with
  | zero => simp [onward, grow, Address.straight]
  | succ t ih =>
    rw [onward, grow, mem_union, mem_biUnion]
    constructor
    · rintro (mem | ⟨γ, mem, child⟩)
      · exact ⟨β, mem, [], Nat.zero_le _, rfl⟩
      obtain ⟨s, straight, rfl⟩ := mem_image.1 child
      obtain ⟨j, -, rfl⟩ := mem_image.1 straight
      obtain ⟨α, base, ω, short, rfl⟩ := ih.1 mem
      exact ⟨α, base, ω ++ [j], by simpa using short, α.straight_concat ω j⟩
    · rintro ⟨α, mem, ω, short, rfl⟩
      obtain rfl | ⟨ω, j, rfl⟩ := ω.eq_nil_or_concat'
      · exact .inl mem
      refine .inr ⟨α.straight ω, ih.2 ⟨α, mem, ω, by simpa using short, rfl⟩, ?_⟩
      rw [Address.straight_concat]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ j))

end RandomWiring.Exploration
