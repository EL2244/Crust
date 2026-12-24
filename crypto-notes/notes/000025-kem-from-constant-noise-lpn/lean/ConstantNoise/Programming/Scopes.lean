import ConstantNoise.Programming.Branching

/-! # Starting on blank tables, and releasing them afterwards

A routine can open new address spaces for tables of its own. Since it releases them in the end, a solver that calls it many
times needs their memory only once. -/

noncomputable section
namespace ConstantNoise
open Complexity

/-- A state with `count` slots, for which blank memory stands for the value `blank`. -/
class Blank (τ : Type) [Store τ] where
  blank : τ
  count : ℕ
  number : ∃ number : Slot τ → ℕ, Function.Injective number ∧ ∀ z, number z < count
  holds : ∀ src, Store.Holds src (fun _ _ _ => 0) blank

export Blank (blank)
variable {σ τ α β : Type} [Store σ] [Store τ] [Bits α] [Bits β] {c : Cost}

instance [Blank σ] [Blank τ] : Blank (σ × τ) where
  blank := (blank, blank)
  count := Blank.count σ + Blank.count τ
  number := by
    obtain ⟨f, hf, ltf⟩ := Blank.number (τ := σ)
    obtain ⟨g, hg, ltg⟩ := Blank.number (τ := τ)
    exact ⟨Sum.elim f fun z => Blank.count σ + g z,
      hf.sumElim ((add_right_injective _).comp hg) fun a _ => (Nat.lt_add_right _ (ltf a)).ne,
      fun | .inl z => Nat.lt_add_right _ (ltf z) | .inr z => Nat.add_lt_add_left (ltg z) _⟩
  holds src := ⟨Blank.holds src, Blank.holds src⟩

/-- Release a list of address spaces that were blank in `m₀`. -/
theorem Leads.release {src P W room start stack} {m₀ m : Memory} (spaces : List ℕ) (fits : stack.length < room)
    (blank : ∀ p, p.space ∈ spaces → m₀ p = none) (same : ∀ p ∉ W, m p = m₀ p) (text : At P start (spaces.map .release)) :
    Leads src P W room spaces.length (start :: stack) ((start + spaces.length) :: stack) m (.pure ()) fun _ m' =>
      ∀ p, m' p = if p.space ∈ spaces then none else m p := by
  induction spaces generalizing start m with
  | nil => exact .pure (by simp)
  | cons z spaces ih =>
    have keeps : ∀ p ∉ W, (if p.space = z then none else m p) = m p := fun p hp =>
      ite_eq_right_iff.2 fun e => ((same p hp).trans (blank p (by simp [e]))).symm
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    refine Leads.step text.1 fits (fun _ => rfl) keeps ((ih (fun p hp => blank p (.tail _ hp))
      (fun p hp => (keeps p hp).trans (same p hp)) text.2).mono (fun _ => id) le_rfl le_rfl fun _ _ m' _ h p => ?_)
    by_cases e : p.space = z <;> simp [h p, e]

variable [Blank τ]

/-- A routine that has to work only if the tables `τ` are blank at the start. -/
def StartsBlank (f : σ → α → Law ((τ × σ) × β)) (c : Cost) : Prop :=
  ∀ (lay : Layout (τ × σ)) (top start : ℕ) (input : Idx α → ℕ), 2 ≤ top → (∀ i, input i < top) →
    ∃ (code : Code) (used room : ℕ) (output : Idx β → ℕ), (code.length ≤ c.length ∧ used ≤ c.wires ∧ room ≤ c.room) ∧
      (∀ j, Available input top used (output j)) ∧ ∀ P, At P start code → ∀ src stack s a m,
        lay.Ready src (blank, s) m → OnWires input a m →
        Leads src P (lay.writable top used) (stack.length + 1 + room) c.time (start :: stack) ((start + code.length) :: stack)
          m (f s a) fun y m' => lay.Holds src y.1 m' ∧ OnWires output y.2 m'

theorem Routine.startsBlank {f : τ × σ → α → Law ((τ × σ) × β)} (h : Routine f c) : StartsBlank (fun s => f (blank, s)) c :=
  fun lay top start input two low =>
    let ⟨code, used, room, output, sizes, high, _, run⟩ := h lay top start input two low trivial
    ⟨code, used, room, output, sizes, high, fun P text src stack _ => run P text src stack _⟩

/-- The tables have at most `size` cells. -/
def HasCapacity (τ : Type) [Store τ] (size : ℕ) : Prop :=
  ∃ cells : Finset (Slot τ × List F2 × ℕ), cells.card ≤ size ∧ ∀ z a i, Store.cells z a i → (z, a, i) ∈ cells

/-- The memory of the new tables is bounded by their capacity or by the time. -/
theorem StartsBlank.scope {f : σ → α → Law ((τ × σ) × β)} (h : StartsBlank f c) {total : ℕ}
    (bound : (∃ size, HasCapacity τ size ∧ c.room + size ≤ total) ∨ c.time + Blank.count τ ≤ total) :
    Routine (fun s a => (f s a).map fun y => (y.1.2, y.2))
      ⟨c.time + Blank.count τ, c.length + Blank.count τ, c.wires, total⟩ := fun lay top start input two low _ => by
  classical
  obtain ⟨number, inj, lt⟩ := Blank.number (τ := τ)
  have four := lay.four_lt
  let big : Layout (τ × σ) :=
    { space := Sum.elim (fun z => lay.free + number z) lay.space
      free := lay.free + Blank.count τ
      injective := ((add_right_injective _).comp inj).sumElim lay.injective fun _ z => (Nat.lt_add_right _ (lay.range z).2).ne'
      range := fun
        | .inl z => ⟨Nat.lt_add_right _ four, Nat.add_lt_add_left (lt z) _⟩
        | .inr z => ⟨(lay.range z).1, Nat.lt_add_right _ (lay.range z).2⟩
      four_lt := by omega }
  obtain ⟨code, used, room, output, sizes, high, run⟩ := h big top start input two low
  let spaces := List.range' lay.free (Blank.count τ)
  have mem_spaces (z) : z ∈ spaces ↔ lay.free ≤ z ∧ z < lay.free + Blank.count τ := List.mem_range'_1
  have length_spaces : spaces.length = Blank.count τ := List.length_range'
  have extra (p) (hp : p ∈ big.writable top used) :
      p ∈ lay.writable top used ∨ ∃ z : Slot τ, p.space = lay.free + number z ∧ Store.cells z p.address p.offset := by
    rcases hp with h | ⟨z | z, h⟩
    exacts [.inl (.inl h), .inr ⟨z, h⟩, .inl (.inr ⟨z, h⟩)]
  -- Either way, a stretch that restores the new spaces needs `room'` beside the old tables.
  obtain ⟨room', fits, shrink⟩ : ∃ room', room' ≤ total ∧ ∀ src P stack b m (μ : Law (σ × β)) post,
      Leads src P (big.writable top used) (stack.length + 1 + room) (c.time + Blank.count τ) (start :: stack) b m μ post →
      (∀ x m', post x m' → ∀ p ∈ big.writable top used, p ∉ lay.writable top used → m' p = m p) →
      Leads src P (lay.writable top used) (stack.length + 1 + room') (c.time + Blank.count τ) (start :: stack) b m μ post := by
    rcases bound with ⟨size, ⟨cells, few, all⟩, le⟩ | le
    · let positions := cells.image fun x => (⟨lay.free + number x.1, x.2.1, x.2.2⟩ : Position)
      have : positions.card ≤ cells.card := Finset.card_image_le
      refine ⟨room + positions.card, by omega, fun _ _ _ _ _ _ _ h restored => ?_⟩
      rw [← Nat.add_assoc]
      exact h.restore (fun p hp => (extra p hp).imp_right fun ⟨z, e, cell⟩ =>
        Finset.mem_image.2 ⟨_, all _ _ _ cell, by dsimp only; rw [← e]⟩) restored
    · exact ⟨_, le, fun _ _ _ _ _ _ _ h restored => h.restore_in_time restored⟩
  refine ⟨code ++ spaces.map .release, used, room', output, by simp [length_spaces]; omega, high, trivial,
    fun P text src stack s a m ready wires => ?_⟩
  rw [at_append] at text
  rw [List.length_append, List.length_map, ← Nat.add_assoc start]
  have wasBlank (p : Position) (hp : p.space ∈ spaces) : m p = none := ready.blank p (.inr ((mem_spaces _).1 hp).1)
  have ready' : big.Ready src (blank, s) m := by
    refine ⟨ready.constants, ⟨?_, ready.holds⟩, fun p hp => ready.blank p (hp.imp_right (Nat.le_add_right _ _).trans)⟩
    have zero : (fun z => m.space (big.space (.inl z))) = fun _ _ _ => 0 := by
      funext z address i
      exact congrArg (Option.getD · 0) (ready.blank _ (.inr (Nat.le_add_right _ _)))
    exact zero ▸ Blank.holds src
  refine (shrink src P stack _ m _ (fun y m' => (lay.Holds src y.1 m' ∧ OnWires output y.2 m') ∧
    ∀ p, p.space ∈ spaces → m' p = none) ?_ ?_).mono (fun _ => id) le_rfl le_rfl fun _ _ _ _ => And.left
  · refine (run P text.1 src stack _ a m ready' wires).bind fun y _ m' same now => ?_
    refine ((Leads.release spaces (by omega) wasBlank same text.2).le length_spaces.le).map (fun _ => (y.1.2, y.2))
      fun _ _ m'' _ cleared => ?_
    have kept (z) (hz : z < lay.free) : m''.space z = m'.space z := by
      funext address i
      simp [Memory.space, cleared, mem_spaces, Nat.not_le.2 hz]
    refine ⟨⟨?_, fun j => (congrFun₂ (kept 4 four) [] _).trans (now.2 j)⟩, fun p hp => (cleared p).trans (ite_eq_left hp)⟩
    rw [Layout.Holds, funext fun z => kept _ (lay.range z).2]
    exact now.1.2
  · intro y m' now p hp new
    obtain ⟨z, e, -⟩ := (extra p hp).resolve_left new
    have mem : p.space ∈ spaces := (mem_spaces _).2 (by have := lt z; omega)
    rw [now.2 p mem, wasBlank p mem]

end ConstantNoise
