import MappingClasses.Compute.Promise
import MappingClasses.Tracing.Orbit

/-!
# Itineraries of an interval exchange

Bands of parallel strands are glued end to end along intervals, and each band has a letter. The *itinerary* of a point
is the sequence of the letters that one meets on following its strand. Although the numbers of strands are written in
binary, an itinerary can be found in polynomial time. This is the tracing of Section 6.4, for one strand at a time.

For the proof we lay the intervals side by side and call on `Tracing.Orbit`. A new point `0` leads to the starting
point, and a strand that would return there is led to a dead end at `1`.
-/

noncomputable section

namespace MappingClasses

open Complexity

/-- A band of `width` parallel strands. A point is given by the number of an interval and a position on it. The band
leads from the positions `start, start + 1, …` on the interval `source` to the positions `finish, finish + 1, …` on
`target`. -/
structure Band (β : Type) where
  source : ℕ
  start : ℕ
  target : ℕ
  finish : ℕ
  width : ℕ
  letter : β

variable {β : Type} [Coded β]

/-- Positions and widths are written in binary. -/
instance : Coded (Band β) :=
  .comap (fun b => (b.source, Binary.mk b.start, b.target, Binary.mk b.finish, Binary.mk b.width, b.letter))
    fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl

/-- One of the strands of the band leads from `x` to `y`. -/
def Band.Takes (b : Band β) (x y : ℕ × ℕ) : Prop :=
  ∃ k < b.width, x = (b.source, b.start + k) ∧ y = (b.target, b.finish + k)

/-- At most one strand leaves each point, and at most one arrives. -/
def IsExchange (I : List (Band β)) : Prop :=
  ∀ b ∈ I, ∀ b' ∈ I, ∀ x y x' y', b.Takes x y → b'.Takes x' y' → (x = x' ↔ y = y')

/-- The strands lead from `x` to `y`, without passing through `x` again on the way, and their letters spell `w`. -/
inductive Travels (I : List (Band β)) (x : ℕ × ℕ) : List β → ℕ × ℕ → Prop
  | nil : Travels I x [] x
  | snoc {w y z b} : Travels I x w y → (y = x → w = []) → b ∈ I → b.Takes y z → Travels I x (w ++ [b.letter]) z

namespace Band

variable {I : List (Band β)} {K p : ℕ}

/-- The intervals are laid side by side, with room for `K` points each. The numbers `0` and `1` are kept free. -/
def address (K : ℕ) (x : ℕ × ℕ) : ℕ := 2 + x.1 * K + x.2

theorem two_le_address (K : ℕ) (x : ℕ × ℕ) : 2 ≤ address K x := by unfold address; omega

theorem address_inj {x y : ℕ × ℕ} (hx : x.2 < K) (hy : y.2 < K) : address K x = address K y ↔ x = y := by
  refine ⟨fun h => ?_, congrArg _⟩
  have gap (a b : ℕ) (lt : a < b) : a * K + K ≤ b * K := Nat.succ_mul .. ▸ Nat.mul_le_mul_right K lt
  have same : x.1 = y.1 := by have := gap x.1 y.1; have := gap y.1 x.1; unfold address at h; omega
  exact Prod.ext same (by simpa [address, same] using h)

/-- The strands of a band, except that the one that would arrive at `p` is led to `1` instead. -/
def strips (K p : ℕ) (b : Band β) : List (Strip β) :=
  let s := 2 + b.source * K + b.start
  let t := 2 + b.target * K + b.finish
  [⟨s, t, min b.width (p - t), ⟨[b.letter]⟩⟩,
    ⟨s + (p - t), 1, min b.width (p + 1 - t) - (p - t), ⟨[b.letter]⟩⟩,
    ⟨s + (p + 1 - t), t + (p + 1 - t), b.width - (p + 1 - t), ⟨[b.letter]⟩⟩]

omit [Coded β] in
theorem moves_strips {a c : ℕ} {w : Word β} : Strip.Moves (⟨0, p, 1, ⟨[]⟩⟩ :: I.flatMap (strips K p)) a w c ↔
    a = 0 ∧ w = ⟨[]⟩ ∧ c = p ∨ ∃ b ∈ I, ∃ x y, b.Takes x y ∧
      a = address K x ∧ w = ⟨[b.letter]⟩ ∧ c = if address K y = p then 1 else address K y := by
  constructor
  · rintro ⟨s, mem, inside, rfl, rfl⟩
    obtain rfl | mem := List.mem_cons.1 mem
    · exact .inl (by simpa using inside)
    obtain ⟨b, hb, mem⟩ := List.mem_flatMap.1 mem
    refine .inr ⟨b, hb, _, _, ⟨a - (2 + b.source * K + b.start), ?_, rfl, rfl⟩, ?_⟩ <;>
      simp only [strips, List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      obtain rfl | rfl | rfl := mem <;> dsimp only at inside ⊢ <;> (try split_ifs) <;>
      (try simp only [address] at *) <;> first | omega | exact ⟨by omega, trivial, by first | trivial | omega⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨b, hb, _, _, ⟨k, lt, rfl, rfl⟩, rfl, rfl, rfl⟩)
    · exact ⟨_, List.mem_cons_self, by simp⟩
    suffices Strip.Moves (strips K p b) _ _ _ from
      this.imp fun s h => ⟨List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨b, hb, h.1⟩), h.2⟩
    simp only [Strip.Moves, strips, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      true_and]
    split_ifs with back <;> simp only [address, and_true] at back ⊢ <;> omega

omit [Coded β] in
/-- The strips define an injective partial map. -/
theorem moves_strips_injective {p : ℕ × ℕ} (exchange : IsExchange I)
    (inside : ∀ {b x y}, b ∈ I → b.Takes x y → x.2 < K ∧ y.2 < K) {a c a' c' : ℕ} {w w' : Word β}
    (moves : Strip.Moves (⟨0, address K p, 1, ⟨[]⟩⟩ :: I.flatMap (strips K (address K p))) a w c)
    (moves' : Strip.Moves (⟨0, address K p, 1, ⟨[]⟩⟩ :: I.flatMap (strips K (address K p))) a' w' c') :
    a = a' ↔ c = c' := by
  have two := two_le_address K
  rw [moves_strips] at moves moves'
  obtain ⟨rfl, -, rfl⟩ | ⟨b, hb, x, y, h, rfl, -, rfl⟩ := moves <;>
    obtain ⟨rfl, -, rfl⟩ | ⟨b', hb', x', y', h', rfl, -, rfl⟩ := moves'
  · simp
  · grind
  · grind
  · rw [address_inj (inside hb h).1 (inside hb' h').1, exchange b hb b' hb' _ _ _ _ h h',
      ← address_inj (inside hb h).2 (inside hb' h').2]
    have := two y
    have := two y'
    split_ifs <;> omega

omit [Coded β] in
/-- A path along the strips has not yet begun, or has followed the strand of `p` once around, or is on its way. -/
theorem travels_of_reaches {p : ℕ × ℕ} {c : ℕ} {w : Word β}
    (inside : ∀ {b x y}, b ∈ I → b.Takes x y → x.2 < K ∧ y.2 < K) (start : p.2 < K)
    (reaches : Strip.Reaches (⟨0, address K p, 1, ⟨[]⟩⟩ :: I.flatMap (strips K (address K p))) w c) :
    c = 0 ∧ w.toList = [] ∨ c = 1 ∧ w.toList ≠ [] ∧ Travels I p w.toList p ∨
      ∃ y, c = address K y ∧ y.2 < K ∧ Travels I p w.toList y ∧ (y = p → w.toList = []) := by
  have two := two_le_address K
  induction reaches with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @snoc u a _ _ _ moves ih =>
    obtain ⟨rfl, rfl, rfl⟩ | ⟨b, hb, x, y, takes, rfl, rfl, rfl⟩ := moves_strips.1 moves
    · have nil : (u ++ ⟨[]⟩).toList = [] := by
        obtain h | h | ⟨y, h, -⟩ := ih
        exacts [by simpa using h, by omega, by have := two y; omega]
      exact .inr (.inr ⟨p, rfl, start, by rw [nil]; exact .nil, fun _ => nil⟩)
    obtain ⟨x', eq, lt, before, fresh⟩ := (ih.resolve_left fun h => by have := two x; omega).resolve_left
      fun h => by have := two x; omega
    obtain rfl := (address_inj (inside hb takes).1 lt).1 eq
    have after := before.snoc fresh hb takes
    simp only [address_inj (inside hb takes).2 start]
    split_ifs with back
    · exact .inr (.inl ⟨rfl, by simp, back ▸ after⟩)
    · exact .inr (.inr ⟨y, rfl, (inside hb takes).2, after, (absurd · back)⟩)

/-- More than any position that occurs. -/
def room (I : List (Band β)) (k : ℕ) : ℕ := (I.map fun b => b.start + b.finish + b.width).sum + k + 1

omit [Coded β] in
theorem Takes.lt_room {b : Band β} {x y : ℕ × ℕ} (h : b.Takes x y) (mem : b ∈ I) (k : ℕ) :
    x.2 < room I k ∧ y.2 < room I k := by
  obtain ⟨j, lt, rfl, rfl⟩ := h
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun b => b.start + b.finish + b.width) mem)
  simp only [room]
  omega

end Band

open Band in
/-- **Tracing.** One can find the itinerary of a point until it first returns or comes to a dead end. -/
theorem canFind_itinerary : CanFind (fun ((I, _, _) : List (Band β) × ℕ × Binary ℕ) => IsExchange I)
    fun (I, i, k) (w : Word β) => ∃ y, Travels I (i, k.val) w.toList y ∧
      (y = (i, k.val) ∧ w.toList ≠ [] ∨ ∀ b ∈ I, ∀ z, ¬ b.Takes y z) := by
  refine ⟨fun (I, i, k) => Strip.journey
    (⟨0, 2 + i * room I k.val + k.val, 1, ⟨[]⟩⟩ :: I.flatMap (strips (room I k.val) (2 + i * room I k.val + k.val))),
    by polytime, fun (I, i, ⟨k⟩) exchange => ?_⟩
  have inside {b x y} (mem : b ∈ I) (h : b.Takes x y) := h.lt_room mem k
  have start : (i, k).2 < room I k := by unfold room; omega
  dsimp only
  generalize room I k = K at inside start
  rw [show 2 + i * K + k = address K (i, k) from rfl]
  generalize (i, k) = p at start
  have two := two_le_address K
  obtain ⟨c, reaches, dead⟩ := Strip.journey_spec (J := ⟨0, address K p, 1, ⟨[]⟩⟩ :: I.flatMap (strips K (address K p)))
    (moves_strips_injective exchange inside) (by simp only [moves_strips]; grind)
  generalize Strip.journey _ = w at reaches ⊢
  obtain ⟨rfl, -⟩ | ⟨-, ne, closed⟩ | ⟨y, rfl, -, travels, -⟩ := travels_of_reaches inside start reaches
  · exact (dead _ _ (moves_strips.2 (.inl ⟨rfl, rfl, rfl⟩))).elim
  · exact ⟨p, closed, .inl ⟨rfl, ne⟩⟩
  · exact ⟨y, travels, .inr fun b hb z takes => dead _ _ (moves_strips.2 (.inr ⟨b, hb, y, z, takes, rfl, rfl, rfl⟩))⟩

end MappingClasses
