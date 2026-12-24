import RandomWiring.Wiring.DoublePath
import RandomWiring.Wiring.SideWires

/-!
# A double path in a forest gives a gadget

Once the double path is placed in a window, each address ends in a definite round, whatever the wiring is. The nodes of
the gadget are those of the double path and the ends of the short addresses that stay in the window.
-/

noncomputable section
namespace RandomWiring
open Finset Exploration

variable {a h : ℕ} {W : Wiring a h} {route : Route a}

namespace Exploration.Address
variable (r : Fin h → ℕ) (H : ℕ)

/-- The round in which the last wire of an address begins, if the initial column `y` is placed in round `r y`. -/
def origin : Address a h → ℤ
  | root x => r x.1
  | step α _ => origin α + if α.descends then -1 else 1

/-- The round in which an address ends. -/
def round (α : Address a h) : ℤ := α.origin r + if α.descends then -1 else 1

/-- All nodes on the way lie in the rounds `1, …, H`. The last one is not counted. -/
def Within : Address a h → Prop
  | root _ => True
  | step α _ => Within α ∧ 1 ≤ α.round r ∧ α.round r ≤ H

variable {r H} {α : Address a h}

theorem round_step (down : α.descends = true) (j : Fin a) : (α.step (.inl j)).round r = α.round r - 1 := by
  simp only [round, origin, descends, down, ite_true]
  omega

theorem round_straight (down : α.descends = true) (ω : List (Fin a)) :
    (α.straight ω).round r = α.round r - ω.length := by
  induction ω generalizing α with
  | nil => simp [straight]
  | cons j ω ih =>
    rw [straight, ih (α := α.step (.inl j)) down, round_step down, List.length_cons]
    omega

theorem within_straight (down : α.descends = true) (within : α.Within r H) (ω : List (Fin a))
    (room : ω.length ≤ α.round r ∧ α.round r ≤ H) : (α.straight ω).Within r H := by
  induction ω generalizing α with
  | nil => exact within
  | cons j ω ih =>
    rw [List.length_cons] at room
    exact ih (α := α.step (.inl j)) down ⟨within, by omega⟩ (by rw [round_step down]; omega)

end Exploration.Address

/-- In a forest, a function of the columns can be prescribed on the initial columns and through the addresses. -/
theorem Exploration.Seed.IsForest.exists_label {B : Seed a h} {S : Finset (Address a h)} (forest : B.IsForest S W)
    {X : Type} (f : Fin h → X) (g : Address a h → X) :
    ∃ label : Fin h → X, (∀ y ∈ B.columns, label y = f y) ∧ ∀ α ∈ S, label (α.column W) = g α := by
  have distinct : Function.Injective fun α : S => α.1.column W := fun α β same =>
    Subtype.ext ((forest β β.2).2 α α.2 same)
  exact ⟨Function.extend (fun α : S => α.1.column W) (g ·) f,
    fun y initial => Function.extend_apply' _ _ _ fun ⟨α, ends⟩ => (forest α α.2).1 (ends ▸ initial),
    fun α mem => distinct.extend_apply _ _ ⟨α, mem⟩⟩

namespace DoublePath
variable (path : DoublePath W route) (H : ℕ)

open Classical in
/-- The round of a node of the double path. -/
def roundOf (y : Fin h) : ℕ :=
  (H + 1) / 2 + if mem : ∃ k p, k ≤ path.length ∧ y = path.column p k then mem.choose else 0

theorem roundOf_column (p : Fin 2) {k : ℕ} (le : k ≤ path.length) :
    path.roundOf H (path.column p k) = (H + 1) / 2 + k := by
  have mem : ∃ k' p', k' ≤ path.length ∧ path.column p k = path.column p' k' := ⟨k, p, le, rfl⟩
  obtain ⟨p', le', same⟩ := mem.choose_spec
  rw [roundOf, dite_eq_left mem]
  exact congrArg _ ((path.column_eq_iff _ _ _ _ le le').1 same).1.symm

/-- Go down from the source through input 0, `n + 1` times. -/
def belowSource (n : ℕ) : Address a h :=
  (Address.root (path.column 0 0, .inl path.first)).straight (List.replicate n path.first)

theorem starts_belowSource (n : ℕ) : path.seed.Starts (path.belowSource n) := by
  refine Seed.Starts.straight ⟨path.column_mem 0 (Nat.zero_le _), fun mem => ?_⟩ _
  obtain ⟨p, k, lt, ⟨-, ⟨⟩⟩ | ⟨same, -⟩⟩ := path.mem_ports.1 mem
  cases ((path.column_eq_iff _ _ _ _ (Nat.zero_le _) lt).1 same).1

theorem length_belowSource (n : ℕ) : (path.belowSource n).length = n := by simp [belowSource, Address.length]

theorem descends_belowSource (n : ℕ) : (path.belowSource n).descends = true := Address.descends_straight _ _

theorem round_entry :
    (Address.root (path.column 0 0, .inl path.first)).round (path.roundOf H) = ((H + 1) / 2 : ℕ) - 1 := by
  have source := path.roundOf_column H 0 (Nat.zero_le _)
  simp only [Address.round, Address.origin, Address.descends, Sum.isLeft_inl, ite_true]
  omega

theorem round_belowSource (n : ℕ) : (path.belowSource n).round (path.roundOf H) = ((H + 1) / 2 : ℕ) - 1 - n := by
  rw [belowSource, Address.round_straight rfl, round_entry, List.length_replicate]

theorem arrival_belowSource (n : ℕ) : (path.belowSource n).arrival W =
    output (W.down (path.column 0 0, path.first) (List.replicate (n + 1) path.first)) :=
  Address.arrival_straight (v := W (path.column 0 0, path.first)) rfl _

/-- The short addresses that go down to round 0. The wires that enter the gadget are among their last wires. -/
def bottomAddresses (pos : 0 < H) : BottomAddresses path.seed H where
  addresses := (path.seed.ball (2 * H)).filter fun α => α.descends = true ∧ α.round (path.roundOf H) = 0
  target := path.belowSource ((H + 1) / 2 - 1)
  target_mem := mem_filter.2 ⟨Seed.mem_ball.2 ⟨path.starts_belowSource _, by rw [length_belowSource]; omega⟩,
    path.descends_belowSource _, by rw [round_belowSource]; omega⟩
  subset_ball := filter_subset _ _
  descends _ mem := (mem_filter.1 mem).2.1
  level α mem ω ω' same := by
    obtain ⟨-, down, zero⟩ := mem_filter.1 mem
    have rounds := congrArg (Address.round (path.roundOf H)) same
    rw [Address.round_straight down, Address.round_straight (path.descends_belowSource _), round_belowSource] at rounds
    omega

/-- The nodes of the gadget, with their rounds, their distances and their ports towards the double path. -/
structure Labels where
  nodes : Finset (Fin h)
  (round dist : Fin h → ℕ)
  parent : Fin h → Port a
  mem_nodes : ∀ y, y ∈ nodes ↔ y ∈ path.seed.columns ∨ ∃ α ∈ path.seed.ball (2 * H), α.column W = y ∧ α.length < 2 * H ∧
    α.Within (path.roundOf H) H ∧ 1 ≤ α.round (path.roundOf H) ∧ α.round (path.roundOf H) ≤ H
  initial : ∀ y ∈ path.seed.columns, round y = path.roundOf H y ∧ dist y = 0
  reached : ∀ α ∈ path.seed.ball (2 * H), round (α.column W) = (α.round (path.roundOf H)).toNat ∧
    dist (α.column W) = α.length + 1 ∧ parent (α.column W) = (α.arrival W).2

theorem exists_labels (forest : path.seed.IsForest (path.seed.ball (2 * H)) W) : Nonempty (path.Labels H) := by
  classical
  obtain ⟨round, round₀, round₁⟩ := forest.exists_label (path.roundOf H) fun α => (α.round (path.roundOf H)).toNat
  obtain ⟨dist, dist₀, dist₁⟩ := forest.exists_label (fun _ => 0) fun α => α.length + 1
  obtain ⟨parent, -, parent₁⟩ := forest.exists_label (fun _ => .inl path.first) fun α => (α.arrival W).2
  exact ⟨⟨_, round, dist, parent, mem_filter_univ, fun y mem => ⟨round₀ y mem, dist₀ y mem⟩,
    fun α mem => ⟨round₁ α mem, dist₁ α mem, parent₁ α mem⟩⟩⟩

theorem nextRound_eq (ρ : ℕ) (q : Port a) : nextRound ρ q = if q.isLeft then ρ - 1 else ρ + 1 := by cases q <;> rfl

namespace Labels
variable {path H} (L : path.Labels H) {α : Address a h} {y : Fin h} {q : Port a}

/-- The port `q` of the node `y` leads away from the double path. -/
def Outward (y : Fin h) (q : Port a) : Prop := y ∈ L.nodes ∧ ¬path.Uses y q ∧ (0 < L.dist y → q ≠ L.parent y)

theorem round_mem (short : 8 * path.length ≤ H) (y : Fin h) (mem : y ∈ L.nodes) : 1 ≤ L.round y ∧ L.round y ≤ H := by
  obtain initial | ⟨α, near, rfl, -, -, inside⟩ := (L.mem_nodes y).1 mem
  · obtain ⟨p, k, le, rfl⟩ := path.mem_columns.1 initial
    have := path.long
    rw [(L.initial _ initial).1, path.roundOf_column H p le]
    omega
  · rw [(L.reached α near).1]
    omega

/-- An address that stays in the window leaves its last node by an outward port. -/
theorem outward (near : α ∈ path.seed.ball (2 * H)) (within : α.Within (path.roundOf H) H)
    (leaves : α.departure W = (y, q)) :
    L.Outward y q ∧ L.dist y = α.length ∧ L.round y = α.origin (path.roundOf H) := by
  cases α with
  | root x =>
    obtain rfl : x = (y, q) := leaves
    obtain ⟨initial, free⟩ := (Seed.mem_ball.1 near).1
    obtain ⟨round, dist⟩ := L.initial y initial
    exact ⟨⟨(L.mem_nodes y).2 (.inl initial), mt path.mem_ports.2 free, by omega⟩, dist, congrArg _ round⟩
  | step α s =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((Address.departure_step s).symm.trans leaves)
    have near' := (Seed.isSearch_ball _).parent α s near
    obtain ⟨round, dist, parent⟩ := L.reached α near'
    refine ⟨⟨(L.mem_nodes _).2 (.inr ⟨α, near', rfl, (Seed.mem_ball.1 near).2, within⟩), fun uses => ?_,
      fun _ => parent ▸ leave_ne _ _⟩, dist, ?_⟩
    · cases dist.symm.trans (L.initial _ (path.seed.column_mem _ (path.mem_ports.2 uses))).2
    · rw [round]
      exact Int.toNat_of_nonneg (le_trans (by decide) within.2.1)

/-- Conversely, every outward port has such an address. -/
theorem exists_address (outward : L.Outward y q) :
    ∃ α ∈ path.seed.ball (2 * H), α.Within (path.roundOf H) H ∧ α.departure W = (y, q) := by
  obtain initial | ⟨α, near, rfl, short, within⟩ := (L.mem_nodes y).1 outward.1
  · exact ⟨.root (y, q), Seed.mem_ball.2 ⟨⟨initial, mt path.mem_ports.1 outward.2.1⟩, Nat.zero_le _⟩, trivial, rfl⟩
  · obtain ⟨-, dist, parent⟩ := L.reached α near
    obtain ⟨s, rfl⟩ := exists_leave (parent ▸ outward.2.2 (by omega))
    exact ⟨α.step s, Seed.mem_ball.2 ⟨(Seed.mem_ball.1 near).1, short⟩, within, rfl⟩

/-- The gadget. -/
def gadget (short : 8 * path.length ≤ H) (small : (#path.seed.columns + #(path.seed.ball (2 * H))) * a ≤ a ^ (3 * H)) :
    Gadget W route H where
  path := path
  short := short
  nodes := L.nodes
  round := L.round
  dist := L.dist
  parent := L.parent
  round_mem := L.round_mem short
  small := by
    have subset : L.nodes ⊆ path.seed.columns ∪ (path.seed.ball (2 * H)).image (Address.column W) := fun y mem =>
      mem_union.2 (((L.mem_nodes y).1 mem).imp_right fun ⟨α, near, ends, _⟩ => mem_image.2 ⟨α, near, ends⟩)
    grw [card_le_card subset, card_union_le, card_image_le, small]
  on_path p k le :=
    have initial := path.column_mem p le
    ⟨(L.mem_nodes _).2 (.inl initial), (L.initial _ initial).2,
      (L.initial _ initial).1.trans (path.roundOf_column H p le)⟩
  of_dist_zero y mem zero := by
    obtain initial | ⟨α, near, rfl, -⟩ := (L.mem_nodes y).1 mem
    · exact path.mem_columns.1 initial
    · cases (L.reached α near).2.1.symm.trans zero
  toward y mem pos y' q' mate := by
    obtain initial | ⟨α, near, rfl, -, within, inside⟩ := (L.mem_nodes y).1 mem
    · exact absurd (L.initial y initial).2 pos.ne'
    obtain ⟨round, dist, parent⟩ := L.reached α near
    rw [parent] at mate ⊢
    obtain ⟨outward, dist', round'⟩ := L.outward near within ((mate_mate W _).symm.trans mate)
    refine ⟨outward.1, by omega, ?_, outward.2⟩
    rw [nextRound_eq, Address.isLeft_arrival, round]
    rw [Address.round] at inside ⊢
    cases down : α.descends <;>
      simp only [down, Bool.not_true, Bool.not_false, reduceCtorEq, ↓reduceIte] at inside ⊢ <;> omega
  away y mem near q unused other low high y' q' mate := by
    obtain ⟨α, inBall, within, leaves⟩ := L.exists_address ⟨mem, unused, other⟩
    obtain ⟨-, dist, round⟩ := L.outward inBall within leaves
    have arrives : α.arrival W = (y', q') := by rw [Address.arrival, leaves, mate]
    have next : α.round (path.roundOf H) = nextRound (L.round y) q := by
      rw [Address.round, ← round, ← α.isLeft_departure W, leaves]
      rw [nextRound_eq] at low ⊢
      dsimp only
      split_ifs at low ⊢ <;> omega
    have labels := L.reached α inBall
    rw [Address.column, arrives] at labels
    exact ⟨(L.mem_nodes _).2 (.inr ⟨α, inBall, congrArg Prod.fst arrives, by omega, within, by omega⟩),
      dist ▸ labels.2.1, labels.1.trans (by omega), labels.2.2⟩
  reads_target := by
    have := path.long
    obtain ⟨n, half⟩ : ∃ n, (H + 1) / 2 = n + 1 + 1 := ⟨(H + 1) / 2 - 2, by omega⟩
    have length := path.length_belowSource n
    have round := path.round_belowSource H n
    have near : path.belowSource n ∈ path.seed.ball (2 * H) := Seed.mem_ball.2 ⟨path.starts_belowSource n, by omega⟩
    have within : (path.belowSource n).Within (path.roundOf H) H :=
      Address.within_straight (α := .root (path.column 0 0, .inl path.first)) (r := path.roundOf H) (H := H) rfl trivial
        (List.replicate n path.first) (by rw [round_entry, List.length_replicate]; omega)
    refine ⟨_, (L.mem_nodes _).2 (.inr ⟨_, near, rfl, by omega, within, by omega⟩),
      (L.reached _ near).1.trans (by omega), ?_⟩
    rw [Address.column, arrival_belowSource, target, half, List.replicate_succ' (n := n + 1), W.down_append]
    rfl

/-- The inputs of a node in round 1 are outward. -/
theorem outward_input (short : 8 * path.length ≤ H) (mem : y ∈ L.nodes) (first : L.round y = 1) (j : Fin a) :
    L.Outward y (.inl j) := by
  have new : y ∉ path.seed.columns := fun initial => by
    have := path.long
    rw [(L.initial y initial).1, roundOf] at first
    omega
  refine ⟨mem, fun uses => new (path.seed.column_mem _ (path.mem_ports.2 uses)), fun _ same => ?_⟩
  obtain ⟨α, near, rfl, -, within, -⟩ := ((L.mem_nodes y).1 mem).resolve_left new
  obtain ⟨round, -, parent⟩ := L.reached α near
  obtain ⟨outward, -, origin⟩ := L.outward near within (y := (α.departure W).1) (q := (α.departure W).2) rfl
  have up : α.descends = false := by simpa [← parent, ← same] using (α.isLeft_arrival W).symm
  have := L.round_mem short _ outward.1
  rw [Address.round, up, ite_eq_right Bool.false_ne_true] at round
  omega

end Labels

/-- If the neighbourhood of a double path is a forest, then it is a gadget. -/
theorem exists_gadget (pos : 0 < H) (short : 8 * path.length ≤ H)
    (small : (#path.seed.columns + #(path.seed.ball (2 * H))) * a ≤ a ^ (3 * H))
    (forest : path.seed.IsForest (path.seed.ball (2 * H)) W) :
    ∃ G : Gadget W route H, (path.bottomAddresses H pos).Names W G.bottom := by
  obtain ⟨L⟩ := path.exists_labels H forest
  refine ⟨L.gadget short small, (path.arrival_belowSource _).trans ?_, fun v mem => ?_⟩
  · rw [show (H + 1) / 2 - 1 + 1 = (H + 1) / 2 by omega]
    rfl
  obtain ⟨⟨y, j⟩, reads, rfl⟩ := mem_image.1 mem
  have lowest := mem_filter.1 (mem_product.1 reads).1
  have first : L.round y = 1 := lowest.2
  obtain ⟨α, near, within, leaves⟩ := L.exists_address (L.outward_input (y := y) short lowest.1 first j)
  have down : α.descends = true := by rw [← α.isLeft_departure W, leaves]; rfl
  refine ⟨α, mem_filter.2 ⟨near, down, ?_⟩, by rw [Address.arrival, leaves]; rfl⟩
  rw [Address.round, ← (L.outward near within leaves).2.2, first, ite_eq_left down]
  rfl

end DoublePath
end RandomWiring
