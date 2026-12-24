import SixRounds.Birthday.Simulator
import SixRounds.Simulators.Loops

/-!
# The simulator runs in polynomial time

This holds for every network whose operations take polynomial time.
-/

noncomputable section
namespace SixRounds.Birthday
open Cryptography Complexity

namespace Network

/-! ## The memory grows slowly -/

section
variable {r : ℕ} {K Tag W X : Type} (net : Network r K Tag W X)

/-- The number of entries and unused words. -/
def load (M : Memory r Tag W) : ℕ := M.1.length + M.2.length

theorem path_eq_mapIdx (d : Bool) (σ : Vertex r K X) (ys : List W) :
    net.path d σ ys = ys.mapIdx fun i y => (net.point d ((ys.take i).foldl (net.next d) σ), y) := by
  induction ys generalizing σ with
  | nil => rfl
  | cons y ys ih => simp [path, ih]

theorem load_draw (M : Memory r Tag W) (z : Point r Tag W) : load (draw M z) ≤ load M + 2 := by
  simp only [load, draw, List.length_append, List.length_singleton, List.length_tail]
  omega

theorem load_finish (M : Memory r Tag W) (d : Bool) (a b : Vertex r K X) : load (net.finish M d a b) ≤ load M + 2 := by
  have := net.width
  simp only [load, finish, fill, path_eq_mapIdx, List.length_append, List.length_mapIdx, List.length_take, List.length_drop,
    net.length_solve]
  omega

theorem load_advance (M : Memory r Tag W) (f : K × Bool × X → X) : load ((net.advance M).run f) ≤ load M + 2 := by
  unfold advance
  split
  · exact load_draw _ _
  · rw [QueryAlg.run_bind, QueryAlg.run_ret]
    split
    exacts [net.load_finish _ _ _ _, Nat.le_add_right _ _]

theorem load_cascade (n : ℕ) (M : Memory r Tag W) (f : K × Bool × X → X) :
    load ((net.cascade n M).run f) ≤ load M + 2 * n := by
  induction n generalizing M with
  | zero => exact le_rfl
  | succ n ih =>
    have := net.load_advance M f
    rw [cascade, QueryAlg.run_bind]
    exact (ih _).trans (by omega)

end

/-! ## The steps of the simulator -/

universe u v

/-- The data of the networks have codes of polynomial length, and their operations take polynomial time. -/
structure Computed {α : Type u} (e : α → Tree) {r : ℕ} {K Tag W X : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (Tag a)]
    [∀ a, Coded (W a)] [∀ a, Coded (X a)] (net : ∀ a, Network r (K a) (Tag a) (W a) (X a)) : Prop where
  short : Bounded e K ∧ Bounded e Tag ∧ Bounded e W ∧ Bounded e X
  w : PTime e fun a => (net a).w
  flip : PTime (ext e fun a => Entry r (Tag a) (W a)) fun p => (net p.1).flip p.2
  point : PTime (ext e fun a => Bool × Vertex r (K a) (X a)) fun p => (net p.1).point p.2.1 p.2.2
  next : PTime (ext e fun a => Bool × Vertex r (K a) (X a) × W a) fun p => (net p.1).next p.2.1 p.2.2.1 p.2.2.2
  between : PTime (ext e fun a => Point r (Tag a) (W a) × Point r (Tag a) (W a)) fun p => (net p.1).between p.2.1 p.2.2
  solve : PTime (ext e fun a => Bool × Vertex r (K a) (X a) × X a) fun p => (net p.1).solve p.2.1 p.2.2.1 p.2.2.2

namespace Computed
variable {α : Type u} {α' : Type v} {e : α → Tree} {e' : α' → Tree} {r : ℕ} {K Tag W X : α → Type} [∀ a, Coded (K a)]
  [∀ a, Coded (Tag a)] [∀ a, Coded (W a)] [∀ a, Coded (X a)] {net : ∀ a, Network r (K a) (Tag a) (W a) (X a)}
  {T : ∀ a, List (Entry r (Tag a) (W a))} {M : ∀ a, Memory r (Tag a) (W a)} {d : α → Bool} {σ τ : ∀ a, Vertex r (K a) (X a)}
  {z : ∀ a, Point r (Tag a) (W a)}

theorem pull (h : Computed e net) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) : Computed e' fun a => net (φ a) :=
  have along {ι β : α → Type} [∀ a, Coded (ι a)] [∀ a, Coded (β a)] {f : ∀ p : Σ a, ι a, β p.1} (h : PTime (ext e ι) f) :
      PTime (ext e' fun a => ι (φ a)) fun p => f ⟨φ p.1, p.2⟩ :=
    h.pull (fun p : Σ a, ι (φ a) => ⟨φ p.1, p.2⟩) (hφ.ext_map ι)
  have ⟨bK, bTag, bW, bX⟩ := h.short
  ⟨⟨bK.pull φ hφ, bTag.pull φ hφ, bW.pull φ hφ, bX.pull φ hφ⟩, h.w.pull φ hφ,
    along (β := fun a => Entry r (Tag a) (W a)) h.flip, along (β := fun a => Point r (Tag a) (W a)) h.point,
    along (β := fun a => Vertex r (K a) (X a)) h.next, along (β := fun a => Vertex r (K a) (X a)) h.between,
    along (β := fun a => List (W a)) h.solve⟩

@[ptime] theorem ptime_ahead (hd : PTime e d) (hσ : PTime e σ) : PTime e fun a => ahead (d a) (σ a) := by
  unfold ahead
  ptime

@[ptime] theorem ptime_draw (hM : PTime e M) (hz : PTime e z) : PTime e fun a => draw (M a) (z a) := by
  unfold draw
  ptime

@[ptime] theorem pquery_askAll [∀ a, Nonempty (X a)] {l : ∀ a, List (Bool × Vertex r (K a) (X a))} (bK : Bounded e K)
    (bX : Bounded e X) (hl : PTime e l) : PQuery e fun a => askAll (l a) := by
  refine (PQuery.loop
    (σ := fun a => List (Bool × Vertex r (K a) (X a) × Vertex r (K a) (X a)) × List (Bool × Vertex r (K a) (X a)))
    (L := fun _ m s => (askAll (s.2.take m)).bind fun answers => .ret (s.1 ++ answers))
    (fun _ s => s.2.head?.elim (.ret (.inr s.1)) fun c => .ask (queryAt c.1 c.2) fun y =>
      .ret (.inl (s.1 ++ [(c.1, c.2, start r c.2.2.1 (!c.1) y)], s.2.tail)))
    (fun a _ s => s.1.length + s.2.length ≤ (l a).length) ?_ (by simp) ?_
    (((SmallIf.length_le hl.length.pbound (by ptime)).prod (.length_le hl.length.pbound (by ptime))).mono
      fun _ _ ⟨_, _, _⟩ => by omega) hl.length (PTime.nil.pair hl) (by unfold queryAt start; ptime)
    (.ret (PTime.var.fst.append .nil))).congr fun a => by simp
  · rintro a m ⟨done, _ | ⟨⟨d, σ⟩, rest⟩⟩ <;> simp [askAll, QueryAlg.bind_assoc]
  · rintro a - ⟨done, _ | ⟨c, rest⟩⟩ s' f le run <;> cases run
    simp at le ⊢
    omega

variable (h : Computed e net)
include h

@[ptime] theorem ptime_both (hT : PTime e T) : PTime e fun a => (net a).both (T a) := by
  have := h.flip
  unfold both
  ptime

@[ptime] theorem ptime_points (hT : PTime e T) : PTime e fun a => (net a).points (T a) := by
  unfold points
  ptime

@[ptime] theorem ptime_answer (hT : PTime e T) (hz : PTime e z) : PTime e fun a => (net a).answer (T a) (z a) := by
  unfold answer
  ptime

section
variable (hT : PTime e T) (hd : PTime e d) (hσ : PTime e σ)
include hT hd hσ

@[ptime] theorem pdec_open : PDec e fun a => (net a).Open (T a) (d a) (σ a) := by
  have := h.point
  unfold Open
  ptime

@[ptime] theorem ptime_move : PTime e fun a => (net a).move (T a) (d a) (σ a) := by
  have := h.point
  have := h.next
  unfold move
  ptime

@[ptime] theorem ptime_tip : PTime e fun a => (net a).tip (T a) (d a) (σ a) := by
  have ⟨bK, _, _, bX⟩ := h.short
  unfold tip
  ptime

@[ptime] theorem ptime_reach : PTime e fun a => (net a).reach (T a) (d a) (σ a) := by
  unfold reach
  ptime

@[ptime] theorem pdec_approaching : PDec e fun a => (net a).Approaching (T a) (d a) (σ a) := by
  have := h.w
  unfold Approaching
  ptime

@[ptime] theorem pdec_isCheck : PDec e fun a => (net a).IsCheck (T a) (d a) (σ a) := by
  have := h.point
  unfold IsCheck Rising time
  ptime

end

@[ptime] theorem ptime_chains (hT : PTime e T) : PTime e fun a => (net a).chains (T a) := by
  have := h.between
  have := h.next
  unfold chains origin
  ptime

@[ptime] theorem ptime_finish (hM : PTime e M) (hd : PTime e d) (hσ : PTime e σ) (hτ : PTime e τ) :
    PTime e fun a => (net a).finish (M a) (d a) (σ a) (τ a) := by
  have ⟨⟨bK, _, _, bX⟩, w, _, point, next, _, solve⟩ := h
  simp only [finish, fill, path_eq_mapIdx, walk]
  ptime

variable [∀ a, Nonempty (X a)]

@[ptime] theorem pquery_advance (hM : PTime e M) : PQuery e fun a => (net a).advance (M a) := by
  have ⟨bK, _, _, bX⟩ := h.short
  have := h.point
  unfold advance
  ptime

omit [∀ a, Nonempty (X a)] in
theorem smallIf_load {n : α → ℕ} (hn : PTime e n) : SmallIf e fun a (M : Memory r (Tag a) (W a)) => load M ≤ n a :=
  have ⟨_, bTag, bW, _⟩ := h.short
  ((SmallIf.length_le hn.pbound (((Bounded.const _).prod (bTag.prod bW)).prod bW)).prod (.length_le hn.pbound bW)).mono
    fun _ _ le => ⟨(Nat.le_add_right _ _).trans le, (Nat.le_add_left _ _).trans le⟩

@[ptime] theorem pquery_cascade {n : α → ℕ} (hn : PTime e n) (hM : PTime e M) :
    PQuery e fun a => (net a).cascade (n a) (M a) := by
  refine PQuery.loop (L := fun a => (net a).cascade) (fun a M => ((net a).advance M).map .inl)
    (fun a i s => load s ≤ load (M a) + 2 * i) (fun a m s => ?_) (fun _ => le_rfl) (fun a i s s' f le run => ?_)
    ((h.smallIf_load (n := fun a => load (M a) + 2 * n a) (by unfold load; ptime)).mono fun _ _ ⟨_, _, _⟩ => by omega)
    hn hM (by ptime) (.ret .var)
  · rw [QueryAlg.map, QueryAlg.bind_assoc]
    rfl
  · have := (net a).load_advance s f
    rw [QueryAlg.run_map] at run
    cases run
    omega

end Computed

/-- **The simulator runs in polynomial time.** -/
theorem Computed.runsInPolyTime {α : Type} [Coded α] {r : ℕ} {K Tag X : α → Type} [∀ a, Coded (K a)] [∀ a, Coded (Tag a)]
    [∀ a, Coded (X a)] [∀ a, Nonempty (X a)] {n m : α → ℕ} {net : ∀ a, Network r (K a) (Tag a) (Str (n a)) (X a)}
    (h : Computed enc net) (hn : PTime enc n) (hm : PTime enc m) : RunsInPolyTime fun a => (net a).simulator (m a) := by
  have ⟨bK, _, bW, bX⟩ := h.short
  refine runsInPolyTime_of_step (d := fun _ => 0) (by ptime) (by ptime) bW (by ptime) (by ptime)
    (fun a i M => load M ≤ r * m a + r + i * (2 + 2 * (r * m a))) (fun a M hM => ?_) (fun a i M z f le => ?_)
    (bounded_of_smallIf ((h.pull _ ptree_ext).smallIf_load (by ptime)))
  · obtain ⟨ρ, rfl⟩ := mem_support_law.1 hM
    simp [load]
  · rw [QueryAlg.run_bind, Nat.succ_mul i]
    refine ((net a).load_cascade _ _ f).trans ?_
    have := load_draw M z
    split <;> omega

end Network

end SixRounds.Birthday
