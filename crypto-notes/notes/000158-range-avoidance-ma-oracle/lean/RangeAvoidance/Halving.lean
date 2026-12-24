import RangeAvoidance.Halving.Solve
import RangeAvoidance.Halving.Decide

/-!
# The binary search takes polynomial time

A state of the search has a short description, and a step takes two verdicts and one first preimage.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

namespace Layout

/-- A state is written as the tuple of its fields. -/
instance {N : ℕ} {L : Layout N} : Coded L.State :=
  .comap (fun s : L.State => (s.height, s.source, s.word, s.before, s.path, s.done, s.roots))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h => by cases h; rfl

variable {α Ω : Type} {e : α → Tree} {K : Questions Ω} {N : α → ℕ} {L : ∀ a, Layout (N a)}
  {G : ∀ a, Ω → Str (N a) → Str (L a).B} {s : ∀ a, (L a).State}

@[ptime] theorem ptime_state {h w d : α → ℕ} {σs τs : ∀ a, (L a).Roots} {τ : ∀ a, Str (N a)} {path : α → List F2}
    (fields : PTime e fun a => (h a, σs a, w a, τ a, path a, d a, τs a)) :
    PTime e fun a => (⟨h a, σs a, w a, τ a, path a, d a, τs a⟩ : (L a).State) := fields
@[ptime] theorem ptime_height (hs : PTime e s) : PTime e fun a => (s a).height := PTree.fst hs
@[ptime] theorem ptime_source (hs : PTime e s) : PTime e fun a => (s a).source := (PTree.snd hs).fst
@[ptime] theorem ptime_word (hs : PTime e s) : PTime e fun a => (s a).word := (PTree.snd hs).snd.fst
@[ptime] theorem ptime_before (hs : PTime e s) : PTime e fun a => (s a).before := (PTree.snd hs).snd.snd.fst
@[ptime] theorem ptime_path (hs : PTime e s) : PTime e fun a => (s a).path := (PTree.snd hs).snd.snd.snd.fst
@[ptime] theorem ptime_done (hs : PTime e s) : PTime e fun a => (s a).done := (PTree.snd hs).snd.snd.snd.snd.fst
@[ptime] theorem ptime_roots (hs : PTime e s) : PTime e fun a => (s a).roots := (PTree.snd hs).snd.snd.snd.snd.snd

namespace Efficient

theorem current (hL : Efficient e L G K) (hs : PTime e s) : Readable e K fun a ω => (s a).current (G a ω) := by
  have := hL.G.inputs
  have := hL.G.outputs
  have derived := hL.derived (h := fun a => min ((s a).height + (s a).path.length) (N a))
    (l := fun a => if (s a).path = [] then (s a).done else (s a).word)
    (τ := fun a => if (s a).path = [] then (L a).previous (s a).roots (s a).done else (s a).before) (by ptime)
    (fun _ => min_le_right _ _) (ptime_source hs) (by ptime) (by ptime)
  refine ((derived.weaken.on (path := fun p : Σ _ : α, List F2 => (s p.1).path ++ p.2) (by ptime)).apply (fun p y =>
    if (s p.1).height + (s p.1).path.length ≤ N p.1 then y else ofList (L p.1).B ((s p.1).path ++ p.2)) (by ptime)).congr
    fun p ω => ?_
  by_cases le : (s p.1).height + (s p.1).path.length ≤ N p.1
  · simp only [State.current, State.sequence, ite_eq_left le, min_eq_left le]
  · simp only [State.current, State.sequence, ite_eq_right le, initial]

theorem step (hL : Efficient e L G K) (hs : PTime e s) :
    Finds e K.merlin fun a ω y => (s a).Small → y = (s a).step (G a ω) := by
  have := hL.G.inputs
  have := hL.G.outputs
  have := hL.J
  have verdict (b : F2) := hL.verdict (h := fun a => min ((s a).height - 1) (N a))
    (Y := fun a ω => ((s a).current (G a ω)).half b) (by ptime) (fun _ => min_le_right _ _)
    ((hL.current hs).weaken.on (.cons (.const b) .var))
  have verdicts := (verdict 0).pair (verdict 1)
  have top := (verdicts.pair (((hL.current hs).on .nil).viaArthur hL.G.outputs)).apply (fun a v =>
    if (s a).height = 0 then v.2 else join (L a).B fun b => (if b = 0 then v.1.1 else v.1.2).getD fun _ => 0) (by ptime)
  have label := top.comp (fun a ω y => first (G a ω · = y)) (hL.G.weaken.preimage (.of_ptime .var))
  refine (verdicts.pair (top.pair label)).map (fun a v =>
    if (s a).height ≠ 0 ∧ v.1.1 = none then Sum.inl ((s a).half 0)
    else if (s a).height ≠ 0 ∧ v.1.2 = none then .inl ((s a).half 1)
    else v.2.2.elim (.inr v.2.1) fun τ => .inl ((s a).advance τ)) (by unfold State.half State.advance State.whole; ptime) ?_
  rintro a ω _ rfl ⟨short, -⟩
  have two (f : F2 → Option (Str (N a))) (b : F2) : (if b = 0 then f 0 else f 1) = f b := by
    rcases F2.eq_zero_or_one b with rfl | rfl <;> simp
  simp only [min_eq_left (show (s a).height - 1 ≤ N a by omega), ← State.verdicts.eq_1, two]
  rfl

/-- **Claim 8.17, second part.** The search ends at the same string for all answers to the borderline questions, and takes
polynomial time. -/
theorem solve (hL : Efficient e L G K) : Computes e K.merlin fun a ω => (L a).solve (G a ω) := by
  have hN := hL.G.inputs
  have := hL.G.outputs
  have := hL.J
  refine Computes.apply (f := fun a ω => (L a).search (G a ω) ((N a + 2) * (L a).J)) ?_
    (fun _ x => x.elim (fun _ _ => 0) fun y => y) (by ptime)
  refine Finds.iterate (f := fun a ω => Sum.elim (State.step (G a ω)) .inr) (fun _ x => ∀ s, x = .inl s → s.Small) ?_
    (by ptime) (by unfold State.whole; ptime) ?_ fun a ω i _ s eq => ?_
  · refine (hL.weaken.step (s := fun p : Σ a, (L a).State ⊕ Str (L a).B => p.2.elim (fun s => s) fun _ => .whole _ 0 fun _ _ => 0)
      (by unfold State.whole; ptime)).map (fun p y => p.2.elim (fun _ => y) fun z => .inr z) (by ptime) ?_
    rintro ⟨a, s | z⟩ ω y right small
    exacts [right (small s rfl), rfl]
  · have paths : Bounded e fun a => {l : List F2 // l.length ≤ N a + 1} := (Bounded.const F2).list hN.succ.pbound
    obtain ⟨b, hb, le⟩ : Bounded e fun a => Fin (N a + 2) × (L a).Roots × Fin (L a).J × Str (N a) ×
      {l : List F2 // l.length ≤ N a + 1} × Fin (L a).J × (L a).Roots ⊕ Str (L a).B := by ptime
    refine ⟨b, hb, ?_⟩
    rintro a ⟨s | y, small⟩
    · obtain ⟨short, word, done⟩ := small s rfl
      exact le a (.inl (⟨s.height, by omega⟩, s.source, ⟨_, word⟩, s.before, ⟨s.path, by omega⟩, ⟨_, done⟩, s.roots))
    · exact le a (.inr y)
  · have valid := (L a).search_valid (G a ω) i
    rw [search, eq] at valid
    exact valid.1.small

end Efficient

end Layout

end RangeAvoidance
