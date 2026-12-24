import ConstantNoise.Programming.Routine

/-! # Routines one after the other, and routines on a part of the state

Each routine writes only to wires above those of its predecessors, so it leaves their results alone and costs add. -/

noncomputable section
namespace ConstantNoise
open Complexity
variable {σ τ υ α β γ : Type} [Store σ] [Store τ] [Store υ] [Bits α] [Bits β] [Bits γ] {lay : Layout σ}
  {src : Source} {m m' : Memory} {top used : ℕ} {s s' : σ} {c d : Cost}

/-! ## What a routine leaves alone -/

theorem Layout.writable_mono {top' used' : ℕ} (lo : top ≤ top') (hi : top' + used' ≤ top + used) :
    lay.writable top' used' ⊆ lay.writable top used :=
  fun _ h => h.imp_left fun ⟨a, b, _, _⟩ => ⟨a, b, by omega, by omega⟩

theorem Layout.wire_same (same : ∀ p ∉ lay.writable top used, m' p = m p) {i : ℕ} (h : i < top) :
    m'.wire i = m.wire i := by
  refine congrArg (Option.getD · 0) (same _ ?_)
  rintro (⟨-, -, le, -⟩ | ⟨z, e, -⟩)
  · exact Nat.not_le.2 h le
  · exact (lay.range z).1.ne e

theorem OnWires.keep {place : Idx α → ℕ} {a : α} (h : OnWires place a m) (low : ∀ i, place i < top)
    (same : ∀ p ∉ lay.writable top used, m' p = m p) : OnWires place a m' :=
  fun i => (Layout.wire_same same (low i)).trans (h i)

theorem OnWires.pair {p : Idx α → ℕ} {q : Idx β → ℕ} {a : α} {b : β} (ha : OnWires p a m) (hb : OnWires q b m) :
    OnWires (α := α × β) (Sum.elim p q) (a, b) m
  | .inl i => ha i
  | .inr j => hb j

theorem Layout.Ready.keep (h : lay.Ready src s m) (two : 2 ≤ top) (same : ∀ p ∉ lay.writable top used, m' p = m p)
    (holds : lay.Holds src s' m') : lay.Ready src s' m' where
  constants b := (Layout.wire_same same ((ZMod.val_lt b).trans_le two)).trans (h.constants b)
  holds := holds
  blank p hp := by
    refine (same p ?_).trans (h.blank p hp)
    have := lay.four_lt
    rintro (⟨e, -⟩ | ⟨z, e, -⟩)
    · omega
    · have := lay.range z
      omega

theorem Available.lt {input : Idx α → ℕ} {o : ℕ} (h : Available input top used o) (two : 2 ≤ top)
    (low : ∀ i, input i < top) : o < top + used := by
  rcases h with h | ⟨i, rfl⟩ | h
  exacts [by omega, Nat.lt_add_right _ (low i), h.2]

/-! ## Composition -/

variable {req req₂ : (Idx α → ℕ) → Prop} {prom prom₂ : ℕ → ℕ → (Idx β → ℕ) → Prop} {f f' : σ → α → Law (σ × β)}

theorem RoutineOn.weaken (h : RoutineOn req prom f c) (le : c ≤ d) (hreq : ∀ input, req₂ input → req input)
    (hprom : ∀ top used output, used ≤ c.wires → prom top used output → prom₂ top used output) :
    RoutineOn req₂ prom₂ f d := fun lay top start input two low ok => by
  obtain ⟨code, used, room, output, sizes, high, promise, run⟩ := h lay top start input two low (hreq _ ok)
  obtain ⟨time, _, _⟩ := le
  exact ⟨code, used, room, output, by omega, high, hprom _ _ _ (by omega) promise,
    fun P text src stack s a m ready wires => (run P text src stack s a m ready wires).le time⟩

theorem RoutineOn.le (h : RoutineOn req prom f c) (le : c ≤ d) : RoutineOn req prom f d :=
  h.weaken le (fun _ => id) fun _ _ _ _ => id

theorem RoutineOn.routine (h : RoutineOn (fun _ => True) prom f c) : Routine f c :=
  h.weaken ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩ (fun _ => id) fun _ _ _ _ _ => trivial

theorem RoutineOn.of_eq (h : RoutineOn req prom f c) (e : ∀ s a, f' s a = f s a) : RoutineOn req prom f' c :=
  (funext fun s => funext (e s) : f' = f) ▸ h

theorem RoutineOn.seq {req' : (Idx (α × β) → ℕ) → Prop} {prom' final : ℕ → ℕ → (Idx γ → ℕ) → Prop}
    {g : σ → α × β → Law (σ × γ)} (hf : RoutineOn req prom f c) (hg : RoutineOn req' prom' g d)
    (link : ∀ top used input middle, req input → prom top used middle →
      req' (Sum.elim input middle) ∧ ∀ used' output, prom' (top + used) used' output → final top (used + used') output) :
    RoutineOn req final (fun s a => (f s a).bind fun y => g y.1 (a, y.2)) (c + d) := by
  intro lay top start input two low ok
  obtain ⟨code, used, room, middle, sizes, high, promise, run⟩ := hf lay top start input two low ok
  obtain ⟨ok', last⟩ := link top used input middle ok promise
  obtain ⟨code', used', room', output, sizes', high', promise', run'⟩ :=
    hg lay (top + used) (start + code.length) (Sum.elim input middle) (by omega)
      (fun | .inl i => Nat.lt_add_right _ (low i) | .inr j => (high j).lt two low) ok'
  have available (j) : Available input top (used + used') (output j) := by
    rcases high' j with h | ⟨i | i, e⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨i, e⟩)
    · exact e ▸ (high i).imp_right (.imp_right fun h => ⟨h.1, by have := h.2; show middle i < _; omega⟩)
    · exact .inr (.inr (by omega))
  refine ⟨code ++ code', used + used', max room room', output, by simp; omega, available,
    last _ _ promise', fun P text src stack s a m ready wires => ?_⟩
  rw [at_append] at text
  rw [List.length_append, ← Nat.add_assoc start]
  refine ((run P text.1 src stack s a m ready wires).mono
    (post' := fun y m' => lay.Ready src y.1 m' ∧ OnWires (α := α × β) (Sum.elim input middle) (a, y.2) m')
    (Layout.writable_mono le_rfl (by omega)) (by omega) le_rfl ?_).bind fun y _ m' _ now => ?_
  · exact fun y _ m' same now => ⟨ready.keep two same now.1, (wires.keep low same).pair now.2⟩
  · exact (run' P text.2 src stack y.1 (a, y.2) m' now.1 now.2).mono (Layout.writable_mono (by omega) (by omega))
      (by omega) le_rfl fun _ _ _ _ => id

namespace Routine

theorem mono (h : Routine f c) (le : c ≤ d) : Routine f d := RoutineOn.le h le

theorem congr (h : Routine f c) (e : ∀ s a, f' s a = f s a) : Routine f' c := RoutineOn.of_eq h e

/-- The second routine sees the input and the output of the first. -/
theorem bind {g : σ → α × β → Law (σ × γ)} (hf : Routine f c) (hg : Routine g d) :
    Routine (fun s a => (f s a).bind fun y => g y.1 (a, y.2)) (c + d) :=
  RoutineOn.seq hf hg fun _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩

/-- Rearranging wires takes no code. -/
theorem wiring {g : α → β} (h : IsProj g) : Routine (fun (s : σ) a => .pure (s, g a)) ⟨0, 0, 0, 0⟩ := by
  intro lay top start input two low _
  choose source spec using fun j => mem_inputs_iff.1 (h j)
  refine ⟨[], 0, 0, fun j => (source j).elim input ZMod.val, by simp, fun j => ?_, trivial,
    fun P _ src stack s a m ready wires => Leads.pure ⟨ready.holds, fun j => ?_⟩⟩
  · dsimp only
    rcases source j with i | b
    exacts [.inr (.inl ⟨i, rfl⟩), .inl (ZMod.val_lt b)]
  · refine Eq.trans ?_ (congrFun (spec j) a)
    dsimp only
    rcases source j with i | b
    exacts [wires i, ready.constants b]

/-- Read the output wires as a value of another type. -/
theorem reinterpret {g : σ → α → σ × β} {g' : σ → α → γ} (h : Routine (fun s a => .pure ((g s a).1, g' s a)) c)
    (source : Idx β → Idx γ) (same : ∀ s a j, bit j (g s a).2 = bit (source j) (g' s a)) :
    Routine (fun s a => .pure (g s a)) c := fun lay top start input two low ok => by
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ := h lay top start input two low ok
  refine ⟨code, used, room, fun j => output (source j), sizes, fun _ => high _, trivial,
    fun P text src stack s a m ready wires => (run P text src stack s a m ready wires).map (fun _ => g s a) ?_⟩
  intro y hy m' _ now
  obtain rfl : y = ((g s a).1, g' s a) := by simpa [Law.support_pure] using hy
  exact ⟨now.1, fun j => (now.2 _).trans (same s a j).symm⟩

theorem approx {t : ℕ} (h : Routine f c) (close : ∀ s a, Close (t * slack) (f s a) (f' s a))
    (support : ∀ s a, (f s a).support ⊆ (f' s a).support) : Routine f' (c + ⟨t, 0, 0, 0⟩) :=
  fun lay top start input two low ok => by
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ := h lay top start input two low ok
  exact ⟨code, used, room, output, by simp; omega, high, trivial, fun P text src stack s a m ready wires =>
    (run P text src stack s a m ready wires).approx (close s a) (support s a)⟩

/-- The room is bounded by the time. -/
theorem memory_le_time (h : Routine f c) : Routine f ⟨c.time, c.length, c.wires, c.time⟩ :=
  fun lay top start input two low ok => by
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ := h lay top start input two low ok
  exact ⟨code, used, c.time, output, by dsimp only; omega, high, trivial, fun P text src stack s a m ready wires =>
    (run P text src stack s a m ready wires).restore_in_time fun _ _ _ _ h h' => (h' h).elim⟩

theorem performs {t : ℕ} (h : Routine f c) (time : c.time ≤ t) (length : c.length ≤ 2 ^ 66 * t)
    (wires : c.wires ≤ t := by unfold_costs <;> omega) : Performs f t :=
  h.memory_le_time.mono ⟨time, by rwa [Cost.ofTime_length], wires, time⟩

end Routine

/-! ## Parts of the state -/

/-- The part `get s` of the state lies in some of its slots, and changing these slots amounts to `set`. -/
def IsPart (get : σ → τ) (set : σ → τ → σ) : Prop :=
  ∃ slot : Slot τ → Slot σ, Function.Injective slot ∧ (∀ z a i, Store.cells z a i → Store.cells (slot z) a i) ∧
    ∀ src M s, Store.Holds src M s → Store.Holds src (fun z => M (slot z)) (get s) ∧
      ∀ M' t, (∀ z, (∀ z', slot z' ≠ z) → M' z = M z) → Store.Holds src (fun z => M' (slot z)) t →
        Store.Holds src M' (set s t)

theorem IsPart.unit : IsPart (fun _ : σ => ()) fun s _ => s :=
  ⟨Empty.elim, fun z => z.elim, fun z => z.elim, fun _ M _ h =>
    ⟨trivial, fun M' _ same _ => (funext fun z => same z fun z' => z'.elim : M' = M) ▸ h⟩⟩

theorem IsPart.fst : IsPart (Prod.fst : σ × τ → σ) fun s t => (t, s.2) := by
  refine ⟨Sum.inl, Sum.inl_injective, fun _ _ _ => id, fun _ M _ h => ⟨h.1, fun M' _ same now => ⟨now, ?_⟩⟩⟩
  have e : (fun z : Slot τ => M' (.inr z)) = fun z => M (.inr z) := funext fun z => same _ fun _ => Sum.inl_ne_inr
  exact e ▸ h.2

theorem IsPart.snd : IsPart (Prod.snd : σ × τ → τ) fun s t => (s.1, t) := by
  refine ⟨Sum.inr, Sum.inr_injective, fun _ _ _ => id, fun _ M _ h => ⟨h.2, fun M' _ same now => ⟨?_, now⟩⟩⟩
  have e : (fun z : Slot σ => M' (.inl z)) = fun z => M (.inl z) := funext fun z => same _ fun _ => Sum.inr_ne_inl
  exact e ▸ h.1

theorem IsPart.trans {get : σ → τ} {set : σ → τ → σ} {get' : τ → υ} {set' : τ → υ → τ} (h : IsPart get set)
    (h' : IsPart get' set') : IsPart (fun s => get' (get s)) fun s u => set s (set' (get s) u) := by
  obtain ⟨slot, inj, cells, holds⟩ := h
  obtain ⟨slot', inj', cells', holds'⟩ := h'
  refine ⟨fun z => slot (slot' z), inj.comp inj', fun _ _ _ h => cells _ _ _ (cells' _ _ _ h), fun src M s h => ?_⟩
  obtain ⟨outer, back⟩ := holds src M s h
  obtain ⟨inner, back'⟩ := holds' src _ _ outer
  exact ⟨inner, fun M' u same now => back M' _ (fun z hz => same z fun _ => hz _)
    (back' _ u (fun z hz => same _ fun z' e => hz z' (inj e)) now)⟩

/-- A record is kept as the tuple of its fields. -/
abbrev Store.comap {ρ : Type} (fields : ρ → τ) : Store ρ := ⟨Slot τ, Store.cells, fun src M s => Store.Holds src M (fields s)⟩

theorem IsPart.comap {ρ : Type} (fields : ρ → τ) (record : τ → ρ) (h : ∀ t, fields (record t) = t) :
    @IsPart ρ τ (.comap fields) _ fields fun _ t => record t :=
  ⟨id, Function.injective_id, fun _ _ _ => id, fun src _ _ now => ⟨now, fun M' t _ now =>
    (congrArg (Store.Holds (σ := τ) src M') (h t)).mpr now⟩⟩

theorem Routine.zoom {get : σ → τ} {set : σ → τ → σ} {g : τ → α → Law (τ × β)} (h : Routine g c) (part : IsPart get set) :
    Routine (fun s a => (g (get s) a).map fun y => (set s y.1, y.2)) c := fun lay top start input two low ok => by
  obtain ⟨slot, inj, cells, holds⟩ := part
  let small : Layout τ := ⟨fun z => lay.space (slot z), lay.free, lay.injective.comp inj, fun _ => lay.range _, lay.four_lt⟩
  obtain ⟨code, used, room, output, sizes, high, -, run⟩ := h small top start input two low ok
  refine ⟨code, used, room, output, sizes, high, trivial, fun P text src stack s a m ready wires => ?_⟩
  obtain ⟨before, after⟩ := holds src _ s ready.holds
  refine Leads.mono (W := small.writable top used) ?_
    (fun p hp => hp.imp_right fun ⟨z, e, cell⟩ => ⟨slot z, e, cells _ _ _ cell⟩) le_rfl le_rfl fun _ _ _ _ => id
  refine (run P text src stack (get s) a m ⟨ready.constants, before, ready.blank⟩ wires).map _ fun y _ m' same now =>
    ⟨after _ _ (fun z hz => ?_) now.1, now.2⟩
  funext address i
  refine congrArg (Option.getD · 0) (same _ ?_)
  rintro (⟨e, -⟩ | ⟨z', e, -⟩)
  exacts [(lay.range z).1.ne' e, hz z' (lay.injective e).symm]

theorem Procedure.routine {g : α → Law β} (h : Procedure g c) : Routine (fun (s : σ) a => (g a).map fun b => (s, b)) c :=
  (Routine.zoom h (IsPart.unit (σ := σ)) :)

end ConstantNoise
