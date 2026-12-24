import SixRounds.Birthday.Worlds.States
import Shared.Cryptography.Ideal.Basic

/-!
# The simulator finds the ripe chains

With a cipher that fits the state, what the simulator does next depends on the state alone, and is a move of the game. If it
does nothing, no chain is ripe.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s s' : State net} {T : List (Entry r Tag W)} {d : Bool}
  {σ : Vertex r K X} {c : Chain r K X} {l : Link r K X} {E : K × Bool × X → X} {j : ℕ}

theorem run_askAll (ps : List (Bool × Vertex r K X)) : (askAll ps).run E = ps.map fun p => (p.1, p.2, partner E p.1 p.2) := by
  induction ps <;> simp [askAll, partner, *]

theorem asked_askAll (ps : List (Bool × Vertex r K X)) : (askAll ps).asked E = ps.map fun p => queryAt p.1 p.2 := by
  induction ps <;> simp [askAll, *]

/-- The simulator's search finds every chain of length two or more. -/
theorem Network.Valid.mem_chains (hT : net.Valid T) (two : 2 ≤ net.reach T d σ) : (d, σ) ∈ net.chains T := by
  have o : net.Open T d σ := open_iff.2 (by omega)
  have both : ∀ e, net.Open T e (net.move T d σ) := forall_dir d (open_iff.2 (by have := o.reach_move; omega)) o.back
  simp only [chains, List.mem_flatMap, List.mem_map]
  refine ⟨_, answer_mem (both false).2, _, answer_mem (both true).2, d, by simp, congrArg _ ?_⟩
  rw [origin, net.between_point (both true).1 (both false).1]
  cases d <;> exact hT.move_move o

/-- If the chain is ripe, it still has `w` open rounds on one side, in which it can be adapted. -/
def Network.HasRoom (net : Network r K Tag W X) (c : Chain r K X) : Prop := c.Ripe → ∃ d, net.w ≤ ahead d (c.last d)

theorem Network.hasRoom_of_length_le (h : c.length ≤ 6) : net.HasRoom c := fun _ => by
  have := net.rounds
  rw [Bool.exists_bool]
  unfold Chain.length at h
  split_ifs at h <;> omega

namespace State

/-- The simulator may have made this query. -/
def Asked (s : State net) (x : K × Bool × X) : Prop := ∃ d σ, s.Checked d σ ∧ queryAt d σ = x

/-- The chain that starts at `σ` has length six, counting its other half if it passes through a cipher query. -/
def Due (s : State net) (d : Bool) (σ : Vertex r K X) : Prop :=
  6 ≤ net.reach s.table d σ ∨ ∃ l ∈ s.links, l d = σ ∧ 6 ≤ net.reach s.table d σ + net.reach s.table (!d) (l !d)

theorem Sound.checked (hs : s.Sound) (h : net.IsCheck s.table d σ) : s.Checked d σ := by
  obtain ⟨start, pos, len⟩ := h
  have o : net.Open s.table d σ := open_iff.2 (by omega)
  have o' : net.Open s.table d (net.move s.table d σ) := open_iff.2 (by have := o.reach_move; omega)
  have live {τ} (e : net.tip s.table d τ = net.tip s.table d σ) : τ ∉ s.adapted := fun a => by
    obtain ⟨l, hl, tips⟩ := hs.adapted_closed τ a
    have := tips (!d) ▸ hs.link_end hl !d
    rw [Bool.not_not, e] at this
    omega
  exact ⟨start, len.imp (⟨·, live (o'.tip_move.trans o.tip_move)⟩) fun k => ⟨k.1, k.2, live o.tip_move⟩⟩

/-- The simulator queries the cipher only at the checks of the state. -/
theorem Sound.asked_advance (hs : s.Sound) (ρ : List W) : ∀ x ∈ (net.advance (s.table, ρ)).asked E, s.Asked x := by
  unfold advance
  split
  · simp
  · intro x hx
    rw [QueryAlg.asked_bind, asked_askAll, QueryAlg.asked, List.append_nil] at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, _, hs.checked (of_decide_eq_true (List.mem_filter.1 hp).2), rfl⟩

/-- A check meets the table only if it is one of the distinguisher's queries. -/
theorem Fits.link_of_open (fits : s.Fits E) (hs : s.Sound) (h : net.IsCheck s.table d σ)
    (o : net.Open s.table (!d) (Birthday.partner E d σ)) : ∃ l ∈ s.links, l d = σ := by
  obtain ⟨l, known, rfl⟩ := fits.checks d σ (hs.checked h) o
  refine ⟨l, known.resolve_right fun k => ?_, rfl⟩
  have := k.2 d ▸ h.2.1
  have := k.1 (!d) ▸ ahead_not d (l !d)
  omega

theorem Fits.due_iff (fits : s.Fits E) (hs : s.Sound) (h : net.IsCheck s.table d σ) :
    6 ≤ net.reach s.table d σ + net.reach s.table (!d) (Birthday.partner E d σ) ↔ s.Due d σ := by
  constructor
  · refine fun six => or_iff_not_imp_left.2 fun short => ?_
    obtain ⟨l, hl, rfl⟩ := fits.link_of_open hs h (open_iff.2 (by omega))
    exact ⟨l, hl, rfl, fits.partner hs (.inl hl) d ▸ six⟩
  · rintro (six | ⟨l, hl, rfl, six⟩)
    exacts [by omega, by rwa [fits.partner hs (.inl hl)]]

/-- When no chain is approaching an end of the network, the simulator finishes the first chain that is due. -/
theorem Fits.run_advance (fits : s.Fits E) (hs : s.Sound)
    (idle : (net.chains s.table).find? (fun p => net.Approaching s.table p.1 p.2) = none) (ρ : List W) :
    (net.advance (s.table, ρ)).run E =
      ((net.chains s.table).find? fun p => net.IsCheck s.table p.1 p.2 ∧ s.Due p.1 p.2).elim (s.table, ρ) fun p =>
        net.finish (s.table, ρ) p.1 (net.tip s.table p.1 p.2) (net.tip s.table (!p.1) (Birthday.partner E p.1 p.2)) := by
  have due (d σ) := and_congr_right (fits.due_iff (d := d) (σ := σ) hs)
  simp only [advance, idle, QueryAlg.run_bind, run_askAll, List.find?_map, List.find?_filter, Function.comp_def,
    decide_eq_true_eq, due]
  cases List.find? _ (net.chains s.table) <;> rfl

variable [Fintype K] [Fintype X]

/-- Every ripe chain can still be adapted. -/
def Roomy (s : State net) : Prop := ∀ c ∈ s.long, net.HasRoom c

theorem AtRest.roomy (rest : s.AtRest) : s.Roomy := fun c hc ripe => (rest c hc ripe).elim

theorem Roomy.of_short (h : s.Roomy) (short : ∀ c ∈ s'.long, c.length ≤ 6 ∨ c ∈ s.long) : s'.Roomy := fun c hc =>
  (short c hc).elim hasRoom_of_length_le (h c)

/-- A ripe chain that is not approaching an end of the network has reached one, and has room at the other. -/
theorem Roomy.arrived (roomy : s.Roomy) (hT : net.Valid s.table)
    (idle : ∀ p ∈ net.chains s.table, ¬net.Approaching s.table p.1 p.2) (f : s.Front d σ) (pos : 0 < ahead d σ) :
    ahead d (net.tip s.table (!d) σ) = r ∧ net.w ≤ ahead d σ := by
  have six := f.six
  have six' : 6 ≤ net.reach s.table d (net.tip s.table (!d) σ) := by rw [hT.reach_tip']; omega
  have forth := idle _ (hT.mem_chains (six'.trans' (by decide)))
  have back := idle _ (hT.mem_chains (d := !d) (σ := σ) (by omega))
  simp only [Approaching, hT.tip_tip, tip_of_not_open f.stop, Bool.not_not, not_open_tip, f.stop, not_false_iff,
    true_and] at forth back
  have := ahead_not d (net.tip s.table (!d) σ)
  obtain ⟨e, room⟩ := roomy _ f.long (f.ripe pos)
  rcases Bool.eq_or_eq_not e d with rfl | rfl <;> simp only [chainAt, tip_of_not_open f.stop] at room <;> omega

/-- **Every ripe chain is found.** Of the two halves of a chain through a cipher query, one has length four, or else both have
length three and the one on the side of the answer begins with a pair that leads to its third entry. -/
theorem Invariant.exists_due (I : s.Invariant j) (roomy : s.Roomy)
    (idle : ∀ p ∈ net.chains s.table, ¬net.Approaching s.table p.1 p.2) (hc : c ∈ s.long) (ripe : c.Ripe) :
    ∃ d σ, net.IsCheck s.table d σ ∧ s.Due d σ := by
  have hT := I.sound.valid
  obtain ⟨six, e, pos⟩ := ripe
  obtain ⟨l, hl, gap, rfl⟩ | ⟨σ, free, -, rfl⟩ := mem_long.1 hc
  · have start := I.sound.link_start l hl
    have found (d) (len) : ∃ d σ, net.IsCheck s.table d σ ∧ s.Due d σ := ⟨d, l d, ⟨start d, by
      have := start d ▸ net.reach_add s.table d (l d)
      have := I.sound.short hl gap d
      have := net.rounds
      have := net.width
      omega, len⟩, .inr ⟨l, hl, rfl, length_grow_link start d ▸ six⟩⟩
    obtain ⟨d, rising⟩ := I.outward l hl gap
    rw [length_grow_link start d] at six
    by_cases three : 3 ≤ net.reach s.table d (l d)
    exacts [found d (.inr ⟨three, rising (by omega)⟩), found (!d) (.inl (by omega))]
  · rw [length_chainAt σ e, ← hT.reach_tip'] at six
    replace pos : 0 < ahead e (net.tip s.table e (net.tip s.table (!e) σ)) := by rwa [hT.tip_tip]
    have start := (roomy.arrived hT idle (I.sound.front six pos (by rw [Anchored, hT.tip_tip]; exact free e)) pos).1
    rw [hT.tip_tip, hT.tip_tip] at start
    exact ⟨e, _, ⟨start, pos, .inl (by omega)⟩, .inl six⟩

/-- What the simulator does in one step, as a function of the cipher and of its random words. -/
inductive Step (s : State net) (step : (K × Bool × X → X) → List W → Memory r Tag W) : Prop
  /-- Nothing. -/
  | rest : s.AtRest → (∀ E ρ, s.Fits E → step E ρ = (s.table, ρ)) → Step s step
  /-- It draws at the near end of a ripe chain. -/
  | approach (d : Bool) (σ : Vertex r K X) : s.Front d σ → 0 < ahead d σ → net.w ≤ ahead (!d) (net.tip s.table (!d) σ) →
    (∀ E ρ, step E ρ = draw (s.table, ρ) (net.point d σ)) → Step s step
  /-- It fills the gap of one of the distinguisher's cipher queries. -/
  | wrap (l : Link r K X) (d : Bool) : l ∈ s.links → net.reach s.table d (l d) + net.reach s.table (!d) (l !d) = 6 →
    (∀ E ys ρ, s.Fits E → ys.length = net.w → step E (ys ++ ρ) = (s.table ++ s.gapFill l d ys, ρ)) → Step s step
  /-- It draws `g` entries, and adapts the last `w` to a new answer of the cipher. -/
  | finish (d : Bool) (σ : Vertex r K X) (g : ℕ) : s.Front d σ → ahead d σ = g + net.w →
    ahead d (net.tip s.table (!d) σ) = r → (∀ E ys ρ, s.Fits E → ys.length = g →
      step E (ys ++ ρ) = (s.table ++ net.fill d σ ys (E (queryAt d (net.tip s.table (!d) σ))), ρ)) → Step s step

/-- **Each step of the simulator is one of these four.** -/
theorem Invariant.step (I : s.Invariant j) (roomy : s.Roomy) : s.Step fun E ρ => (net.advance (s.table, ρ)).run E := by
  have hs := I.sound
  have := net.rounds
  have := net.width
  cases first : (net.chains s.table).find? fun p => net.Approaching s.table p.1 p.2 with
  | some p =>
    obtain ⟨d, σ⟩ := p
    obtain ⟨stop, six, pos, room⟩ : net.Approaching s.table d σ := by simpa using List.find?_some first
    have rear := tip_of_not_open stop
    exact .approach d _ (hs.front six pos (hs.not_anchored (by rw [rear]; omega))) pos (by rwa [hs.valid.tip_tip, rear])
      fun E ρ => by simp only [advance, first, QueryAlg.run]
  | none =>
  have idle (p) (hp : p ∈ net.chains s.table) : ¬net.Approaching s.table p.1 p.2 := by simpa using List.find?_eq_none.1 first p hp
  have run {E} (fits : s.Fits E) := fits.run_advance hs first
  cases second : (net.chains s.table).find? fun p => net.IsCheck s.table p.1 p.2 ∧ s.Due p.1 p.2 with
  | none =>
    refine .rest (fun c hc ripe => ?_) fun E ρ fits => by rw [run fits, second]; rfl
    obtain ⟨d, σ, check, due⟩ := I.exists_due roomy idle hc ripe
    exact List.find?_eq_none.1 second (d, σ) (hs.valid.mem_chains (by have := check.2.2; omega)) (decide_eq_true ⟨check, due⟩)
  | some p =>
    obtain ⟨d, σ⟩ := p
    obtain ⟨check, due⟩ : net.IsCheck s.table d σ ∧ s.Due d σ := by simpa using List.find?_some second
    simp only [second, Option.elim] at run
    have finish {a b : Vertex r K X} {ys} (ρ) (len : ahead d a - ahead d b - net.w = ys.length) :
        net.finish (s.table, ys ++ ρ) d a b = (s.table ++ net.fill d a ys b.2.2, ρ) := by simp [finish, len]
    have := check.1 ▸ net.reach_add s.table d σ
    by_cases wrap : ∃ l ∈ s.links, l d = σ
    · obtain ⟨l, hl, rfl⟩ := wrap
      have := hs.short hl (fun j => check.2.1.ne' (by simpa [j d] using hs.link_end hl !d)) d
      have six : net.reach s.table d (l d) + net.reach s.table (!d) (l !d) = 6 := by
        obtain _ | ⟨l', hl', e, _⟩ := due
        · omega
        · obtain rfl := hs.link_unique l' hl' l hl d e; omega
      refine .wrap l d hl six fun E ys ρ fits len => ?_
      have := hs.link_start l hl (!d) ▸ net.reach_add s.table (!d) (l !d)
      have := ahead_not d (net.tip s.table (!d) (l !d))
      rw [run fits, fits.partner hs (.inl hl), finish ρ (by omega), gapFill]
    · have f := hs.front (due.resolve_right fun ⟨l, hl, e, _⟩ => wrap ⟨l, hl, e⟩) check.2.1
        fun ⟨l, hl, e⟩ => wrap ⟨l, hl, e.symm.trans (tip_start check.1)⟩
      obtain ⟨rear, room⟩ := roomy.arrived hs.valid idle f check.2.1
      refine .finish d _ _ f (Nat.sub_add_cancel room).symm rear fun E ys ρ fits len => ?_
      have : ahead d (partner E d σ) = 0 := by simpa [partner] using ahead_not d (partner E d σ)
      rw [run fits, tip_of_not_open (mt (fits.link_of_open hs check) wrap), finish ρ (by omega), hs.valid.tip_tip,
        tip_start check.1]
      rfl

end State
end SixRounds.Birthday
