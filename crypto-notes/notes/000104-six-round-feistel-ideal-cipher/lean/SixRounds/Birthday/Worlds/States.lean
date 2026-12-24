import SixRounds.Birthday.Forest.Invariant
import SixRounds.Birthday.Simulator

/-!
# The two worlds as seen from a state of the game

A cipher `Fits` a state if the ideal world with that cipher can pass through the state, and a tuple of primitives `Explains` it
if the real world does. Both conditions get stronger as the game goes on.
-/

noncomputable section
namespace SixRounds.Birthday
open Classical Network Cryptography

variable {r : ℕ} {K Tag W X : Type} {net : Network r K Tag W X} {s s' s'' : State net} {C : Finset (Point r Tag W)}
  {B : List (Entry r Tag W)} {d : Bool} {σ : Vertex r K X} {c : Chain r K X} {l : Link r K X} {E : K × Bool × X → X}

/-- The vertex that the cipher puts at the other end of the network. -/
def partner (E : K × Bool × X → X) (d : Bool) (σ : Vertex r K X) : Vertex r K X := start r σ.2.1 (!d) (E (queryAt d σ))

namespace State

/-- The cipher has the known values, and no check has met the table by accident. -/
structure Fits (s : State net) (E : K × Bool × X → X) : Prop where
  known : ∀ l, s.Known l → ∀ d, E (queryAt d (l d)) = (l !d).2.2
  checks : ∀ d σ, s.Checked d σ → net.Open s.table (!d) (partner E d σ) → ∃ l, s.Known l ∧ l d = σ

/-- The primitives agree with the table and give the answers that the distinguisher got from the cipher. -/
def Explains (s : State net) (F : Point r Tag W → W) : Prop :=
  Agrees F s.table ∧ ∀ l ∈ s.links, ∀ d, net.run F d r (l d) = l !d

/-- What we need to know of a later state. -/
structure Precedes (s s' : State net) : Prop where
  points : ∀ {z}, z ∈ net.points s.table → z ∈ net.points s'.table
  checked : ∀ {d σ}, s.Checked d σ → s'.Checked d σ
  fits : ∀ {E}, s'.Fits E → s.Fits E
  explains : ∀ {F}, s'.Explains F → s.Explains F

theorem Precedes.refl (s : State net) : s.Precedes s := ⟨id, id, id, id⟩

theorem Precedes.trans (h : s.Precedes s') (h' : s'.Precedes s'') : s.Precedes s'' :=
  ⟨h'.points ∘ h.points, h'.checked ∘ h.checked, h.fits ∘ h'.fits, h.explains ∘ h'.explains⟩

theorem Fits.partner (h : s.Fits E) (hs : s.Sound) (known : s.Known l) (d : Bool) : partner E d (l d) = l !d := by
  rw [Birthday.partner, h.known l known, ← hs.known_key known, start_eq (hs.known_start known _)]

/-- A value of the cipher that becomes known has one end on no chain, so an earlier check at it has failed. -/
theorem precedes_of (hs' : s'.Sound) (table : s'.table = s.table ++ B) (links : s.links ⊆ s'.links)
    (known : ∀ l, s.Known l → s'.Known l) (checked : ∀ {d σ}, s.Checked d σ → s'.Checked d σ)
    (new : ∀ l, s'.Known l → s.Known l ∨ ∃ d, ¬net.Open s.table d (l d)) : s.Precedes s' := by
  refine ⟨fun h => by simp [table, h], checked, fun fits => ⟨fun l h => fits.known l (known l h), fun d σ check o => ?_⟩,
    fun h => ⟨fun e he => h.1 e (table ▸ List.mem_append_left _ he), fun l hl => h.2 l (links hl)⟩⟩
  obtain ⟨l, hl, rfl⟩ := fits.checks d σ (checked check) (table ▸ o.append)
  rw [fits.partner hs' hl] at o
  refine ⟨l, (new l hl).resolve_right (not_exists_not.2 (forall_dir d (open_iff.2 ?_) o)), rfl⟩
  have := check.2; omega

theorem known_link {l' : Link r K X} : (s.link l).Known l' ↔ s.Known l' ∨ l' = l := by
  simp only [Known, link, Finset.mem_insert]; tauto

theorem precedes_link (hs' : (s.link l).Sound) (stop : ¬net.Open s.table d (l d)) : s.Precedes (s.link l) :=
  precedes_of hs' (List.append_nil _).symm (Finset.subset_insert ..) (fun _ h => known_link.2 (.inl h)) id
    fun _ h => (known_link.1 h).imp_right fun e => ⟨d, by rwa [e]⟩

variable [Fintype K] [Fintype X]

theorem LuckyMove.precedes (h : s.LuckyMove C B) (hs' : (s.add C B).Sound)
    (new : ∀ l, (s.add C B).Known l → s.Known l ∨ ∃ d, ¬net.Open s.table d (l d)) : s.Precedes (s.add C B) :=
  precedes_of hs' rfl (fun _ => id)
    (fun l k => k.imp_right fun k => ⟨k.1, fun d => by
      rw [add_table, ← h.valid.tip_append d d, k.2 d]; simpa using tip_start (net := net) (T := s.table ++ B) (k.1 !d)⟩)
    (·.add h.valid (h.batch.new h.lucky)) new

/-- A value of the cipher becomes known in a move only by a chain that passes length six. -/
theorem known_add (hs' : (s.add C B).Sound) (known : (s.add C B).Known l) :
    s.Known l ∨ ∃ c ∈ (s.add C B).long, ¬(c.length ≤ 6 ∨ c ∈ s.long) ∧ ∀ d, c.last d = l !d := by
  refine or_iff_not_imp_left.2 fun new => ?_
  obtain ⟨start, joins⟩ := known.resolve_left fun h => new (.inl h)
  have last : ∀ d, net.tip (s.add C B).table d (l true) = l !d := forall_dir true (joins _) (tip_start (start _))
  have len : 6 < (net.chainAt (s.add C B).table (l true)).length := by
    have := start true ▸ ahead_not true (l true)
    have := start false ▸ ahead_not false (l false)
    have := net.rounds
    have := net.width
    simp only [Chain.length, chainAt, last, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] at *
    omega
  refine ⟨_, mem_long.2 (.inr ⟨l true, fun d ⟨l', hl, e⟩ => ?_, by omega, rfl⟩), not_or.2 ⟨len.not_ge, fun old => ?_⟩, last⟩
  · rw [last, Bool.not_not] at e
    exact new (.inl (hs'.known_unique known (.inl hl) e ▸ hl))
  · obtain ⟨_, -, -, e⟩ | ⟨σ, -, -, e⟩ := mem_long.1 old
    · cases congrArg Chain.wrap e
    have tips (d) : l (!d) = net.tip s.table d σ := (last d).symm.trans (congrArg (·.last d) e)
    refine new (.inr ⟨start, fun d => ?_⟩)
    rw [tips d, show l d = _ by simpa using tips !d]
    exact (Valid.left hs'.valid).tip_tip ..

theorem known_of_short (hs' : (s.add C B).Sound) (short : ∀ c ∈ (s.add C B).long, c.length ≤ 6 ∨ c ∈ s.long) (l : Link r K X)
    (known : (s.add C B).Known l) : s.Known l :=
  (known_add hs' known).resolve_right fun ⟨c, hc, n, _⟩ => n (short c hc)

/-- A draw at the end of a ripe chain can complete only that chain. -/
theorem Invariant.known_draw_front {j : ℕ} {y : W} (I : s.Invariant j) (f : s.Front d σ) (pos : 0 < ahead d σ)
    (lucky : s.Lucky {net.point d σ} [(net.point d σ, y)]) :
    letI s' := s.add {net.point d σ} [(net.point d σ, y)]
    s.Precedes s' ∧ ∀ l, s'.Known l → s.Known l ∨ l d = net.tip s.table (!d) σ := by
  obtain ⟨I', f', rear, stop, short⟩ := I.draw_front f pos lucky
  have new (l) (known) : s.Known l ∨ l d = net.tip s.table (!d) σ ∧ l (!d) = net.next d σ y :=
    (known_add I'.sound known).imp_right fun ⟨c, hc, n, last⟩ => by
      obtain rfl := ((short c hc).resolve_left (not_or.1 n).1).resolve_left fun k => n (.inr k.1)
      exact ⟨by simpa using (last !d).symm.trans rear, (last d).symm.trans (tip_of_not_open f'.stop)⟩
  exact ⟨LuckyMove.precedes ⟨I.sound, batch_draw (fun k => f.stop ⟨pos, k⟩) y, lucky⟩ I'.sound
    fun l k => (new l k).imp_right fun k => ⟨!d, by rwa [k.2]⟩, fun l k => (new l k).imp_right (·.1)⟩

end State
end SixRounds.Birthday
