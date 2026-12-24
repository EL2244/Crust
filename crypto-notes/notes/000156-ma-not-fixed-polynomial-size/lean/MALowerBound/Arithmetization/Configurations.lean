import MALowerBound.Arithmetization.Computations
import MALowerBound.Arithmetization.Tapes

/-!
# Configurations as bits

A configuration in space `s` on an input of length `m` is written on `O(m + s)` bits, in such a way that each bit of the
first configuration is a constant or a bit of the input, and each bit of the next configuration is given by a formula.
This is the first half of the proof of Lemma 9.2, for machines with any number of tapes and with an oracle.
-/

noncomputable section

namespace MALowerBound.OracleMachine

open Complexity TuringMachine Classical

/-- A configuration is written on finitely many tracks. Each state has a track that is all ones in that state, each head
has one that marks its position, and each tape has two for its symbols. -/
inductive Track (M : OracleMachine)
  | state (q : Option (Fin M.states)) | head (τ : M.Tape) | symbol (τ : M.Tape) (second : Bool)
  deriving Fintype

variable {M : OracleMachine}

instance : Coded M.Track := .ofFinite _

/-- The two bits of a symbol say whether it is not blank and whether it is 1. -/
def symbolBit (σ : Option Bool) (second : Bool) : Bool := if second then σ.getD false else σ.isSome

/-- The bit at the position `j` of each track. -/
def trackBit (x : List Bool) (s : ℕ) (c : M.Config) : M.Track × ℕ → Bool
  | (.state q, _) => q = c.state
  | (.head τ, j) => j = position s c τ
  | (.symbol τ b, j) => symbolBit (cell x s c τ j) b

/-! ## The first configuration -/

/-- Each bit of the first configuration is a bit of the input or a constant. -/
def firstBit (m s : ℕ) : M.Track → ℕ → Fin m ⊕ Bool
  | .state q, _ => .inr (q = some M.start)
  | .head τ, j => .inr (j = if τ = .input then 1 else if τ = .output then 0 else s)
  | .symbol τ second, j =>
    if h : τ = .input ∧ 0 < j ∧ j - 1 < m then if second then .inl ⟨j - 1, h.2.2⟩ else .inr true else .inr false

theorem trackBit_first {m : ℕ} (x : Fin m → Bool) (s : ℕ) (track : M.Track) (j : ℕ) :
    trackBit (List.ofFn x) s (M.run (List.ofFn x) 0) (track, j) = (firstBit m s track j).elim x id := by
  obtain q | (_ | _ | k) | ⟨_ | _ | k, _ | _⟩ := track
  · rfl
  all_goals simp [trackBit, firstBit, run, position, cell, symbolBit]
  all_goals obtain _ | j := j <;> simp [inputCell] <;> split <;> simp [*]

theorem ptime_firstBit {α : Type} {e : α → Tree} {m s j : α → ℕ} {track : α → M.Track} (hm : PTime e m) (hs : PTime e s)
    (ht : PTime e track) (hj : PTime e j) : PTime e fun a => firstBit (m a) (s a) (track a) (j a) := by
  refine PTime.constCases (f := fun track a => firstBit (m a) (s a) track (j a)) (fun track => ?_) ht
  cases track <;> simp only [firstBit] <;> ptime

/-! ## The next configuration -/

/-- The bits `ξ` show the view `v`, with the heads at the positions `h`. -/
def Shows (A : Lang) (v : M.View) (h : M.Tape → ℕ) (ξ : M.Track × ℕ → Bool) : Prop :=
  (∀ τ, ξ (.head τ, h τ)) ∧ ξ (.state v.1, 0) ∧ (∀ τ b, symbolBit (v.2.1 τ) b ↔ ξ (.symbol τ b, h τ)) ∧
    (v.2.2 ↔ (List.ofFn fun j : Fin (h .output) => ξ (.symbol .output true, j)) ∈ A)

/-- The new value of a bit, given the view, the positions of the heads and its old value. -/
def newBit (m : ℕ) (v : M.View) (h : M.Tape → ℕ) (old : Bool) : M.Track → ℕ → Bool
  | .state q, _ => q = v.state
  | .head τ, j => j = v.moved m τ (h τ)
  | .symbol τ b, j => if v.erases τ then false else if j = h τ then symbolBit (v.written τ) b else old

/-- The formula for one bit of the next configuration, on tracks of length `l`. -/
def NextBit (A : Lang) (m l : ℕ) (name : M.Track × ℕ) (ξ : M.Track × ℕ → Bool) : Prop :=
  ∃ (v : M.View) (h : M.Tape → Fin l), Shows A v (fun τ => h τ) ξ ∧ newBit m v (fun τ => h τ) (ξ name) name.1 name.2

section Correctness

variable {A : Lang} {x : List Bool} {s l : ℕ} {c : M.Config} {ξ : M.Track × ℕ → Bool}

theorem Fits.trackBit_step (fits : Fits x s c) (name : M.Track × ℕ) : trackBit x s (M.stepWith A x c) name =
    newBit x.length (view A x s c) (position s c) (trackBit x s c name) name.1 name.2 := by
  obtain ⟨q | τ | ⟨τ, b⟩, j⟩ := name <;>
    simp only [trackBit, newBit, fits.state_step, fits.position_step, fits.cell_step]
  split_ifs <;> simp [symbolBit]

/-- The bits of a configuration show its view and no other. -/
theorem shows_iff (agree : ∀ track, ∀ j < l, ξ (track, j) = trackBit x s c (track, j)) {v : M.View} {h : M.Tape → ℕ}
    (lt : ∀ τ, h τ < l) : Shows A v h ξ ↔ h = position s c ∧ v = view A x s c := by
  refine Iff.trans (and_congr_left' (by simp [agree, lt, trackBit, funext_iff])) (and_congr_right ?_)
  rintro rfl
  have question : (List.ofFn fun j : Fin (position s c .output) => ξ (.symbol .output true, j)) = c.output :=
    List.ext_getElem (by simp [position]) fun j _ hj => by
      simp [agree _ j (hj.trans (lt .output)), trackBit, symbolBit, cell, hj]
  have symbols : ∀ σ σ', (∀ b, symbolBit σ b ↔ symbolBit σ' b) ↔ σ = σ' := by decide
  simp only [question, agree _ 0 (Nat.zero_lt_of_lt (lt .input)), agree _ _ (lt _), trackBit, symbols]
  obtain ⟨q, σ, _ | _⟩ := v <;> simp [view, funext_iff]

/-- The formula is right. -/
theorem Fits.nextBit_iff (fits : Fits x s c) (long : x.length + 2 * s + 2 ≤ l)
    (agree : ∀ track, ∀ j < l, ξ (track, j) = trackBit x s c (track, j)) (name : M.Track × ℕ) (used : name.2 < l) :
    NextBit A x.length l name ξ ↔ trackBit x s (M.stepWith A x c) name := by
  have lt (τ) := (fits.position_lt τ).trans_le long
  rw [fits.trackBit_step, NextBit, agree name.1 name.2 used]
  refine ⟨fun ⟨v, h, shows, new⟩ => ?_, fun new => ⟨_, fun τ => ⟨_, lt τ⟩, (shows_iff agree lt).2 ⟨rfl, rfl⟩, new⟩⟩
  obtain ⟨heads, rfl⟩ := (shows_iff agree fun τ => (h τ).2).1 shows
  rwa [heads] at new

end Correctness

section Arithmetization

variable {W : World} {α : Type} {e : α → Tree} {m l : α → ℕ} {v : α → M.View} {h : α → M.Tape → ℕ}
  {name : α → M.Track × ℕ}

theorem ptime_newBit (old : Bool) (hm : PTime e m) (hv : PTime e v) (hh : PTime e h) (hn : PTime e name) :
    PTime e fun a => newBit (m a) (v a) (h a) old (name a).1 (name a).2 := by
  refine PTime.constCases (f := fun (p : M.View × M.Track) a => newBit (m a) p.1 (h a) old p.2 (name a).2)
    (fun ⟨v, track⟩ => ?_) (hv.pair hn.fst)
  cases track <;> simp only [newBit, View.moved] <;> polytime

theorem arithmetized_shows (hv : PTime e v) (hh : PTime e h) : Arithmetized W e fun a => Shows W.A (v a) (h a) := by
  refine .and (.all ?_ (.var ?_)) <| .and (.var ?_) <| .and (.all ?_ (.all ?_ (.iff (.of_pdec ?_) (.var ?_))))
    (.iff (.of_pdec ?_) (.ask ?_ ?_))
  all_goals ptime

/-- The formula has polynomial size, since there are only polynomially many ways to place the heads. -/
theorem arithmetized_nextBit (hm : PTime e m) (hl : PTime e l) (hn : PTime e name) :
    Arithmetized W e fun a => NextBit W.A (m a) (l a) (name a) := by
  refine .ex (by ptime) <| .ex (.piConst _ (by ptime)) <| .and (arithmetized_shows (by ptime) (by ptime)) ?_
  refine .of_var (α := Σ p : Σ _ : α, M.View, M.Tape → Fin (l p.1))
    (fun p old => newBit (m p.1.1) p.1.2 (fun τ => p.2 τ) old (name p.1.1).1 (name p.1.1).2) ?_ fun _ => ?_
  all_goals ptime [ptime_newBit]

end Arithmetization

end MALowerBound.OracleMachine
