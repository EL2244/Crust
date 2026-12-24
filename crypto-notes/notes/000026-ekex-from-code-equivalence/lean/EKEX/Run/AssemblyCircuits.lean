import EKEX.Run.RoundCircuits

/-! # Gate counts for the rounds of a half-batch -/

noncomputable section
namespace EKEX.Schedule
open Complexity Matrix Run
set_option synthInstance.maxSize 4000
variable {S : Schedule} {r : ℕ} {p : ℕ} [Modulus p] {V : ℕ}

variable (S) in
/-- What the scripts say about Alice's message of one round, and Bob's answer before it. -/
abbrev Cue (p : ℕ) : Type := (Bool × (Fin S.marked → ZMod p)) × Matrix (Fin S.marked) (Fin S.marked) (ZMod p) × (Fin S.marked → ZMod p)

def cueOf {X : Type} (r : ℕ) (d : S.Scripts p ⊕ X) : S.Cue p :=
  d.elim (fun σ => ((σ.1.relays r, σ.1.value r), σ.2.turn (r - 1), σ.2.shift (r - 1))) fun _ => ((false, 0), 0, 0)

def completeOn (c : S.Cue p) : S.Draft r p → S.Body r p → Law (S.Stage r p) := S.complete r ⟨fun _ => c.1.1, fun _ => c.1.2⟩

def draftOn (c : S.Cue p) : S.Stage r p → Law (S.Draft (r + 1) p) :=
  S.draft r (⟨fun _ => c.1.1, fun _ => c.1.2⟩, ⟨fun _ => c.2.1, fun _ => c.2.2⟩)

variable (valid : S.Valid)
include valid

@[circuit] theorem Valid.samples_complete (le : r < S.last + 1) :
    Samples (fun x : S.Cue p × S.Draft r p × S.Body r p => completeOn x.1 x.2.1 x.2.2) (6 * 2 ^ 64) := by
  have sized := valid.2.1 r (by omega)
  obtain ⟨_, _, _, _⟩ := sized.bounds
  obtain ⟨_, _, _⟩ := sized.chart_bounds
  have := valid.len_past (p := p) (r := r) (by omega)
  have cases (c : S.Cue p) (x : S.Draft r p) (β) : completeOn c x β = x.2.elim
      ((randomCode p (Fin (S.headerLength r)) 24).bind fun Z =>
        (if c.1.1 then unif _ else law fun w => opening c.1.2 w).map fun z => ((x.1, β), S.decode r Z β, z))
      fun y => .pure ((x.1, y.1), y.2) := by obtain ⟨_, _ | _⟩ := x <;> rfl
  circuit [cases]

@[circuit] theorem Valid.samples_draft (lt : r < S.last) : Samples (fun x : S.Cue p × S.Stage r p => draftOn x.1 x.2) (26 * 2 ^ 64) := by
  have sized := valid.2.1 r lt.le
  have sized' := valid.2.1 (r + 1) lt
  obtain ⟨_, _, _, _⟩ := sized'.bounds
  obtain ⟨_, _, _, _⟩ := (valid.2.2 r lt).bounds
  have := valid.len_past (p := p) (r := r + 1) lt
  circuit [draftOn, draft, relayed]

/-- A circuit that knows the scripts and the fixed messages can draw a half-batch. -/
theorem Valid.samples_assemble {α : Type} [Bits α] (few : V ≤ 400) (D : ℕ → ℕ) (le : r ≤ S.last) (d : α → Fin V → S.Scripts p ⊕ S.Sent r p)
    (cues : ∀ t, HasCirc (fun x i => cueOf t (d x i)) (2 ^ 70)) {s : ℕ} (fixed : HasCirc (fun x i => (d x i).getRight?) s)
    (small : s + r * 2 ^ 60 ≤ 2 ^ 70) : Samples (fun x => S.assemble D r (d x)) ((r + 1) * (7 * 2 ^ 75)) := by
  induction r generalizing s with
  | zero =>
    obtain ⟨_, _, _, long⟩ := (valid.2.1 0 le).bounds
    have := valid.len_past (p := p) le
    have := samples_interpolate (p := p) (D := D 0) few long
    have round : Samples (fun y : (Fin V → S.Cue p) × (Fin V → Option (S.Sent 0 p)) => together (S.prescribes 0) (D 0)
        (fun i => (y.2 i).elim (.pure ((), none)) fun m => S.fixedDraft 0 m) fun i => completeOn (y.1 i)) (111 * 2 ^ 71) := by
      circuit [together, prescribes, fixedDraft]
    refine ((round.after _ (Circuit.pair (cues 0) fixed)).mono (by omega)).congr fun x =>
      congrArg₂ (together _ _) (funext fun i => ?_) (funext fun i => ?_) <;> dsimp only <;> cases d x i <;> rfl
  | succ r ih =>
    obtain ⟨_, _, _, long⟩ := (valid.2.1 _ le).bounds
    obtain ⟨_, _, _, _⟩ := (valid.2.1 r (by omega)).bounds
    have := valid.len_past (p := p) le
    have := valid.len_past (p := p) (r := r) (by omega)
    have := samples_interpolate (p := p) (D := D (r + 1)) few long
    have cut : HasCirc (fun (m : Fin V → Option (S.Sent (r + 1) p)) i => (m i).map (S.earlier r)) (2 ^ 60) := by
      have : HasCirc (fun m : (S.Past p r × S.Offer r p × S.Reply r p) × S.Body (r + 1) p => (m.1.1, m.1.2.1.1)) 0 := by circuit
      replace : HasCirc (fun m : S.Sent (r + 1) p => S.earlier r m) 0 := this
      circuit
    have before := ih (by omega) (fun x i => (d x i).map id (S.earlier r))
      (fun t => Circuit.congr (cues t) fun x => funext fun i => by cases d x i <;> rfl)
      (Circuit.congr (Circuit.after cut _ fixed) fun x => funext fun i => by cases d x i <;> rfl) (by omega)
    have round : Samples (fun y : ((Fin V → S.Cue p) × (Fin V → Option (S.Sent (r + 1) p))) × (Fin V → S.Stage r p) =>
        together (S.prescribes (r + 1)) (D (r + 1)) (fun i => (y.1.2 i).elim (draftOn (y.1.1 i) (y.2 i)) fun m => S.fixedDraft (r + 1) m)
          fun i => completeOn (y.1.1 i)) (111 * 2 ^ 71) := by
      circuit [together, prescribes, fixedDraft]
    have step := round.after _ (Circuit.pair (Circuit.after (Circuit.pair (cues (r + 1)) fixed) _ Circuit.fst) Circuit.snd)
    refine (before.bind (step.congr fun y => congrArg₂ (together _ _) (funext fun i => ?_) (funext fun i => ?_))).mono (by omega) <;>
      dsimp only <;> cases d y.1 i <;> rfl

end EKEX.Schedule
