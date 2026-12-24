import Games.Layer.Rolled
import Games.N000001.Mldsa
/-! The three solvers in the bound of note 000001 for ML-DSA-65 roll dice if the forger does. -/
open Sylvanite Common Common.Ladder Classical
namespace Games.N000001
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A program of the note that no oracle tells from a program with dice. -/
def Dicey (p : Prog Q R α) : Prop := Rolls (up p)

theorem Dicey.pure (a : α) : Dicey (pure a : Prog Q R α) := Rolls.pure a
theorem Dicey.call (x : Q) : Dicey (call x : Prog Q R _) := Rolls.query x .pure
theorem Dicey.sample {p : PMF α} (h : Rolled p) : Dicey (sample p : Prog Q R _) := h Q R
theorem Dicey.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Dicey p) (hf : ∀ a, Dicey (f a)) : Dicey (p >>= f) := by
  unfold Dicey; rw [up_bind]; exact Rolls.bind h hf
theorem Dicey.map {p : Prog Q R α} (h : Dicey p) (f : α → β) : Dicey (f <$> p) := h.bind fun _ => .pure _
theorem Dicey.serve {p : Prog Q R α} (h : Dicey p) {g : ∀ x, σ → Prog Q' R' (R x × σ)} (hg : ∀ x s, Dicey (g x s)) (s) : Dicey (p.serve g s) := by
  unfold Dicey; rw [up_serve]; exact Rolls.sim h hg s
theorem Dicey.aside {ν : ∀ z, PMF (R' z)} (hν : ∀ z, Rolled (ν z)) {p : Prog (Q ⊕ Q') (Two R R') α} (h : Dicey p) : Dicey (aside ν p) :=
  (h.serve (by
    rintro (x | z) T
    · exact (Dicey.call x).map _
    · simp only [keeps]; split
      exacts [.pure _, (Dicey.sample (hν z)).map _]) _).map _

theorem Dicey.down₂ {c : Comp (Q ⊕ Q') (SumR R R') α} (h : Rolls c) : Dicey (down₂ c) := by
  have e : Two R R' = SumR R R' := funext fun x => by cases x <;> rfl
  obtain ⟨d, hd⟩ := h
  have one (c : Comp (Q ⊕ Q') (SumR R R') α) : up (N000001.down₂ c) = c.subst (R' := Two R R') fun
      | .inl x => .query (.inl x) .pure | .inr x => .query (.inr x) .pure := by
    induction c with
    | query x k ih => cases x <;> exact congrArg _ (funext ih)
    | _ => simp_all [up, N000001.down₂, Comp.subst]
  unfold Dicey; rw [one]
  exact Rolls.subst ⟨d, hd⟩ fun x => by cases x <;> exact .query _ .pure

section
variable {hash : Bytes → Prog Q R Out} (h : ∀ x, Dicey (hash x))
include h
theorem digest_dicey (k m) : Dicey (digest hash k m) := (h _).bind fun _ => (h _).bind fun _ => .pure _
theorem recompute_dicey (k m s) : Dicey (recompute hash k m s) := (digest_dicey h ..).bind fun _ => (h _).bind fun _ => .pure _
theorem accepts_dicey (ω k m s) : Dicey (accepts hash ω k m s) :=
  Dicey.bind ((recompute_dicey h ..).bind fun _ => (h _).bind fun _ => .pure _) fun _ => .pure _
theorem challengeOf_dicey (mu w) : Dicey (challengeOf hash mu w) := (h _).bind fun _ => (h _).bind fun _ => .pure _
end

theorem rolled_box (n lo w) : Rolled (boxInt n lo w) := (Rolled.unif _).map _
theorem rolled_key : Rolled Stock.key := (rolled_box _ _ _).bind fun _ => (rolled_box _ _ _).bind fun _ => .pure _

theorem merged_dicey (x T) : Dicey (merged x T) := by
  unfold merged; split
  · exact .pure _
  · refine (Dicey.sample (.unif _)).bind fun _ => ?_
    split
    · exact .pure _
    · refine (Dicey.call _).bind fun _ => (Dicey.sample ?_).bind fun _ => .pure _
      unfold given; split
      exacts [.filter _ _, .unif _]

variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (full : Bool) (L : ℕ)

theorem overlay_dicey (T x) : Dicey (Ladder.overlay ν T x) := by
  unfold Ladder.overlay; cases T.lookup x
  exacts [.call _, .pure _]

theorem simHost_dicey (k x T) : Dicey (simHost ν L k x T) := by
  rcases x with (y | z) | m
  · exact (overlay_dicey ..).map _
  · exact (Dicey.call _).map _
  · refine (digest_dicey (overlay_dicey ν T) ..).bind fun mu => ?_
    induction L with
    | zero => exact .pure _
    | succ L ih =>
      refine (Dicey.sample (.unif _)).bind fun _ => (overlay_dicey ..).bind fun _ => (Dicey.sample ((rolled_box _ _ _).map _)).bind fun _ => ?_
      dsimp only; split
      exacts [.pure _, ih]

variable (A : Forger (Bytes ⊕ Z) (Two (fun _ => Out) V) Bytes ((Rho × Mat) × Vec 6 Fq) (Option Sig))

/-- The note's solvers for MLWE, SelfTargetMSIS and MSIS, made from `A`. -/
noncomputable def lweSolver (a : Rho × Mat) (t : Vec 6 Fq) := aside ν (toMlwe (.romWith ν) true 55 (toKeyOnly ν L (chosen ν full L A)) a t)
noncomputable def targetSolver := toOne fun a t => aside ν (toStmsis (.romWith ν) true (toKeyOnly ν L (chosen ν full L A)) a t)
noncomputable def sisSolver (a : Rho × Mat) := aside ν (toMsisStrong ν Stock.key L (chosen ν full L A) a)

/-- They roll dice if the forger does and dice can draw the answers of the further oracles. -/
theorem solvers_roll (hν : ∀ z, Rolled (ν z)) (hA : ∀ k, Rolls (A k)) :
    (∀ a t, Rolls (up (lweSolver ν full L A a t))) ∧ (∀ a t, Rolls (up (targetSolver ν full L A a t))) ∧ ∀ a, Rolls (up (sisSolver ν full L A a)) := by
  have c (k) : Dicey (chosen ν full L A k) := .down₂ ((hA _).bind fun _ => .pure _)
  have k (k) : Dicey (toKeyOnly ν L (chosen ν full L A) k) := ((c k).serve (simHost_dicey ν L k) _).map _
  have h (x) : Dicey ((World.romWith ν).hash x) := .call _
  refine ⟨fun a t => Dicey.aside hν ((k _).bind fun _ => accepts_dicey h ..), fun a t => ?_, fun a => Dicey.aside hν ?_⟩
  · exact (Dicey.sample (.unif _)).bind fun _ => Dicey.bind (Dicey.serve (Dicey.aside hν ((k _).bind fun _ => (recompute_dicey h ..).bind fun _ => .pure _))
      merged_dicey _) fun _ => ((challengeOf_dicey Dicey.call ..).serve merged_dicey _).bind fun _ => .pure _
  · exact (Dicey.sample rolled_key).bind fun _ => ((c _).serve (simHost_dicey ν L _) _).bind fun _ =>
      (recompute_dicey (overlay_dicey ν _) ..).bind fun _ => .pure _

end Games.N000001
