import Games.Layer.Spare
import Games.Rational.Quantum
import Games.Rational.Spare
/-! Quantum solvers of search problems, with rational amplitudes, as quantum programs of note 000005 in the standard games. -/
open Sylvanite Sylvanite.Quantum
namespace Games.Rational
variable {X H Y A T S Z : Type} {G : Note.Reg X Y} [DecidableEq X] [Nonempty Y] (u : List Y) (hu : u ≠ [])

/-- The meaning of an algorithm of the note in the model of note 000005, against the oracle alone. -/
noncomputable abbrev meaning (s₀ : S) (P : Note.QP G X Y S) : Comp X (fun _ => Y) S := den Comp.ask (dice (circuit (fun _ => id) s₀ P))

/-- A search problem, where the solver has a random oracle of its own. -/
theorem search_quantum (a₀ : A) (s₀ : S) (pA : Dist A) (valid) (P : A → Note.QP G X Y S) :
    ENNReal.ofReal (search pA valid fun a => ((Note.den id (P a)).run (lazy u) []).map (·.1) : ℚ) ≤
      sis (law a₀ pA) valid (fun a => rom (fun _ => entry u hu) (meaning s₀ (P a))) true :=
  bind_le _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun a => by
    have := (den_solver u hu (fun s => .ret (valid a s)) s₀ (P a)).1
    simp only [chance, Rational.Pr, E_run_bind, run, E_pure, toDice, dice] at this
    simp only [Rational.Pr, E_map]
    refine this.trans_eq ?_
    simp only [rom, run_bind, Comp.run, PMF.map_bind, PMF.pure_map, PMF.map_comp]; rfl

/-- SelfTargetMSIS, where the solver calls the oracle of the problem in superposition. -/
theorem target_quantum (a₀ : A × T) (s₀ : S) (pA : Dist (A × T)) (valid) (P : A × T → Note.QP G X Y S) (f : A × T → S → X × Z) :
    ENNReal.ofReal (target pA u valid fun a => (Note.den id (P a)).map (f a) : ℚ) ≤
      selfTarget' (law a₀ pA) (entry u hu) valid (fun a => (meaning s₀ (P a)).bind fun s => .pure (f a s)) true :=
  bind_le _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun a => by
    have := (den_solver u hu (fun s => .ask (f a s).1 fun y => .ret (valid a.1 a.2 (f a s).1 y (f a s).2)) s₀ (P a)).1
    simp only [chance, Rational.Pr, E_run_bind, E_run_map, toDice, dice, id, bind_assoc, Comp.bind] at this ⊢
    exact this

/-- The same for a solver that first draws a value from `d`. -/
theorem target_drawn {E : Type} (a₀ : A × T) (e₀ : E) (s₀ : S) (pA : Dist (A × T)) (d : Dist E) (valid) (P : A × T → E → Note.QP G X Y S)
    (f : A × T → S → X × Z) : ENNReal.ofReal (target pA u valid fun a => .coin d fun e => (Note.den id (P a e)).map (f a) : ℚ) ≤
      selfTarget' (law a₀ pA) (entry u hu) valid (fun a => .sample (law e₀ d) fun e => (meaning s₀ (P a e)).bind fun s => .pure (f a s)) true :=
  bind_le _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun a => by
    have := bind_le e₀ d (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun e =>
      (den_solver u hu (fun s => .ask (f a s).1 fun y => .ret (valid a.1 a.2 (f a s).1 y (f a s).2)) s₀ (P a e)).1
    simp only [chance, Rational.Pr, E_run_bind, E_run_map, toDice, dice, id, bind_assoc, Comp.bind, rom, Comp.run, PMF.map_bind, run, E_bind] at this ⊢
    exact this

/-- An algorithm runs at most as its program does when that reads the table once. -/
theorem den_plays (s₀ : S) (P : Note.QP G X Y S) : Plays False (fun _ => id) (Note.den id P) ((readAll Comp.ask G.pts).bind fun F =>
    ((dice (circuit (fun _ => id) s₀ P)).sim (step fun x => .pure (F x)) (reg G).init).bind fun o => .pure o.1) := fun σ τ φ st o h s f => by
  rw [Note.den, id, mean_run_bind]
  refine (mean_mono _ fun r => ?_).trans ((readAll_plays G.y0 G.pts _ _ _ _ _ h s fun r => Ex (((dice (circuit (fun _ => id) s₀ P)).sim
    (step fun x => .pure (r.1 x)) (reg G).init).run o r.2) fun r => f (r.1.1, r.2)).trans ⟨le_of_eq ?_, nofun⟩)
  · simpa only [one_pow, ENNReal.ofReal_one, one_mul] using born_le r.1 h s₀ f nofun P _ 1 _ first_eq r.2
  · simp only [run_bind, Ex_bind, Comp.run, Ex_pure]
    refine congrArg _ (funext fun r => congrArg₂ _ ?_ rfl)
    refine congrArg (fun t => Comp.run _ (Comp.sim t _ _) _) (funext fun x => funext fun s => ?_)
    rcases x with (I | q) | c <;> try rfl
    simp only [step]
    rw [readAll_congr _ fun x m => if_pos ((List.mem_append.1 (mem_reg (Finset.mem_toList.1 m))).elim id id)]

/-- The same where only some of the solver's points belong to the oracle of the problem. -/
theorem target_spare [DecidableEq H] (inH : X → Option H) (a₀ : A × T) (s₀ : S) (pA : Dist (A × T)) (valid) (P : A × T → Note.QP G X Y S)
    (f : A × T → S → H × Z) : ENNReal.ofReal (target pA u valid fun a => ((Note.den id (P a)).via (spare u inH) []).map fun r => f a r.1 : ℚ) ≤
      selfTarget' (law a₀ pA) (entry u hu) valid
        (fun a => ((meaning s₀ (P a)).sim (spared (entry u hu) inH) []).bind fun r => .pure (f a r.1)) true :=
  bind_le _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun a => by
    let won (s : S) : Prog H Y Bool := .ask (f a s).1 fun y => .ret (valid a.1 a.2 (f a s).1 y (f a s).2)
    let φ {X : Type} : Table X Y → Log X fun _ => Y := List.map fun e => (⟨e.1, e.2⟩ : Σ _ : X, Y)
    have L := lazy_answers (x := False) (Q := H) u hu
    have h : Answers False (fun _ => id) (Prod.map φ φ) (wrap (spare u inH) (lazy u)) fun p s =>
        ((spared (entry u hu) inH p s.1).run (ro fun _ => entry u hu) s.2).map fun o => (o.1.1, o.1.2, o.2) := fun s p g => by
      simp only [wrap, spare, spared]
      cases inH p with
      | some x => simpa [run, mean_map, mean_bind, mean_pure, aside, Comp.run, Ex_map, Ex_bind, Ex_pure] using L s.2 x fun r => g (r.1, φ s.1, r.2)
      | none =>
        simpa [run, mean_map, mean_bind, mean_pure, aside, Comp.run, Ex_map, Ex_bind, Ex_pure] using
          lazy_answers (x := False) u hu s.1 p fun r => g (r.1, r.2, φ s.2)
    have := den_plays s₀ (P a) _ _ _ _ _ h ([], []) fun r => Ex ((dice (toDice (fun _ => id) false (won r.1))).run (ro fun _ => entry u hu) r.2.2)
      fun r => .ofReal (ind r.1 : ℚ)
    simp only [bind_assoc, Comp.bind]
    rw [den_spared _ inH _ G.pts (fun x m => (List.mem_append.1 (mem_reg m)).elim id id)
      fun s => .query (f a s).1 fun y => .pure (valid a.1 a.2 (f a s).1 y (f a s).2),
      ← mean_eq _ _ fun _ => ind_nonneg _,
      mean_run_bind, map, mean_run_bind, mean_run_via]
    simp only [run, mean_pure]
    refine le_trans (mean_mono (x := False) _ fun r => ?_).1 (this.1.trans_eq ?_)
    · simpa only [won, run, Prod.map_snd] using toDice_plays (fun _ => id) false (won r.1) nofun _ _ _ _ _ L r.2.2 fun r => .ofReal (ind r.1 : ℚ)
    · simp only [apply_true, rom, Ex_map, run_bind, run_sim, Ex_bind, Comp.run, Ex_pure, won, toDice, dice, id]
      rfl

end Games.Rational
