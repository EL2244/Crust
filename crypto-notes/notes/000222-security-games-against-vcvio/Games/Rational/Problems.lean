import Games.Layer.Lattice
import Games.Rational.Forge
/-! Laws, games of any form and search problems over finite rational coins. -/
open Sylvanite ENNReal
namespace Games.Rational
variable {X Y A T S Z α : Type}

/-- The law of a finite rational coin, drawn with dice. The missing mass goes to `a₀`. -/
noncomputable def law (a₀ : α) (d : Dist α) : PMF α :=
  ((dice (toDice (Q := Empty) (R := fun _ => Empty) (fun _ => id) a₀ (.coin d .ret))).run nofun ()).map Prod.fst

theorem mean_law (a₀ : α) (d : Dist α) (f) : Le (d.mass = 1) (mean d f) (Ex (law a₀ d) f) := by
  have := toDice_plays (x := d.mass = 1) (Q := Empty) (R := fun _ => Empty) (fun _ => id) a₀ (.coin d .ret)
    (fun h => And.intro h fun _ _ => trivial) Unit Unit id nofun nofun nofun () fun r => f r.1
  rw [law, Ex_map]
  simp only [run, mean_bind, mean_pure] at this
  exact this

theorem apply_true (p : PMF Bool) : p true = Ex p fun b => .ofReal (ind b : ℚ) := by simp [Ex, ind]
theorem ind_nonneg (b) : 0 ≤ ind b := by cases b <;> decide
theorem E_nonneg (d : Dist α) {g : α → ℚ} (h : ∀ a, 0 ≤ g a) : 0 ≤ d.E g := by
  have := E_mono d h
  rwa [show d.E (fun _ => 0) = 0 from (lsum_eq ..).trans (by simp)] at this

/-- For a bit the law keeps the chance of `true`, whether or not the coin stops. -/
theorem law_true (d : Dist Bool) : law false d true = .ofReal (d.Pr id : ℚ) := by
  have m : d.mass = (d.atoms.map (·.2)).sum := (lsum_eq ..).trans (by simp)
  have := roll_mean (S := ⟨Empty, fun _ => Empty⟩) (τ := Unit) nofun () (fun r => .ofReal (ind r.1 : ℚ)) .pure (.pure false) d.atoms 1 d.nn
    (m ▸ d.mass_le_one)
  rw [apply_true, law, Ex_map, show d.Pr id = d.E ind from rfl, ← mean_eq d ind ind_nonneg]
  simpa [dice, Comp.run, Ex_pure, mean, show ind false = 0 from rfl, toDice] using this

/-- An average over a coin that does not stop. -/
theorem bind_true (a₀ : α) {d : Dist α} (h : d.mass = 1) {g : α → ℚ} (hg : ∀ a, 0 ≤ g a) {k : α → PMF Bool}
    (hk : ∀ a, k a true = .ofReal (g a)) : ((law a₀ d).bind k) true = .ofReal (d.E g : ℚ) := by
  rw [← mean_eq d g hg, (mean_law a₀ d _).eq h, PMF.bind_apply]; simp only [hk, Ex]

theorem bind_le (a₀ : α) (d : Dist α) {g : α → ℚ} (hg : ∀ a, 0 ≤ g a) {k : α → PMF Bool}
    (hk : ∀ a, .ofReal (g a) ≤ k a true) : .ofReal (d.E g : ℚ) ≤ ((law a₀ d).bind k) true := by
  rw [← mean_eq d g hg, PMF.bind_apply]
  exact (mean_law a₀ d _).1.trans (Ex_mono (x := False) _ fun a => ⟨hk a, nofun⟩).1

/-- A solver of the note does at least as well in the standard search problem. -/
theorem search_le (a₀ : A) (s₀ : S) (pA : Dist A) (valid) (B : A → Dist S) :
    ENNReal.ofReal (search pA valid B : ℚ) ≤ sis (law a₀ pA) valid (fun a => law s₀ (B a)) true :=
  bind_le _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun a => by
    rw [apply_true, Ex_map]
    exact (mean_eq (B a) (fun s => ind (valid a s)) fun _ => ind_nonneg _).ge.trans (mean_law s₀ _ _).1

variable [DecidableEq X] (u : List Y) (hu : u ≠ [])

/-- The same with the oracle, in the form of SelfTargetMSIS. -/
theorem target_le (a₀ : A × T) (o₀ : X × Z) (pA : Dist (A × T)) (valid) (B : A × T → Prog X Y (X × Z)) :
    ENNReal.ofReal (target pA u valid B : ℚ) ≤
      selfTarget' (law a₀ pA) (entry u hu) valid (fun a => dice (toDice (fun _ => id) o₀ (B a))) true :=
  bind_le _ _ (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun a =>
    (Plays.chance (x := False) ((toDice_plays _ o₀ (B a) nofun).bind fun o =>
      toDice_plays (fun _ => id) false (.ask o.1 fun y => .ret (valid a.1 a.2 o.1 y o.2)) nofun) u hu).1

/-- A game of any form whose steps and judge do not stop is the same game over the programs of note 000005, for every adversary with dice. -/
theorem play_ofDice {C R W F : Type} {step : W → C → Prog X Y (R × W)} {won : F → W → Prog X Y Bool} (hs : ∀ w c, Total (step w c))
    (hw : ∀ o w, Total (won o w)) (w : W) (r₀ : R × W) (B : Dice C (fun _ => R) F) :
    ENNReal.ofReal (chance u (play step w won (ofDice (fun _ => some) B)) : ℚ) = rom (fun _ => entry u hu)
      (((dice B).sim (fun c w => dice (toDice (fun _ => id) r₀ (step w c))) w).bind fun r => dice (toDice (fun _ => id) false (won r.1 r.2))) true :=
  (Plays.chance (x := True) (((ofDice_plays (fun _ => id) _ (fun _ _ => rfl) B).via (fun w c σ τ φ st o H s f => by
    simpa only [run_bind, Ex_bind, Comp.run, Ex_pure, id] using toDice_plays _ r₀ _ (fun _ => hs w c) σ τ φ st o H s f) w).bind fun _ =>
      toDice_plays _ _ _ fun _ => hw _ _) u hu).eq trivial

/-- The same for every adversary of the note and its form with dice: at most, and equal if no coin stops the run. -/
theorem play_toDice {C R W F : Type} (step : W → C → Prog X Y (R × W)) (won : F → W → Prog X Y Bool) (w : W) (r₀ : R × W) (o₀ : F)
    (B : Prog C R F) : Le (Total B ∧ (∀ w c, Total (step w c)) ∧ ∀ o w, Total (won o w)) (.ofReal (chance u (play step w won B) : ℚ))
      (rom (fun _ => entry u hu) (((dice (toDice (fun _ => id) o₀ B)).sim (fun c w => dice (toDice (fun _ => id) r₀ (step w c))) w).bind
        fun r => dice (toDice (fun _ => id) false (won r.1 r.2))) true) :=
  Plays.chance (((toDice_plays (fun _ => id) o₀ B And.left).via (fun w c σ τ φ st o H s f => by
    simpa only [run_bind, Ex_bind, Comp.run, Ex_pure, id] using toDice_plays _ r₀ _ (fun h => h.2.1 w c) σ τ φ st o H s f) w).bind fun _ =>
      toDice_plays _ _ _ fun h => h.2.2 _ _) u hu

end Games.Rational
