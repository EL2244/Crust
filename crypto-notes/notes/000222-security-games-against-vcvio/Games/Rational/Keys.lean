import Games.Rational.Forge
/-! The forgery games of a scheme that stops under some keys. -/
open Sylvanite ENNReal Classical
namespace Games.Rational
variable {X Y M PK SK S : Type} (F : Scheme X Y M PK SK S)

/-- The scheme whose key pair is always `k`. -/
def Scheme.at (k : PK × SK) : Scheme X Y M PK SK S := ⟨.ret k, fun _ _ => F.sign k.1 k.2, fun _ => F.verify k.1⟩

variable [DecidableEq X] (u : List Y)

/-- The chance of a key pair under which a coin of the signer or of the verifier can stop the run. -/
noncomputable def Scheme.stops : ℚ := chance u (F.keygen.bind fun k => .ret (decide ¬(F.at k).Total))

theorem mean_add {α : Type} (d : Dist α) (f g) : mean d (fun a => f a + g a) = mean d f + mean d g := by
  simp only [mean, mul_add, List.sum_map_add]

/-- A forger with dice wins the standard game as often as its form in the note wins the note's game, or more often by at most the chance
of such a key pair. -/
theorem forge_near (k₀ s₀ new) (hu : u ≠ []) (hk : Total F.keygen) (B : PK → Dice (X ⊕ M) (SumR (fun _ => Y) fun _ => S) (M × S)) :
    let p : ℚ := chance u (F.forge new fun pk => ofDice untag (B pk))
    rom (fun _ => entry u hu) ((F.layer k₀ s₀).forge new fun pk => dice (B pk)) true ∈
      Set.Icc (.ofReal p) (.ofReal p + .ofReal (F.stops u : ℚ)) := by
  refine ⟨((forge_plays (x := False) F nofun k₀ s₀ new fun _ => ofDice_plays _ _ (by rintro (_ | _) _ <;> rfl) _).chance u hu).1, ?_⟩
  have H := lazy_answers (Q := X) (x := True) u hu
  have nn : ∀ r : Bool × Table X Y, 0 ≤ ind r.1 := fun r => by cases r.1 <;> decide
  have e : ∀ p : PMF Bool, p true = Ex p fun b => .ofReal (ind b : ℚ) := fun p => by simp [Ex, ind]
  rw [e, rom, Ex_map, Games.Scheme.forge, run_bind, Ex_bind, Scheme.stops, chance, chance, Pr, Pr, ← mean_eq _ _ nn, ← mean_eq _ _ nn,
    Scheme.forge, mean_run_bind, mean_run_bind, ← mean_add]
  refine ((toDice_plays _ k₀ _ (fun _ => hk) _ _ _ _ _ H [] _).2 trivial).trans (mean_mono (x := False) _ fun r => ⟨?_, nofun⟩).1
  by_cases t : (F.at r.1).Total
  · exact le_add_right ((forge_plays (F.at r.1) (fun _ => t) k₀ s₀ new (fun _ => ofDice_plays _ _ (by rintro (_ | _) _ <;> rfl) _)
      _ _ _ _ _ H r.2 fun r => .ofReal (ind r.1 : ℚ)).2 trivial)
  · refine le_add_left ?_
    simp only [run, mean_pure, t, not_false_eq_true, decide_true]
    exact (Ex_mono (x := False) _ (g := fun _ => 1) fun o => ⟨by cases o.1 <;> simp [ind], nofun⟩).1.trans (by simp [Ex, ind])

end Games.Rational
