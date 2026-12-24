import Sponge.Def
import Games.Layer.Subst
import Games.Rational.Problems
/-! The games of note 000007 over a random permutation, with Mathlib's uniform law on permutations. -/
open Sylvanite Games.Rational MlDsa MlDsa.Sponge Classical
open Problems (Y)
namespace Games.N000007

theorem mean_perms {S : Type} [Fintype S] (u : List (S → S)) (nd : u.Nodup) (all : ∀ π, π ∈ u) (f : (S → S) → ENNReal) :
    mean (unif (u.filter fun π => ∀ x y, π x = π y → x = y)) f = Ex (PMF.uniformOfFintype (Equiv.Perm S)) fun π => f π := by
  have nd' := nd.filter fun π => ∀ x y, π x = π y → x = y
  have e : (u.filter fun π => ∀ x y, π x = π y → x = y).toFinset = Finset.univ.map ⟨fun π : Equiv.Perm S => (π : S → S), DFunLike.coe_injective⟩ := by
    ext π
    simp only [List.mem_toFinset, List.mem_filter, all, true_and, decide_eq_true_eq, Finset.mem_map, Finset.mem_univ]
    exact ⟨fun h => ⟨.ofBijective π (Finite.injective_iff_bijective.1 fun x y => h x y), rfl⟩, fun ⟨σ, h⟩ x y => h ▸ fun e => σ.injective e⟩
  rw [mean_unif, Rational.Ex_unif, ← List.sum_toFinset _ nd', ← List.toFinset_card_of_nodup nd', e, Finset.sum_map, Finset.card_map]; rfl

/-- `perms` is the uniform law on the permutations of the state. -/
theorem perms_eq (f : (St → St) → ENNReal) : mean perms f = Ex (PMF.uniformOfFintype (Equiv.Perm St)) fun π => f π := by
  unfold perms
  convert mean_perms (FinSum.univ (St → St)) FinSum.nodup_univ FinSum.mem_univ f

theorem answer_symm (π : Equiv.Perm St) (y) : answer π (false, y) = π.symm y :=
  π.eq_symm_apply.2 (epsilon_spec (p := fun x => π x = y) ⟨_, π.apply_symm_apply y⟩)

variable {C R W F : Type} (step : (St → St) → W → C → Orc (R × W)) (r₀ : R × W)

/-- The challenger answers commands by its steps, and calls of the permutation in both directions. -/
noncomputable def answers (π : Equiv.Perm St) : ∀ q : C ⊕ PQ, W → Comp XQ (fun _ => Y) (Answer C R PQ St q × W)
  | .inl c, w => dice (toDice (fun _ => id) r₀ (step π w c))
  | .inr (true, x), w => .pure (π x, w)
  | .inr (false, y), w => .pure (π.symm y, w)

/-- A game whose steps and judge do not stop is the game over a uniform permutation, with the sponge over it as the two functions, for every
adversary with dice. -/
theorem wins_perm {won : F → W → Orc Bool} (hs : ∀ π w c, Total (step π w c)) (hw : ∀ o w, Total (won o w)) (w : W)
    (B : Dice (C ⊕ PQ) (Answer C R PQ St) F) : ENNReal.ofReal (wins step w won (ofDice untag B) : ℚ) =
      ((PMF.uniformOfFintype (Equiv.Perm St)).bind fun π => (((dice B).sim (answers step r₀ π) w).bind fun r =>
        dice (toDice (fun _ => id) false (won r.1 r.2))).eval (sponge π)) true := by
  unfold wins
  refine (mean_eq _ _ fun _ => E_nonneg _ fun _ => ind_nonneg _).symm.trans ?_
  rw [perms_eq, PMF.bind_apply]
  refine congrArg (Ex _) (funext fun π => ?_)
  have h : Answers True (R := fun _ => Y) (fun _ => id) id (fun (_ : Unit) q => .pure (sponge π q, ())) fun q s => PMF.pure (sponge π q, s) :=
    fun _ _ _ => by rw [mean_pure, Rational.Ex_pure]; exact .refl _
  have := ((((ofDice_plays tag untag (by rintro (_ | _) _ <;> rfl) B).via (g' := answers step r₀ π) (g := fun w q => match q with
    | .inl c => (step π w c).map fun r => (.inl r.1, r.2)
    | .inr p => .ret (.inr (answer π p), w)) (fun w q => ?_) w).bind fun r => toDice_plays _ false _ fun _ => hw r.1 r.2) _ _ _ _ _ h ()
      fun r => .ofReal (ind r.1 : ℚ)).eq trivial
  · rw [mean_eq _ (fun r : Bool × Unit => ind r.1) fun _ => ind_nonneg _] at this
    rw [eval_eq_run, apply_true, Rational.Ex_map]
    exact this
  · rcases q with c | ⟨_ | _, x⟩
    · exact (toDice_plays _ r₀ _ fun _ => hs π w c).bind fun _ => .ret _
    · dsimp only; rw [answer_symm]; exact .ret _
    · exact .ret _

end Games.N000007
