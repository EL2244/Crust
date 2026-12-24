import Games.N000007.Given
import Games.N000007.Permutation
/-! `valueP` is the standard game over a uniform permutation. `Games/N000007/OverSponge.lean` joins it to the game of the note. -/
open Sylvanite Games.Rational MlDsa MlDsa.Sponge Classical
open Problems (Y)
namespace Games.N000007

theorem forge_fixed {X Y M PK SK S : Type} (F : Rational.Scheme X Y M PK SK S) (hF : F.Total) (k₀ s₀ new) (O : X → Y) {A B}
    (h : ∀ pk, Plays True tag (A pk) (B pk)) : ENNReal.ofReal (((F.forge new A).run (fun (_ : Unit) q => .pure (O q, ())) ()).Pr (·.1) : ℚ) =
      ((F.layer k₀ s₀).forge new B).eval O true := by
  have o : Answers True (R := fun _ => Y) (fun _ => id) id (fun (_ : Unit) q => .pure (O q, ())) fun q s => PMF.pure (O q, s) :=
    fun _ _ _ => by rw [mean_pure, Rational.Ex_pure]; exact .refl _
  have := (forge_plays F (fun _ => hF) k₀ s₀ new h _ _ _ _ _ o () fun r => .ofReal (ind r.1 : ℚ)).eq trivial
  rw [mean_eq _ (fun r : Bool × Unit => ind r.1) fun _ => ind_nonneg _] at this
  rw [eval_eq_run, apply_true, Rational.Ex_map]
  exact this

/-- Passes requests for signatures on, and answers the other calls by `f`. -/
def calls {X Y M P T : Type} (f : P → T) : ∀ q : M ⊕ P, Comp (X ⊕ M) (SumR (fun _ => Y) fun _ => Bytes) (Answer M Bytes P T q)
  | .inl m => .query (.inr m) .pure
  | .inr p => .pure (f p)

theorem given_plays {X Y M P T α : Type} (g : P → T) (B : Dice (M ⊕ P) (Answer M Bytes P T) α) :
    Plays True (tag (X := X) (Y := Y)) (given g (ofDice untag B)) ((dice B).subst (calls g)) := by
  induction B with
  | pure a => exact .ret a
  | unif n k ih =>
    intro σ τ φ st o H s f
    simp only [ofDice, given, dice, Comp.subst, run, Comp.run, mean_bind, Rational.Ex_bind]
    refine (mean_mono _ fun i => ih i σ τ φ st o H s f).trans ?_
    rw [mean_unif, Rational.Ex_unif, Fin.sum_univ_def]; simp only [List.length_finRange, Fintype.card_fin]; exact .refl _
  | query q k ih =>
    rcases q with m | p
    · intro σ τ φ st o H s f
      have := H s (.inr m) fun r => Ex (((dice (k (r.1.elim (fun _ => []) id))).subst (calls g)).run o r.2) f
      simp only [ofDice, given, dice, Comp.subst, calls, Comp.bind, run, Comp.run, mean_bind, Rational.Ex_bind]
      simp only [tag, Sum.elim_inr, id] at this
      refine Le.trans (mean_mono _ fun r => ?_) this
      simp only [untag, Sum.getLeft?]
      exact ih _ σ τ φ st o H r.2 f
    · simp only [ofDice, given, dice, Comp.subst, calls, Comp.bind, untag, Sum.getRight?]; exact ih (g p)

variable {D : Skel.Dist Signer.Seed} (strong : Bool) (B : Bytes → Dice (Octets ⊕ PQ) (Answer Octets Bytes PQ St) (Octets × Bytes))

variable (D) in
/-- The EUF-CMA game, or the strong game, with the sponge over `π`, which the forger calls in both directions. -/
noncomputable def standard (π : Equiv.Perm St) : PMF Bool :=
  ((if strong then ((scheme D).layer ([], []) []).suf else ((scheme D).layer ([], []) []).euf)
    fun pk => (dice (B pk)).subst (calls fun p => if p.1 then π p.2 else π.symm p.2)).eval (sponge π)

/-- For every forger with dice, `valueP` is its success in that game over a uniform permutation. -/
theorem valueP_eq (h : D.mass = 1) : ENNReal.ofReal (valueP D strong fun pk => ofDice untag (B pk) : ℚ) =
    ((PMF.uniformOfFintype (Equiv.Perm St)).bind (standard D strong B)) true := by
  have one (π) {A B'} (p : ∀ pk, Plays True tag (given (answer π) (A pk)) (B' pk)) : ENNReal.ofReal (valueAt D strong A π : ℚ) =
      (((scheme D).layer ([], []) []).forge (fresh strong) B').eval (sponge π) true := by
    unfold valueAt; exact forge_fixed (scheme D) (total h) ([], []) [] (fresh strong) (sponge π) p
  have nn (A π) : 0 ≤ valueAt D strong A π := by unfold valueAt; exact E_nonneg _ fun _ => ind_nonneg _
  have e (F : Games.Scheme XQ (fun _ => Y) Octets Bytes Bytes Bytes) : (if strong then F.suf else F.euf) = F.forge (fresh strong) := by
    cases strong; exacts [euf_eq F, suf_eq F]
  rw [valueP, ← mean_eq _ _ (nn _), perms_eq, PMF.bind_apply, Ex]
  refine tsum_congr fun π => congrArg _ ?_
  rw [standard, e, ← show answer π = fun p => if p.1 then π p.2 else π.symm p.2 from funext fun ⟨b, x⟩ => by cases b; exacts [answer_symm π x, rfl]]
  exact one π fun pk => given_plays _ (B pk)

end Games.N000007
