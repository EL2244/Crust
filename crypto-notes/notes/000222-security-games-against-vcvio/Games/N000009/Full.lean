import Games.N000009.Alg
import Games.Layer.Eager
import Games.Layer.Guess
import Games.Layer.Keyed
import Games.Layer.Monad
import OneRound.Primitives
/-! The full game of note 000009 and its PRF game. The note's adversaries toss no coins; its oracles are functions drawn at the start. -/
open Sylvanite OneRound Classical
namespace Games.N000009
variable {X X' α σ : Type} {Y : X → Type} {Y' : X' → Type}

/-- `sub` is `subst`. -/
theorem sub_eq (f : ∀ x, Alg Y' (Y x)) (A : Alg Y α) : dice (up (A.sub f)) = (dice (up A)).subst fun x => dice (up (f x)) := by
  induction A <;> simp_all [Alg.sub, up, dice, Comp.subst, up_bind, dice_bind]

/-- `play` with no stop is `sim`. -/
theorem play_eq (step : σ → ∀ x, Alg Y' (Y x × σ)) (A : Alg Y Bool) (s : σ) :
    dice (up (A.play step (fun _ => True) s)) = (dice (up A)).sim (fun x s => dice (up (step s x))) s := by
  induction A generalizing s <;> simp_all [Alg.play, up, dice, Comp.sim, up_bind, dice_bind]

theorem run_bind' {β} (O : ∀ x, Y x) (A : Alg Y α) (f : α → Alg Y β) : (A.bind f).run O = (f (A.run O)).run O := by
  induction A <;> simp_all [Alg.bind, Alg.run]

theorem run_play (O : ∀ x, Y' x) (step : σ → ∀ x, Alg Y' (Y x × σ)) (A : Alg Y Bool) (s : σ) :
    (dice (up A)).run (fun x s => PMF.pure ((step s x).run O)) s = PMF.pure ((A.play step (fun _ => True) s).run O) := by
  induction A generalizing s <;> simp_all [Alg.play, up, dice, Comp.run, Alg.run]

theorem pr_true {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → Bool) :
    OneRound.Pr (fun ω => f ω = true) = (((PMF.uniformOfFintype Ω).bind fun ω => PMF.pure (f ω)) true).toReal := by
  rw [pr_eq, Sylvanite.Pr, PMF.toOuterMeasure_apply, PMF.bind_apply]
  exact congrArg _ (tsum_congr fun ω => by cases h : f ω <;> simp [Set.indicator, h])

section
variable {Server W K : Type} {T : ℕ} {P : OneRound.Scheme Y Server T W K} {G : P.Game} [Fintype K] [Nonempty (G.Ω × G.Draw)]

/-- The honest parties of the note's game, for a challenge bit and an outcome. -/
noncomputable def parties (i : Bool × G.Ω × G.Draw) : G.Parties Y :=
  let s := (P.setup (G.word i.2.2.1) i.2.2.2.2.1).run (G.oracle i.2.1)
  { ask := Alg.query, key := s.1, hide k := if i.1 then k else i.2.2.2.1
    serve k _ := P.serve k (s.2 k), next c m now := P.next now (G.typed m i.2.2.1) (i.2.2.2.2.2 c) }

/-- The bit of an adversary with any coins that plays against the note's challenger. -/
noncomputable def bit (B : K × (G.M → P.Stored) → Comp G.Move (Scheme.Game.Move.Seen G) Bool) (real : Bool) : PMF Bool :=
  guess (fun i => ((parties i).hide (parties i).key, fun k : G.M => ((P.setup (G.word i.2.2.1) i.2.2.2.2.1).run (G.oracle i.2.1)).2 k))
    (fun i x s => PMF.pure (((parties i).step s x).run (G.oracle i.2.1))) (fun _ => Scheme.Game.Run.init G) B
    ((PMF.uniformOfFintype (G.Ω × G.Draw)).map (real, ·))

/-- For an adversary without coins this is the note's game. -/
theorem advantage_eq (A : G.Adversary) :
    Scheme.Game.advantage A = (adv (bit (fun x => dice (up (A x.1 x.2))) true) (bit (fun x => dice (up (A x.1 x.2))) false)).toReal := by
  rw [adv_toReal, Scheme.Game.advantage, pr_true, pr_true]
  simp only [bit, guess, PMF.bind_map, Function.comp_def, run_play, PMF.pure_map, Scheme.Game.result, Scheme.Game.play, bind, run_bind']
  rfl

/-- Coins do not help: each adversary has a choice of its coins with at least its advantage, so the note's bounds on the advantage hold for an
adversary whose choices all keep the budgets and the assumed advantages. -/
theorem coins_le (B : K × (G.M → P.Stored) → Comp G.Move (Scheme.Game.Move.Seen G) Bool) : ∃ A : G.Adversary,
    (∀ k st, Fix (B (k, st)) (up (A k st))) ∧ (adv (bit B true) (bit B false)).toReal ≤ Scheme.Game.advantage A := by
  obtain ⟨d, hd, le⟩ := exists_fix_adv _ _ _ B ((PMF.uniformOfFintype (G.Ω × G.Draw)).map (true, ·))
    ((PMF.uniformOfFintype (G.Ω × G.Draw)).map (false, ·))
  have alg {c : Comp G.Move (Scheme.Game.Move.Seen G) Bool} {d} (h : Fix c d) : ∃ A, up A = d := by
    induction h with
    | pure a => exact ⟨.ret a, rfl⟩
    | query q k k' _ ih => choose A e using ih; exact ⟨.ask q A, congrArg _ (funext e)⟩
    | sample p k b d _ ih => exact ih
  choose A e using fun x => alg (hd x)
  refine ⟨fun k st => A (k, st), fun k st => (e _).symm ▸ hd _, ?_⟩
  rw [advantage_eq]; simp only [Prod.mk.eta, e]
  exact ENNReal.toReal_mono (adv_ne_top _ _) le
end

section
variable [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

/-- A uniform function on a finite domain is the lazy random oracle. -/
theorem oracle_eq [DecidableEq X] (A : Alg Y Bool) : OneRound.Pr (fun O : Oracle Y => A.run O = true) = (rom (unif Y) (dice (up A)) true).toReal := by
  rw [pr_true, rom_eager]; simp only [run_eq]

variable {R Key In V : Type} [Fintype R] [Nonempty R] [Fintype Key] [Nonempty Key] [Fintype In] [Fintype V] [Nonempty V]

/-- The distinguisher with its coins and the oracle `O` inside. -/
noncomputable def inside (B : R → Alg (Both Y fun _ : In => V) Bool) (O : Oracle Y) : Comp In (fun _ => V) Bool :=
  .sample (PMF.uniformOfFintype R) fun r => (dice (up (B r))).subst fun | .inl x => .pure (O x) | .inr x => .query x .pure

/-- `prfAdv` is the distance between the standard experiments, each averaged over the random oracle. -/
theorem prf_eq (F : Key → In → Alg Y V) (B : R → Alg (Both Y fun _ : In => V) Bool) : prfAdv F B =
    (adv ((PMF.uniformOfFintype (Oracle Y)).bind fun O => prfReal (PMF.uniformOfFintype Key) (fun k x => (F k x).run O) (inside B O))
      ((PMF.uniformOfFintype (Oracle Y)).bind fun O => prfIdeal (inside B O))).toReal := by
  have e (O : Oracle Y) (f : In → V) : (inside B O).eval f = (PMF.uniformOfFintype R).bind fun r => PMF.pure ((B r).run (O.both f)) := by
    refine congrArg (PMF.bind _) (funext fun r => (eval_subst _ _ (O.both f) (fun q => ?_) _).trans (run_eq ..))
    cases q <;> rfl
  rw [adv_toReal, prfAdv]
  simp only [prfReal, prfIdeal, rom_eager, e]
  erw [pr_true fun ω : Oracle Y × Key × R => (B ω.2.2).run (ω.1.both fun x => (F ω.2.1 x).run ω.1),
    pr_true fun ω : Oracle Y × (In → V) × R => (B ω.2.2).run (ω.1.both ω.2.1)]
  simp only [unif_prod]
end

end Games.N000009
