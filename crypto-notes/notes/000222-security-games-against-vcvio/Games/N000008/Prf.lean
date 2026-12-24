import Games.N000008.Selection
import Games.Layer.Monad
/-! Under one name of a key, the game for the PRF in note 000008 is the standard game. -/
open Sylvanite Faest Selection Games.N000006
namespace Games.N000008

instance (m : ℕ) : Fintype (GF m) := Fintype.ofEquiv (BitVec m) ⟨GF.mk, GF.val, fun _ => rfl, fun _ => rfl⟩
instance (m : ℕ) : Nonempty (GF m) := ⟨⟨0⟩⟩
def push {α n} : Vector α n × α ≃ Vector α (n + 1) :=
  ⟨fun p => p.1.push p.2, fun v => (v.pop, v.back), fun p => Prod.ext (by simp) (by simp [Vector.back]), fun v => Vector.push_pop_back v⟩
instance {α n} [Fintype α] : Fintype (Vector α n) :=
  Fintype.ofEquiv (Fin n → α) ⟨Vector.ofFn, fun v i => v[i], fun f => by funext i; simp, fun v => by ext; simp⟩
instance {α n} [Nonempty α] : Nonempty (Vector α n) := ⟨.replicate n (Classical.arbitrary α)⟩

theorem eval_vec {T : Faest.Sig} {α} [Fintype α] [Nonempty α] (F : ∀ q, T.R q) (p : Prog T α) (h : (dice p).eval F = PMF.uniformOfFintype α) (n) :
    (dice (p.vec n)).eval F = PMF.uniformOfFintype _ := by
  induction n with
  | zero =>
    have : Unique (Vector α 0) := ⟨⟨#v[]⟩, fun v => by ext i h; omega⟩
    ext v; simp [Prog.vec, dice, Comp.eval, Subsingleton.elim v #v[]]
  | succ n ih =>
    simp only [Prog.vec, dice_bind, eval_bind, ih, h, dice, Comp.eval]
    exact (unif_prod fun p => PMF.pure (push p)).symm.trans (uniform_map _ push.bijective)

theorem eval_word {T : Faest.Sig} (F : ∀ q, T.R q) (m n) : (dice (S := T) ((GF.random (m := m)).vec n)).eval F = PMF.uniformOfFintype _ :=
  eval_vec F _ (by rw [GF.random, dice_bind, eval_bind, eval_bits]; exact uniform_map GF.mk ⟨fun _ _ => congrArg GF.val, fun x => ⟨x.val, rfl⟩⟩) n

variable (G : Protocol) (name : Protocol.KeyName G) {α : Type}

/-- A standard distinguisher that asks for masks under the key `name`. -/
def toPrf (B : Dice G.MaskInput (fun _ => G.Word) α) : Prog G.PrfSig α :=
  B.lift (S := ⟨G.MaskInput, fun _ => G.Word⟩) fun x => Prog.ask (S := G.PrfSig) (.mask name x)

theorem real_eq (F : G.S.Functions) (f : Protocol.Prf G) (B : Dice G.MaskInput (fun _ => G.Word) α) :
    (dice (G.withPrf f (toPrf G name B))).eval F = prfReal (PMF.uniformOfFintype _) f.mask (dice B) := by
  have hit (k) (B : Dice G.MaskInput (fun _ => G.Word) α) :
      (dice (((toPrf G name B).simulate (G.realPrf f) [(name, k)]).bind fun r => .pure r.1)).eval F = (dice B).eval (f.mask k) := by
    induction B with
    | pure a => rfl
    | unif n c ih => exact congrArg (PMF.bind _) (funext ih)
    | query x c ih =>
      simpa [toPrf, Prog.lift, Prog.ask, Prog.bind, Prog.simulate, Protocol.realPrf, Faest.Group.lazily, bind, pure, dice, Comp.eval] using ih _
  induction B with
  | pure a => exact (PMF.bind_const ..).symm
  | unif n c ih => exact (congrArg (PMF.bind _) (funext ih)).trans (PMF.bind_comm ..)
  | query x c ih =>
    rw [prfReal, ← eval_bits (T := G.S.All) F, ← funext fun k => hit k (.query x c)]
    simp [Protocol.withPrf, toPrf, Prog.lift, Prog.ask, Prog.bind, Prog.simulate, Protocol.realPrf, Faest.Group.lazily, bind, pure, dice, Comp.eval,
      dice_bind, eval_bind]

theorem ideal_eq (F : G.S.Functions) (B : Dice G.MaskInput (fun _ => G.Word) α) :
    (dice (G.withRandom (toPrf G name B))).eval F = prfIdeal (dice B) := by
  let st (L : Log G.MaskInput fun _ => G.Word) : G.Outputs := ([], L.map fun e => ((name, e.1), e.2))
  have get (L x) : (st L).2.lookup (name, x) = L.get x := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      by_cases h : x = e.1
      · subst h; exact List.lookup_cons_self.trans (List.dlookup_cons_eq L e.1 e.2).symm
      · refine .trans ?_ (ih.trans (List.dlookup_cons_ne L e h).symm)
        simp only [st, List.map_cons, List.lookup_cons]; rw [beq_false_of_ne fun c => h (congrArg Prod.snd c)]
  simp only [Protocol.withRandom, toPrf, bind, pure, dice_bind, dice_sim, dice_lift, sim_subst, eval_bind, eval_sim]
  rw [show (([], []) : G.Outputs) = st [] from rfl, ← run_map st (ro (unif _)), PMF.bind_map]
  · rfl
  · intro x L
    simp only [Prog.ask, dice, Comp.run, PMF.bind_pure, Protocol.idealPrf, Faest.Group.lazily, get, ro, bind, pure]
    cases L.get x with
    | some y => simp [PMF.pure_map, dice, Comp.eval, Prog.bind, Comp.bind]
    | none => simp only [dice_bind, eval_bind, eval_word, PMF.map_comp, PMF.bind_bind, dice, Comp.eval, PMF.pure_bind]; erw [eval_word]; rfl

/-- For such a distinguisher, `advPrf` is the difference of the two standard games. -/
theorem advPrf_eq (F : G.S.Functions) (f : Protocol.Prf G) (B : Dice G.MaskInput (fun _ => G.Word) Bool) :
    (G.advPrf F f (toPrf G name B) : ℝ) = (prfReal (PMF.uniformOfFintype _) f.mask (dice B) true).toReal - (prfIdeal (dice B) true).toReal := by
  rw [Protocol.advPrf, Rat.cast_sub, probWith_eq, probWith_eq, real_eq, ideal_eq]

end Games.N000008
