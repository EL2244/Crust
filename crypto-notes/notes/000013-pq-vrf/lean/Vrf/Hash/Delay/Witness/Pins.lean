import Vrf.Hash.Delay.Witness.Controls
import Vrf.Qrom.Witness.Counted
/-! # Pins: the term in quantum queries, calm values, both forms of closeness, and the simulator on a small system -/
noncomputable section
namespace Vrf.Hash.Delay.Witness
open Classical Common Quantum Quantum.Textbook Function Vrf.Core
/-- One quantum query and no classical ask tell the games apart by 1/2, where hδ + ε is 0. The shape of the root is that of the
hiding lemma, and its controls are in `Vrf.Qrom.Witness.Hide` and `Roots`. -/
def NeedsQuery : Prop := let F := one Unit (fun _ => ()) True
  ∃ p, Qrom.Counted Call.still Call.asks 1 1 1 0 p ∧ pr (F.real p) (fun r => r.1) = 1 ∧ pr (F.ideal p) (fun r => r.1) = 1 / 2
/-- A public bit says whether the point holds the secret bit. The point is hidden where it does, and not everywhere. -/
def NeedsCalm : Prop := let F : Family Bool Bool Unit Bool :=
    ⟨fun _ => False, fun _ => 0, fun _ => .univ, fun _ v => v false && v true, {false}, fun _ => True⟩
  F.Hidden (· false = true) (1 / 2) ∧ ∀ δ < 1, ¬ F.Hidden (fun _ => True) δ
/-- `Ideal` bounds the difference of the two chances, and each chance by the root of the other. -/
def Roots : Prop := ∀ (X Y : Type) [Fintype Y] [Nonempty Y] (S : System X fun _ => Y) [Fintype S.Out] [Nonempty S.Out] (M : S.Sim) A x e,
  let E := Env.random fun _ : X => unif Y; let p := S.real E A; let p' := E.Pr ((M.game fun _ => unif S.Out).run A ())
  Ideal M A x e ↔ M.delta E (fun _ => unif S.Out) A ≤ x + e ∧ √p ≤ √(p' + e) + x ∧ √p' ≤ √(p + e) + x
/-- One secret, and one output at the point that is the secret. The act shows it, and opens the output if `o` holds. -/
@[reducible] def lone (o : Prop) : System (Fin 3) fun _ => Fin 3 where
  Pub := Unit; σ := Fin 3; Entry := Unit; Out := Fin 3; Act := Unit; Ans _ := Fin 3
  start := ((), ·) <$> sample (unif _)
  output _ _ s := some <$> call s
  act _ _ s := pure (s, s)
  done _ _ := true
  opens l _ := o ∧ l ≠ []
def loneLayout (o : Prop) : Layout (lone o) Unit where
  F := ⟨fun _ => False, fun _ => 0, fun _ => .univ, fun _ v => v (), ∅, fun _ => True⟩
  out := Equiv.refl _; pub _ := (); state v _ := v (); shown l := {_i | l ≠ []}
  defined _ _ := true; agrees _ _ := true; ans _ _ v := v ()
  keeps _ _ _ := rfl
  blind := inferInstanceAs (IsEmpty Empty)
/-- Asks for the secret, and compares its hash with the output. -/
def compares (o : Prop) : (lone o).Player Prop := fun _ =>
  .ask (.inr (.act ())) fun s => .ask (.inl s) fun y => .ask (.inr (.output ())) fun z => .ret (z = some y)
/-- The premises of `Simulated` hold if the act opens the output, and then the simulator answers as the real game does. If the act
does not open it, the layout does not fit, and one call beats the bound hδ + ε = 1/3. -/
def NeedsOpens : Prop := (∀ o, (loneLayout o).F.Ok 0 (1 / 3) ∧ Plays Sum.isLeft 0 0 1 (compares o) ∧
    (lone o).real (.random fun _ => unif _) (compares o) = 1) ∧
  ((loneLayout True).Fits ∧ Ideal (loneLayout True).sim (compares True) 0 0) ∧
  ¬ (loneLayout False).Fits ∧ ¬ Ideal (loneLayout False).sim (compares False) 0 (1 / 3)

def probe (x : Fin 2) : Program (Call Unit Unit Unit) Bool (ZMod 2) := if x = 0 then .ask (.ask ()) fun y => .ret (cond y 1 0) else .ret 0
theorem fixed_probe {Z : Type} {h : Call Unit Unit Unit → Set Unit → Program Z Bool (Bool × Set Unit)}
    {z} (e : h (.ask ()) ∅ = (·, ∅) <$> call z)
    (g : Z → Bool) {α} (p : Prog (Fin 2) (fun _ => ZMod 2) α) :
    fixed g ((p.via probe).serve h ∅) = (fixed (fun x => if x = 0 then cond (g z) 1 0 else 0) p).map (·, ∅) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun x => (x, (∅ : Set Unit))) a).symm
  | draw q k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    refine Eq.trans ?_ (ih _)
    simp only [Prog.via, probe]
    split_ifs
    · simp only [Prog.bind, Prog.serve, e]; rfl
    · rfl
theorem needsQuery : NeedsQuery := by
  have bit (a b : Bool) : ((cond a 1 0 : ZMod 2) = cond b 1 0) = (a = b) := by cases a <;> cases b <;> simp
  let q := (Wit.deutsch.shadow ()).via probe >>= fun a => Prog.ask (.tip ()) fun t => .ret (a = cond t 1 0)
  have run {Z : Type} {h : Call Unit Unit Unit → Set Unit → Program Z Bool (Bool × Set Unit)} {z} (e : h (.ask ()) ∅ = (·, ∅) <$> call z)
      (g : Z → Bool) : fixed g (q.serve h ∅) = fixed g ((same (.ask ()) (.tip ())).serve h ∅) := by
    rw [show q.serve h ∅ = _ from Law.serve_bind .., ← bind_eq, Hop.fixed_bind, fixed_probe e, LiftWitness.deutsch_fixed, PMF.pure_map,
      PMF.pure_bind]
    simp only [same, Prog.serve, e, if_true, one_ne_zero, if_false, add_zero, bit]; rfl
  refine ⟨q, ((Qrom.counting.2.1 _ _ _ _ _ _).2 _ _ _ _ (((Qrom.counting.2.1 _ _ _ _ _ _).2 _ _ _ _ Qrom.Witness.oneQuery.1).2.2.2
    _ _ probe Call.still Call.asks 1 fun x => ?_)).2.2.1 _ _ 0 fun _ => ⟨le_rfl, fun _ => trivial⟩, ?_, ?_⟩
  · show Qrom.Reads _ _ (probe x) 1
    unfold probe; split_ifs; exacts [⟨rfl, le_rfl, fun _ => trivial⟩, trivial]
  · refine pr_real _ (fun g v => ?_) needsHidden.1
    have := congrArg (PMF.map Prod.fst) (run (h := (one Unit (fun _ => ()) True).answer v) rfl g)
    rw [← fixed_answer _ g v _ ∅, this]; exact (PMF.pure_map ..).trans (congrArg _ (eq_true rfl))
  · rw [← needsHidden.2.2.2.2, pr_mean, pr_mean, mean_ideal, mean_ideal]
    exact congrArg _ (mean_congr _ fun w _ => by
      rw [lazy_of_fixed _ (run (z := .inl ()) (congrArg (_ <$> ·) (read_closed w ())))])
theorem needsCalm : NeedsCalm := by
  unfold NeedsCalm; intro F
  have k : ¬ F.Known ∅ true := fun h => by cases h with | pub a => cases a | shown a => exact a | hash a _ => exact a
  refine ⟨⟨by norm_num, fun S w x => le_trans (pr_mono _ fun u ⟨_, c, _, _, no, e⟩ =>
      ⟨(), fun k => no fun j _ => by cases j; exacts [.pub rfl, k],
    by simpa only [F, c, Bool.true_and, id] using e⟩)
    ((pr_guess_of spread_bit (F.Known S) w (fun _ : Unit => true) x).trans (by simp))⟩, fun δ l h => l.not_ge ?_⟩
  exact (pr_all _ fun u => ⟨trivial, trivial, .inr (), trivial, fun a => k (a _ trivial), by
      simp only [F, mix_on (K := F.Known ∅) (.pub rfl : F.Known ∅ false), Bool.false_and]⟩).symm.trans_le (h.2 ∅ (fun _ => false) false)
theorem lone_known {o S} : (loneLayout o).F.Known S () → () ∈ S := fun h => by
  cases h with | pub a => exact a.elim | shown a => exact a | hash a _ => exact a.elim
theorem lone_ideal (o : Prop) : (Env.random fun _ : Fin 3 => unif (Fin 3)).Pr
    (((loneLayout o).sim.game fun _ => unif (Fin 3)).run (compares o) ()) = if o then 1 else 1 / 3 := by
  have r (w : Unit → Fin 3) : (loneLayout o).F.read w ((loneLayout o).shown [((), true)]) (w ()) = call (.inr ()) := by
    have c : ∃ n, (loneLayout o).F.Live n ∧ (loneLayout o).F.Open ((loneLayout o).shown [((), true)]) n ∧
        (loneLayout o).F.point n w = w () :=
      ⟨.inr (), trivial, fun _ _ => .shown (List.cons_ne_nil _ _), rfl⟩
    rw [Family.read, dif_pos c]
    have := c.choose_spec.1
    generalize c.choose = n at this
    cases n; exacts [this.elim, rfl]
  have op : System.Opened (S := lone o) [((), true)] () ↔ o := ⟨fun ⟨_, _, a⟩ => a.1, fun a => ⟨_, List.suffix_refl _, a, by simp⟩⟩
  have (z : Fin 3 ⊕ Fin 3 ⊕ Unit) : Countable (Below (loneLayout o) z) := by
    rcases z with _ | _ | _ <;> exact inferInstanceAs (Countable (Fin 3))
  rw [Env.Pr, Env.law_random, Layer.run, aside, moved]
  refine (congrArg (fun p : PMF Prop => (p True).toReal)
      ((congrArg (lazy _ _) (funext fun z => by cases z <;> rfl : _ = fun _ => none)).trans
    (lazy_of_fixed (V := Below (loneLayout o)) _ (p' := .ask (.inr (.inr ())) fun y : Fin 3 => .ret (o ∨ y = Classical.arbitrary _))
      fun g => ?_))).trans ?_
  · refine (congrArg (PMF.bind _) (funext fun w => ?_)).trans (PMF.bind_const ..)
    show fixed g (Prog.bind (Prog.bind
        (_ <$> (loneLayout o).sim.under _ (_ <$> ((loneLayout o).F.read w ((loneLayout o).shown [((), true)]) (w ())).via _)) _) _) = _
    rw [r]
    show fixed g (Prog.bind (Prog.bind (_ <$> Prog.bind (ite (System.Opened (S := lone o) [((), true)] ()) _ _) _) _) _) = _
    by_cases c : o
    · erw [if_pos (op.2 c)]; exact congrArg PMF.pure (propext (iff_of_true rfl (.inl c)))
    · erw [if_neg (mt op.1 c)]; exact congrArg PMF.pure (propext (Option.some_inj.trans (or_iff_right c).symm))
  · show (((unif (Fin 3)).bind fun y => .pure (o ∨ y = Classical.arbitrary _)) True).toReal = _
    rw [← mean_ind_true, Common.mean_bind]
    by_cases c : o <;> simp only [mean_pure, c, true_or, false_or, if_true, if_false]
    · simp [ind_pos, Common.mean_const]
    · exact (congrArg _ (mean_ind_eq (unif (Fin 3)) _)).trans (by simp)
theorem needsOpens : NeedsOpens := by
  have real (o) : (lone o).real (.random fun _ => unif _) (compares o) = 1 := by
    rw [System.real, Env.Pr, Env.law_random, lazy_of_fixed _ (p' := pure True) fun g =>
      ?_]
    · simp [lazy_pure]
    · exact (congrArg (PMF.bind (unif (Fin 3))) (funext fun w => congrArg PMF.pure (eq_true rfl))).trans (PMF.bind_const ..)
  refine ⟨fun o => ⟨⟨by norm_num, fun _ _ _ h => h () trivial, fun _ h => h.elim, fun | _, .inr _, .inr _, _, _, _, _ => rfl,
    (pr_none _ fun _ a => a trivial).le, fun S w x => le_trans (pr_mono _ fun u ⟨_, _, _, no, e⟩ => ⟨(), fun k => no fun _ _ => k, e⟩)
      ((pr_guess_of (f := id) (γ := 1 / 3) (fun b => by simp [pr_mean, mean_ind_eq])
          ((loneLayout o).F.Known S) w (fun u : Unit => u) x).trans (by simp))⟩,
    (playsAll ..).1 _ 1 fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, real o⟩,
    ⟨⟨fun g sol h => ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ h => h _ (.shown (List.cons_ne_nil _ _)), by simp [loneLayout], fun _ _ _ _ => List.cons_ne_nil _ _,
      fun l _ h => ⟨l, List.suffix_refl l, trivial, lone_known (h () trivial)⟩⟩, ?_⟩,
    fun h => (h.opens [((), true)] () fun _ _ => .shown (List.cons_ne_nil _ _)).choose_spec.2.1, fun h => ?_⟩
  · rw [show sol = id from funext fun s => funext fun i => (h s i).trans (if_neg id)]
    exact (congrArg (PMF.map fun s : Fin 3 => ((), s)) (unif_map_equiv (Equiv.funUnique Unit (Fin 3))).symm).trans
      ((PMF.map_comp ..).trans (by congr!))
  · unfold Ideal; intro E; rw [real, lone_ideal]; simp [Close]
  · have := h.1
    rw [real, lone_ideal] at this; norm_num [abs_le] at this
theorem pins : NeedsQuery ∧ NeedsCalm ∧ Roots ∧ NeedsOpens := ⟨needsQuery, needsCalm, fun _ _ _ _ _ _ _ _ _ _ _ => .rfl, needsOpens⟩
end Vrf.Hash.Delay.Witness
