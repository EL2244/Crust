import Vrf.Qrom.Statement.Inner
import Vrf.Qrom.Statement.Superposed
import Vrf.Qrom.Proof.Normal.Aside
import Vrf.Math.Tape
import Vrf.Core.Main
/-! # A small scheme with exact simulators -/
noncomputable section
namespace Vrf.Qrom.Normal.Witness
open Classical Vrf.Core Function Vrf.Math
open Common hiding right map_bind
open scoped ENNReal
variable (X V : Type) [Fintype X] [Fintype V] [Nonempty V] (n : ℕ) (c : Bool)

/-- The key is a uniform table, the value is its entry, and the proof is the value. The verifier accepts each value. -/
@[reducible] def toy : Scheme Empty Nothing :=
  { PK := Unit, In := X, Out := V, Proof := V, SK := X → V, Aux := Unit, Leak := Unit, keygen := ((), ·) <$> sample (unif _),
    eval := fun _ k x => pure (some (k x)), verify := fun _ _ v => pure (some v), prove := fun _ k x _ => pure ((some (k x), ()), k) }
/-- n users, with corruption if c holds. -/
abbrev users := (toy X V).system ((toy X V).lasting n c)
abbrev values := scheme.valued (toy X V) ((toy X V).lasting n c) fun _ _ _ => trivial
/-- The answer to an act, from the values that it opens. -/
def answer {G : Type} {RG : G → Type} (val : Fin n × X → Prog G RG V) : (a : (users X V n c).Act) → Prog G RG ((users X V n c).Ans a)
  | .prove i x _ => (fun v => (some v, ())) <$> val (i, x)
  | .corrupt i => if c then some <$> Math.all fun x => val (i, x) else pure none
def agreed : (users X V n c).Act → Bool | .prove .. => true | .corrupt _ => c
theorem answer_done {G : Type} {RG : G → Type} (val : Fin n × X → Prog G RG V) (a) :
    Leaves (fun r : _ × Unit => (users X V n c).done a r.1 = agreed X V n c a) ((·, ()) <$> answer X V n c val a) := by
  refine Hop.leaves_bind (P := fun r => (users X V n c).done a r = agreed X V n c a) ?_ fun _ h => h
  rcases a with ⟨i, x, _⟩ | i
  · exact Hop.leaves_map _ fun _ => rfl
  · cases c
    · exact rfl
    · exact Hop.leaves_map _ fun _ => rfl
/-- The simulator reads the values that an act opens. -/
def sim : (users X V n c).Sim :=
  { τ := Unit, Z := Empty, V := Nothing, ν := fun _ => pure (), start := pure (fun _ => (), ()), oracle := fun x => x.elim,
    defined := fun _ _ => pure true, agrees := fun a _ => pure (agreed X V n c a, ()),
    act := fun a _ _ => (·, ()) <$> answer X V n c (fun e => (·.getD (Classical.arbitrary V)) <$> right (call (R := fun _ => Option V) e)) a,
    keeps := fun a _ => answer_done X V n c _ a }
/-- The same with gap tests and narrow checks. -/
def simChecks : (probed (values X V n c) false).Sim :=
  { sim X V n c with peek := fun
    | .inl (.inr _), _ => pure true
    | .inr g, _ => (fun y => decide (y = some g.2.2)) <$> right (call (R := fun _ => Option V) g.2.1) }

theorem pi_unif (E : Type) [Fintype E] [DecidableEq E] : Subgaussian.pi (fun _ : E => unif V) = unif (E → V) := PMF.ext fun g => by
  simp [Subgaussian.pi_apply, ENNReal.inv_pow]
/-- If both games read one table of outputs by the same code, δ is 0. -/
theorem exact {S : System Empty Nothing} [Fintype S.Entry] [Fintype S.Out] [Nonempty S.Out] (M : S.Sim) {τ : Type} (k : S.Pub) (t₀ : τ)
    (st : (S.Entry → S.Out) → τ → S.σ) (ι : τ → (M.game fun _ => unif S.Out).σ)
    (h : (x : Empty ⊕ S.Ask) → τ → Prog S.Entry (fun _ => S.Out) (Two Nothing S.Reply x × τ))
    (start : fixed (fun _ => ()) S.start = (Subgaussian.pi fun _ => unif S.Out).map fun g => (k, st g t₀))
    (real : ∀ g x t, (fun r => (r.1, k, st g r.2)) <$> (h x t).via (fun e => pure (g e)) = S.bare.host x (k, st g t))
    (first : (M.game fun _ => unif S.Out).first () = pure (k, ι t₀))
    (ideal : ∀ x t, (fun r => (r.1, ι r.2)) <$> (h x t).via (fun e => call (R := Two Nothing (Two M.V fun _ => S.Out)) (.inr (.inr e))) =
      (M.game fun _ => unif S.Out).host x (ι t)) (A) : M.delta .closed (fun _ => unif S.Out) A = 0 := by
  let D := Prod.fst <$> (A k).serve h t₀
  have a : Env.closed.law (S.bare.run A ()) = (Subgaussian.pi fun _ => unif S.Out).bind fun g => fixed g D := by
    rw [Env.closed, Env.law_fixed]
    refine (congrArg _ (bind_map_left ..)).trans ((fixed_seq ..).trans ?_)
    rw [start, PMF.bind_map]
    refine congrArg _ (funext fun g => ?_)
    have := serve_abs (fun t => ((k, st g t) : S.bare.σ)) (real g) (A k) t₀
    rw [← via_serve] at this
    refine (congrArg (fun p => fixed _ (p >>= _)) this.symm).trans ?_
    refine (congrArg _ (bind_map_left ..)).trans ?_
    rw [← fixed_via (R := Nothing) (fun _ => ()) (fun e => pure (g e)) g (fun _ => rfl) D, via_map]; rfl
  have b : Env.closed.law ((M.game fun _ => unif S.Out).run A ()) = (Subgaussian.pi fun _ => unif S.Out).bind fun g => fixed g D := by
    have := serve_abs ι ideal (A k) t₀
    rw [← via_serve] at this
    rw [Env.closed, Env.law_fixed, Layer.run, first, pure_bind]
    dsimp only
    refine (congrArg (fun p => fixed _ (aside _ (p >>= _))) this.symm).trans ?_
    refine (congrArg (fun p => fixed _ (aside _ p)) (bind_map_left ..)).trans ((fixed_aside ..).trans ?_)
    rw [← Tape.lazy_eq_pi,
      ← Env.law_random, ← random_rename (ν' := (M.game fun _ => unif S.Out).ν) (fun _ => unif S.Out) (e := Sum.inr) (fun _ => id) Sum.inr_injective
        (fun _ => PMF.map_id _) D]
    refine congrArg _ ((via_bind ..).trans (.trans ?_ (via_map ..).symm))
    exact congrArg (· >>= _) (via_via ..)
  rw [System.Sim.delta, System.real, Env.Pr, Env.Pr, a, b, sub_self, abs_zero]
theorem answer_via {G G' : Type} {RG : G → Type} {RG' : G' → Type} (val : Fin n × X → Prog G RG V) (f : (x : G) → Prog G' RG' (RG x)) (a) :
    (answer X V n c val a).via f = answer X V n c (fun e => (val e).via f) a := by
  rcases a with ⟨i, x, _⟩ | i
  · exact via_map ..
  · cases c
    · rfl
    · simp only [answer, if_true, Math.all, via_map, via_each]
/-- The state of the users whose values are g. -/
def keys (g : Fin n × X → V) : (users X V n c).σ := fun i => (fun x => g (i, x), fun x => g (i, x))
def shown (g : Fin n × X → V) : (a : (users X V n c).Act) → (users X V n c).Ans a
  | .prove i x _ => (some (g (i, x)), ())
  | .corrupt i => if c then some fun x => g (i, x) else none
theorem act_keys (g : Fin n × X → V) (k a) : (users X V n c).act k a (keys X V n c g) = pure (shown X V n c g a, keys X V n c g) ∧
    (answer X V n c call a).via (fun e => (pure (g e) : Prog Empty Nothing V)) = pure (shown X V n c g a) ∧
    (users X V n c).done a (shown X V n c g a) = agreed X V n c a := by
  rcases a with ⟨i, x, _⟩ | i
  · exact ⟨congrArg (fun s => Prog.ret ((some (g (i, x)), ()), s)) (update_eq_self ..), rfl, rfl⟩
  · cases c
    · exact ⟨rfl, rfl, rfl⟩
    · refine ⟨rfl, ?_, rfl⟩
      simp only [answer, if_true, Math.all, via_map, via_each, via_call, each_pure, map_pure, Equiv.symm_apply_apply]; rfl
theorem start_keys : fixed (fun _ => ()) (users X V n c).start =
    (Subgaussian.pi fun _ : Fin n × X => unif V).map fun g => (fun _ => (), keys X V n c g) := by
  rw [pi_unif, ← unif_map_equiv (Equiv.curry (Fin n) X V).symm, PMF.map_comp, unif_pi, fixed_map, each_map, fixed_map, fixed_each, PMF.map_comp]
  simp only [fixed_sample]; rfl
theorem under_answer {G : Type} {RG : G → Type} (val : Fin n × X → Prog G RG V) (a l) (f) (b)
    (h : ∀ y, System.Opened (S := users X V n c) ((a, agreed X V n c a) :: l) y → f (.inr y) = some <$> val y) :
    ((sim X V n c).act a b ()).via f = (·, ()) <$> answer X V n c val a := by
  refine (via_map ..).trans (congrArg _ ((answer_via ..).trans ?_))
  have one (y : Fin n × X) (o : System.Opened (S := users X V n c) ((a, agreed X V n c a) :: l) y) :
      ((·.getD (Classical.arbitrary V)) <$> right (call (R := fun _ => Option V) y)).via f = val y :=
    (via_map ..).trans ((congrArg (_ <$> ·) ((via_call f (.inr y)).trans (h y o))).trans ((Functor.map_map ..).trans (id_map _)))
  rcases a with ⟨i, x, a⟩ | i
  · exact congrArg ((fun v => (some v, ())) <$> ·) (one (i, x) ⟨_, List.suffix_rfl, .inr ⟨x, a, List.mem_cons_self, .inl rfl⟩⟩)
  · cases c
    · rfl
    · exact congrArg (some <$> Math.all ·) (funext fun x => one (i, x) ⟨_, List.suffix_rfl, .inl ⟨l, List.suffix_rfl, trivial⟩⟩)
theorem sim_delta (A) : (sim X V n c).delta .closed (fun _ => unif V) A = 0 := by
  refine exact (sim X V n c) (fun _ => ()) [] (fun g _ => keys X V n c g) (fun l => ((), l)) (fun
    | .inr (.output e), l => (fun v => (some v, l)) <$> call e
    | .inr (.act a), l => (·, (a, agreed X V n c a) :: l) <$> answer X V n c call a) (start_keys X V n c) ?_ rfl ?_ A
  · rintro g (⟨⟨⟩⟩ | e | a | ⟨⟨⟩⟩) l
    · rfl
    · have := act_keys X V n c g (fun _ => ()) a
      refine (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) this.2.1))).trans
        (.trans ?_ (congrArg (_ <$> ·) this.1).symm)
      rfl
  · rintro (⟨⟨⟩⟩ | e | a | ⟨⟨⟩⟩) l
    · rfl
    · refine .trans ?_ (congrArg (· >>= fun r => pure (r.1, r.2, (a, agreed X V n c a) :: l)) 
        (under_answer X V n c (fun y => call (R := Two Nothing (Two Nothing fun _ : Fin n × X => V)) (.inr (.inr y))) a l _ true fun _ h => if_pos h)).symm
      refine .trans ?_ (Law.map_bind ..).symm
      exact (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (answer_via ..)))).trans (Functor.map_map ..)
theorem simChecks_delta (A) : (simChecks X V n c).delta .closed (fun _ => unif V) A = 0 := by
  refine exact (simChecks X V n c) (fun _ => ()) [] (fun g l => (keys X V n c g, l)) (fun l => ((), l)) (fun
    | .inr (.output e), l => (fun v => (some v, l)) <$> call e
    | .inr (.act a), l => (·, (a, agreed X V n c a) :: l) <$> answer X V n c call a
    | .inr (.peek (.inl (.inr _))), l => pure (true, l)
    | .inr (.peek (.inr g)), l => if System.Opened l g.2.1 then (fun v => (decide (v = g.2.2), l)) <$> call g.2.1 else pure (false, l))
    ((fixed_map ..).trans (by rw [start_keys, PMF.map_comp]; rfl)) ?_ rfl ?_ A
  · rintro g (⟨⟨⟩⟩ | e | a | (⟨⟨⟩⟩ | e) | p) l
    · rfl
    · have := act_keys X V n c g (fun _ => ()) a
      refine (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) this.2.1))).trans
        (.trans ?_ (congrArg (_ <$> _ <$> ·) this.1).symm)
      exact congrArg (fun b => Prog.ret (shown X V n c g a, fun _ : Fin n => (), keys X V n c g, (a, b) :: l)) this.2.2.symm
    · rfl
    · by_cases h : System.Opened l p.2.1
      · dsimp only; rw [if_pos h]
        exact congrArg (fun b => Prog.ret (b, fun _ : Fin n => (), keys X V n c g, l)) (by simp [h, keys])
      · dsimp only; rw [if_neg h]
        exact congrArg (fun b => Prog.ret (b, fun _ : Fin n => (), keys X V n c g, l)) (by simp [h])
  · rintro (⟨⟨⟩⟩ | e | a | (⟨⟨⟩⟩ | e) | p) l
    · rfl
    · refine .trans ?_ (congrArg (· >>= fun r => pure (r.1, r.2, (a, agreed X V n c a) :: l)) 
        (under_answer X V n c (fun y => call (R := Two Nothing (Two Nothing fun _ : Fin n × X => V)) (.inr (.inr y))) a l _ true fun _ h => if_pos h)).symm
      refine .trans ?_ (Law.map_bind ..).symm
      exact (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (answer_via ..)))).trans (Functor.map_map ..)
    · rfl
    · refine .trans ?_ (congrArg (_ <$> ·) ((via_map ..).trans (congrArg (_ <$> ·) (via_call _ (Sum.inr p.2.1))))).symm
      by_cases h : System.Opened l p.2.1
      · dsimp only; erw [if_pos h, if_pos h]
        exact congrArg (Prog.ask _) (funext fun v => congrArg (fun b => Prog.ret (b, (), l)) (by simp))
      · dsimp only; erw [if_neg h, if_neg h]
        exact congrArg (fun b => Prog.ret (b, (), l)) (by simp)
end Vrf.Qrom.Normal.Witness
