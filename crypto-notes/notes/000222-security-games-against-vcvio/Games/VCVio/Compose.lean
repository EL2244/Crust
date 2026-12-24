import Games.VCVio.Systems
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating
/-! Note 000010's resources, protocols and simulators are VCVio's stateful handlers. The note's ways to compose them are `link`,
`parSum` and `shiftLeft`, up to the maps below. Code is equal as code, resources in law. -/
open OracleComp OracleSpec Sylvanite References.Oracle Games.Rational QueryImpl
open Skel (Prog Sys)
open Comp (Res Proto Simu)
namespace Games.N000010
variable {Q A Q' A' Q₁ A₁ Q₂ A₂ H B C H' B' N D C' A'' C'' H₂ B₂ C₂ α β σ τ : Type}

/-- Dice, and a query without answers, which stops the run. -/
def base : OracleSpec (ℕ ⊕ Unit) := unifSpec + (Unit →ₒ Empty)

/-- Dice are fair, and a stop is a failure. -/
noncomputable def fate : QueryImpl base SPMF
  | .inl n => 𝒮[(unifSpec.query n : ProbComp _)]
  | .inr _ => failure

/-- The run stops. -/
def stop : OracleComp base α := Empty.elim <$> liftM (base.query (.inr ()))

/-- A coin of the note. -/
def toss (d : Skel.Dist α) : OracleComp base α :=
  simulateQ (fun n => liftM (base.query (.inl n)) : QueryImpl unifSpec (OracleComp base)) (draw d).run >>= (·.elim stop pure)

/-- A program of the note. -/
def prog : Prog Q A α → OracleComp (base + (Q →ₒ A)) α
  | .ret a => pure a
  | .ask q k => liftM ((base + (Q →ₒ A)).query (.inr q)) >>= fun a => prog (k a)
  | .coin d k => liftComp (toss d) _ >>= fun b => prog (k b)

/-- The code of a protocol or a simulator. -/
def code (g : τ → Q → Prog Q' A' (A × τ)) : Stateful (base + (Q' →ₒ A')) (Q →ₒ A) τ := fun q => StateT.mk fun t => prog (g t q)

/-- One interface of a resource. -/
def steps (st : Step σ Q A) : Stateful base (Q →ₒ A) σ := fun q => StateT.mk fun s => toss (st s q)

/-- A handler that also passes on dice and stops. -/
def passing {ι κ : Type} {I : OracleSpec ι} {E : OracleSpec κ} [MonadLiftT (OracleQuery base) (OracleQuery I)] (h : Stateful I E σ) :
    Stateful I (base + E) σ := (QueryImpl.ofLift base (OracleComp I)).liftTarget (StateT σ (OracleComp I)) + h

/-- The note types the answers of two interfaces as a sum: answers are tagged on the way up. -/
def tagged : QueryImpl (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂) (OracleComp ((Q₁ →ₒ A₁) + (Q₂ →ₒ A₂)))
  | .inl q => .inl <$> liftM (((Q₁ →ₒ A₁) + (Q₂ →ₒ A₂)).query (.inl q))
  | .inr q => .inr <$> liftM (((Q₁ →ₒ A₁) + (Q₂ →ₒ A₂)).query (.inr q))

/-- The caller reads the tag, and stops if it is the wrong one. Dice and stops are passed on. -/
def readL : QueryImpl (base + (Q₁ →ₒ A₁)) (OracleComp (base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)))
  | .inl t => liftM ((base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)).query (.inl t))
  | .inr q => liftM ((base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)).query (.inr (.inl q))) >>= Sum.elim pure fun _ => liftComp stop _
def readR : QueryImpl (base + (Q₂ →ₒ A₂)) (OracleComp (base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)))
  | .inl t => liftM ((base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)).query (.inl t))
  | .inr q => liftM ((base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)).query (.inr (.inr q))) >>= Sum.elim (fun _ => liftComp stop _) pure

/-- `parSum` with the interfaces typed as in the note, and one source of dice and stops for both sides. -/
def beside (h₁ : Stateful (base + (Q₁ →ₒ A₁)) (Q →ₒ A) σ) (h₂ : Stateful (base + (Q₂ →ₒ A₂)) (Q' →ₒ A') τ) :
    Stateful (base + (Q₁ ⊕ Q₂ →ₒ A₁ ⊕ A₂)) (Q ⊕ Q' →ₒ A ⊕ A') (σ × τ) :=
  mapStateTBase (@readL Q₁ A₁ Q₂ A₂ + @readR Q₁ A₁ Q₂ A₂) (h₁.parSum h₂) ∘ₛ tagged

/-- Three interfaces, bracketed the other way. -/
def regroup : QueryImpl (Q ⊕ Q₁ ⊕ Q₂ →ₒ A ⊕ A₁ ⊕ A₂) (OracleComp ((Q ⊕ Q₁) ⊕ Q₂ →ₒ (A ⊕ A₁) ⊕ A₂)) := fun q =>
  Equiv.sumAssoc .. <$> liftM (((Q ⊕ Q₁) ⊕ Q₂ →ₒ (A ⊕ A₁) ⊕ A₂).query ((Equiv.sumAssoc ..).symm q))

theorem passing_lift {ι κ : Type} {I : OracleSpec ι} {E : OracleSpec κ} [MonadLiftT (OracleQuery base) (OracleQuery I)] (h : Stateful I E σ)
    (oa : OracleComp base α) (s) : (simulateQ (passing h) (liftComp oa (base + E))).run s = (·, s) <$> liftComp oa I := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    have : (simulateQ (passing h) (liftComp (liftM (base.query t) : OracleComp base _) (base + E))).run s =
        (·, s) <$> liftComp (liftM (base.query t) : OracleComp base _) I := by
      erw [show liftComp (liftM (base.query t) : OracleComp base _) (base + E) = liftM ((base + E).query (.inl t)) from rfl, simulateQ_spec_query]
      simp [passing]
    simp only [simulateQ_bind, StateT.run_bind, liftComp_bind, map_bind, this, bind_map_left, ih]

/-! Code. -/

theorem prog_bind (T : Prog Q A α) (f : α → Prog Q A β) : prog (T.bind f) = prog T >>= fun a => prog (f a) := by
  induction T <;> simp_all only [Prog.bind, prog, pure_bind, LawfulMonad.bind_assoc]

theorem prog_map (T : Prog Q A α) (f : α → β) : prog (T.map f) = f <$> prog T := by
  simp only [Prog.map, prog_bind, prog, bind_pure_comp]

theorem prog_fail : prog (Prog.fail : Prog Q A α) = liftComp stop _ := by
  have : toss (Skel.Dist.zero : Skel.Dist Empty) = stop := rfl
  simp only [Prog.fail, prog, this, stop, liftComp_map, bind_map_left, map_eq_pure_bind, liftComp_bind, LawfulMonad.bind_assoc]
  exact bind_congr fun e => Empty.elim e

/-- `via` is `simulateQ` from a state. -/
theorem via_eq (g : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (t) : prog (T.via g t) = (passing (code g)).runState t (prog T) := by
  unfold Stateful.runState
  induction T generalizing t with
  | ret a => rfl
  | ask q k ih => simp only [via, prog, prog_bind, ih, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]; rfl
  | coin d k ih => simp only [via, prog, ih, simulateQ_bind, StateT.run_bind, passing_lift, bind_map_left]

/-- The simulator that passes every call is the identity. -/
theorem id_eq : passing (code (Simu.id A C).step) = Stateful.id _ := by
  funext q s; rcases q with t | q <;> rfl

/-- One simulator on top of another. -/
theorem comp_eq (S : Simu A'' C'' A' C') (S₂ : Simu A' C' A C) : code (S.comp S₂).step = (code S.step).link (passing (code S₂.step)) := by
  funext q s
  exact (prog_map ..).trans (congrArg _ (via_eq ..))

/-- A program for one of two interfaces. -/
theorem inL_eq (T : Prog Q₁ A₁ α) : prog (Comp.inL T : Prog (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) α) = simulateQ readL (prog T) := by
  have lift {β} (oa : OracleComp base β) : simulateQ (readL (Q₁ := Q₁) (A₁ := A₁) (Q₂ := Q₂) (A₂ := A₂)) (liftComp oa _) = liftComp oa _ := by
    induction oa using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind t k ih => simp only [liftComp_bind, simulateQ_bind, ih]; rfl
  induction T with
  | ret a => rfl
  | coin d k ih => simp only [Comp.inL, prog, liftComp_bind, simulateQ_bind, ih, lift]
  | ask q k ih =>
    simp only [Comp.inL, prog, simulateQ_bind, simulateQ_spec_query, ← ih, readL, LawfulMonad.bind_assoc]
    refine bind_congr fun | .inl a => rfl | .inr a => ?_
    simp only [prog_fail, stop, Sum.elim_inr, map_eq_pure_bind, liftComp_bind, LawfulMonad.bind_assoc]
    exact bind_congr fun e => Empty.elim e

theorem inR_eq (T : Prog Q₂ A₂ α) : prog (Comp.inR T : Prog (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) α) = simulateQ readR (prog T) := by
  have lift {β} (oa : OracleComp base β) : simulateQ (readR (Q₁ := Q₁) (A₁ := A₁) (Q₂ := Q₂) (A₂ := A₂)) (liftComp oa _) = liftComp oa _ := by
    induction oa using OracleComp.inductionOn with
    | pure a => rfl
    | query_bind t k ih => simp only [liftComp_bind, simulateQ_bind, ih]; rfl
  induction T with
  | ret a => rfl
  | coin d k ih => simp only [Comp.inR, prog, liftComp_bind, simulateQ_bind, ih, lift]
  | ask q k ih =>
    simp only [Comp.inR, prog, simulateQ_bind, simulateQ_spec_query, ← ih, readR, LawfulMonad.bind_assoc]
    refine bind_congr fun | .inr a => rfl | .inl a => ?_
    simp only [prog_fail, stop, Sum.elim_inl, map_eq_pure_bind, liftComp_bind, LawfulMonad.bind_assoc]
    exact bind_congr fun e => Empty.elim e

section
variable {ι κ : Type} {I : OracleSpec ι} {I' : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m] (o : QueryImpl I m) (o' : QueryImpl I' m)
  (h : Stateful I (Q →ₒ A) σ) (h' : Stateful I' (Q' →ₒ A') τ)
theorem par_inl (q s t) : ((mapStateTBase (o + o') (h.parSum h') ∘ₛ tagged) (.inl q)).run (s, t) =
    (fun r => (.inl r.1, r.2, t)) <$> simulateQ o ((h q).run s) := by
  simp only [apply_compose, tagged, simulateQ_map, simulateQ_spec_query, StateT.run_map, mapStateTBase, StateT.run_mk]
  erw [Stateful.parSum_apply_inl_run, simulateQ_map, simulateQ_add_liftComp_left, Functor.map_map]; rfl
theorem par_inr (q s t) : ((mapStateTBase (o + o') (h.parSum h') ∘ₛ tagged) (.inr q)).run (s, t) =
    (fun r => (.inr r.1, s, r.2)) <$> simulateQ o' ((h' q).run t) := by
  simp only [apply_compose, tagged, simulateQ_map, simulateQ_spec_query, StateT.run_map, mapStateTBase, StateT.run_mk]
  erw [Stateful.parSum_apply_inr_run, simulateQ_map, simulateQ_add_liftComp_right, Functor.map_map]; rfl
end

theorem beside_inl (g : σ → Q → Prog Q₁ A₁ (A × σ)) (g' : τ → Q' → Prog Q₂ A₂ (A' × τ)) (q s t) :
    (beside (code g) (code g') (.inl q)).run (s, t) = (fun r => (.inl r.1, r.2, t)) <$> prog (Comp.inL (g s q)) :=
  (par_inl ..).trans (congrArg _ (inL_eq _).symm)
theorem beside_inr (g : σ → Q → Prog Q₁ A₁ (A × σ)) (g' : τ → Q' → Prog Q₂ A₂ (A' × τ)) (q s t) :
    (beside (code g) (code g') (.inr q)).run (s, t) = (fun r => (.inr r.1, s, r.2)) <$> prog (Comp.inR (g' t q)) :=
  (par_inr ..).trans (congrArg _ (inR_eq _).symm)

theorem inL_map (T : Prog Q₁ A₁ α) (f : α → β) : prog (Comp.inL (T.map f) : Prog (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) β) = f <$> prog (Comp.inL T) := by
  simp only [inL_eq, prog_map, liftComp_map, simulateQ_map]
theorem inR_map (T : Prog Q₂ A₂ α) (f : α → β) : prog (Comp.inR (T.map f) : Prog (Q₁ ⊕ Q₂) (A₁ ⊕ A₂) β) = f <$> prog (Comp.inR T) := by
  simp only [inR_eq, prog_map, liftComp_map, simulateQ_map]

/-- A simulator beside an interface that is passed on. -/
theorem right_eq (S : Simu A' C' A C) : code (S.right N D).step =
    Stateful.transportState (beside (code (Simu.id N D).step) (code S.step)) (Equiv.punitProd S.τ) := by
  funext q t
  rcases q with n | a
  · refine (prog_map ..).trans (Eq.trans ?_ (congrArg _ (beside_inl ..)).symm); simp [Simu.id, inL_map]; rfl
  · refine (prog_map ..).trans (Eq.trans ?_ (congrArg _ (beside_inr ..)).symm); simp; rfl

theorem left_eq (S : Simu A' C' A C) : code (S.left N D).step =
    Stateful.transportState (beside (code S.step) (code (Simu.id N D).step)) (Equiv.prodPUnit S.τ) := by
  funext q t
  rcases q with a | n
  · refine (prog_map ..).trans (Eq.trans ?_ (congrArg _ (beside_inl ..)).symm); simp; rfl
  · refine (prog_map ..).trans (Eq.trans ?_ (congrArg _ (beside_inr ..)).symm); simp [Simu.id, inR_map]; rfl

/-- The distinguisher with the simulator inside. -/
theorem absorb_eq (S : Simu A' C' A C) (T : Prog (H ⊕ A') (B ⊕ C') α) :
    prog (S.absorb T) = (passing (code (S.right H B).step)).shiftLeft S.t0 (prog T) := by
  refine (prog_map ..).trans (congrArg _ (Eq.trans ?_ (via_eq (S.right H B).step T S.t0)))
  congr; funext t q; cases q <;> rfl

/-- A budget of the note is a bound of VCVio, where dice and stops are free. -/
theorem prog_budget (c : Q → ℕ) (T : Prog Q A α) (n) (h : T.Budget c n) :
    (prog T).IsQueryBound n (fun t b => Sum.elim (fun _ => 0) c t ≤ b) fun t b => b - Sum.elim (fun _ => 0) c t := by
  induction T generalizing n with
  | ret a => trivial
  | ask q k ih => exact (isQueryBound_query_bind_iff ..).2 ⟨h.1, fun a => ih a _ (h.2 a)⟩
  | @coin β d k ih =>
    have H : ∀ p ∈ d.atoms, 0 < p.2 → _ := fun p hp h0 => ih p.1 n (h _ ⟨_, hp, h0⟩)
    have h0 := d.nn
    let P (x : Faest.Prog Faest.Sig.empty (Option β)) := IsQueryBound (liftComp (simulateQ (fun n => liftM (base.query (.inl n)) :
      QueryImpl unifSpec (OracleComp base)) (VCVio.ofCoins x) >>= (·.elim stop pure)) (base + (Q →ₒ A)) >>= fun b => prog (k b)) n
      (fun t b => Sum.elim (fun _ => 0) c t ≤ b) fun t b => b - Sum.elim (fun _ => 0) c t
    change P (roll (fun b => .pure (some b)) (.pure none) d.atoms 1)
    generalize d.atoms = l, (1 : ℚ) = m at H h0
    induction l generalizing m with
    | nil => exact ⟨Nat.zero_le _, fun e => Empty.elim e⟩
    | cons p l ih =>
      refine ⟨Nat.zero_le _, fun i : Fin _ => ?_⟩
      change P (if (i.val : ℤ) < (p.2 / m).num then .pure (some p.1) else roll (fun b => .pure (some b)) (.pure none) l (m - p.2))
      split
      · exact H p (by simp) ((h0 p (by simp)).lt_of_ne fun z => by simp [← z] at *; omega)
      · exact ih _ (fun q hq => H q (by simp [hq])) fun q hq => h0 q (by simp [hq])

/-! Resources. -/

theorem some_eq (p : PMF (Option α)) (a : α) : p (some a) = Ex p (·.elim 0 (Set.indicator {a} 1)) := by
  rw [Ex, tsum_eq_single (some a)]
  · simp
  · rintro (_ | x) <;> simp +contextual [Set.indicator_of_notMem]

theorem draw_apply (d : Skel.Dist α) (a : α) : 𝒮[draw d] a = mean d (Set.indicator {a} 1) := by
  rw [← Ex_draw, ← some_eq, ← pr_law, ← OptionT.probOutput_eq, probOutput_def]

theorem mean_draw (d : Skel.Dist α) (f) : mean d f = ∑' a, 𝒮[draw d] a * f a := by
  rw [← Ex_draw, Ex, tsum_option _ ENNReal.summable]
  simp only [Option.elim_none, mul_zero, zero_add, Option.elim_some, ← pr_law, ← OptionT.probOutput_eq]; rfl

/-- The law of a coin has the chances of the note. -/
theorem draw_eq (d : Skel.Dist α) (p : α → Bool) : Pr[fun a => p a | draw d] = .ofReal (d.Pr p : ℚ) := by
  rw [Skel.Dist.Pr, ← mean_eq _ _ fun _ => ind_nonneg _, mean_draw, probEvent_eq_tsum_ite]
  exact tsum_congr fun a => by cases p a <;> simp [ind, probOutput_def]

theorem draw_bind (d : Skel.Dist α) (k : α → Skel.Dist β) : 𝒮[draw (d.bind k)] = 𝒮[draw d] >>= fun a => 𝒮[draw (k a)] := by
  ext b
  rw [← evalSPMF_bind, draw_apply, mean_bind, ← probOutput_def, OptionT.probOutput_eq, pr_law, some_eq, Ex_option]
  simp only [Ex_draw]

theorem draw_pure (a : α) : 𝒮[draw (.pure a)] = pure a := by
  ext b; rw [draw_apply, mean_pure]
  rcases em (a = b) with rfl | e
  · simp
  · rw [Set.indicator_of_notMem (s := {b}) e, eq_comm, SPMF.pure_apply_eq_zero_iff]; first | exact e | exact Ne.symm e

theorem draw_map (d : Skel.Dist α) (f : α → β) : 𝒮[draw (d.map f)] = f <$> 𝒮[draw d] := by
  simp only [Skel.Dist.map, draw_bind, draw_pure, bind_pure_comp]

theorem fate_lift (oa : ProbComp α) : simulateQ fate (simulateQ (fun n => liftM (base.query (.inl n)) : QueryImpl unifSpec (OracleComp base)) oa) = 𝒮[oa] := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, evalSPMF_bind, ih]
    exact congrArg (· >>= _) (simulateQ_spec_query fate (.inl t))

theorem fate_toss (d : Skel.Dist α) : simulateQ fate (toss d) = 𝒮[draw d] := by
  rw [toss, simulateQ_bind, fate_lift]
  generalize draw d = m
  have e (o : Option α) : simulateQ fate (o.elim stop pure) = o.elim failure pure := by
    cases o
    · refine (simulateQ_map ..).trans ((congrArg _ (simulateQ_spec_query fate (.inr ()))).trans ?_); exact (map_eq_pure_bind ..).trans (failure_bind _)
    · rfl
  simp only [e]
  rw [OptionT.evalSPMF_eq, OptionT.mapM']
  exact bind_congr fun o => by cases o <;> rfl

theorem run_law (st : Step σ Q A) (T : Prog Q A α) (s) :
    simulateQ fate ((passing (steps st)).runState s (prog T)) = 𝒮[draw (T.run st s)] := by
  unfold Stateful.runState
  induction T generalizing s with
  | ret a => exact (draw_pure _).symm
  | ask q k ih =>
    simp only [Prog.run, prog, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, draw_bind, ih]
    exact congrArg (· >>= _) (fate_toss _)
  | coin d k ih =>
    simp only [Prog.run, prog, simulateQ_bind, StateT.run_bind, passing_lift, bind_map_left, draw_bind, ih, simulateQ_map, liftComp_self, fate_toss]

/-- The law of a program against a system. -/
theorem out_eq (S : Sys Q A) (T : Prog Q A α) :
    𝒮[draw (T.out S)] = simulateQ fate (toss S.init >>= fun s => (passing (steps S.step)).run s (prog T)) := by
  simp only [Prog.out, draw_map, draw_bind, simulateQ_bind, fate_toss, ← run_law, map_bind, Stateful.run, Stateful.runState, StateT.run'_eq, simulateQ_map]

/-- The handlers fix the laws of the steps. -/
theorem steps_iff (st st' : Step σ Q A) : fate.mapStateTBase (steps st) = fate.mapStateTBase (steps st') ↔ ∀ s q, Skel.Dist.Eqv (st s q) (st' s q) := by
  have one (d d' : Skel.Dist (A × σ)) : 𝒮[draw d] = 𝒮[draw d'] ↔ d.Eqv d' := by
    have pos {f : A × σ → ℚ} (d : Skel.Dist (A × σ)) : d.E f = d.E (fun a => max (f a) 0) - d.E fun a => max (-f a) 0 := by
      have : d.E (fun a => max (f a) 0) = d.E f + d.E fun a => max (-f a) 0 := by
        rw [← Skel.Dist.E_add]; exact E_congr _ fun a => by rcases le_total (f a) 0 with h | h <;> simp [h]
      rw [this]; ring
    classical
    refine ⟨fun h f => ?_, fun h => SPMF.ext fun a => ?_⟩
    · have (g : A × σ → ℚ) (hg : ∀ a, 0 ≤ g a) : d.E g = d'.E g := by
        have := (mean_draw d fun a => .ofReal (g a)).trans (h ▸ (mean_draw d' _).symm)
        rw [mean_eq _ _ hg, mean_eq _ _ hg, ENNReal.ofReal_eq_ofReal_iff] at this
        · exact_mod_cast this
        all_goals exact_mod_cast E_nonneg _ hg
      rw [pos d, pos d', this _ fun _ => le_max_right .., this (fun a => max (-f a) 0) fun _ => le_max_right ..]
    · have : Set.indicator {a} 1 = fun x : A × σ => ENNReal.ofReal (ind (decide (x = a)) : ℚ) := by
        funext x; by_cases e : x = a <;> simp [e, ind]
      rw [draw_apply, draw_apply, this, mean_eq _ _ fun _ => ind_nonneg _, mean_eq _ _ fun _ => ind_nonneg _, h]
  refine ⟨fun h s q => (one ..).1 ?_, fun h => funext fun q => funext fun s => ?_⟩
  · exact (fate_toss _).symm.trans ((congrFun (congrFun h q) s).trans (fate_toss _))
  · exact (fate_toss _).trans (((one ..).2 (h s q)).trans (fate_toss _).symm)

theorem steps_run (st : Step σ Q A) (q s) : (fate.mapStateTBase (steps st) q).run s = 𝒮[draw (st s q)] := fate_toss _

/-- Code on top of a resource. -/
theorem wrap_eq (g : τ → Q → Prog Q' A' (A × τ)) (st : Step σ Q' A') :
    fate.mapStateTBase (steps (wrap g st)) = fate.mapStateTBase ((code g).link (passing (steps st))) := by
  funext q ⟨t, s⟩
  exact (steps_run ..).trans ((draw_map ..).trans ((congrArg _ (run_law ..).symm).trans (simulateQ_map ..).symm))

/-- The two interfaces of a resource share its state. -/
theorem sys_eq (R : Res H B A C) : fate.mapStateTBase (steps R.sys.step) = fate.mapStateTBase (steps R.hon + steps R.adv) ∘ₛ tagged := by
  funext q; refine StateT.ext fun s => ?_
  rcases q with h | a <;> refine (steps_run ..).trans ((draw_map ..).trans ?_) <;> simp [tagged, ← steps_run, mapStateTBase]

/-- Two resources side by side. -/
theorem par_eq (R : Res H B A C) (R' : Res H₂ B₂ A₂ C₂) :
    𝒮[draw (R.par R').init] = simulateQ fate (Prod.mk <$> toss R.init <*> toss R'.init) ∧
    fate.mapStateTBase (steps (R.par R').hon) = mapStateTBase (fate + fate) ((steps R.hon).parSum (steps R'.hon)) ∘ₛ tagged ∧
    fate.mapStateTBase (steps (R.par R').adv) = mapStateTBase (fate + fate) ((steps R.adv).parSum (steps R'.adv)) ∘ₛ tagged := by
  refine ⟨by simp [draw_bind, draw_map, fate_toss, seq_eq_bind_map], ?_, ?_⟩ <;> funext q <;> refine StateT.ext fun ⟨s, t⟩ => ?_ <;>
    rcases q with h | a <;> refine (steps_run ..).trans ((draw_map ..).trans ?_) <;>
    first | exact ((par_inl ..).trans (congrArg _ (fate_toss _))).symm | exact ((par_inr ..).trans (congrArg _ (fate_toss _))).symm

theorem run_inL (R : Res H B A C) (T : Prog H B α) (s) : 𝒮[draw ((Comp.inL T).run R.sys.step s)] = 𝒮[draw (T.run R.hon s)] := by
  induction T generalizing s <;> simp_all only [Comp.inL, Prog.run, draw_bind, draw_map, bind_map_left]
theorem run_inR (R : Res H B A C) (T : Prog A C α) (s) : 𝒮[draw ((Comp.inR T).run R.sys.step s)] = 𝒮[draw (T.run R.adv s)] := by
  induction T generalizing s <;> simp_all only [Comp.inR, Prog.run, draw_bind, draw_map, bind_map_left]
theorem run_map (st : Step σ Q A) (T : Prog Q A α) (f : α → β) (s) : 𝒮[draw ((T.map f).run st s)] = Prod.map f id <$> 𝒮[draw (T.run st s)] := by
  simp [← run_law, prog_map, Stateful.runState]; rfl
theorem run_call (st : Step σ Q A) (q s) : 𝒮[draw ((Comp.call q).run st s)] = 𝒮[draw (st s q)] := by
  simp [Comp.call, Prog.run, draw_bind, draw_pure]

/-- A simulator on a resource: the honest interface is passed on. -/
theorem simu_eq (S : Simu A' C' A C) (R : Res H B A C) :
    𝒮[draw (S.on R).init] = simulateQ fate ((S.t0, ·) <$> toss R.init) ∧
    fate.mapStateTBase (steps (S.on R).sys.step) = fate.mapStateTBase ((code (S.right H B).step).link (passing (steps R.sys.step))) := by
  refine ⟨by simp [draw_map, fate_toss], ?_⟩
  rw [← wrap_eq]; funext q ⟨t, s⟩
  rcases q with h | a <;> refine (steps_run ..).trans (Eq.trans ?_ (steps_run ..).symm) <;>
    simp only [wrap, Simu.right, draw_map, run_map, run_inL R, run_inR R, run_call] <;> simp

/-- A protocol on a resource: its two parts share their state, and the interface of the adversary is passed on. -/
theorem proto_eq (π : Proto H' B' N D H B) (R : Res H B A C) :
    𝒮[draw (π.on R).init] = simulateQ fate ((π.t0, ·) <$> toss R.init) ∧
    fate.mapStateTBase (steps (π.on R).sys.step) = fate.mapStateTBase (Stateful.link
      (Stateful.transportState (beside ((code π.hon + code π.net) ∘ₛ tagged) (code (Simu.id A C).step)) (Equiv.prodPUnit π.τ) ∘ₛ regroup)
      (passing (steps R.sys.step))) := by
  refine ⟨by simp [draw_map, fate_toss], ?_⟩
  let S : Simu (H' ⊕ N) (B' ⊕ D) H B := ⟨π.τ, π.t0, fun t => fun
    | .inl h => (π.hon t h).map (Prod.map .inl id)
    | .inr n => (π.net t n).map (Prod.map .inr id)⟩
  have e : (code π.hon + code π.net) ∘ₛ tagged = code S.step := by
    funext q; refine StateT.ext fun t => ?_; rcases q with h | n <;> refine Eq.trans ?_ (prog_map ..).symm <;> simp [tagged, code] <;> rfl
  have e' : code (S.left A C).step ∘ₛ regroup = code fun t q => ((S.left A C).step t ((Equiv.sumAssoc ..).symm q)).map (Prod.map (Equiv.sumAssoc ..) id) := by
    funext q; refine StateT.ext fun t => ?_; refine Eq.trans ?_ (prog_map ..).symm; simp [regroup, code]; rfl
  erw [e, ← left_eq S, e', ← wrap_eq]; funext q ⟨t, s⟩
  rcases q with h | n | a <;> refine (steps_run ..).trans (Eq.trans ?_ (steps_run ..).symm) <;>
    simp only [wrap, Simu.left, S, draw_map, run_map, run_inL R, run_inR R, run_call, Equiv.sumAssoc_symm_apply_inl,
      Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumAssoc_symm_apply_inr_inr] <;> simp

end Games.N000010
