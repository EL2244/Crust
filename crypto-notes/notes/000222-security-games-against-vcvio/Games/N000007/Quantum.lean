import Games.N000007.Weight
import Games.N000007.Reals
import Games.Rational.Quantum
/-! Quantum programs of note 000005 as algorithms with complex amplitudes of note 000007, on a given table of the oracle. -/
open Sylvanite Sylvanite.Quantum Matrix Games.Rational Skel.QL Classical
namespace Games.N000007
variable {X Y Q A α σ τ : Type} {RQ : Q → Type} (G : Skel.Q.Reg X Y)

/-- Programs that roll dice, apply any instrument to the registers (left), call the oracle in superposition and ask classical queries. -/
abbrev Circuit (Q : Type) (RQ : Q → Type) :=
  Dice (Option (Instr G.B) ⊕ Q) (SumR (fun | some I => Fin I.n | none => Unit) RQ)

/-- As programs of note 000005. -/
noncomputable def program : Circuit G Q RQ α → Quantum.Prog (fun _ : X => Y) (reg G) Q RQ α
  | .pure a => .pure a
  | .unif n k => .sample (PMF.uniformOfFintype (Fin (n + 1))) fun i => program (k i)
  | .query (.inl (some I)) k => .query (.inl (.act I)) fun i => program (k i)
  | .query (.inl none) k => .query (.inl (.query (call G []))) fun u => program (k u)
  | .query (.inr q) k => .query (.inr q) fun r => program (k r)

variable {G}
/-- A state of note 000007 as a complex vector. -/
noncomputable def vec (v : VC G) (b : G.B) : ℂ := ⟨real (v.1 b), real (v.2 b)⟩

theorem real_rsum {ι : Type} (l : List ι) (f) : real (rsum l f) = (l.map fun i => real (f i)).sum := by
  induction l with
  | nil => exact real_zero
  | cons a l ih => rw [rsum, real_add, ih]; rfl
theorem real_sum (f : G.B → _) : real (rsum G.uB f) = ∑ b, real (f b) := by
  rw [real_rsum, ← List.sum_toFinset _ G.nodup]; rfl
theorem real_nrm (v : VC G) : real (nrmC v) = ∑ b, ‖vec v b‖ ^ 2 := by
  simp only [nrmC, nrmR, real_add, real_sum, real_mul, ← Finset.sum_add_distrib, Complex.sq_norm, Complex.normSq_apply, vec]
theorem vec_app (K : Matrix G.B G.B ℂ) (v : VC G) :
    vec (appC (fun b c => unreal (K b c).re) (fun b c => unreal (K b c).im) v) = K *ᵥ vec v := by
  funext b
  apply Complex.ext <;>
    simp [vec, appC, appR, real_add, real_sub, real_sum, real_mul, real_unreal, mulVec, dotProduct, Finset.sum_add_distrib, add_comm]

/-- An instrument of note 000005 as one of note 000007. -/
noncomputable def ins (I : Instr G.B) : InsC G (Fin I.n) where
  l := List.finRange I.n
  P i b c := unreal (I.K i b c).re
  S i b c := unreal (I.K i b c).im
  le v := real_le.1 (by simp only [real_rsum, real_nrm, vec_app, ← Fin.sum_univ_def, I.sum_sq, le_refl])

/-- As algorithms of note 000007. They stop on an answer that `d` does not read. -/
noncomputable def algorithm (d : ∀ q, A → Option (RQ q)) : Circuit G Q RQ α → CP G Q A α
  | .pure a => .ret a
  | .unif n k => .coin (unif (List.finRange (n + 1))) fun i => algorithm d (k i)
  | .query (.inl (some I)) k => .meas (ins I) fun i => algorithm d (k i)
  | .query (.inl none) k => .qry [] (algorithm d (k ()))
  | .query (.inr q) k => .ask q fun a => match d q a with
    | some r => algorithm d (k r)
    | none => .coin (unif ([] : List Empty)) nofun

/-- They write nothing over the oracle. -/
theorem algorithm_plain (d : ∀ q, A → Option (RQ q)) (p : Circuit G Q RQ α) : Plain (algorithm d p) := by
  induction p with
  | pure a => trivial
  | unif n k ih => exact ih
  | query q k ih =>
    rcases q with (_ | I) | q
    · exact ⟨rfl, ih ()⟩
    · exact ih
    · simp only [algorithm, Plain]
      intro a
      cases d q a
      exacts [nofun, ih _]

variable [DecidableEq X] (h : X → Y) (st : Step σ Q A) {g : α × σ → ℚ}

theorem real_ER {β : Type} (d : Skel.Dist β) (f) (hf : ∀ b, 0 ≤ real (f b)) :
    0 ≤ real (ER d f) ∧ ENNReal.ofReal (real (ER d f)) = mean d fun b => .ofReal (real (f b)) := by
  rw [ER, real_rsum, mean]
  have hd := d.nn
  generalize d.atoms = l at hd
  induction l with
  | nil => simp
  | cons p l ih =>
    have h0 : (0 : ℝ) ≤ (p.2 : ℚ) := by exact_mod_cast hd p (by simp)
    obtain ⟨a, b⟩ := ih fun q m => hd q (List.mem_cons_of_mem p m)
    simp only [List.map_cons, List.sum_cons, real_mul, real_ofRat] at a b ⊢
    exact ⟨add_nonneg (mul_nonneg h0 (hf _)) a, by rw [ENNReal.ofReal_add (mul_nonneg h0 (hf _)) a, b, ENNReal.ofReal_mul h0]⟩

theorem run_nonneg (hg : ∀ r, 0 ≤ g r) (T : CP G Q A α) (v s) : 0 ≤ real (T.run h st g v s) := by
  induction T generalizing v s with
  | ret a => rw [CP.run, real_mul, real_nrm, real_ofRat]; have := hg (a, s); positivity
  | ask q k ih => exact (real_ER _ _ fun _ => ih ..).1
  | coin d k ih => exact (real_ER _ _ fun _ => ih ..).1
  | meas I k ih => rw [CP.run, real_rsum]; exact List.sum_nonneg (List.forall_mem_map.2 fun _ _ => ih ..)
  | qry o k ih => exact ih ..

/-- On the table `h`, against challengers that answer alike, the weight that note 000007 gives to a payoff is its mean under the Born rule
of note 000005. The state `v` is `c` times the unit vector `ψ`. -/
theorem run_eq [Nonempty Y] {e : ∀ q, RQ q → A} {d} (hd : ∀ q r, d q (e q r) = some r) {φ : σ → τ} {o} (H : Answers True e φ st o)
    (g : α × τ → ℚ) (hg : ∀ r, 0 ≤ g r) (p : Circuit G Q RQ α) (v : VC G) (c : ℝ) (ψ : Ket G.B) (hv : vec v = (c : ℂ) • ψ.1) (s : σ) :
    ENNReal.ofReal (real ((algorithm d p).run h st (fun r => g (r.1, φ r.2)) v s)) = .ofReal (c ^ 2) *
      Ex (((program G p).sim (step fun x => .pure (h x)) ψ).run o (φ s)) fun r => .ofReal (g (r.1.1, r.2)) := by
  have nn := fun T v s => run_nonneg h st (G := G) (g := fun r => g (r.1, φ r.2)) (fun _ => hg _) T v s
  have out : ∀ {β : Type} (p : PMF β) (a f), Ex p (fun b => a * f b) = a * Ex p f := fun p a f => by
    simp only [Ex, ← ENNReal.tsum_mul_left, mul_left_comm]
  induction p generalizing v c ψ s with
  | pure a =>
    simp only [algorithm, program, CP.run, Comp.sim, Comp.run, Rational.Ex_pure, real_mul, real_nrm, real_ofRat, hv, Pi.smul_apply, smul_eq_mul,
      norm_mul, mul_pow, ← Finset.mul_sum, ψ.2, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact ENNReal.ofReal_mul (sq_nonneg c)
  | unif n k ih =>
    simp only [algorithm, program, CP.run, Comp.sim, Comp.run, Rational.Ex_bind, (real_ER _ _ fun _ => nn ..).2, ih _ v c ψ hv, ← out]
    rw [mean_unif, Ex_unif, Fin.sum_univ_def]; simp only [List.length_finRange, Fintype.card_fin]
  | query q k ih =>
    rcases q with (_ | I) | q
    · obtain ⟨H', e, a⟩ := readAll_const (R := fun _ => Y) (RY := RQ) h (reg G).D.toList
      simp only [algorithm, program, CP.run, Comp.sim, step, e]
      refine ih () _ c (ψ.perm ((call G []).σ H')) (funext fun b => ?_) s
      have : H' (G.pt b) = h (G.pt b) := a _ (Finset.mem_toList.2 ((call G []).dom b _ rfl))
      exact (congrFun hv _).trans (congrArg (fun y => (c : ℂ) • ψ.1 (G.act ((look [] (G.pt b)).getD y) b)) this.symm)
    · simp only [algorithm, program, CP.run, Comp.sim, step, Comp.coin, Comp.bind, Comp.run, Rational.Ex_bind, real_rsum, ins,
        ← Fin.sum_univ_def, Instr.born, Rational.Ex_map]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => nn .., ← out, Ex, tsum_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih i _ (c * √(∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2)) (Quantum.normalize (I.K i *ᵥ ψ.1) ψ) (by
        rw [vec_app, hv, mulVec_smul, Complex.ofReal_mul, mul_smul, ← smul_normalize]), PMF.ofFintype_apply, mul_pow,
        Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (sq_nonneg c), mul_assoc, mul_left_comm]
      rfl
    · simp only [algorithm, CP.run, (real_ER _ _ fun _ => nn ..).2]
      have := (H s q fun r => (d q r.1).elim 0 fun a => .ofReal (c ^ 2) *
        Ex (((program G (k a)).sim (step fun x => .pure (h x)) ψ).run o r.2) fun r => .ofReal (g (r.1.1, r.2))).eq trivial
      simp only [hd, Option.elim_some, out] at this
      refine Eq.trans (congrArg _ (funext fun r => ?_)) (this.trans (congrArg _ (Rational.Ex_bind ..).symm))
      cases d q r.1 with
      | some a => exact ih a v c ψ hv r.2
      | none => simp [CP.run, ER, rsum, real_zero, Skel.Dist.unif]

omit [DecidableEq X] in
/-- The first states agree. -/
theorem vec_first : vec (up G G.v0, fun _ => 0) = ((1 : ℝ) : ℂ) • (reg G).init.1 := by
  rw [Complex.ofReal_one, one_smul]
  funext b
  by_cases c : b = G.b0 <;> apply Complex.ext <;> simp [vec, up, Skel.Q.Reg.v0, reg, real_ofRat, real_zero, c]

omit [DecidableEq X] in
/-- The budgets agree: `w q` for a classical query and `a` for a call in superposition. -/
theorem algorithm_budget (d : ∀ q, A → Option (RQ q)) (w : Q → ℕ) (a : ℕ) (p : Circuit G Q RQ α) (n)
    (h : (program G p).Cost (Quantum.weight a w) n) : (algorithm d p).Budget w a n := by
  induction p generalizing n with
  | pure a => trivial
  | unif m k ih => cases h with | sample _ _ _ h => exact fun b _ => ih b _ (h b)
  | query q k ih =>
    rcases q with (_ | I) | q <;> obtain ⟨h0, h1⟩ := cost_query.1 h
    · exact ⟨h0, ih _ _ (h1 ())⟩
    · exact fun i => ih _ _ (h1 i)
    · simp only [algorithm, CP.Budget]
      refine ⟨h0, fun x => ?_⟩
      cases d q x with
      | some r => exact ih r _ (h1 r)
      | none => exact nofun

/-- In a game whose steps and judge do not stop and whose challenger passes the reads of the table to the oracle, the chance that note 000007
gives to the algorithm is the chance of the program in the model of note 000005. -/
theorem weight_eq [Nonempty Y] {C O W : Type} (u : List Y) (hu : u ≠ []) {st : W → C → Prog X Y (A × W)} {won : O → W → Prog X Y Bool}
    (hs : ∀ w c, Total (st w c)) (hw : ∀ o w, Total (won o w)) (r₀ : A × W) {l} (hl : ∀ U w, via st (l U) w = U.map (·, w))
    {hash : X → Comp C (fun _ => A) Y} (p : Circuit G C (fun _ => A) O) (w : W) :
    let g := fun c w => dice (toDice (fun _ => id) r₀ (st w c))
    (∀ x w, (hash x).sim g w = .query x fun y => .pure (y, w)) →
    ENNReal.ofReal (real (weight u st w won l (algorithm (fun _ => some) p))) = rom (fun _ => entry u hu)
      (((den hash (program G p)).sim g w).bind fun r => dice (toDice (fun _ => id) false (won r.1 r.2))) true := by
  intro g hg
  let φ : Table X Y → Log X fun _ => Y := List.map fun e => (⟨e.1, e.2⟩ : Σ _ : X, Y)
  let ψ : (Log X fun _ => Y) → Table X Y := List.map fun e => (e.1, e.2)
  have L := lazy_answers (x := True) (Q := X) u hu
  let pay := fun r : O × W × Log X fun _ => Y => ((won r.1 r.2.1).run (lazy u) (ψ r.2.2)).Pr (·.1)
  have nn : ∀ r, 0 ≤ pay r := fun _ => E_nonneg _ fun _ => ind_nonneg _
  have H : Answers True (fun _ => id) (fun s : W × _ => (s.1, φ s.2)) (wrap st (lazy u))
      fun c s => ((g c s.1).run (ro fun _ => entry u hu) s.2).map fun r => (r.1.1, r.1.2, r.2) := fun s c f => by
    simpa only [wrap, mean_map, Rational.Ex_map, id] using
      toDice_plays _ r₀ _ (fun _ => hs s.1 c) _ _ _ _ _ L s.2 fun r => f (r.1.1, r.1.2, r.2)
  have e : (fun r : O × W × Table X Y => ((won r.1 r.2.1).run (lazy u) r.2.2).Pr (·.1)) = fun r => pay (r.1, r.2.1, φ r.2.2) := by
    simp [pay, φ, ψ, Function.comp_def]
  rw [weight, e, (real_ER _ _ fun r : (X → Y) × _ => run_nonneg r.1 _ (fun _ => nn _) ..).2,
    den_once _ hg _ (G.pts ++ G.pts) fun x => mem_reg]
  simp only [run_eq _ _ (d := fun _ => some) (fun _ _ => rfl) H pay nn p _ 1 _ vec_first, one_pow, ENNReal.ofReal_one, one_mul]
  let F := fun (T : X → Y) (s : W × Log X fun _ => Y) => Ex (((program G p).sim (step fun x => .pure (T x)) (reg G).init).run
    (fun c s => ((g c s.1).run (ro fun _ => entry u hu) s.2).map fun r => (r.1.1, r.1.2, r.2)) s) fun r => .ofReal (pay (r.1.1, r.2) : ℚ)
  have a := mean_run_via st (lazy u) (l (Skel.Q.readAll G.y0 (G.pts ++ G.pts))) w [] fun r => F r.1.1 (r.1.2, φ r.2)
  refine a.symm.trans ?_
  rw [hl, Skel.Prog.map, mean_run_bind]
  simp only [run, mean_pure]
  have b := (readAll_plays G.y0 (G.pts ++ G.pts) _ _ _ _ _ L [] fun r => F r.1 (w, r.2)).eq trivial
  refine b.trans ?_
  simp only [F, apply_true, rom, Rational.Ex_map, run_bind, Rational.Ex_bind, Comp.run, Rational.Ex_pure, run_sim (g := g)]
  refine congrArg _ (funext fun o => congrArg₂ _ ?_ (funext fun r => ?_))
  · refine congrArg (fun t => Comp.run _ (Comp.sim t _ _) _) (funext fun x => funext fun s => ?_)
    rcases x with (I | q) | c <;> try rfl
    simp only [step]
    rw [readAll_congr _ fun x m => if_pos (mem_reg (Finset.mem_toList.1 m))]
  · have := (toDice_plays _ false _ (fun _ => hw r.1.1 r.2.1) _ _ _ _ _ L (ψ r.2.2) fun r => .ofReal (ind r.1 : ℚ)).eq trivial
    rw [mean_eq _ (fun r : Bool × Table X Y => ind r.1) fun _ => ind_nonneg _] at this
    refine this.trans ?_
    simp [ψ, Function.comp_def]

end Games.N000007
