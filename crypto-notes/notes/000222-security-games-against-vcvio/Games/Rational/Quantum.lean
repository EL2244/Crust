import QuantumNames
import Games.Layer.Once
import Games.Rational.Problems
/-! Quantum algorithms with rational amplitudes (note 000007 and the machine part of note 000001) as quantum programs of note 000005. -/
open Sylvanite Sylvanite.Quantum Matrix Classical
open scoped ComplexOrder MatrixOrder
namespace Games.Rational
variable {X Y Q A α β σ τ : Type} {RQ : Q → Type} (G : Note.Reg X Y)

noncomputable instance : Fintype G.B := ⟨G.uB.toFinset, fun b => List.mem_toFinset.2 (G.all b)⟩

/-- The registers, as note 000005 has them. -/
noncomputable def reg : Reg X where
  W := G.B
  D := G.pts.toFinset
  init := ⟨fun b => if b = G.b0 then 1 else 0, by simp [apply_ite]⟩

theorem reg_mem {G : Note.Reg X Y} (b) : G.pt b ∈ (reg G).D := List.mem_toFinset.2 (List.mem_map.2 ⟨b, G.all b, rfl⟩)
theorem mem_reg {G : Note.Reg X Y} {x} (h : x ∈ (reg G).D) : x ∈ G.pts ++ G.pts := List.mem_append_left _ (List.mem_toFinset.1 h)

variable [DecidableEq X] in
/-- The call of the oracle in superposition, with the entries `o` written over its table. -/
noncomputable def call (o : Table X Y) : Query (fun _ : X => Y) (reg G) where
  at' b := some (G.pt b)
  σ H := Function.Involutive.toPerm (fun b : G.B => G.act (Note.over o H (G.pt b)) b) fun b : G.B =>
    (congrArg (fun x => G.act (Note.over o H x) _) (G.pt_act _ b)).trans (G.act_act _ b)
  dom b _ h := Option.some.inj h ▸ reg_mem b
  reads _ _ b h := congrArg (fun y => G.act ((look o (G.pt b)).getD y) b) (h _ rfl)
  keeps _ b := congrArg some (G.pt_act _ b)

variable {G}
theorem lsum_univ (f : G.B → ℚ) : lsum G.uB f = ∑ b, f b := by rw [lsum_eq, ← List.sum_toFinset _ G.nodup]; rfl
theorem nrm_eq (v : G.V) : (G.nrm v : ℝ) = ∑ b, ‖(v b : ℂ)‖ ^ 2 := by
  rw [show G.nrm v = _ from lsum_univ fun b => v b * v b]
  simp only [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [sq]
/-- A rational matrix as a complex one. -/
def mat (M : G.B → G.B → ℚ) : Matrix G.B G.B ℂ := fun b c => M b c
theorem app_eq (M) (v : G.V) : (fun b => (G.app M v b : ℂ)) = mat M *ᵥ fun b => (v b : ℂ) := funext fun b => by
  rw [show G.app M v b = _ from lsum_univ fun c => M b c * v c]; simp [mat, mulVec, dotProduct]

/-- The weight that an instrument loses. -/
noncomputable def loss (I : Note.Ins G β) : Matrix G.B G.B ℂ := 1 - ∑ i : Fin I.l.length, (mat (I.M I.l[i]))ᴴ * mat (I.M I.l[i])

theorem loss_nonneg (I : Note.Ins G β) : 0 ≤ loss I := by
  have re : ∀ x : G.B → ℝ, ∑ i : Fin I.l.length, ∑ b, (∑ c, (I.M I.l[i] b c : ℝ) * x c) ^ 2 ≤ ∑ b, x b ^ 2 := fun x => by
    refine (DenseRange.piMap fun _ : G.B => Rat.denseRange_cast (𝕜 := ℝ)).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
    have := I.le v
    rw [lsum_eq, ← List.ofFn_getElem_eq_map, List.sum_ofFn] at this
    simp only [show ∀ w, G.nrm w = _ from fun w => lsum_univ fun b => w b * w b,
      show ∀ M w b, G.app M w b = _ from fun M w b => lsum_univ fun c => M b c * w c] at this
    simp only [Pi.map_apply, sq]; exact_mod_cast this
  have h : ∀ φ : G.B → ℂ, star φ ⬝ᵥ φ = ((∑ w, ‖φ w‖ ^ 2 : ℝ) : ℂ) := fun φ => by simp [dotProduct, Complex.conj_mul']
  refine Matrix.nonneg_iff_posSemidef.2 (.of_dotProduct_mulVec_nonneg
    (isHermitian_one.sub (by simp [IsHermitian, conjTranspose_sum])) fun x => ?_)
  simp only [loss, sub_mulVec, one_mulVec, dotProduct_sub, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec (star x),
    ← star_mulVec, h]
  norm_cast
  have := add_le_add (re fun b => (x b).re) (re fun b => (x b).im)
  simp only [← Finset.sum_add_distrib, sq] at this
  simp only [Complex.sq_norm]
  simpa [Complex.normSq_apply, mat, mulVec, dotProduct] using this

/-- The instrument with one more outcome, which has the lost weight. -/
noncomputable def fill (I : Note.Ins G β) : Instr G.B where
  n := I.l.length + 1
  K := Fin.cons (CFC.sqrt (loss I)) fun i => mat (I.M I.l[i])
  sum := by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [(Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (loss I))).isHermitian, CFC.sqrt_mul_sqrt_self _ (loss_nonneg I), loss, sub_add_cancel]

variable [DecidableEq X]

/-- An algorithm of the note as a quantum program with dice. It returns `a₀` where a coin or an instrument stops the run. -/
noncomputable def circuit (e : ∀ q, RQ q → A) (a₀ : α) : Note.QP G Q A α → Dice (Op (fun _ : X => Y) (reg G) ⊕ Q) (SumR OpR RQ) α
  | .ret a => .pure a
  | .ask q k => .query (.inr q) fun r => circuit e a₀ (k (e q r))
  | .coin d k => roll (fun b => circuit e a₀ (k b)) (.pure a₀) d.atoms 1
  | .meas I k => .query (.inl (.act (fill I))) (Fin.cases (.pure a₀) fun i => circuit e a₀ (k I.l[i]))
  | .qry o k => .query (.inl (.query (call G o))) fun _ => circuit e a₀ k

/-- On the table `h`, an algorithm of the note gains at most what its program gains under the Born rule of note 000005, and as much if the
challenger does not stop and `a₀` gains nothing. The state `v` is `c` times the unit vector `ψ`. -/
theorem born_le [Nonempty Y] {x : Prop} (h : X → Y) {e : ∀ q, RQ q → A} {φ : σ → τ} {st : Step σ Q A} {o} (H : Answers x e φ st o) (a₀ : α)
    (f : α × τ → ENNReal) (h0 : x → ∀ t, f (a₀, t) = 0) (T : Note.QP G Q A α) (v : G.V) (c : ℝ) (ψ : Ket G.B) (hv : (fun b => (v b : ℂ)) = (c : ℂ) • ψ.1) (s : σ) :
    Le x (.ofReal (c ^ 2) * mean ((Note.born h T v).run st s) fun r => f (r.1, φ r.2))
      (.ofReal (c ^ 2) * Ex (((dice (circuit e a₀ T)).sim (step fun x => .pure (h x)) ψ).run o (φ s)) fun r => f (r.1.1, r.2)) := by
  have mul : ∀ {a b : ENNReal} k, Le x a b → Le x (k * a) (k * b) := fun k h => ⟨mul_le_mul_right h.1 k, fun y => mul_le_mul_right (h.2 y) k⟩
  have out : ∀ {β : Type} (p : PMF β) (a f), Ex p (fun b => a * f b) = a * Ex p f := fun p a f => by
    simp only [Ex, ← ENNReal.tsum_mul_left, mul_left_comm]
  have out' : ∀ {β : Type} (p : Rational.Dist β) (a f), mean p (fun b => a * f b) = a * mean p f := fun p a f => by
    simp only [mean, ← List.sum_map_mul_left, mul_left_comm]
  induction T generalizing v c ψ s with
  | ret a => simp only [Note.born, circuit, dice, run, Comp.sim, Comp.run, mean_pure, Ex_pure, Le.refl]
  | ask q k ih =>
    rw [Note.born, run, mean_bind, ← out']
    refine (mean_mono _ fun r : A × σ => ih r.1 v c ψ hv r.2).trans ?_
    rw [out']
    exact mul _ ((H s q fun r => Ex (((dice (circuit e a₀ (k r.1))).sim (step fun x => .pure (h x)) ψ).run o r.2)
      fun r => f (r.1.1, r.2)).trans ⟨(Ex_bind ..).ge, fun _ => (Ex_bind ..).le⟩)
  | coin d k ih =>
    rw [Note.born, run, mean_bind, ← out']
    refine (mean_mono _ fun b => ih b v c ψ hv s).trans ?_
    simp only [out', circuit]
    erw [run_sim, Ex_map]
    conv => enter [2, 2, 2, b]; erw [run_sim, Ex_map]
    have r := fun o t f => roll_le (S := ⟨_, SumR OpR RQ⟩) (τ := Ket G.B × τ) o t f (fun b => circuit e a₀ (k b)) (.pure a₀) d
    exact mul _ ⟨(r ..).1, fun y => (r ..).2 (.inr ((Ex_pure ..).trans (h0 y _)))⟩
  | qry u k ih =>
    obtain ⟨H', e', a⟩ := readAll_const (R := fun _ => Y) (RY := RQ) h (reg G).D.toList
    simp only [Note.born, circuit, dice, Comp.sim, step, e']
    refine ih _ c (ψ.perm ((call G u).σ H')) (funext fun b => ?_) s
    have : H' (G.pt b) = h (G.pt b) := a _ (Finset.mem_toList.2 ((call G u).dom b _ rfl))
    exact (congrFun hv _).trans (congrArg (fun y => (c : ℂ) • ψ.1 (G.act ((look u (G.pt b)).getD y) b)) this.symm)
  | meas I k ih =>
    have n : ∀ (w : G.V) (c : ℝ) (x : G.B → ℂ), (fun b => (w b : ℂ)) = (c : ℂ) • x → (G.nrm w : ℝ) = c ^ 2 * ∑ b, ‖x b‖ ^ 2 := fun w c x e => by
      simp only [nrm_eq, congrFun e, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have nv := n v c _ hv
    rw [ψ.2, mul_one] at nv
    simp only [Note.born, circuit, dice, run, mean_bind, Comp.sim, step, Comp.coin, Comp.bind, Comp.run, Ex_bind, Instr.born, Ex_map]
    rw [Ex, tsum_fintype, mean, show (I.law v).atoms = I.l.map _ from rfl, List.map_map, ← List.ofFn_getElem_eq_map, List.sum_ofFn,
      Finset.mul_sum, Finset.mul_sum]
    erw [Fin.sum_univ_succ]
    have sum : ∀ {n} {a b : Fin n → ENNReal} {z}, (x → z = 0) → (∀ i, Le x (a i) (b i)) → Le x (∑ i, a i) (z + ∑ i, b i) := fun z h =>
      ⟨(Finset.sum_le_sum fun i _ => (h i).1).trans le_add_self, fun y => by rw [z y, zero_add]; exact Finset.sum_le_sum fun i _ => (h i).2 y⟩
    refine sum (fun y => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ((Ex_pure ..).trans (h0 y _)))) fun i => ?_
    have hw := (app_eq (I.M I.l[i]) v).trans (by rw [hv, mulVec_smul])
    have := ih I.l[i] _ (c * √(∑ w, ‖(mat (I.M I.l[i]) *ᵥ ψ.1) w‖ ^ 2)) (Quantum.normalize (mat (I.M I.l[i]) *ᵥ ψ.1) ψ)
      (by rw [hw, Complex.ofReal_mul, mul_smul, ← smul_normalize]) s
    rw [mul_pow, Real.sq_sqrt (by positivity)] at this
    have eq : ∀ {a b : ENNReal}, a = b → Le x a b := fun e => e ▸ .refl _
    refine (eq ?_).trans (this.trans (eq (by rw [ENNReal.ofReal_mul (sq_nonneg c), mul_assoc]; rfl)))
    rw [Function.comp, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg c), Rat.cast_mul, Rat.cast_inv, nv]
    refine congrArg₂ _ (congrArg _ ((congrArg (fun r : ℝ => c ^ 2 * ((c ^ 2)⁻¹ * r)) (n _ c _ hw)).trans ?_)) rfl
    rcases eq_or_ne (c ^ 2) 0 with z | z
    · simp [z]
    · rw [mul_inv_cancel_left₀ z]

omit [DecidableEq X] in
/-- The first states agree. -/
theorem first_eq : (fun b => (G.v0 b : ℂ)) = ((1 : ℝ) : ℂ) • (reg G).init.1 := by
  rw [Complex.ofReal_one, one_smul]
  funext b
  show ((if b = G.b0 then 1 else 0 : ℚ) : ℂ) = if b = G.b0 then 1 else 0
  split <;> simp

/-- A budget of the note bounds the cost of the program. -/
theorem circuit_cost (e : ∀ q, RQ q → A) (a₀ : α) (w : Q → ℕ) (a : ℕ) (T : Note.QP G Q A α) (n) (h : Note.Budget w a T n) :
    (dice (circuit e a₀ T)).Cost (Quantum.weight a w) n := by
  induction T generalizing n with
  | ret a => exact .pure _ _
  | ask q k ih => exact cost_query.2 ⟨h.1, fun r => ih _ _ (h.2 _)⟩
  | coin d k ih => exact roll_cost (S := ⟨_, SumR OpR RQ⟩) (fun b => circuit e a₀ (k b)) _ _ d.nn (fun p hp h0 => ih _ _ (h _ ⟨_, hp, h0⟩)) _
  | meas I k ih => exact cost_query.2 ⟨Nat.zero_le _, Fin.cases (.pure _ _) fun i => ih _ _ (h _)⟩
  | qry o k ih => exact cost_query.2 ⟨h.1, fun _ => ih _ h.2⟩

theorem readAll_plays {x} [Nonempty Y] (y₀ : Y) (l : List X) : Plays x (fun _ => id) (Note.readAll y₀ l)
    ((readAll (R := fun _ => Y) Comp.ask l).bind fun H => .pure fun x => if x ∈ l then H x else y₀) := by
  induction l with
  | nil => exact .ret _
  | cons p l ih =>
    have := (Plays.ask (x := x) (e := fun _ => id) p).bind fun y => ih.bind fun H => .ret (Note.setAt H p y)
    refine Eq.mp (congrArg _ (congrArg (Comp.query p) (funext fun y => ?_))) this
    simp only [Comp.bind, bind, pure, bind_assoc, id]
    congr; funext H; congr; funext z
    by_cases c : z = p <;> simp [Note.setAt, c]

theorem readAll_congr [Nonempty Y] {H H' : X → Y} (l : List X) (h : ∀ x ∈ l, H x = H' x) :
    readAll (R := fun _ => Y) (RY := RQ) (fun x => .pure (H x)) l = readAll (fun x => .pure (H' x)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [readAll, readAll, h x List.mem_cons_self, ih fun y m => h y (List.mem_cons_of_mem _ m)]

/-- In a game whose challenger passes the reads of the table to the oracle, an algorithm of the note wins at most as often as its program
in the model of note 000005, and as often if steps and judge do not stop and the judge refuses `o₀`. -/
theorem den_le [Nonempty Y] {C O W : Type} (u : List Y) (hu : u ≠ []) (st : W → C → Prog X Y (A × W)) (won : O → W → Prog X Y Bool)
    (r₀ : A × W) (o₀ : O) {l} (hl : ∀ U w, via st (l U) w = U.map (·, w)) {hash : X → Comp C (fun _ => A) Y} (T : Note.QP G C A O) (w : W) :
    let g := fun c w => dice (toDice (fun _ => id) r₀ (st w c))
    (∀ x w, (hash x).sim g w = .query x fun y => .pure (y, w)) →
    Le ((∀ w c, Total (st w c)) ∧ (∀ o w, Total (won o w)) ∧ ∀ w, won o₀ w = .ret false)
      (.ofReal (chance u (play st w won (Note.den l T)) : ℚ)) (rom (fun _ => entry u hu)
      (((den hash (dice (circuit (fun _ => id) o₀ T))).sim g w).bind fun r => dice (toDice (fun _ => id) false (won r.1 r.2))) true) := by
  intro g hg
  generalize hx : ((∀ w c, Total (st w c)) ∧ (∀ o w, Total (won o w)) ∧ ∀ w, won o₀ w = .ret false) = x
  have eq : ∀ {a b : ENNReal}, a = b → Le x a b := fun e => e ▸ .refl _
  let φ : Table X Y → Log X fun _ => Y := List.map fun e => (⟨e.1, e.2⟩ : Σ _ : X, Y)
  have L := lazy_answers (x := x) (Q := X) u hu
  let o := fun c (s : W × Log X fun _ => Y) => ((g c s.1).run (ro fun _ => entry u hu) s.2).map fun r => (r.1.1, r.1.2, r.2)
  have H : Answers x (fun _ => id) (fun s : W × _ => (s.1, φ s.2)) (wrap st (lazy u)) o := fun s c f => by
    simpa only [o, wrap, mean_map, Ex_map, id] using toDice_plays _ r₀ _ (fun y => (hx ▸ y).1 _ _) _ _ _ _ _ L s.2 fun r => f (r.1.1, r.1.2, r.2)
  let pay := fun r : O × W × Log X fun _ => Y =>
    Ex ((dice (toDice (fun _ => id) false (won r.1 r.2.1))).run (ro fun _ => entry u hu) r.2.2) fun r => .ofReal (ind r.1 : ℚ)
  let F := fun (t : X → Y) s => Ex (((dice (circuit (fun _ => id) o₀ T)).sim (step fun x => .pure (t x)) (reg G).init).run o s) fun r => pay (r.1.1, r.2)
  rw [den_once _ hg _ G.pts fun x m => (List.mem_append.1 (mem_reg m)).elim id id, chance,
    show ∀ d : Rational.Dist (Bool × Table X Y), d.Pr (·.1) = d.E fun r => ind r.1 from fun _ => rfl, ← mean_eq _ _ fun _ => ind_nonneg _,
    play, mean_run_bind, mean_run_via, Note.den, mean_run_bind]
  refine (mean_mono _ (g := fun r => F r.1 (r.2.1, φ r.2.2)) fun r => ?_).trans ?_
  · have := born_le r.1 H o₀ pay (fun y t => by simp [pay, (hx ▸ y).2.2, toDice, dice, Comp.run, Ex_pure, ind]) T _ 1 _ first_eq r.2
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at this
    refine (mean_mono _ fun r => ?_).trans this
    exact toDice_plays _ false (won r.1 r.2.1) (fun y => (hx ▸ y).2.1 _ _) _ _ _ _ _ L r.2.2 fun r => .ofReal (ind r.1 : ℚ)
  have a := mean_run_via st (lazy u) (l (Note.readAll G.y0 G.pts)) w [] fun r => F r.1.1 (r.1.2, φ r.2)
  refine (eq a.symm).trans ?_
  rw [hl, map, mean_run_bind]
  simp only [run, mean_pure]
  have b := (readAll_plays G.y0 G.pts _ _ _ _ _ L [] fun r => F r.1 (w, r.2))
  refine b.trans (eq ?_)
  simp only [F, apply_true, rom, Ex_map, run_bind, Ex_bind, Comp.run, Ex_pure, run_sim (g := g)]
  refine congrArg _ (funext fun r => congrArg₂ _ ?_ rfl)
  refine congrArg (fun t => Comp.run _ (Comp.sim t _ _) _) (funext fun x => funext fun s => ?_)
  rcases x with (I | q) | c <;> try rfl
  simp only [step]
  rw [readAll_congr _ fun x m => if_pos ((List.mem_append.1 (mem_reg (Finset.mem_toList.1 m))).elim id id)]

/-- The case of an algorithm that runs against the random oracle alone, as solvers of hard problems do, and is then judged. -/
theorem den_solver [Nonempty Y] {O : Type} (u : List Y) (hu : u ≠ []) (won : O → Prog X Y Bool) (o₀ : O) (T : Note.QP G X Y O) :
    Le ((∀ o, Total (won o)) ∧ won o₀ = .ret false) (.ofReal (chance u ((Note.den id T).bind won) : ℚ)) (rom (fun _ => entry u hu)
      ((den Comp.ask (dice (circuit (fun _ => id) o₀ T))).bind fun o => dice (toDice (fun _ => id) false (won o))) true) := by
  have via_ask : ∀ {β : Type} (U : Prog X Y β), via (fun (_ : Unit) x => .ask x fun y => .ret (y, ())) U () = U.map (·, ()) := fun U => by
    induction U with
    | ret a => rfl
    | ask q k ih => exact congrArg (fun k => (.ask q k : Prog X Y _)) (funext ih)
    | coin d k ih => exact congrArg (fun k => (.coin d k : Prog X Y _)) (funext ih)
  have sim_ask : ∀ {β : Type} (c : Comp X (fun _ => Y) β), c.sim (fun x (_ : Unit) => .query x fun y => .pure (y, ())) () = c.bind fun b => .pure (b, ()) :=
    fun c => by induction c <;> simp_all [Comp.sim, Comp.bind]
  have := den_le u hu (fun (_ : Unit) x => .ask x fun y => .ret (y, ())) (fun o _ => won o) (Classical.arbitrary Y, ()) o₀ (l := id)
    (fun U _ => via_ask U) (hash := Comp.ask) T () fun _ _ => rfl
  simp only [play, via_ask, chance, Rational.Pr, E_run_bind, E_run_map, toDice, dice, id, sim_ask, bind_assoc, Comp.bind] at this
  simp only [chance, Rational.Pr, E_run_bind]
  exact ⟨this.1, fun y => this.2 ⟨fun _ _ _ => trivial, fun _ _ => y.1 _, fun _ => y.2⟩⟩

/-- A distinguisher answers `true` exactly as often as its program. -/
theorem den_alone [Nonempty Y] (u : List Y) (hu : u ≠ []) (T : Note.QP G X Y Bool) :
    ENNReal.ofReal (chance u (Note.den id T) : ℚ) = rom (fun _ => entry u hu) (den Comp.ask (dice (circuit (fun _ => id) false T))) true := by
  have := (den_solver u hu .ret false T).eq ⟨fun _ => trivial, rfl⟩
  simp only [chance, Rational.Pr, E_run_bind, run, E_pure, toDice, dice] at this
  refine Eq.trans this ?_
  simp [rom, run_bind, Comp.run]

end Games.Rational
