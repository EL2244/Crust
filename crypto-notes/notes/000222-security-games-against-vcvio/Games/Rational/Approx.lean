import Games.Rational.Quantum
/-! Quantum programs of note 000005 as algorithms with rational amplitudes (note 000007 and the machine part of note 000001), up to any `ε`. -/
open Sylvanite Sylvanite.Quantum Matrix Classical Finset
namespace Games.Rational
variable {X Y Q A α β σ τ : Type} {RQ : Q → Type}

/-- A real contraction is close to a rational one. -/
theorem exists_near {I J : Type} [Fintype I] [Fintype J] (U : Matrix I J ℝ) (hU : ∀ v, ∑ i, (U *ᵥ v) i ^ 2 ≤ ∑ j, v j ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : I → J → ℚ, ∀ v : J → ℝ, ∑ i, (∑ j, G i j * v j) ^ 2 ≤ ∑ j, v j ^ 2 ∧ ∑ i, ((U *ᵥ v) i - ∑ j, G i j * v j) ^ 2 ≤ δ ^ 2 * ∑ j, v j ^ 2 := by
  obtain ⟨s, s0, s1, sδ⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 2 * s ≤ δ := ⟨min (1 / 2) (δ / 2), by positivity,
    (min_le_left ..).trans_lt (by norm_num), by linarith [min_le_right (1 / 2) (δ / 2)]⟩
  let n : ℝ := Fintype.card I * Fintype.card J + 1
  have n1 : 1 ≤ n := le_add_of_nonneg_left (by positivity)
  choose G hG using fun i j => exists_rat_near ((1 - s) * U i j) (show 0 < s / n by positivity)
  refine ⟨G, fun v => ?_⟩
  let E i := ∑ j, (G i j - (1 - s) * U i j) * v j
  have nn : 0 ≤ ∑ j, v j ^ 2 := by positivity
  have hE : ∑ i, E i ^ 2 ≤ s ^ 2 * ∑ j, v j ^ 2 := by
    have row (i) : E i ^ 2 ≤ Fintype.card J * (s / n) ^ 2 * ∑ j, v j ^ 2 := (sum_mul_sq_le_sq_mul_sq ..).trans <| mul_le_mul_of_nonneg_right
      ((sum_le_card_nsmul _ _ ((s / n) ^ 2) fun j _ => sq_le_sq' (by linarith [(abs_lt.1 (hG i j)).2]) (by linarith [(abs_lt.1 (hG i j)).1])).trans_eq (by simp)) nn
    refine (sum_le_card_nsmul _ _ _ fun i _ => row i).trans ?_
    rw [card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, div_pow, mul_div_assoc']
    gcongr
    rw [div_le_iff₀ (by positivity), mul_comm]
    gcongr
    nlinarith
  have split (i) : ∑ j, G i j * v j = (1 - s) * (U *ᵥ v) i + E i := by
    simp only [mulVec, dotProduct, E, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  simp only [split]
  constructor
  · have : s * ∑ i, ((1 - s) * (U *ᵥ v) i + E i) ^ 2 ≤ s * (1 - s) * ∑ i, (U *ᵥ v) i ^ 2 + ∑ i, E i ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [mul_nonneg (sub_nonneg.2 s1.le) (sq_nonneg (s * (U *ᵥ v) i - E i))]
    exact le_of_mul_le_mul_left (this.trans (by nlinarith [mul_le_mul_of_nonneg_left (hU v) (mul_nonneg s0.le (sub_nonneg.2 s1.le))])) s0
  · have : ∑ i, ((U *ᵥ v) i - ((1 - s) * (U *ᵥ v) i + E i)) ^ 2 ≤ 2 * s ^ 2 * ∑ i, (U *ᵥ v) i ^ 2 + 2 * ∑ i, E i ^ 2 := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (s * (U *ᵥ v) i + E i)]
    have h2 : (2 * s) ^ 2 * ∑ j, v j ^ 2 ≤ δ ^ 2 * ∑ j, v j ^ 2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left (hU v) (sq_nonneg s)]

section weights
variable [DecidableEq X] {G : Note.Reg X Y} (h : X → Y) (st : Step σ Q A) (g : α × σ → ENNReal)

/-- The squared length of the branches of a real state, weighted by the gain `g`. -/
noncomputable def heft : Note.QP G Q A α → (G.B → ℝ) → σ → ENNReal
  | .ret a, v, s => .ofReal (∑ b, v b ^ 2) * g (a, s)
  | .ask q k, v, s => mean (st s q) fun r => heft (k r.1) v r.2
  | .coin d k, v, s => mean d fun b => heft (k b) v s
  | .meas I k, v, s => (I.l.map fun o => heft (k o) (fun b => ∑ c, I.M o b c * v c) s).sum
  | .qry u k, v, s => heft k (fun b => v (G.act (Note.over u h (G.pt b)) b)) s

theorem mean_lin (d : Rational.Dist β) (a b : ENNReal) (f f') : mean d (fun x => a * f x + b * f' x) = a * mean d f + b * mean d f' := by
  simp only [mean, mul_add, List.sum_map_add, ← List.sum_map_mul_left, mul_left_comm]

theorem mean_const_le (d : Rational.Dist β) (a : ENNReal) : mean d (fun _ => a) ≤ a := by
  have := (mean_law (Classical.choice ⟨none⟩) (d.map some) fun _ => a).1
  rwa [mean_map, Ex, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul] at this

theorem mean_plus (d : Rational.Dist β) (f a) : mean d (fun b => f b + a) ≤ mean d f + a := by
  simpa only [one_mul] using (mean_lin d 1 1 f fun _ => a).trans_le (add_le_add le_rfl (mul_le_mul_right (mean_const_le d a) 1))

theorem heft_add {t : ℝ} (ht : 0 < t) (T : Note.QP G Q A α) (u v s) :
    heft h st g T (u + v) s ≤ .ofReal (1 + t) * heft h st g T u s + .ofReal (1 + t⁻¹) * heft h st g T v s := by
  induction T generalizing u v s with
  | ret a =>
    simp only [heft, ← mul_assoc, ← add_mul]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr
    simp only [mul_sum, ← sum_add_distrib, Pi.add_apply]
    refine sum_le_sum fun b _ => le_of_mul_le_mul_left ?_ ht
    have : t * ((1 + t⁻¹) * v b ^ 2) = (t + 1) * v b ^ 2 := by field_simp
    nlinarith [sq_nonneg (t * u b - v b)]
  | ask q k ih => exact (mean_mono (x := False) _ fun r : A × σ => ⟨ih r.1 u v r.2, nofun⟩).1.trans_eq (mean_lin ..)
  | coin d k ih => exact (mean_mono (x := False) _ fun b => ⟨ih b u v s, nofun⟩).1.trans_eq (mean_lin ..)
  | meas I k ih =>
    simp only [heft, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine List.sum_le_sum fun o _ => le_of_eq_of_le (congrArg (heft h st g (k o) · s) (funext fun b => ?_)) (ih o _ _ s)
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  | qry o k ih => exact ih _ _ s

omit [DecidableEq X] in
theorem ins_real (I : Note.Ins G β) (x : G.B → ℝ) : (I.l.map fun o => ∑ b, (∑ c, (I.M o b c : ℝ) * x c) ^ 2).sum ≤ ∑ b, x b ^ 2 := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
  refine (DenseRange.piMap fun _ : G.B => Rat.denseRange_cast (𝕜 := ℝ)).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) fun v => ?_
  have := I.le v
  rw [lsum_eq, ← List.ofFn_getElem_eq_map, List.sum_ofFn] at this
  simp only [show ∀ w, G.nrm w = _ from fun w => lsum_univ fun b => w b * w b,
    show ∀ M w b, G.app M w b = _ from fun M w b => lsum_univ fun c => M b c * w c] at this
  simp only [Pi.map_apply, sq]; exact_mod_cast this

theorem ofReal_sum (l : List β) {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) : (l.map fun b => ENNReal.ofReal (f b)).sum = .ofReal (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, ENNReal.ofReal_add (hf a) (List.sum_nonneg (List.forall_mem_map.2 fun b _ => hf b))]

theorem heft_le (hg : ∀ r, g r ≤ 1) (T : Note.QP G Q A α) (v s) : heft h st g T v s ≤ .ofReal (∑ b, v b ^ 2) := by
  induction T generalizing v s with
  | ret a => exact mul_le_of_le_one_right' (hg _)
  | ask q k ih => exact (mean_mono (x := False) _ fun r : A × σ => ⟨ih r.1 v r.2, nofun⟩).1.trans (mean_const_le ..)
  | coin d k ih => exact (mean_mono (x := False) _ fun b => ⟨ih b v s, nofun⟩).1.trans (mean_const_le ..)
  | meas I k ih =>
    exact (List.sum_le_sum fun o _ => ih o _ s).trans ((ofReal_sum _ fun _ => by positivity).trans_le (ENNReal.ofReal_le_ofReal (ins_real I v)))
  | qry o k ih => exact (ih _ s).trans_eq (congrArg _ (Equiv.sum_comp ((call G o).σ h) fun b : G.B => v b ^ 2))

/-- On rational states it is the note's Born rule. -/
theorem heft_born (hg : ∀ r, g r ≤ 1) (T : Note.QP G Q A α) (v : G.V) (s) :
    heft h st g T (fun b => v b) s = .ofReal (G.nrm v : ℚ) * mean ((Note.born h T v).run st s) g := by
  have out {β : Type} (p : Rational.Dist β) (a f) : mean p (fun b => a * f b) = a * mean p f := by
    simp only [mean, ← List.sum_map_mul_left, mul_left_comm]
  have nrm (v : G.V) : ((G.nrm v : ℚ) : ℝ) = ∑ b, (v b : ℝ) ^ 2 := by rw [show G.nrm v = _ from lsum_univ fun b => v b * v b]; simp [sq]
  induction T generalizing v s with
  | ret a => rw [heft, nrm, Note.born, run, mean_pure]
  | ask q k ih => simp only [heft, ih, out, Note.born, run, mean_bind]
  | coin d k ih => simp only [heft, ih, out, Note.born, run, mean_bind]
  | qry o k ih =>
    rw [heft, Note.born]
    refine (ih (G.orc (Note.over o h) v) s).trans (congrArg (ENNReal.ofReal · * _) ?_)
    rw [nrm, nrm]; exact Equiv.sum_comp ((call G o).σ h) fun b : G.B => (v b : ℝ) ^ 2
  | meas I k ih =>
    rcases eq_or_ne (G.nrm v) 0 with z | z
    · have := heft_le h st g hg (.meas I k) (fun b => v b) s
      rw [← nrm, z] at this
      simpa [z] using this
    have app (o) : (fun b => ∑ c, (I.M o b c : ℝ) * v c) = fun b => (G.app (I.M o) v b : ℝ) := funext fun b => by
      rw [show G.app (I.M o) v b = _ from lsum_univ fun c => I.M o b c * v c]; simp
    simp only [heft, app, ih, Note.born, run, mean_bind]
    rw [mean, show (I.law v).atoms = I.l.map _ from rfl, List.map_map, ← List.sum_map_mul_left]
    refine congrArg _ (List.map_congr_left fun o _ => ?_)
    rw [Function.comp, ← mul_assoc, ← ENNReal.ofReal_mul (by rw [nrm]; positivity), Rat.cast_mul, Rat.cast_inv,
      mul_inv_cancel_left₀ (Rat.cast_ne_zero.2 z)]
end weights

variable (G : Note.Reg X Y)

/-- Programs that roll dice, apply any instrument to the registers (left), call the oracle in superposition and ask classical queries. -/
abbrev Circuit (Q : Type) (RQ : Q → Type) := Dice (Option (Instr G.B) ⊕ Q) (SumR (fun | some I => Fin I.n | none => Unit) RQ)

/-- The registers with one more bit, which tells the real from the imaginary part. -/
def twice : Note.Reg X Y where
  B := G.B × Bool
  uB := G.uB ×ˢ [false, true]
  nodup := G.nodup.product (by decide)
  all b := List.mem_product.2 ⟨G.all _, by cases b.2 <;> simp⟩
  b0 := (G.b0, false)
  y0 := G.y0
  pt b := G.pt b.1
  act y b := (G.act y b.1, b.2)
  act_act y b := Prod.ext (G.act_act ..) rfl
  pt_act y b := G.pt_act ..

variable {G}
def parts (φ : G.B → ℂ) (b : (twice G).B) : ℝ := if b.2 then (φ b.1).im else (φ b.1).re

theorem sum_twice (f : (twice G).B → ℝ) : ∑ b, f b = ∑ b : G.B, (f (b, false) + f (b, true)) := by
  refine (Fintype.sum_equiv (show (twice G).B ≃ G.B × Bool from Equiv.refl _) f (fun b : G.B × Bool => f b) fun _ => rfl).trans ((Fintype.sum_prod_type _).trans ?_)
  simp [add_comm]
theorem sum_parts (φ : G.B → ℂ) : ∑ b, parts φ b ^ 2 = ∑ b, ‖φ b‖ ^ 2 := by
  simp only [Complex.sq_norm]; simp [sum_twice, parts, Complex.normSq_apply, sq]

/-- A rational instrument near `I`. -/
theorem exists_ins (I : Instr G.B) {δ : ℝ} (hδ : 0 < δ) : ∃ J : Note.Ins (twice G) (Fin I.n), J.l = List.finRange I.n ∧
    ∀ φ, ∑ i, ∑ b, (parts (I.K i *ᵥ φ) b - ∑ c, J.M i b c * parts φ c) ^ 2 ≤ δ ^ 2 * ∑ b, ‖φ b‖ ^ 2 := by
  let U : Matrix (Fin I.n × (twice G).B) (twice G).B ℝ := fun i c => parts (fun b => I.K i.1 b c.1 * if c.2 then Complex.I else 1) i.2
  have app (φ i) : (U *ᵥ parts φ) i = parts (I.K i.1 *ᵥ φ) i.2 := by
    obtain ⟨i, b, x⟩ := i
    cases x <;> simp [U, mulVec, dotProduct, sum_twice, parts, Complex.re_sum, Complex.im_sum, sub_eq_add_neg, add_comm]
  have onto (v : (twice G).B → ℝ) : v = parts fun b => ⟨v (b, false), v (b, true)⟩ := funext fun ⟨b, x⟩ => by cases x <;> rfl
  obtain ⟨M, hM⟩ := exists_near U (fun v => by rw [onto v]; simp only [app, Fintype.sum_prod_type, sum_parts, I.sum_sq, le_refl]) hδ
  refine ⟨⟨List.finRange I.n, fun i b c => M (i, b) c, fun v => ?_⟩, rfl, fun φ => by simpa only [app, Fintype.sum_prod_type, sum_parts] using (hM (parts φ)).2⟩
  have := (hM fun b => v b).1
  simp only [Fintype.sum_prod_type] at this
  simp only [lsum_eq (List.finRange _), ← Fin.sum_univ_def, show ∀ w, (twice G).nrm w = _ from fun w => lsum_univ fun b => w b * w b,
    show ∀ M w b, (twice G).app M w b = _ from fun M w b => lsum_univ fun c => M b c * w c, ← sq]
  exact_mod_cast this

variable [DecidableEq X]

/-- As programs of note 000005. -/
noncomputable def program : Circuit G Q RQ α → Quantum.Prog (fun _ : X => Y) (reg G) Q RQ α
  | .pure a => .pure a
  | .unif n k => .sample (PMF.uniformOfFintype (Fin (n + 1))) fun i => program (k i)
  | .query (.inl (some I)) k => .query (.inl (.act I)) fun i => program (k i)
  | .query (.inl none) k => .query (.inl (.query (call G []))) fun u => program (k u)
  | .query (.inr q) k => .query (.inr q) fun r => program (k r)

/-- As algorithms with rational amplitudes. The errors along a path add up to less than `ε`. -/
noncomputable def rational : Circuit G Q (fun _ => A) α → {ε : ℝ // 0 < ε} → Note.QP (twice G) Q A α
  | .pure a, _ => .ret a
  | .unif n k, ε => .coin (unif (List.finRange (n + 1))) fun i => rational (k i) ε
  | .query (.inl (some I)) k, ε => .meas (exists_ins I (show 0 < min 1 (ε.1 / 6) from lt_min one_pos (by linarith [ε.2]))).choose
      fun i => rational (k i) ⟨ε.1 / 2, half_pos ε.2⟩
  | .query (.inl none) k, ε => .qry [] (rational (k ()) ε)
  | .query (.inr q) k, ε => .ask q fun a => rational (k a) ε

/-- The budgets agree: `w q` for a classical query and `a` for a call in superposition. -/
theorem rational_budget (w : Q → ℕ) (a : ℕ) (p : Circuit G Q (fun _ => A) α) (ε n) (h : (program p).Cost (Quantum.weight a w) n) :
    Note.Budget w a (rational p ε) n := by
  induction p generalizing ε n with
  | pure a => trivial
  | unif m k ih => exact fun b _ => ih b _ _ (cost_sample.1 h b)
  | query q k ih =>
    rcases q with (_ | I) | q <;> obtain ⟨h0, h1⟩ := cost_query.1 h
    exacts [⟨h0, ih _ _ _ (h1 ())⟩, fun i => ih _ _ _ (h1 i), ⟨h0, fun x => ih _ _ _ (h1 x)⟩]

theorem program_le [Nonempty Y] (h : X → Y) {φ : σ → τ} {st : Step σ Q A} {o} (H : Answers True (fun _ => id) φ st o) (f : α × τ → ENNReal) (hf : ∀ r, f r ≤ 1)
    (p : Circuit G Q (fun _ => A) α) (ε) (c : ℝ) (ψ : Ket G.B) (s : σ) :
    .ofReal (c ^ 2) * Ex (((program p).sim (step fun x => .pure (h x)) ψ).run o (φ s)) (fun r => f (r.1.1, r.2)) ≤
      heft h st (fun r => f (r.1, φ r.2)) (rational p ε) (parts ((c : ℂ) • ψ.1)) s + .ofReal (ε.1 * c ^ 2) := by
  have out {β : Type} (p : PMF β) (a f) : Ex p (fun b => a * f b) = a * Ex p f := by simp only [Ex, ← ENNReal.tsum_mul_left, mul_left_comm]
  have out' {β : Type} (p : Rational.Dist β) (a f) : mean p (fun b => a * f b) = a * mean p f := by
    simp only [mean, ← List.sum_map_mul_left, mul_left_comm]
  have size (ψ : Ket G.B) (c : ℝ) : ∑ b, ‖((c : ℂ) • ψ.1) b‖ ^ 2 = c ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_sum, ψ.2, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  induction p generalizing ε c ψ s with
  | pure a => simp only [program, rational, heft, Comp.sim, Comp.run, Ex_pure, sum_parts, size, le_self_add]
  | unif n k ih =>
    simp only [program, rational, heft, Comp.sim, Comp.run, Ex_bind]
    rw [← out]
    refine le_trans (le_of_eq ?_) ((mean_mono (x := False) _ fun i => ⟨ih i ε c ψ s, nofun⟩).1.trans (mean_plus ..))
    rw [mean_unif, Ex_unif, Fin.sum_univ_def]; simp only [List.length_finRange, Fintype.card_fin]
  | query q k ih =>
    rcases q with (_ | I) | q
    · obtain ⟨H', e, a⟩ := readAll_const (R := fun _ => Y) (RY := fun _ : Q => A) h (reg G).D.toList
      simp only [program, rational, heft, Comp.sim, step, e]
      refine (ih () ε c (ψ.perm ((call G []).σ H')) s).trans_eq (congrArg (heft h st _ _ · s + _) (funext fun b => ?_))
      have : H' (G.pt b.1) = h (G.pt b.1) := a _ (Finset.mem_toList.2 ((call G []).dom b.1 _ rfl))
      exact congrArg (fun y => parts ((c : ℂ) • ψ.1) (G.act ((look [] (G.pt b.1)).getD y) b.1, b.2)) this
    · simp only [program, rational, heft, Comp.sim, step, Comp.coin, Comp.bind, Comp.run, Ex_bind, Instr.born, Ex_map]
      have δ0 : 0 < min 1 (ε.1 / 6) := lt_min one_pos (by linarith [ε.2])
      have h2 := half_pos ε.2
      obtain ⟨hl, near⟩ := (exists_ins I δ0).choose_spec
      have δ1 := min_le_left 1 (ε.1 / 6)
      have δ2 := min_le_right 1 (ε.1 / 6)
      generalize (exists_ins I δ0).choose = J at hl near ⊢
      generalize min 1 (ε.1 / 6) = δ at *
      let v := parts ((c : ℂ) • ψ.1)
      let T i := heft h st (fun r => f (r.1, φ r.2)) (rational (k i) ⟨ε.1 / 2, h2⟩)
      let u i b := ∑ x, (J.M i b x : ℝ) * v x
      let w i b := parts (I.K i *ᵥ (c : ℂ) • ψ.1) b - u i b
      have le (i x) : T i x s ≤ .ofReal (∑ b, x b ^ 2) := heft_le h st _ (fun _ => hf _) _ _ _
      have short : ∑ i, ∑ b, u i b ^ 2 ≤ c ^ 2 := by
        have := ins_real J v
        rwa [hl, ← Fin.sum_univ_def, sum_parts, size] at this
      have close : ∑ i, ∑ b, w i b ^ 2 ≤ δ ^ 2 * c ^ 2 := size ψ c ▸ near _
      rw [hl, ← Fin.sum_univ_def, ← out, Ex, tsum_fintype]
      have each (i) : ENNReal.ofReal (∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2) * (.ofReal (c ^ 2) *
          Ex (((program (k i)).sim (step fun x => .pure (h x)) (Quantum.normalize (I.K i *ᵥ ψ.1) ψ)).run o (φ s)) fun r => f (r.1.1, r.2)) ≤
          T i (u i) s + .ofReal (δ * ∑ b, u i b ^ 2 + (1 + δ⁻¹) * ∑ b, w i b ^ 2 + ε.1 / 2 * c ^ 2 * ∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2) := by
        have := ih i ⟨ε.1 / 2, h2⟩ (c * √(∑ w, ‖(I.K i *ᵥ ψ.1) w‖ ^ 2)) (Quantum.normalize (I.K i *ᵥ ψ.1) ψ) s
        rw [Complex.ofReal_mul, mul_smul, ← smul_normalize, ← mulVec_smul, mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (sq_nonneg c),
          show parts (I.K i *ᵥ (c : ℂ) • ψ.1) = u i + w i from funext fun b => (add_sub_cancel ..).symm] at this
        rw [mul_left_comm, ← mul_assoc]
        refine this.trans ((add_le_add (heft_add h st _ δ0 _ _ _ s) le_rfl).trans ?_)
        rw [ENNReal.ofReal_add zero_le_one δ0.le, ENNReal.ofReal_one, add_mul, one_mul, add_assoc, add_assoc,
          ENNReal.ofReal_add (p := δ * _ + _) (by positivity) (by positivity), ENNReal.ofReal_add (p := δ * _) (by positivity) (by positivity),
          ENNReal.ofReal_mul δ0.le, ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + δ⁻¹), add_assoc, mul_assoc]
        gcongr <;> exact le ..
      refine (sum_le_sum fun i _ => each i).trans ?_
      rw [sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
      gcongr
      simp only [sum_add_distrib, ← mul_sum, I.sum_sq, ψ.2]
      have a : (1 + δ⁻¹) * ∑ i, ∑ b, w i b ^ 2 ≤ (δ ^ 2 + δ) * c ^ 2 :=
        (mul_le_mul_of_nonneg_left close (by positivity)).trans_eq (by field_simp)
      nlinarith [mul_le_mul_of_nonneg_left short δ0.le, sq_nonneg c, mul_le_mul_of_nonneg_right δ2 (sq_nonneg c),
        mul_nonneg (mul_nonneg δ0.le (sub_nonneg.2 δ1)) (sq_nonneg c)]
    · simp only [program, rational, heft]
      have := (H s q fun r => .ofReal (c ^ 2) *
        Ex (((program (k r.1)).sim (step fun x => .pure (h x)) ψ).run o r.2) fun r => f (r.1.1, r.2)).eq trivial
      simp only [out, out', id] at this
      refine le_trans (le_of_eq ((congrArg _ (Ex_bind ..)).trans this.symm)) (le_trans (le_of_eq (out' ..).symm) ?_)
      exact (mean_mono (x := False) _ fun r : A × σ => ⟨ih r.1 ε c ψ r.2, nofun⟩).1.trans (mean_plus (st s q) _ _)

/-- In a game whose steps and judge do not stop and whose challenger passes the reads of the table to the oracle, a program in the model of
note 000005 wins at most as often as its rational form, up to `ε`. -/
theorem le_rational [Nonempty Y] {C O W : Type} (u : List Y) (hu : u ≠ []) {st : W → C → Prog X Y (A × W)} {won : O → W → Prog X Y Bool}
    (hs : ∀ w c, Total (st w c)) (hw : ∀ o w, Total (won o w)) (r₀ : A × W) {l} (hl : ∀ U w, via st (l U) w = U.map (·, w))
    {hash : X → Comp C (fun _ => A) Y} (p : Circuit G C (fun _ => A) O) (ε) (w : W) :
    let g := fun c w => dice (toDice (fun _ => id) r₀ (st w c))
    (∀ x w, (hash x).sim g w = .query x fun y => .pure (y, w)) →
    rom (fun _ => entry u hu) (((den hash (program p)).sim g w).bind fun r => dice (toDice (fun _ => id) false (won r.1 r.2))) true ≤
      .ofReal (chance u (play st w won (Note.den l (rational p ε))) : ℚ) + .ofReal ε.1 := by
  intro g hg
  let φ : Table X Y → Log X fun _ => Y := List.map fun e => (⟨e.1, e.2⟩ : Σ _ : X, Y)
  have L := lazy_answers (x := True) (Q := X) u hu
  let o := fun c (s : W × Log X fun _ => Y) => ((g c s.1).run (ro fun _ => entry u hu) s.2).map fun r => (r.1.1, r.1.2, r.2)
  have H : Answers True (fun _ => id) (fun s : W × _ => (s.1, φ s.2)) (wrap st (lazy u)) o := fun s c f => by
    simpa only [o, wrap, mean_map, Ex_map, id] using toDice_plays _ r₀ _ (fun _ => hs _ _) _ _ _ _ _ L s.2 fun r => f (r.1.1, r.1.2, r.2)
  let pay := fun r : O × W × Log X fun _ => Y =>
    Ex ((dice (toDice (fun _ => id) false (won r.1 r.2.1))).run (ro fun _ => entry u hu) r.2.2) fun r => .ofReal (ind r.1 : ℚ)
  have one (r) : pay r ≤ 1 := by
    have := apply_true (((dice (toDice (fun _ => id) false (won r.1 r.2.1))).run (ro fun _ => entry u hu) r.2.2).map Prod.fst)
    rw [Ex_map] at this
    exact this.symm.trans_le (PMF.coe_le_one ..)
  have mem (x) (m : x ∈ (reg G).D) : x ∈ (twice G).pts := by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ((List.mem_append.1 (mem_reg m)).elim id id)
    exact List.mem_map.2 ⟨(b, false), (twice G).all _, rfl⟩
  let F := fun (t : X → Y) s => Ex (((program p).sim (step fun x => .pure (t x)) (reg G).init).run o s) fun r => pay (r.1.1, r.2)
  rw [den_once _ hg _ (twice G).pts mem, chance,
    show ∀ d : Rational.Dist (Bool × Table X Y), d.Pr (·.1) = d.E fun r => ind r.1 from fun _ => rfl, ← mean_eq _ _ fun _ => ind_nonneg _,
    play, mean_run_bind, mean_run_via, Note.den, mean_run_bind]
  refine le_trans (le_of_eq ?_) (le_trans (mean_mono (x := False) _ (f := fun r : (X → Y) × W × Table X Y => F r.1 (r.2.1, φ r.2.2)) fun r => ⟨?_, nofun⟩).1
    (mean_plus ..))
  · have a := mean_run_via st (lazy u) (l (Note.readAll G.y0 (twice G).pts)) w [] fun r => F r.1.1 (r.1.2, φ r.2)
    refine Eq.trans ?_ a
    rw [hl, map, mean_run_bind]
    simp only [run, mean_pure]
    refine Eq.trans ?_ ((readAll_plays G.y0 (twice G).pts _ _ _ _ _ L [] fun r => F r.1 (w, r.2)).eq trivial).symm
    simp only [F, apply_true, rom, Ex_map, run_bind, Ex_bind, Comp.run, Ex_pure, run_sim (g := g)]
    refine congrArg _ (funext fun r => congrArg₂ _ ?_ rfl)
    refine congrArg (fun t => Comp.run _ (Comp.sim t _ _) _) (funext fun x => funext fun s => ?_)
    rcases x with (I | q) | c <;> try rfl
    simp only [step]
    rw [readAll_congr _ fun x m => if_pos (mem x (Finset.mem_toList.1 m))]
  · have := program_le r.1 H pay one p ε 1 (reg G).init r.2
    have first : parts (((1 : ℝ) : ℂ) • (reg G).init.1) = fun b => (((twice G).v0 b : ℚ) : ℝ) := funext fun (⟨b, x⟩ : G.B × Bool) => by
      have : (twice G).v0 (b, x) = if (b, x) = (G.b0, false) then 1 else 0 := if_congr Iff.rfl rfl rfl
      rw [this, Complex.ofReal_one, one_smul]
      cases x <;> by_cases e : b = G.b0 <;> simp [parts, reg, e]
    have unit : (((twice G).nrm (twice G).v0 : ℚ) : ℝ) = 1 := by
      rw [nrm_eq]; simp only [congrFun first_eq, Complex.ofReal_one, one_smul]; exact (reg (twice G)).init.2
    erw [first] at this
    rw [heft_born _ _ _ (fun _ => one _), unit] at this
    simp only [one_pow, ENNReal.ofReal_one, one_mul, mul_one] at this ⊢
    refine this.trans (add_le_add (le_of_eq (congrArg _ (funext fun r => ?_))) le_rfl)
    exact ((toDice_plays _ false (won r.1 r.2.1) (fun _ => hw _ _) _ _ _ _ _ L r.2.2 fun r => .ofReal (ind r.1 : ℚ)).eq trivial).symm

end Games.Rational
