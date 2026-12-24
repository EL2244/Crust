import Games.N000012.Kit
import Games.Layer.Cost
/-! Note 000012, oracle lemmas. Every quantum program of note 000005 with dice against one oracle is an algorithm with standard queries into one register,
each quantum query becoming two queries and each classical call one. -/
open Sylvanite Sylvanite.Quantum OracleKit DepthBound Matrix Finset Classical ENNReal
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Games.N000012.Kit
variable {X Y α : Type} [Fintype X] [Nonempty X] [Fintype Y] [AddCommGroup Y] {G : Reg X}

instance : Inhabited G.W := ⟨Classical.choice (by
  by_contra h; have := G.init.2; rw [not_nonempty_iff] at h; simp at this)⟩

local instance (priority := high) : DecidableEq (G.W × Y) :=
  fun a b => @instDecidableEqProd G.W Y (fun a b => propDecidable (a = b)) (fun a b => propDecidable (a = b)) a b

/-- The state `v` beside an empty answer register. -/
def empty (v : G.W → ℂ) (u : G.W × Y) : ℂ := if u.2 = 0 then v u.1 else 0

/-- An instrument on the register of the program. -/
def first (I : Instr G.W) : Instr (G.W × Y) := ⟨I.n, fun i => of fun u u' => if u.2 = u'.2 then I.K i u.1 u'.1 else 0, by
  ext u u'
  have := congrFun (congrFun I.sum u.1) u'.1
  simp only [Matrix.sum_apply, mul_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type, one_apply, Prod.ext_iff] at this ⊢
  by_cases e : u.2 = u'.2
  · simp [e, ← this, apply_ite star]
  · simp [e, apply_ite star, Ne.symm e]⟩

theorem first_empty (I : Instr G.W) (i v) : (first I).K i *ᵥ empty (Y := Y) v = empty (I.K i *ᵥ v) := by
  funext u; by_cases e : u.2 = 0 <;> simp [first, empty, mulVec, dotProduct, Fintype.sum_prod_type, e]

/-- A permutation of the basis. -/
def moves (e : Equiv.Perm (G.W × Y)) : Instr (G.W × Y) := unitary (of fun u u' => if u = e u' then 1 else 0) (by
  ext u u'; simp [mul_apply, one_apply, apply_ite star, eq_comm])

theorem moves_apply (e : Equiv.Perm (G.W × Y)) (i v u) : ((moves e).K i *ᵥ v) u = v (e.symm u) := by
  simp [moves, unitary, mulVec, dotProduct, ← Equiv.symm_apply_eq]

/-- Measures the answer register and empties it. -/
def reads : Instr (G.W × Y) := ⟨Fintype.card Y, fun i => of fun u u' => if u = (u'.1, 0) ∧ u'.2 = (Fintype.equivFin Y).symm i then 1 else 0, by
  ext u u'
  rw [Matrix.sum_apply, (Fintype.equivFin Y).symm.sum_comp fun y => ((of fun u u' : G.W × Y => if u = (u'.1, 0) ∧ u'.2 = y then (1 : ℂ) else 0)ᴴ *
    of fun u u' : G.W × Y => if u = (u'.1, 0) ∧ u'.2 = y then (1 : ℂ) else 0) u u']
  simp only [mul_apply, Fintype.sum_prod_type]
  by_cases a : u.1 = u'.1 <;> by_cases b : u.2 = u'.2 <;> simp [one_apply, apply_ite star, ite_and, Prod.ext_iff, a, b, Ne.symm]⟩

theorem reads_apply (i v) (u : G.W × Y) : (reads.K i *ᵥ v) u = if u.2 = 0 then v (u.1, (Fintype.equivFin Y).symm i) else 0 := by
  by_cases e : u.2 = 0 <;> simp [reads, mulVec, dotProduct, Fintype.sum_prod_type, ite_and, Prod.ext_iff, e]

/-- Puts the register into the first state of the program. -/
def start : Instr G.W := ⟨Fintype.card G.W, fun i => of fun w w' => if w' = (Fintype.equivFin _).symm i then G.init.1 w else 0, by
  ext u u'
  rw [Matrix.sum_apply, (Fintype.equivFin G.W).symm.sum_comp fun y => ((of fun w w' => if w' = y then G.init.1 w else 0)ᴴ *
    of fun w w' => if w' = y then G.init.1 w else 0) u u']
  have : ∑ w, star (G.init.1 w) * G.init.1 w = 1 := by
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, G.init.2, Complex.ofReal_one]
  by_cases e : u = u' <;> simp [mul_apply, one_apply, apply_ite star, e, ← this]⟩

/-- The input that a query reads, and what it does when the answer is `y`. -/
def input (j : Query (fun _ : X => Y) G) (w : G.W) : X := (j.at' w).getD (Classical.arbitrary X)
def given (j : Query (fun _ : X => Y) G) (y : Y) : Equiv.Perm G.W := j.σ fun _ => y

theorem given_eq (j : Query (fun _ : X => Y) G) (H : X → Y) (w) : given j (H (input j w)) w = j.σ H w :=
  j.reads _ _ w fun q h => by simp [input, h]

/-- Applies the query for the answer that the register holds, and negates the answer. -/
def circuit (j : Query (fun _ : X => Y) G) : Equiv.Perm (G.W × Y) :=
  (Equiv.prodComm ..).trans ((Equiv.prodShear (Equiv.neg Y) (given j)).trans (Equiv.prodComm ..))

def steps : Dice (Op (fun _ : X => Y) G ⊕ X) (SumR OpR fun _ => Y) α → Alg X Y G.W α
  | .pure a => .pure a
  | .unif n k => .unif n fun i => steps (k i)
  | .query (.inl (.act I)) k => .query (.inl (first I)) fun i => steps (k i)
  | .query (.inl (.query j)) k => .query (.inr (input j)) fun _ => .query (.inl (moves (circuit j))) fun _ => .query (.inr (input j)) fun _ => steps (k ())
  | .query (.inr x) k => .query (.inr fun _ => x) fun _ => .query (.inl reads) fun i => steps (k ((Fintype.equivFin Y).symm i))

/-- The program as an algorithm. -/
def algorithm (d : Dice (Op (fun _ : X => Y) G ⊕ X) (SumR OpR fun _ => Y) α) : Alg X Y G.W α := .query (.inl (first start)) fun _ => steps d

theorem algorithm_cost {d : Dice (Op (fun _ : X => Y) G ⊕ X) (SumR OpR fun _ => Y) α} {q} (h : (dice d).Cost (weight 2 fun _ => 1) q) :
    (dice (algorithm d)).Cost queries q := by
  refine cost_query.2 ⟨Nat.zero_le _, fun _ => ?_⟩
  change (dice (steps d)).Cost queries q
  induction d generalizing q with
  | pure a => exact .pure _ _
  | unif n k ih => exact .sample _ _ _ fun i => ih i (cost_sample.1 h i)
  | query x k ih =>
    obtain ⟨a, h⟩ := cost_query.1 h
    obtain (I | j) | x := x
    · exact cost_query.2 ⟨a, fun i => ih i (h i)⟩
    · exact cost_query.2 ⟨one_le_two.trans a, fun _ => cost_query.2 ⟨Nat.zero_le _, fun _ => cost_query.2 ⟨(Nat.le_sub_of_add_le (show 1 + 1 ≤ q from a) :), fun _ => ih () (h ())⟩⟩⟩
    · exact cost_query.2 ⟨a, fun _ => cost_query.2 ⟨Nat.zero_le _, fun _ => ih _ (h _)⟩⟩

theorem mass_steps (H : X → Y) (E : α → Prop) (d : Dice (Op (fun _ : X => Y) G ⊕ X) (SumR OpR fun _ => Y) α) (ψ : Ket G.W) :
    ENNReal.ofReal (mass id (adds H) E (steps d) (empty ψ.1)) = Ex (((dice d).sim (step Comp.ask) ψ).eval H) fun o => if E o.1 then 1 else 0 := by
  have nil (d : Alg X Y G.W α) : mass id (adds H) E d 0 = 0 := by simpa using mass_smul id (adds H) E d 0 0
  induction d generalizing ψ with
  | pure a =>
    have : ∑ u : G.W × Y, ‖empty ψ.1 u‖ ^ 2 = 1 := by simpa [empty, Fintype.sum_prod_type, apply_ite] using ψ.2
    by_cases h : E a <;> simp [steps, mass, dice, Comp.sim, Comp.eval, Ex_pure, this, h]
  | unif n k ih =>
    change _ = Ex (PMF.bind _ fun j => ((dice (k j)).sim (step Comp.ask) ψ).eval H) _
    simp only [Ex_bind, ← ih]
    rw [Ex, tsum_fintype, steps, mass, ofReal_div_of_pos (by positivity), ofReal_sum_of_nonneg fun _ _ => mass_nonneg .., div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, PMF.uniformOfFintype_apply, Fintype.card_fin, ← ofReal_natCast, Nat.cast_succ]
  | query x k ih =>
    obtain (I | j) | x := x
    · change _ = Ex (PMF.bind (I.born ψ) fun o => ((dice (k o.1)).sim (step Comp.ask) o.2).eval H) _
      simp only [Ex_bind, ← ih, steps, mass, id, first_empty]
      exact sum_eq_born I ψ (V := fun i v => mass id (adds H) E (steps (k i)) (empty v)) (fun _ _ => mass_nonneg ..) fun i r v => by
        rw [← mass_smul]; congr; funext u; simp [empty]
    · rw [dice, Comp.sim, eval_bind, eval_query, PMF.pure_bind, ← ih]
      simp only [steps, mass, id]
      erw [Fin.sum_univ_one]
      congr; funext ⟨w, y⟩
      obtain ⟨w, rfl⟩ := (j.σ H).surjective w
      have same (H' w) : input j (j.σ H' w) = input j w := by simp only [input, j.keeps]
      have back (z w) : input j ((given j z).symm w) = input j w := by rw [← same fun _ => z]; exact congrArg _ ((given j z).apply_symm_apply w)
      rw [adds_apply]; erw [moves_apply, adds_apply]
      simp only [empty, Ket.perm, Equiv.symm_apply_apply, same]
      change (if -(y - _) - H (input j ((given j (-(y - _))).symm (j.σ H w))) = 0 then ψ.1 ((given j (-(y - _))).symm (j.σ H w)) else 0) = _
      rw [back, same]
      by_cases e : y = 0
      · simp [e, ← given_eq]
      · simp [e]
    · change _ = Ex (((dice (k (H x))).sim (step Comp.ask) ψ).eval H) _
      rw [← ih]
      simp only [steps, mass, id]
      erw [sum_eq_single (Fintype.equivFin Y (H x)) (fun i _ ne => ?_) fun h => (h (mem_univ _)).elim]
      · congr; simp
        funext u; erw [reads_apply, adds_apply]; simp [empty]
      · refine Eq.trans (congrArg _ (funext fun u => ?_)) (nil _)
        have : (Fintype.equivFin Y).symm i - H x ≠ 0 := fun e => ne (by rw [← sub_eq_zero.1 e]; simp)
        erw [reads_apply, adds_apply]; simp [empty, this]

/-- The algorithm has the probabilities of the program, for each oracle `H`. -/
theorem pr_algorithm (H : X → Y) (E : α → Prop) (d : Dice (Op (fun _ : X => Y) G ⊕ X) (SumR OpR fun _ => Y) α) :
    Pr ((den Comp.ask (prog (algorithm d))).eval H) E = Pr ((den Comp.ask (dice d)).eval H) E := by
  have den {M : Reg X} (c : Quantum.Prog (fun _ => Y) M X (fun _ => Y) α) :
      Pr ((den Comp.ask c).eval H) E = Ex ((c.sim (step Comp.ask) M.init).eval H) fun o => if E o.1 then 1 else 0 := by
    change Pr (Comp.eval _ (Comp.bind _ _)) _ = _
    simp only [Pr_eq_Ex, eval_bind, Ex_bind, Function.comp, Comp.eval, Ex_pure]
  rw [den, den, ← mass_steps]
  refine (mass_eq (M := reg X Y G.W) (O := adds H) (L := id) (fun I => I.sum) (fun a => Acts.query _ fun w w' => rfl) E _ _).symm.trans (congrArg _ ?_)
  have e : (reg X Y G.W).init.1 = empty (Pi.single default 1) := funext fun u => by by_cases a : u.2 = 0 <;> simp [reg, empty, Prod.ext_iff, Pi.single_apply, a]
  change ∑ i, mass id (adds H) E (steps d) ((first start).K i *ᵥ (reg X Y G.W).init.1) = _
  rw [e]
  simp only [first_empty]
  erw [sum_eq_single (Fintype.equivFin G.W default) (fun i _ ne => ?_) fun h => (h (mem_univ _)).elim]
  · congr; funext w; simp [start]
  · have : start.K i *ᵥ Pi.single default 1 = (0 : G.W → ℂ) := funext fun w => by
      simp [start, show default ≠ (Fintype.equivFin G.W).symm i from fun e => ne (by simp [e])]
    rw [this, show empty 0 = (0 : G.W × Y → ℂ) from funext fun _ => by simp [empty]]
    simpa using mass_smul id (adds H) E (steps d) 0 0

/-- One-way to hiding for a hidden set, for all quantum programs with dice. A quantum query counts twice in `q`. -/
theorem one_way_to_hiding_all [Fintype α] {Ω Z : Type} [Fintype Ω] [Fintype Z] (μ : OracleKit.Dist Ω) (z : Ω → Z)
    (d : Z → Dice (Op (fun _ : X => Y) G ⊕ X) (SumR OpR fun _ => Y) α) (HL : Ω → X → Y) (HR : Z → X → Y) (S : Ω → Finset X)
    (agree : ∀ ω, ∀ x ∉ S ω, HL ω x = HR (z ω) x) {e : ℝ} (e0 : 0 ≤ e) (hid : ∀ a x, μ.pr (fun ω => z ω = a ∧ x ∈ S ω) ≤ e * μ.pr (z · = a))
    {q : ℕ} (hq : ∀ a, (dice (d a)).Cost (weight 2 fun _ => 1) q) (win : Ω → α → Prop) :
    |(μ.mean fun ω => (Pr ((den Comp.ask (dice (d (z ω)))).eval (HL ω)) (win ω)).toReal) -
      μ.mean fun ω => (Pr ((den Comp.ask (dice (d (z ω)))).eval (HR (z ω))) (win ω)).toReal| ≤ 2 * q * √e := by
  simpa only [pr_algorithm] using one_way_to_hiding μ z (fun a => algorithm (d a)) HL HR S agree e0 hid (fun a => algorithm_cost (hq a)) win

/-- The collision bound for all quantum programs of note 000005. A quantum query counts twice in `q`. -/
theorem collision_all {Dg : Type} {dig : Y → Dg} {p : ℝ} (flat : Flat dig p) (p0 : 0 ≤ p) (c : Quantum.Prog (fun _ => Y) G X (fun _ => Y) (X × X))
    {q : ℕ} (hq : c.Cost (weight 2 fun _ => 1) q) :
    (rom (unif _) (collides dig (den Comp.ask c)) true).toReal ≤ 8 / 3 * (q + 2) ^ 3 * p + 4 / Fintype.card Y := by
  have e {M : Reg X} (c : Quantum.Prog (fun _ => Y) M X (fun _ => Y) (X × X)) : rom (unif _) (collides dig (den Comp.ask c)) true =
      Ex (table (unif _)) fun H => Pr ((den Comp.ask c).eval H) fun o => o.1 ≠ o.2 ∧ dig (H o.1) = dig (H o.2) := by
    simp only [rom_eq_table, collides, true_eq_Ex, Ex_bind, eval_bind, Comp.eval, Ex_pure, Pr_eq_Ex, decide_eq_true_eq]
    congr!
  have r (H) (c : Quantum.Prog (fun _ => Y) G X (fun _ => Y) (X × X)) (E) : Pr ((den Comp.ask c).eval H) E =
      Ex (c.run (fun x ψ => (step Comp.ask x ψ).eval H) G.init) fun o => if E o.1 then 1 else 0 := by
    change Pr (Comp.eval _ (Comp.bind _ _)) _ = _
    simp only [Pr_eq_Ex, eval_bind, Ex_bind, Function.comp, Comp.eval, Ex_pure, eval_sim]
  obtain ⟨d, hd, le⟩ := exists_fix_seen (table (unif fun _ : X => Y)) (fun _ => ()) (fun H x ψ => (step Comp.ask x ψ).eval H) (fun _ => G.init)
    (g := fun H (o : (X × X) × _) => if o.1.1 ≠ o.1.2 ∧ dig (H o.1.1) = dig (H o.1.2) then 1 else 0) (fun _ _ => by split <;> simp) fun _ => c
  refine le_trans (toReal_mono (PMF.apply_ne_top _ _) ?_) (collision flat p0 (algorithm (d ())) (algorithm_cost ((hd ()).cost hq)))
  rw [e, e]
  simp only [pr_algorithm, r]
  convert le

end Games.N000012.Kit
