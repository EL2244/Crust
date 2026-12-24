import Sylvanite.Spec.Quantum
import Games.Layer.Coins
import Games.Layer.Table
/-! The Born rule of note 000005 against branches that are not normalised, and its query against a fixed function. -/
open Sylvanite Sylvanite.Quantum ENNReal Matrix
namespace Games
variable {W : Type} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
theorem smul_normalize (φ : W → ℂ) (ψ : Ket W) : φ = ((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ) • (Quantum.normalize φ ψ).1 := by
  funext w
  by_cases h : ∑ w, ‖φ w‖ ^ 2 = 0
  · simpa [h] using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 h w (Finset.mem_univ w)
  · have : ((√(∑ w, ‖φ w‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (by positivity)]; exact h
    have e : Quantum.normalize φ ψ = _ := dif_neg h
    rw [e]
    exact (mul_div_cancel₀ _ this).symm

/-- A sum of quadratic quantities over the branches is their mean under the Born rule. -/
theorem sum_eq_born (I : Instr W) (ψ : Ket W) {V : Fin I.n → (W → ℂ) → ℝ} (h0 : ∀ i v, 0 ≤ V i v)
    (h2 : ∀ i (r : ℝ) v, V i ((r : ℂ) • v) = r ^ 2 * V i v) :
    ENNReal.ofReal (∑ i, V i (I.K i *ᵥ ψ.1)) = Ex (I.born ψ) fun o => ENNReal.ofReal (V o.1 o.2.1) := by
  rw [Instr.born, Ex_map, Ex, tsum_fintype, ofReal_sum_of_nonneg fun _ _ => h0 ..]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PMF.ofFintype_apply, ← ofReal_mul (by positivity)]
  conv_lhs => rw [smul_normalize (I.K i *ᵥ ψ.1) ψ, h2, Real.sq_sqrt (by positivity)]

/-- A unitary as an instrument with one outcome. -/
def unitary (U : Matrix W W ℂ) (h : Uᴴ * U = 1) : Instr W := ⟨1, fun _ => U, by simpa using h⟩

/-- A fair die as an instrument that leaves the state alone. -/
noncomputable def die (n : ℕ) : Instr W := ⟨n + 1, fun _ => (((√(n + 1))⁻¹ : ℝ) : ℂ) • 1, by
  have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have e : (((√(n + 1))⁻¹ : ℝ) : ℂ) * ((√(n + 1))⁻¹ : ℝ) = ((n : ℂ) + 1)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  simp only [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, one_mul, Complex.star_def, Complex.conj_ofReal, e,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  push_cast
  rw [mul_inv_cancel₀ this, one_smul]⟩

/-- The instrument that puts the register into the basis state `t`. -/
noncomputable def reset (t : W) : Instr W := ⟨Fintype.card W, fun i => single t ((Fintype.equivFin W).symm i) 1, by
  rw [(Fintype.equivFin W).symm.sum_comp fun w => (single t w (1 : ℂ))ᴴ * single t w 1]
  simp only [conjTranspose_single, single_mul_single_same, star_one, one_mul]
  exact sum_single_one⟩

variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Nonempty (R q)]

theorem eval_readAll (H : ∀ q, R q) (l : List Q) : ∃ H', (readAll Comp.ask l).eval H = PMF.pure H' ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, nofun⟩
  | cons q l ih =>
    obtain ⟨H', e, h⟩ := ih
    refine ⟨Function.update H' q (H q), ?_, fun x hx => ?_⟩
    · change ((readAll Comp.ask l).bind _).eval H = _
      rw [eval_bind, e, PMF.pure_bind]; rfl
    · by_cases c : x = q
      · subst c; simp
      · rw [Function.update_of_ne c]; exact h x (by simpa [c] using hx)

/-- Against the function `H`, a superposition query permutes the basis by `σ H`. -/
theorem eval_query {M : Reg Q} (H : ∀ q, R q) (q : Query R M) (ψ : Ket M.W) :
    (step (Y := Q) (RY := R) Comp.ask (.inl (.query q)) ψ).eval H = PMF.pure ((), ψ.perm (q.σ H)) := by
  obtain ⟨H', e, h⟩ := eval_readAll H M.D.toList
  change ((readAll Comp.ask M.D.toList).bind _).eval H = _
  rw [eval_bind, e, PMF.pure_bind, show q.σ H = q.σ H' from Equiv.ext fun w => q.reads _ _ w fun x hx =>
    (h x (Finset.mem_toList.2 (q.dom w x hx))).symm]
  rfl

/-- Against the function `H`, the program `c` applies `U` to the register. -/
def Acts {M : Reg Q} (H : ∀ q, R q) (c : Prog R M Q R Unit) (U : Matrix M.W M.W ℂ) : Prop :=
  ∀ ψ : Ket M.W, ∃ ψ' : Ket M.W, ψ'.1 = U *ᵥ ψ.1 ∧ (c.sim (step Comp.ask) ψ).eval H = PMF.pure ((), ψ')

variable {M : Reg Q} {H : ∀ q, R q}

theorem Acts.skip : Acts (M := M) H (.pure ()) 1 := fun ψ => ⟨ψ, (one_mulVec _).symm, rfl⟩

theorem Acts.seq {c c' U U'} (h : Acts (M := M) H c U) (h' : Acts H c' U') : Acts H (c.bind fun _ => c') (U' * U) := fun ψ => by
  obtain ⟨φ, e, r⟩ := h ψ
  obtain ⟨φ', e', r'⟩ := h' φ
  exact ⟨φ', by rw [e', e, mulVec_mulVec], by rw [sim_bind, eval_bind, r, PMF.pure_bind, r']⟩

theorem Acts.query (q : Query R M) {U} (hU : ∀ w w', U w w' = if w = q.σ H w' then 1 else 0) :
    Acts H (.query (.inl (.query q)) .pure) U := fun ψ =>
  ⟨ψ.perm (q.σ H), funext fun w => by simp [Ket.perm, mulVec, dotProduct, hU, ← Equiv.symm_apply_eq],
    by rw [Comp.sim, eval_bind, eval_query, PMF.pure_bind]; rfl⟩

theorem Acts.unitary {U : Matrix M.W M.W ℂ} (h : Uᴴ * U = 1) :
    Acts H (.query (.inl (.act (unitary U h))) fun _ => .pure ()) U := fun ψ => by
  have n : ∑ w, ‖(U *ᵥ ψ.1) w‖ ^ 2 = 1 := (Fin.sum_univ_one _).symm.trans (((Games.unitary U h).sum_sq ψ.1).trans ψ.2)
  refine ⟨Quantum.normalize (U *ᵥ ψ.1) ψ, by simpa [n] using (smul_normalize (U *ᵥ ψ.1) ψ).symm, ?_⟩
  change ((Games.unitary U h).born ψ).bind _ = _
  rw [Instr.born, PMF.bind_map]
  exact PMF.bind_const _ (PMF.pure ((), Quantum.normalize (U *ᵥ ψ.1) ψ))

section algorithms
open Classical Finset
variable {A C α : Type} [Fintype A] [DecidableEq A]

/-- An algorithm rolls dice, applies instruments to its register `A` and makes calls `C` that act on the state. -/
abbrev Algorithm (A C : Type) [Fintype A] [DecidableEq A] := Dice (Instr A ⊕ C) (SumR (fun I => Fin I.n) fun _ => Unit)

/-- The squared length of the branches that end in `E`, when `K` acts as `L K` and the call `c` as `O c`. -/
noncomputable def mass (L : Matrix A A ℂ → Matrix W W ℂ) (O : C → Matrix W W ℂ) (E : α → Prop) : Algorithm A C α → (W → ℂ) → ℝ
  | .pure a, v => if E a then ∑ x, ‖v x‖ ^ 2 else 0
  | .unif n k, v => (∑ i, mass L O E (k i) v) / (n + 1)
  | .query (.inl I) k, v => ∑ i, mass L O E (k i) (L (I.K i) *ᵥ v)
  | .query (.inr q) k, v => mass L O E (k ()) (O q *ᵥ v)

omit [DecidableEq W] in
theorem mass_nonneg (L O) (E : α → Prop) (d : Algorithm A C α) (v : W → ℂ) : 0 ≤ mass L O E d v := by
  induction d generalizing v with
  | pure b => unfold mass; split <;> positivity
  | unif n k ih => exact div_nonneg (sum_nonneg fun _ _ => ih ..) (by positivity)
  | query q k ih => rcases q with I | q; exacts [sum_nonneg fun _ _ => ih .., ih ..]

omit [DecidableEq W] in
theorem mass_smul (L O) (E : α → Prop) (d : Algorithm A C α) (r : ℝ) (v : W → ℂ) :
    mass L O E d ((r : ℂ) • v) = r ^ 2 * mass L O E d v := by
  induction d generalizing v with
  | pure b => by_cases h : E b <;> simp [mass, mul_pow, mul_sum, h]
  | unif n k ih => simp only [mass, ih, ← mul_sum, mul_div_assoc]
  | query q k ih => rcases q with I | q <;> simp only [mass, mulVec_smul, ih, ← mul_sum]

variable {L : Matrix A A ℂ → Matrix M.W M.W ℂ} (hL : ∀ I : Instr A, ∑ i, (L (I.K i))ᴴ * L (I.K i) = 1)

/-- The algorithm as a quantum program on a register that holds `A`, its calls being answered by the programs `c q`. -/
noncomputable def beside (c : C → Prog R M Q R Unit) (d : Algorithm A C α) : Prog R M Q R α :=
  (dice d).subst fun | .inl I => .query (.inl (.act ⟨I.n, fun i => L (I.K i), hL I⟩)) .pure | .inr q => c q

theorem mass_eq {c : C → Prog R M Q R Unit} {O} (h : ∀ q, Acts H (c q) (O q)) (E : α → Prop) (d : Algorithm A C α) (ψ : Ket M.W) :
    ENNReal.ofReal (mass L O E d ψ.1) = Ex (((beside hL c d).sim (step Comp.ask) ψ).eval H) fun o => if E o.1 then 1 else 0 := by
  induction d generalizing ψ with
  | pure b => by_cases h : E b <;> simp [mass, beside, dice, Comp.subst, Comp.sim, Comp.eval, Ex_pure, ψ.2, h]
  | unif n k ih =>
    change _ = Ex (PMF.bind _ fun j => ((beside hL c (k j)).sim (step Comp.ask) ψ).eval H) _
    simp only [Ex_bind, ← ih]
    rw [Ex, tsum_fintype, mass, ofReal_div_of_pos (by positivity), ofReal_sum_of_nonneg fun _ _ => mass_nonneg .., div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm, PMF.uniformOfFintype_apply, Fintype.card_fin, ← ofReal_natCast, Nat.cast_succ]
  | query q k ih =>
    rcases q with I | q
    · change _ = Ex (PMF.bind (Instr.born ⟨I.n, fun i => L (I.K i), hL I⟩ ψ) fun o =>
        ((beside hL c (k o.1)).sim (step Comp.ask) o.2).eval H) _
      simp only [Ex_bind, ← ih]
      exact sum_eq_born ⟨I.n, fun i => L (I.K i), hL I⟩ ψ (V := fun j => mass L O E (k j)) (fun _ _ => mass_nonneg ..)
        fun _ _ _ => mass_smul ..
    · obtain ⟨ψ', e, r⟩ := h q ψ
      change _ = Ex ((((c q).bind fun u => beside hL c (k u)).sim (step Comp.ask) ψ).eval H) _
      rw [sim_bind, eval_bind, r, PMF.pure_bind, ← ih, e]; rfl

/-- The mean of `mass` over a uniform oracle is the probability in the model of note 000005. -/
theorem mean_mass {Ω : Type} [Fintype Ω] [Nonempty Ω] {c : C → Prog R M Q R Unit} {H : Ω → _} {O : Ω → C → _}
    (h : ∀ ω q, Acts (H ω) (c q) (O ω q))
    (E : Ω → α → Prop) (d : Algorithm A C α) : (∑ ω, mass L (O ω) (E ω) d M.init.1) / Fintype.card Ω =
      (Ex (PMF.uniformOfFintype Ω) fun ω => Pr ((den Comp.ask (beside hL c d)).eval (H ω)) (E ω)).toReal := by
  have : ∀ ω, Pr ((den Comp.ask (beside hL c d)).eval (H ω)) (E ω) = ENNReal.ofReal (mass L (O ω) (E ω) d M.init.1) := fun ω => by
    rw [mass_eq hL (h ω)]
    change Pr (Comp.eval _ (Comp.bind _ _)) _ = _
    simp only [Pr_eq_Ex, eval_bind, Ex_bind, Function.comp, Comp.eval, Ex_pure]
  simp only [Ex, tsum_fintype, this, PMF.uniformOfFintype_apply, ← mul_sum,
    ← ofReal_sum_of_nonneg fun _ _ => mass_nonneg ..]
  rw [toReal_mul, toReal_ofReal (sum_nonneg fun _ _ => mass_nonneg ..)]
  simp [div_eq_inv_mul]

end algorithms

/-- Orthonormal columns extend to a unitary. -/
theorem exists_unitary (J : Matrix W W ℂ) (s : Set W) (h : ∀ u ∈ s, ∀ u' ∈ s, (Jᴴ * J) u u' = (1 : Matrix W W ℂ) u u') :
    ∃ V : Matrix W W ℂ, Vᴴ * V = 1 ∧ ∀ u ∈ s, ∀ w, V w u = J w u := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℂ) (E := EuclideanSpace ℂ W) (ι := W) (by simp)
    (v := fun u => WithLp.toLp 2 fun w => J w u) (s := s) (by
      classical
      refine orthonormal_iff_ite.2 fun u u' => ?_
      simpa [PiLp.inner_apply, mul_apply, one_apply, mul_comm, Subtype.ext_iff] using h u u.2 u' u'.2)
  refine ⟨of fun w u => b u w, ?_, fun u hu w => by simp [hb u hu]⟩
  ext u u'
  simpa [PiLp.inner_apply, mul_apply, one_apply, mul_comm] using orthonormal_iff_ite.1 b.orthonormal u u'

end Games
