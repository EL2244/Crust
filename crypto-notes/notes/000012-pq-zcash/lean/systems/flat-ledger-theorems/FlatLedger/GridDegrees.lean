import FlatLedger.PaymentProofDefs
/-! Degrees, the grid sum, reading at theta. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace FlatLedger.PaymentProof
open TapeTheorems

section
variable {K : Type} [Field K] {n m : ℕ} {f g : K → K}
/-- f is a polynomial function of degree at most n. -/
def PD (n : ℕ) (f : K → K) : Prop := ∃ p : K[X], p.natDegree ≤ n ∧ ∀ a, p.eval a = f a
theorem PD.const (c : K) : PD n fun _ => c := ⟨C c, by simp, by simp⟩
theorem PD.mono (h : PD n f) (hm : n ≤ m) : PD m f := let ⟨p, d, e⟩ := h; ⟨p, d.trans hm, e⟩
theorem PD.congr (h : PD n f) (e : ∀ a, f a = g a) : PD n g := funext e ▸ h
theorem PD.add (h : PD n f) (h' : PD n g) : PD n fun a => f a + g a :=
  let ⟨p, d, e⟩ := h; let ⟨p', d', e'⟩ := h'
  ⟨p + p', (natDegree_add_le _ _).trans (max_le d d'), fun a => by simp [e, e']⟩
theorem PD.mul (h : PD n f) (h' : PD m g) : PD (n + m) fun a => f a * g a :=
  let ⟨p, d, e⟩ := h; let ⟨p', d', e'⟩ := h'
  ⟨p * p', natDegree_mul_le.trans (add_le_add d d'), fun a => by simp [e, e']⟩
theorem PD.cmul (c : K) (h : PD n f) : PD n fun a => c * f a := ((PD.const (n := 0) c).mul h).mono (by omega)
theorem PD.mulc (c : K) (h : PD n f) : PD n fun a => f a * c := h.mul (PD.const (n := 0) c)
theorem PD.pow (e : ℕ) : PD e fun a : K => a ^ e := ⟨X ^ e, by simp, by simp⟩
theorem PD.sum {ι : Type} (s : Finset ι) {f : ι → K → K} (h : ∀ i ∈ s, PD n (f i)) : PD n fun a => ∑ i ∈ s, f i a := by
  choose! p d e using h
  exact ⟨∑ i ∈ s, p i, natDegree_sum_le_of_forall_le _ _ d, fun a => by
    rw [eval_finset_sum]; exact sum_congr rfl fun i hi => e i hi a⟩
theorem PD.mv {σ : Type} {p : MvPolynomial σ K} (hp : p.totalDegree ≤ m) {f : K → σ → K} (h : ∀ v, PD n fun a => f a v) :
    PD (m * n) fun a => MvPolynomial.eval (f a) p := by
  choose q d e using h
  refine ⟨MvPolynomial.aeval q p, MvPolynomial.aeval_natDegree_le p hp q d, fun a => ?_⟩
  rw [← coe_aeval_eq_eval, ← AlgHom.coe_toRingHom]
  change (Polynomial.aeval a) (MvPolynomial.aeval q p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  simp [e, MvPolynomial.aeval_eq_eval]
end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Fintype K]
theorem br_spec {θ : K} (h : (minpoly k θ).natDegree = Module.finrank k K) (y : K) :
    (br k θ y).degree < (Module.finrank k K : ℕ) ∧ aeval θ (br k θ y) = y := by
  haveI : Module.Finite k K := Module.Finite.of_finite
  have top := (Field.primitive_element_iff_minpoly_natDegree_eq k θ).2 h
  have hi : IsIntegral k θ := Algebra.IsIntegral.isIntegral θ
  have ex : ∃ p : k[X], p.degree < (Module.finrank k K : ℕ) ∧ aeval θ p = y := by
    have : y ∈ (IntermediateField.adjoin k {θ}).toSubalgebra := by rw [top]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    refine ⟨p %ₘ minpoly k θ, ?_, ?_⟩
    · rw [← h, ← degree_eq_natDegree (minpoly.ne_zero hi)]; exact degree_modByMonic_lt _ (minpoly.monic hi)
    · rw [minpoly.aeval_modByMonic_minpoly]; exact hp
  rw [br, dif_pos ex]; exact ex.choose_spec
end

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

theorem L_pd {i : Fin 3} {a : K} (h : a ∈ P.D i) : PD (#(P.D i) - 1) (P.L i a) :=
  ⟨_, (Lagrange.natDegree_basis (Set.injOn_id _) h).le, fun _ => rfl⟩
theorem L_grid {i : Fin 3} {a b : K} (ha : a ∈ P.D i) (hb : b ∈ P.D i) : P.L i a b = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) ha
  · exact Lagrange.eval_basis_of_ne (v := id) h hb
theorem prod_off (s : Finset (Fin 3)) (a z : Pt K) {i : Fin 3} (h : i ∉ s) (r : K) :
    ∏ i' ∈ s, P.L i' (a i') (Function.update z i r i') = ∏ i' ∈ s, P.L i' (a i') (z i') :=
  prod_congr rfl fun i' h' => by rw [Function.update_of_ne (ne_of_mem_of_not_mem h' h)]
theorem prod_pd (s : Finset (Fin 3)) (a z : Pt K) (i : Fin 3) (ha : a i ∈ P.D i) :
    PD (#(P.D i) - 1) fun r => ∏ i' ∈ s, P.L i' (a i') (Function.update z i r i') := by
  by_cases h : i ∈ s
  · refine ((P.L_pd ha).mulc (∏ i' ∈ s.erase i, P.L i' (a i') (z i'))).congr fun r => ?_
    rw [← mul_prod_erase s _ h, Function.update_self, P.prod_off _ _ _ (notMem_erase i s)]
  · exact (PD.const _).congr fun r => (P.prod_off s a z h r).symm
theorem mem_cells {a : Pt K} : a ∈ P.cells ↔ (∀ i, a i ∈ P.D i) ∧ a 2 ≠ P.ν := by simp [cells]
theorem interp_pd (T : Pt K → K) (z : Pt K) (i : Fin 3) :
    PD (#(P.D i) - 1) fun r => P.interp T (Function.update z i r) :=
  PD.sum _ fun a ha => (P.prod_pd univ a z i ((P.mem_cells.1 ha).1 i)).cmul _
theorem w_pd (W : P.Tab) (z : Pt K) (i : Fin 3) (j) : PD (#(P.D i) - 1) fun r => P.w W (Function.update z i r) j := by
  refine (P.interp_pd _ z i).add (PD.mulc _ ?_)
  by_cases h : i = 2
  · subst h; exact (P.L_pd P.hν).congr fun r => by rw [Function.update_self]
  · exact (PD.const _).congr fun r => by rw [Function.update_of_ne (Ne.symm h)]
theorem pow_pd (z : Pt K) (i i' : Fin 3) (e : ℕ) : PD e fun r => Function.update z i r i' ^ e := by
  by_cases h : i' = i
  · subst h; exact (PD.pow e).congr fun r => by rw [Function.update_self]
  · exact (PD.const _).congr fun r => by rw [Function.update_of_ne h]
theorem w0_pd (W : P.Tab) (z : Pt K) (i : Fin 3) (j) : PD 5 fun r => P.w0 W (Function.update z i r) j :=
  (PD.const _).add (PD.sum _ fun e _ => ((pow_pd z i e.1 _).mono (by omega)).mulc _)
theorem Ψ_pd (W : P.Tab) (z : Pt K) (i : Fin 3) :
    PD (P.d i) fun r => P.Ψ (Function.update z i r) (P.w0 W (Function.update z i r)) := by
  have := P.D3 i
  refine PD.sum _ fun i' _ => ?_
  by_cases h : i' = i
  · subst h
    refine (PD.cmul (P.Λ i' z) (PD.sum (range (#(P.D i') - 1)) fun e he => ((pow_pd z i' i' (5 * e)).mul (P.w0_pd W z i' (P.rg i' e))).mono
      (by have := mem_range.1 he; unfold d; omega))).congr fun r => ?_
    rw [Λ, Λ, P.prod_off _ _ _ (notMem_erase _ _)]
  · refine ((P.prod_pd _ P.o z i (P.ho i)).mul (PD.sum (n := 5) _ fun e _ => ?_)).mono (by unfold d; omega)
    exact ((P.w0_pd W z i _).cmul (z i' ^ (5 * e))).congr fun r => by rw [Function.update_of_ne h]
/-- Phi has degree at most d_i in Z_i, for any rows. -/
theorem Φ_pd (X u) (W : P.Tab) (z : Pt K) (i : Fin 3) : PD (P.d i) fun r => P.Φ X u W (Function.update z i r) := by
  refine PD.add (PD.sum _ fun s _ => ((P.interp_pd _ z i).mul (PD.mv (n := #(P.D i) - 1) (P.sym_deg s) ?_)).mono
    (by unfold d; omega)) (P.Ψ_pd W z i)
  rintro (j | j)
  exacts [P.w_pd W z i j, P.interp_pd _ z i]
theorem T2_pd (X u W) (a b : K) : PD (P.d 2) (P.T2 X u W a b) :=
  (P.Φ_pd X u W ![a, b, 0] 2).congr fun r => congrArg _ (by funext i; fin_cases i <;> simp)
theorem T1_pd (X u W) (a : K) : PD (P.d 1) (P.T1 X u W a) := PD.sum _ fun c _ =>
  (P.Φ_pd X u W ![a, 0, c] 1).congr fun r => congrArg _ (by funext i; fin_cases i <;> simp)
theorem T0_pd (X u W) : PD (P.d 0) (P.T0 X u W) := PD.sum _ fun b _ => PD.sum _ fun c _ =>
  (P.Φ_pd X u W ![0, b, c] 0).congr fun r => congrArg _ (by funext i; fin_cases i <;> simp)

theorem grid_sum (f : Pt K → K) :
    ∑ a ∈ P.D 0, ∑ b ∈ P.D 1, ∑ c ∈ P.D 2, f ![a, b, c] = ∑ z ∈ Fintype.piFinset P.D, f z := by
  simp only [← sum_product']
  refine sum_nbij' (fun x => ![x.1, x.2.1, x.2.2]) (fun z => (z 0, z 1, z 2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_product] at hx
    exact Fintype.mem_piFinset.2 fun i => by fin_cases i <;> simp [hx]
  · intro z hz
    simp [Fintype.mem_piFinset.1 hz]
  · intro x _; simp
  · intro z _; funext i; fin_cases i <;> simp
  · intro x _; rfl
theorem interp_grid (T : Pt K → K) {z : Pt K} (hz : ∀ i, z i ∈ P.D i) : P.interp T z = if z ∈ P.cells then T z else 0 := by
  rw [← sum_ite_eq' P.cells z T]
  refine sum_congr rfl fun a ha => ?_
  rw [prod_congr rfl fun i _ => P.L_grid ((P.mem_cells.1 ha).1 i) (hz i), prod_ite_zero]
  simp [funext_iff]
/-- The sum of Psi over the grid; it reads neither the coins nor the instance. -/
noncomputable def pad (W : P.Tab) : K := ∑ z ∈ Fintype.piFinset P.D, P.Ψ z (P.w0 W z)
theorem total (X u) (W : P.Tab) :
    ∑ a ∈ P.D 0, P.T0 X u W a = ∑ ι, P.lam u ι * P.lhs X (fun a => W (.inl (.inl a))) ι + P.pad W := by
  unfold T0 T1 T2
  rw [P.grid_sum]
  simp only [Φ, sum_add_distrib, pad]
  congr 1
  have : ∀ z ∈ Fintype.piFinset P.D, P.gate X u z (P.w W z) = if z 2 ≠ P.ν then ∑ ι, P.lam u ι * ∑ s, P.Γ X ι z s *
      MvPolynomial.eval (Sum.elim (fun j => algebraMap k K (W (.inl (.inl z)) j)) (P.c z)) (P.sym s) else 0 := by
    intro z hz
    have hz := Fintype.mem_piFinset.1 hz
    by_cases h : z 2 ≠ P.ν
    · have hc := P.mem_cells.2 ⟨hz, h⟩
      have e : P.w W z = fun j => algebraMap k K (W (.inl (.inl z)) j) := funext fun j => by
        rw [w, P.interp_grid _ hz, if_pos hc, P.L_grid P.hν (hz 2), if_neg (Ne.symm h), zero_mul, add_zero]
      simp only [gate, e, P.interp_grid _ hz, if_pos hc, if_pos h, sum_mul, mul_sum, mul_assoc]
      exact sum_comm
    · have hc : z ∉ P.cells := fun c => h (P.mem_cells.1 c).2
      simp only [gate, P.interp_grid (fun a => ∑ ι, P.lam u ι * P.Γ X ι a _) hz, if_neg hc, if_neg h, zero_mul, sum_const_zero]
  rw [sum_congr rfl this, ← sum_filter, sum_comm]
  exact sum_congr rfl fun ι _ => by rw [lhs, mul_sum]; rfl

theorem co_spec {p : k[X]} (h : p.degree < P.k0) : ∑ j, P.co p j • P.xb j = p := by
  have hc : ∀ i, IsUnit (P.xb i).leadingCoeff := fun i => (leadingCoeff_ne_zero.2 (P.xb.ne_zero i)).isUnit
  have m : p ∈ Submodule.span k ((P.xb.basis hc) '' Set.Iio P.k0) := by
    rw [show (P.xb.basis hc : ℕ → k[X]) = P.xb from funext (P.xb.basis_eq_self hc), P.xb.span_degreeLT fun i _ => hc i]
    exact mem_degreeLT.2 h
  rw [Module.Basis.mem_span_image] at m
  conv_rhs => rw [← (P.xb.basis hc).linearCombination_repr p, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (s := range P.k0) (fun i hi => mem_range.2 (m hi)) _ (by simp)]
  rw [← Fin.sum_univ_eq_sum_range fun j => (P.xb.basis hc).repr p j • P.xb.basis hc j]
  simp [co]
theorem coef_sum (W : P.Tab) (r : Pt K) (ξ : K) (j) :
    ∑ row, P.coef r ξ row * algebraMap k K (W row j) = P.w W r j + ξ * P.w0 W r j := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, coef, w, w0, wide, interp, ite_mul, zero_mul,
    mul_add, mul_sum, mul_assoc]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  congr 2
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem mult_deg {θ : K} (h : (minpoly k θ).natDegree = Module.finrank k K) (r : Pt K) (ξ : K) (i) :
    (P.mult r θ ξ i).natDegree ≤ Module.finrank k K * P.μ := by
  cases i with
  | none => rw [mult, P.R.io_deg, h, mul_comm]
  | some i =>
    refine natDegree_sum_le_of_forall_le _ _ fun c _ => natDegree_mul_le.trans ?_
    haveI : Module.Finite k K := Module.Finite.of_finite
    have f0 : 0 < Module.finrank k K := Module.finrank_pos
    have : (br k θ (P.γ r ξ (i, c))).natDegree + 1 ≤ Module.finrank k K := by
      rcases (PolyMultLevels.deg_lt_iff _ _).1 (br_spec h (P.γ r ξ (i, c))).1 with z | z
      · rw [z, natDegree_zero]; exact f0
      · exact z
    have := Nat.mul_le_mul_left P.μ this
    have := P.R.du_deg c
    rw [P.R.io_deg, mul_comm _ P.μ]
    linarith
/-- The true z. -/
noncomputable def zz (r : Pt K) (θ ξ : K) (φ : P.Tup) : B[X] := ∑ i, P.mult r θ ξ i * φ i
theorem zz_deg {θ : K} (h : (minpoly k θ).natDegree = Module.finrank k K) (r ξ) {φ : P.Tup} (d : ∀ i, (φ i).degree < P.kk) :
    (P.zz r θ ξ φ).degree < (P.kk + Module.finrank k K * P.μ : ℕ) :=
  PolyMultLevels.deg_sum_lt _ fun i _ => PolyMultLevels.deg_mul_lt (P.mult_deg h r ξ i) (d i) le_rfl
/-- rd of the true z, at theta. -/
theorem read {θ : K} (h : (minpoly k θ).natDegree = Module.finrank k K) (r ξ) {φ : P.Tup} (d : ∀ i, (φ i).degree < P.kk) :
    aeval θ (P.R.rd (P.zz r θ ξ φ)) = P.valAt θ fun j => P.w (P.tab φ) r j + ξ * P.w0 (P.tab φ) r j := by
  have e : ∀ i c, aeval θ (P.R.rd (P.R.du c * P.R.io (br k θ (P.γ r ξ (i, c))) * φ (some i))) =
      ∑ j, P.γ r ξ (i, c) * algebraMap k K (P.co (P.R.comp c (φ (some i))) j) * aeval θ (P.xb j) := fun i c => by
    rw [mul_comm (P.R.du c), mul_assoc, P.R.rd_io, P.R.rd_du, map_mul, (br_spec h _).2]
    conv_lhs => rw [← P.co_spec (P.R.comp_deg c _ _ (d (some i)))]
    simp only [map_sum, map_smul, mul_sum, Algebra.smul_def, mul_assoc, map_mul, AlgHom.commutes]
  simp only [zz, Fintype.sum_option, mult, map_add, P.R.rd_io, map_mul, minpoly.aeval, zero_mul, zero_add, sum_mul, map_sum, e,
    valAt, ← coef_sum]
  rw [← Fintype.sum_prod_type', sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [γ, sum_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun row _ => ?_
  unfold tab
  cases P.loc row with
  | none => simp
  | some ic => simp [ite_mul]
end Par
end FlatLedger.PaymentProof
