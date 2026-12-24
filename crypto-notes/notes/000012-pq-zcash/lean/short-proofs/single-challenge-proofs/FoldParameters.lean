import Mathlib
import ExtractionTheorem
import PrimeFieldFacts
/-! The scheme of Theorem D5 at the page's parameters: p = 1019, 14 scalar folds, the code with 3 ones among 20 bits,
the two norms, and the two-field variant's check ring. -/
open Finset Polynomial
namespace FoldParameters
noncomputable abbrev Φ : ℤ[X] := cyclotomic 1019 ℤ
abbrev O := AdjoinRoot Φ
noncomputable abbrev ζ : O := AdjoinRoot.root Φ
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (1019 : ℕ))
lemma hω : IsPrimitiveRoot ω 1019 := Complex.isPrimitiveRoot_exp _ (by norm_num)
lemma hp : Nat.Prime 1019 := by norm_num
lemma hωk (k : Fin 1018) : IsPrimitiveRoot (ω ^ (k.val + 1)) 1019 :=
  hω.pow_of_coprime _ ((Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm)
lemma root (k : Fin 1018) : aeval (ω ^ (k.val + 1)) Φ = 0 := by
  rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact (hωk k).isRoot_cyclotomic (by norm_num)
/-- the p - 1 embeddings -/
noncomputable def σ (k : Fin 1018) : O →+* ℂ := AdjoinRoot.lift (algebraMap ℤ ℂ) (ω ^ (k.val + 1)) (root k)
lemma σ_mk (k) (g : ℤ[X]) : σ k (AdjoinRoot.mk Φ g) = aeval (ω ^ (k.val + 1)) g := AdjoinRoot.lift_mk _ _
lemma σ_inj (k) : Function.Injective (σ k) := (injective_iff_map_eq_zero _).2 fun x h => by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.mk_eq_zero, Φ, cyclotomic_eq_minpoly (hωk k) (by norm_num)]
  exact minpoly.isIntegrallyClosed_dvd ((hωk k).isIntegral (by norm_num)) (σ_mk k g ▸ h)
instance : IsDomain O := (σ_inj 0).isDomain
lemma mon : Φ.Monic := cyclotomic.monic _ _
lemma deg : Φ.natDegree = 1018 := by rw [natDegree_cyclotomic, Nat.totient_prime hp]
/-- coefficient t in the power basis -/
noncomputable def co (x : O) (t : ℕ) : ℤ := (AdjoinRoot.modByMonicHom mon x).coeff t
lemma σ_co (k) (x : O) : σ k x = ∑ t ∈ range 1018, (co x t : ℂ) * ω ^ ((k.val + 1) * t) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  have d : (g %ₘ Φ).natDegree < 1018 := deg ▸ natDegree_modByMonic_lt g mon fun e => by simpa [e] using deg
  conv_lhs => rw [← AdjoinRoot.mk_leftInverse mon (AdjoinRoot.mk Φ g), σ_mk]
  simp only [co, AdjoinRoot.modByMonicHom_mk]
  rw [aeval_eq_sum_range' d]
  simp only [zsmul_eq_mul, pow_mul]
lemma nω : ‖ω‖ = 1 := hω.norm'_eq_one (by norm_num)
lemma orth {s t : ℕ} (hs : s < 1019) (ht : t < 1019) :
    ∑ k ∈ range 1019, ω ^ (k * s) * (starRingEnd ℂ) (ω ^ (k * t)) = if s = t then 1019 else 0 := by
  have c : (starRingEnd ℂ) ω = ω⁻¹ := (Complex.inv_eq_conj nω).symm
  have e : ∀ k, ω ^ (k * s) * (starRingEnd ℂ) (ω ^ (k * t)) = (ω ^ s * (ω ^ t)⁻¹) ^ k := fun k => by
    rw [map_pow, c, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm s, mul_comm t]
  have n : ω ^ t ≠ 0 := pow_ne_zero _ (hω.ne_zero (by norm_num))
  simp only [e]
  split_ifs with h
  · simp [h, mul_inv_cancel₀ n]
  · have : ω ^ s * (ω ^ t)⁻¹ - 1 ≠ 0 := fun z => h (hω.pow_inj hs ht ((mul_inv_eq_one₀ n).1 (sub_eq_zero.1 z)))
    refine mul_right_cancel₀ this ?_
    rw [geom_sum_mul, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm s, mul_comm t, pow_mul, pow_mul, hω.pow_eq_one]; simp
/-- Parseval's identity, as a bound: Σ_k ‖σ_k x‖² ≤ p Σ_t (co x t)² -/
lemma parseval (x : O) : ∑ k, ‖σ k x‖ ^ 2 ≤ 1019 * ∑ t : Fin 1018, (co x t : ℝ) ^ 2 := by
  set f : ℕ → ℂ := fun k => ∑ t ∈ range 1018, (co x t : ℂ) * ω ^ (k * t) with hf
  have a : ∑ k ∈ range 1019, f k * (starRingEnd ℂ) (f k) = 1019 * ∑ t ∈ range 1018, (co x t : ℂ) ^ 2 := by
    simp only [hf, map_sum, map_mul, map_intCast, sum_mul_sum, mul_mul_mul_comm _ (ω ^ _)]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [sum_comm, sum_congr rfl fun t ht => by
      rw [← mul_sum, orth ((mem_range.1 hs).trans (by norm_num)) ((mem_range.1 ht).trans (by norm_num))]]
    simp only [mul_ite, mul_zero, sum_ite_eq, if_pos hs]; ring
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq] at a
  have b : ∑ k ∈ range 1019, ‖f k‖ ^ 2 = 1019 * ∑ t ∈ range 1018, (co x t : ℝ) ^ 2 := by exact_mod_cast a
  rw [Fin.sum_univ_eq_sum_range (fun t => (co x t : ℝ) ^ 2), ← b, sum_range_succ', ← Fin.sum_univ_eq_sum_range (fun k => ‖f (k + 1)‖ ^ 2)]
  simp only [σ_co]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- vectors over O -/
def Vec (m : ℕ) := Fin m → O
variable {m : ℕ}
noncomputable instance : AddCommGroup (Vec m) := inferInstanceAs (AddCommGroup (Fin m → O))
noncomputable instance : Module O (Vec m) := inferInstanceAs (Module O (Fin m → O))
noncomputable def emb : Vec m →+ EuclideanSpace ℂ (Fin m × Fin 1018) :=
  AddMonoidHom.mk' (fun x => WithLp.toLp 2 fun i => ((√1019)⁻¹ : ℝ) * σ i.2 (x i.1)) fun x y => by
    ext i; change _ * σ i.2 (x i.1 + y i.1) = _; simp [mul_add]
noncomputable def cof : Vec m →+ EuclideanSpace ℝ (Fin m × Fin 1018) :=
  AddMonoidHom.mk' (fun x => WithLp.toLp 2 fun i => (co (x i.1) i.2 : ℝ)) fun x y => by
    ext i; change (co (x i.1 + y i.1) i.2 : ℝ) = _; simp [co]
lemma emb_inj : Function.Injective (emb (m := m)) := (injective_iff_map_eq_zero _).2 fun x h => funext fun i => by
  have : (((√1019)⁻¹ : ℝ) : ℂ) * σ 0 (x i) = 0 := congrArg (fun v => v.ofLp (i, 0)) h
  exact σ_inj 0 ((mul_eq_zero.1 this).resolve_left (by simp) |>.trans (map_zero _).symm)
/-- |x|² = p⁻¹ Σ_σ ‖σ x‖² -/
noncomputable instance : NormedAddCommGroup (Vec m) := NormedAddCommGroup.induced _ _ emb emb_inj
lemma norm_sq (x : Vec m) : ‖x‖ ^ 2 = ∑ i, (1019 : ℝ)⁻¹ * ∑ k, ‖σ k (x i)‖ ^ 2 := by
  change ‖emb x‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change ‖(((√1019)⁻¹ : ℝ) : ℂ) * σ k (x i)‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
lemma le_cof (x : Vec m) : ‖x‖ ≤ ‖cof x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [inv_mul_le_iff₀ (by norm_num)]
  refine (parseval _).trans (le_of_eq ?_)
  exact congrArg (1019 * ·) (sum_congr rfl fun t _ => (sq_abs _).symm)
lemma smul_le (g : O) (T : ℝ) (T0 : 0 ≤ T) (h : ∀ k, ‖σ k g‖ ≤ T) (x : Vec m) : ‖g • x‖ ≤ T * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, norm_sq, norm_sq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, mul_sum univ _ (T ^ 2)]
  gcongr with k
  change ‖σ k (g * x i)‖ ^ 2 ≤ _
  rw [map_mul, norm_mul, mul_pow]; gcongr; exact h k

/-- a symbol is a list of 14 entries, and each entry has a code word with 3 ones among 20 bits -/
noncomputable def sym : ZMod (1019 ^ 14) ≃ (Fin 14 → Fin 1019) := Fintype.equivOfCardEq (by simp)
noncomputable def tri : Fin 1019 ↪ powersetCard 3 (range 20) :=
  (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, card_powersetCard, card_range, Fintype.card_fin]; decide)).some
lemma tri_lt {e κ} (h : κ ∈ (tri e).1) : κ < 20 := mem_range.1 ((mem_powersetCard.1 (tri e).2).1 h)
variable (sg : ℕ → ℤˣ)
/-- the coefficient for the ring fold, with fixed signs sg -/
noncomputable def code (s : ZMod (1019 ^ 14)) : ℤ[X] :=
  ∑ a, ∑ κ ∈ (tri (sym s a)).1, monomial (20 * a.val + κ) (sg (20 * a.val + κ) : ℤ)
lemma code_deg (s) : (code sg s).natDegree ≤ 280 := natDegree_sum_le_of_forall_le _ _ fun a _ =>
  natDegree_sum_le_of_forall_le _ _ fun κ h => (natDegree_monomial_le _).trans (by have := tri_lt h; omega)
lemma code_coeff (s) (a : Fin 14) {κ} (h : κ < 20) : (code sg s).coeff (20 * a.val + κ) = if κ ∈ (tri (sym s a)).1 then (sg (20 * a.val + κ) : ℤ) else 0 := by
  simp only [code, finset_sum_coeff, coeff_monomial]
  rw [sum_eq_single a (fun b _ n => sum_eq_zero fun κ' m => if_neg fun e => n (Fin.ext (by have := tri_lt m; omega))) (by simp)]
  simp
lemma code_norm (s k) : ‖σ k (aeval ζ (code sg s))‖ ≤ 42 := by
  rw [AdjoinRoot.aeval_eq, σ_mk]
  have u : ∀ i, |((sg i : ℤ) : ℝ)| = 1 := fun i => by rcases Int.units_eq_one_or (sg i) with h | h <;> simp [h]
  simp only [code, map_sum, aeval_monomial]
  refine (norm_sum_le_of_le _ (n := fun _ => 3) fun a _ => (norm_sum_le _ _).trans (le_of_eq ?_)).trans (by norm_num)
  simp [u, nω, (mem_powersetCard.1 (tri (sym s a)).2).2]

open QuarticPacking in
/-- Any key, forms, first message and prover, with commitments modulo q1 and the checks in the product of two fields. -/
noncomputable def scheme {n : ℕ} {Z Y K U : Type} [AddCommGroup Z] [Module R Z] [AddCommGroup Y] [Module R Y]
    (bs br : ℝ) (A : Vec m →ₗ[O] Fin n → O ⧸ Ideal.span {(q1 : O)}) (ι : Vec m →+ Z)
    (B : U → (Z × (K → R)) →ₗ[R] (Z × (K → R)) →ₗ[R] R) (symm : ∀ u a b, B u a b = B u b a) (l : U → Z →ₗ[R] R)
    (L : (Z × (K → R)) →ₗ[R] Y) (T : K → Fin n → O ⧸ Ideal.span {(q1 : O)}) (w : Fin 14 → Fin n → O ⧸ Ideal.span {(q1 : O)})
    (wr : Fin n → O ⧸ Ideal.span {(q1 : O)}) (v : U → R) (uh : Y)
    (z : (K → ZMod (1019 ^ 14)) → Fin 14 → Vec m) (zr : (K → ZMod (1019 ^ 14)) → Vec m) :
    ScalarFoldExtractor.Sch (1019 ^ 14) O (Vec m) (Fin n → O ⧸ Ideal.span {(q1 : O)}) R Z Y K (Fin 14) U where
  p' := 509
  hp' := by norm_num
  hp := hp
  ζ := ζ
  hζ := (AdjoinRoot.aeval_eq Φ).trans AdjoinRoot.mk_self
  dg s a := (sym s a : ℕ) - 509
  dg_inj s s' e := sym.injective (funext fun a => Fin.ext (by have := congrFun e a; simp only at this; omega))
  dg_le s a := by have := (sym s a).isLt; rw [abs_le]; omega
  code := code sg
  code_deg s s' := (natDegree_sub_le _ _).trans_lt (max_lt ((code_deg _ _).trans_lt (by norm_num)) ((code_deg _ _).trans_lt (by norm_num)))
  code_one s s' h := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (sym.injective.ne h)
    obtain ⟨κ, hκ⟩ := not_forall.1 (mt Finset.ext (Subtype.val_injective.ne (tri.injective.ne ha)))
    refine ⟨20 * a.val + κ, ?_⟩
    by_cases c : κ ∈ (tri (sym s a)).1 <;> by_cases c' : κ ∈ (tri (sym s' a)).1
    · exact absurd (iff_of_true c c') hκ
    · rcases Int.units_eq_one_or (sg (20 * a.val + κ)) with h | h <;> simp [code_coeff _ _ a (tri_lt c), c, c', h]
    · rcases Int.units_eq_one_or (sg (20 * a.val + κ)) with h | h <;> simp [code_coeff _ _ a (tri_lt c'), c, c', h]
    · exact absurd (iff_of_false c c') hκ
  Tb := 84
  bs := bs
  br := br
  two_le_Tb := by norm_num
  hT s s' x := smul_le _ _ (by norm_num) (fun k => by
    rw [map_sub, map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (code_norm sg s' k) (code_norm sg s k)).trans (by norm_num))) x
  dom r x h := (eq_or_ne r 0).imp_right fun n => funext fun i => (mul_eq_zero.1 (congrFun h i)).resolve_left n
  nu h := by
    obtain ⟨u, hu⟩ := h.exists_right_inv
    have := congrArg (co · 0) hu
    have e : (2 : O) * u = (2 : ℤ) • u := by simp
    have o : AdjoinRoot.modByMonicHom mon 1 = 1 := by
      rw [← map_one (AdjoinRoot.mk Φ), AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff mon).2]
      rw [degree_one, ← natDegree_pos_iff_degree_pos, deg]; norm_num
    simp only [co, e, map_zsmul, coeff_smul, o, coeff_one_zero, smul_eq_mul] at this
    omega
  nz n x := by change ‖emb (n • x)‖ = _ * ‖emb x‖; rw [map_zsmul, norm_zsmul ℝ, Real.norm_eq_abs, Int.cast_abs]
  ns x := ‖cof x‖
  ns_sub x y := by rw [map_sub]; exact norm_sub_le _ _
  ns_z n x := by rw [map_zsmul, norm_zsmul ℝ, Real.norm_eq_abs, Int.cast_abs]
  le_ns := le_cof
  A := A
  tf k x k0 hk h := by
    have c : IsCoprime k (q1 : ℤ) := ((Nat.prime_iff_prime_int.1 q1_prime).irreducible.coprime_iff_not_dvd.2 fun d => by
      have := Int.le_abs_of_dvd k0 d; norm_num at this hk; omega).symm
    obtain ⟨a, b, e⟩ := c
    have q : (q1 : ℤ) • x = 0 := funext fun i => by
      rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast, ← map_natCast (Ideal.Quotient.mk _),
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul, Pi.zero_apply]
    rw [← one_zsmul x, ← e, add_zsmul, mul_zsmul, mul_zsmul, h, q, zsmul_zero, zsmul_zero, add_zero]
  th := th (2 * 509 + 1) 14
  reg := reg 509 14 (by norm_num)
  two := two
  ι := ι
  B := B
  sym := symm
  l := l
  L := L
  T := T
  w := w
  wr := wr
  v := v
  uh := uh
  z := z
  zr := zr
open QuarticPacking in
/-- What counts as a solution, an opening and a witness at these parameters. -/
theorem scheme_spec {n : ℕ} {Z Y K U : Type} [AddCommGroup Z] [Module R Z] [AddCommGroup Y] [Module R Y] [DecidableEq K]
    (bs br A ι B symm l L T w wr v uh z zr) (x : Vec m) (j : K) (W : K → Vec m) :
    ((scheme (n := n) (Z := Z) (Y := Y) (K := K) (U := U) sg bs br A ι B symm l L T w wr v uh z zr).Sol x ↔
      x ≠ 0 ∧ A x = 0 ∧ ‖x‖ ≤ 2 * (1019 * br + 84 * bs)) ∧
    ((scheme (n := n) (Z := Z) (Y := Y) (K := K) (U := U) sg bs br A ι B symm l L T w wr v uh z zr).Opens j x ↔
      A x = T j ∧ ‖cof x‖ ≤ 2 * bs ∧ L (ι x, Pi.single j 1) = 0) ∧
    ((scheme (n := n) (Z := Z) (Y := Y) (K := K) (U := U) sg bs br A ι B symm l L T w wr v uh z zr).Wit W ↔
      (∀ j, A (W j) = T j ∧ ‖cof (W j)‖ ≤ 2 * bs ∧ L (ι (W j), Pi.single j 1) = 0) ∧
      ∀ u i j, B u (ι (W i), Pi.single i 1) (ι (W j), Pi.single j 1) = 0) :=
  ⟨by simp only [ScalarFoldExtractor.Sch.Sol, ScalarFoldExtractor.Sch.Rad, scheme]; norm_num, Iff.rfl, Iff.rfl⟩
section forms
open QuarticPacking
variable {K U Rw : Type} [Fintype K] [DecidableEq K]
abbrev Cell (m : ℕ) := Fin m × Fin 1018
/-- the integer cells of a column, and their images in the check ring -/
noncomputable def cells (x : Vec m) : Cell m → ℤ := fun s => co (x s.1) s.2
noncomputable def toR : Vec m →+ Cell m → R :=
  AddMonoidHom.mk' (fun x s => (cells x s : R)) fun x y => by funext s; change (co (x s.1 + y s.1) s.2 : R) = _; simp [co, cells]
noncomputable abbrev join : ((Cell m → R) × (K → R)) →ₗ[R] Cell m ⊕ K → R := (LinearEquiv.sumArrowLequivProdArrow _ _ R R).symm.toLinearMap
/-- integer quadratic forms in a fold and its coefficients, packed in fours as Σ X^k Q_{4u+k} -/
noncomputable def packed (Q : U → Fin 4 → QuadraticForm ℤ (Cell m ⊕ K → ℤ)) (u : U) :
    ((Cell m → R) × (K → R)) →ₗ[R] ((Cell m → R) × (K → R)) →ₗ[R] R :=
  (Matrix.toLinearMap₂' R ((two.unit⁻¹ : Rˣ).val • ∑ k : Fin 4, x ^ k.val •
    (LinearMap.toMatrix₂' ℤ (Q u k).polarBilin).map (Int.cast : ℤ → R))).compl₁₂ join join
/-- the rows L w = t, read in the first field -/
noncomputable def rows (Lm : Rw → Cell m ⊕ K → ℤ) : ((Cell m → R) × (K → R)) →ₗ[R] Rw → R :=
  (LinearMap.pi fun r => ((1, 0) : R) • ∑ s, (Lm r s : R) • LinearMap.proj s).comp join
noncomputable def pair (W : K → Vec m) (j : K) : Cell m ⊕ K → ℤ := Sum.elim (cells (W j)) (Pi.single j 1)
omit [Fintype K] in
lemma join_pair (W : K → Vec m) (j : K) : join (toR (W j), (Pi.single j 1 : K → R)) = fun s => (pair W j s : R) := by
  funext s; rcases s with s | s
  · rfl
  · change (Pi.single j 1 : K → R) s = ((Pi.single j 1 : K → ℤ) s : R); simp [Pi.single_apply]
lemma packed_symm (Q : U → Fin 4 → QuadraticForm ℤ (Cell m ⊕ K → ℤ)) (u a b) : packed Q u a b = packed Q u b a := by
  simp only [packed, LinearMap.compl₁₂_apply, Matrix.toLinearMap₂'_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, LinearMap.toMatrix₂'_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_comm _ (Pi.single t 1), smul_comm (join a t)]
/-- **Lemma D8, from the two fields to the integers.** For what the extractor calls a witness, the rows hold modulo q1 and, if the
numbers 2E are below q1 q2, every form vanishes on every integer combination of the columns. This is the hypothesis of Lemma D3. -/
theorem forms_vanish {n : ℕ} (Q : U → Fin 4 → QuadraticForm ℤ (Cell m ⊕ K → ℤ)) (Lm : Rw → Cell m ⊕ K → ℤ)
    (bs br A l T w wr v uh z zr) (W : K → Vec m)
    (h : (scheme (n := n) sg bs br A toR (packed Q) (packed_symm Q) l (rows Lm) T w wr v uh z zr).Wit W)
    (hb : (∀ j, ‖cof (W j)‖ ≤ 2 * bs) → ∀ u k i j, |QuadraticMap.polar (Q u k) (pair W i) (pair W j)| < q1 * q2) :
    (∀ r j, (q1 : ℤ) ∣ ∑ s, Lm r s * pair W j s) ∧ ∀ u k (c : K → ℤ), Q u k (Sum.elim (∑ j, c j • cells (W j)) c) = 0 := by
  refine ⟨fun r j => ?_, fun u k c => ?_⟩
  · have := congrArg Prod.fst (congrFun (h.1 j).2.2 r)
    change (rows Lm (toR (W j), Pi.single j 1) r).1 = 0 at this
    simp only [rows, LinearMap.comp_apply, join_pair, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, smul_eq_mul, Prod.fst_mul, one_mul, ← Int.cast_mul, ← Int.cast_sum, Prod.fst_intCast] at this
    exact (zero1 n1.1 n1.2 _ 0 0 0 (by simpa using this)).1
  have e : ∀ k i j, QuadraticMap.polar (Q u k) (pair W i) (pair W j) = 0 := fun k i j => by
    have := h.2 u i j
    change packed Q u (toR (W i), Pi.single i 1) (toR (W j), Pi.single j 1) = 0 at this
    have p : ∀ k, ∑ s, ∑ t, pair W i s * (pair W j t * LinearMap.toMatrix₂' ℤ (Q u k).polarBilin s t) =
        QuadraticMap.polar (Q u k) (pair W i) (pair W j) := fun k => by
      rw [← QuadraticMap.polarBilin_apply_apply]
      conv_rhs => rw [← Matrix.toLinearMap₂'_toMatrix' (R := ℤ) (Q u k).polarBilin, Matrix.toLinearMap₂'_apply]
      rfl
    have s : ∑ k : Fin 4, x ^ k.val * ((QuadraticMap.polar (Q u k) (pair W i) (pair W j) : ℤ) : R) = 0 := by
      refine (Units.mul_right_eq_zero two.unit⁻¹).1 (this ▸ ?_)
      simp only [packed, LinearMap.compl₁₂_apply, join_pair, Matrix.toLinearMap₂'_apply, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.map_apply, smul_eq_mul, ← p, Int.cast_sum, Int.cast_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have b := fun k => hb (fun j => (h.1 j).2.1) u k i j
    obtain ⟨a0, a1, a2, a3⟩ := pack _ _ _ _ (b 0) (b 1) (b 2) (b 3) (by rw [← s, Fin.sum_univ_four]; simp [mul_comm])
    fin_cases k
    exacts [a0, a1, a2, a3]
  have s : Sum.elim (∑ j, c j • cells (W j)) c = ∑ j, c j • pair W j := by
    funext s; rcases s with s | s <;> simp [pair, Pi.single_apply]
  have := QuadraticMap.polar_self (Q u k) (∑ j, c j • pair W j)
  rw [← QuadraticMap.polarBilin_apply_apply] at this
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, QuadraticMap.polarBilin_apply_apply, e, smul_zero,
    sum_const_zero] at this
  rw [s]; simpa using this.symm
end forms
/-- The knowledge error for 74 columns. -/
theorem error : ((74 + 2 : ℝ) / (1019 ^ 14 : ℕ)) < 1 / 2 ^ 133 := by norm_num
end FoldParameters
#print axioms FoldParameters.scheme_spec
#print axioms FoldParameters.forms_vanish
