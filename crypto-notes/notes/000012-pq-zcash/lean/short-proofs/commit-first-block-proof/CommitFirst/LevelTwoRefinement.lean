import CommitFirst.LevelRoutineRefinement
import CommitFirst.CoefficientAgreement
import CommitFirst.CheckerTreeWalk

/-! Level 2 of the checker is level 2 of the tree. -/
set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open Finset Polynomial Module
namespace CommitFirst.ByteVerifier
open TerminalVerifier (F pmap)
open SampledLists SampledLists.BuiltInstances SampledLists.FlatHiding Fold
variable [Fact (cOk = true)]
lemma minp {ζ : F} (h : ζ ∈ Aset F) : (minpoly E ζ).map (algebraMap E F) = ∏ k : Fin 4, (X - C (fq k ζ)) := by
  have i : IsIntegral E ζ := .of_finite E ζ
  let g := FiniteField.frobeniusAlgHom E F
  have gq : ∀ k, fq (k + 1) ζ = g (fq k ζ) := fun k => by
    rw [fq_eq, fq_eq, mul_add, pow_add, pow_mul, mul_one, ← SampledLists.BuiltInstances.cardF rk32]; rfl
  have r : ∀ k, aeval (fq k ζ) (minpoly E ζ) = 0 := fun k => by
    induction k with
    | zero => exact minpoly.aeval E ζ
    | succ k ih => rw [gq, aeval_algHom_apply, ih, map_zero]
  have n : fq 2 ζ ≠ fq 0 ζ := of_decide_eq_true ((deg4_iff ζ).2 h)
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
    ((minpoly.monic i).map _) (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C fun a b e => ?_) fun k =>
      dvd_iff_isRoot.2 (by rw [IsRoot, eval_map_algebraMap, r])) (by
      rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
      simpa [rk4] using minpoly.natDegree_le (A := E) ζ)
  have a1 : fq 1 ζ = g (fq 0 ζ) := gq 0
  have a2 : fq 2 ζ = g (fq 1 ζ) := gq 1
  have a3 : fq 3 ζ = g (fq 2 ζ) := gq 2
  have a4 : fq 0 ζ = g (fq 3 ζ) := gq 3
  fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp only at e; grind)
lemma md_eq {ζ : F} (h : ζ ∈ Aset F) : aeval ζ (derivative (minpoly E ζ)) = prod 3 fun k => ζ + fq (k + 1) ζ := by
  rw [← eval_map_algebraMap, ← derivative_map, minp h, Fin.prod_univ_succ, derivative_mul, prod_eq, Finset.prod_range]
  simp only [eval_add, eval_mul, derivative_X_sub_C, eval_one, eval_prod, eval_sub, eval_X, eval_C, sub_eq, one_mul]
  rw [show fq (0 : Fin 4) ζ = ζ from rfl, CharTwo.add_self_eq_zero, zero_mul, add_zero]; rfl
lemma sb_add (m b : ℕ) : sb E (m + b) = (sb E b).comp (sb E m) := by
  induction b with
  | zero => simp [sb]
  | succ b ih => rw [← add_assoc, sb, sb, ih]; simp
lemma XX_split (m e : ℕ) : XX E e = XX E (e % 2 ^ m) * (XX E (e / 2 ^ m)).comp (sb E m) := by
  rw [← Xn_XX (m := m + e) (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))),
    ← Xn_XX (Nat.mod_lt _ (Nat.two_pow_pos m)), ← Xn_XX (m := e) ((Nat.div_le_self _ _).trans_lt Nat.lt_two_pow_self),
    Xn, Xn, Xn, prod_range_add, Polynomial.prod_comp]
  refine congrArg₂ _ (prod_congr rfl fun b h => by simp [Nat.testBit_mod_two_pow, mem_range.1 h]) (prod_congr rfl fun b _ => ?_)
  rw [Nat.testBit_div_two_pow, add_comm b, sb_add, apply_ite (comp · _), one_comp]
lemma nth_single {R : Type} [DecidableEq R] {r b n : ℕ} (f : Fin r → R) (t : ℕ) (p : Pl R b n) (a : F) :
    nth E f t (Pi.single p a) = if ∃ i, f i = p.1 ∧ t = i * (b * n) + (p.2.1 + b * p.2.2) then a else 0 := by
  obtain ⟨q, c, k⟩ := p
  have l : c + b * k < b * n := by have := Nat.mul_le_mul_left b k.2; have := c.2; rw [Nat.mul_succ] at *; omega
  have key : ∀ i, let u := i * (b * n) + (c + b * k); u / (b * n) = i ∧ u % b = c ∧ u % (b * n) / b = k := fun i =>
    ⟨by rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt l, zero_add],
     by rw [mul_left_comm, Nat.mul_add_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.2],
     by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l, Nat.add_mul_div_left _ _ c.pos, Nat.div_eq_of_lt c.2, zero_add]⟩
  split
  · obtain ⟨i, rfl, rfl⟩ := ‹∃ _, _›
    simp only [nth, key, i.2, c.2, k.2, and_self, dif_pos, LinearMap.proj_apply, Fin.eta, Pi.single_eq_same]
  · rename_i z
    unfold nth; split
    · refine Pi.single_eq_of_ne (fun e => z ?_) _
      simp only [Prod.mk.injEq, Fin.ext_iff] at e
      refine ⟨_, e.1, ?_⟩
      rw [← e.2.1, ← e.2.2, ← Nat.mod_mod_of_dvd t (Dvd.intro n rfl), Nat.mod_add_div, Nat.div_add_mod']
    · rfl
lemma sum2 (a b : ℕ) (f : ℕ → F) : sum (a + b) f = ∑ j, f (ix2 a b j) := by
  rw [sum_eq, sum_range_add, Fintype.sum_sum_type, Finset.sum_range, Finset.sum_range]; rfl
lemma sumF (a : ℕ) (f : ℕ → F) : sum a f = ∑ j : Fin a, f j := by rw [sum_eq, Finset.sum_range]
lemma Tv2 {F0 U R J : Type} [Field F0] [Algebra F0 F] [DecidableEq U] [Fintype R] [Fintype J] {b n l : ℕ}
    (L : CommitFirst.Lv F0 E F U b n l) (ξ φ) (y : J → F) (ζ ψ y' c x) (w : R → E) : L.Tv ξ φ y ζ ψ y' c x w =
    (∑ j, c.1 j * (algebraMap E F x + ξ j)⁻¹ * y j + L.ev ζ (L.el ζ c.2 * y') x / (algebraMap E F (L.T.eval x) - ζ)) +
    ∑ i, (∑ j, c.1 j * (algebraMap E F x + ξ j)⁻¹ * φ j i +
      L.ev ζ (L.el ζ c.2 * ψ i) x / (algebraMap E F (L.T.eval x) - ζ)) * algebraMap E F (w i) := by
  simp only [CommitFirst.Lv.Tv, sub_eq, div_eq_mul_inv, Algebra.smul_def, add_mul, mul_add, sum_mul, mul_sum, sum_add_distrib]
  rw [sum_comm]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring
lemma top_el {F0 U : Type} [Field F0] [Algebra F0 F] [Fintype U] [DecidableEq U] {b n l m : ℕ}
    {L : CommitFirst.Lv F0 E F U b n l} (S : Std L m) (ζ) (f : ℕ → F) (a : F) :
    L.top ζ (L.el ζ fun c => if c + 1 < b then f c else a) = a := by
  have p := L.hT.pos
  rw [CommitFirst.Lv.el, map_sum, sum_eq_single ⟨b - 1, by omega⟩ (fun c _ e => ?_) (by simp)]
  all_goals rw [map_smul, aeval_th, CommitFirst.Lv.top, S.Xc, co_mk _ _ _ _ (natDegree_map_le.trans_lt (by
    rw [(XX_deg _).2]; exact Fin.is_lt _)), coeff_map]
  · have := (XX_deg (F := E) (b - 1)).1.coeff_natDegree
    rw [(XX_deg _).2] at this
    rw [this, if_neg (by dsimp only; omega)]; simp
  · rw [coeff_eq_zero_of_natDegree_lt (by
      rw [(XX_deg _).2]; have := c.2; have : c.1 ≠ b - 1 := fun z => e (Fin.ext z); omega)]; simp

variable {X S0 : Type} {s : Sh} {N : Env E F (Fin 128) s} (front : X → Pt S0) (ck : S0 → Prop) (val : S0 → F)
  (W : S0 → Pl (Fin s.RD) s.mu s.J → Fin 128 → F) {t : Tx}
  {c : T3.C1 E F (Fin s.RD) (Fin s.p) (Fin s.p → F × F) (Fin s.n1) s.mu s.J} {o : Fin s.q → Fin s.n1}
local notation "P" => N.t3 front ck val W
variable (N t c o) in
/-- level 1's data are those of the transcript -/
structure Rd1 : Prop where
  fit : s.fit = true
  V : IsV s N
  ζ : c.ζ = ze s t
  hz : c.ζ ∈ Aset F
  ω : c.ω = dPin _ t.C[0]!
  γ : ∀ j, c.c.1 j = t.c s.iZ (8 + j)
  h : c.h = hp (t.sy s.iZ (8 * s.J)) 0 (8 * s.J)
  o : ∀ u, (o u).1 = x1 s t u
  un : (∑ e : Fin s.mu, t.m s.iP e • aeval (Fold.th N.L1.T c.ζ) (N.L1.Xs e)) * N.L1.el c.ζ c.c.2 = 1
lemma hφ (a) : bit2.fr a = a ^ 2 ^ 32 := iterateFrobeniusEquiv_def ..
lemma v2_def (gm Ts) : (P).v2 c o gm Ts = ∑ u : Fin s.q, gm ^ ((u : ℕ) + 1) * algebraMap E F ((P).Mx c (o u) *
  prj E (P).u0 (Ts u)) + (P).u0 * aeval c.ζ (derivative (minpoly E c.ζ)) * aeval c.ζ c.h := rfl
lemma W2_def (gm p a) : (P).W2 c o gm p a = let w := Pi.single p (N.L2.B.e a)
  ∑ u : Fin s.q, gm ^ ((u : ℕ) + 1) * algebraMap E F (((P).dG w).eval ((P).p1.x (o u)) + (P).Mx c (o u) * prj E (P).u0
    (∑ j, c.c.1 j * ((P).yof w j / (algebraMap E F ((P).p1.x (o u)) - (c.ω j).1)))) + (P).tG c ((P).dG w) := rfl
lemma ga_eq (u : Fin s.q) : (ga s t)[u.1]! = t.c s.iS 0 ^ (u.1 + 1) := by
  have z : (pows (t.c s.iS 0) (s.q + 1)).size = s.q + 1 := by
    have : ∀ k (f : F → F) a, (Nat.repeat (fun p : A × F => (p.1.push p.2, f p.2)) k (#[], a)).1.size = k := fun k f a => by
      induction k with
      | zero => rfl
      | succ k ih => simp [Nat.repeat, ih]
    exact this _ (gf.mul · _) _
  rw [ga, getElem!_pos _ _ (by simp [z]), Array.getElem_extract, ← getElem!_pos, pows_eq _ (by omega), add_comm]
variable (D : Rd1 N t c o)
include D
lemma px (u) : algebraMap E F ((P).p1.x (o u)) = om (x1 s t u) := (D.V.om _).trans (by rw [D.o])
lemma pu : (P).u0 = UA[0]! := by show N.L2.B.es 0 = _; rw [D.V.b2]; rfl
lemma Ms_eq (u : Fin s.q) : (Ms s t)[u.1]! = algebraMap E F ((P).Mx c (o u)) := by
  rw [Ms, tab_get _ u.2, T3.Mx, ← aeval_algebraMap_apply_eq_algebraMap_eval, px front ck val W D, CommitFirst.Lv.Mp, aeval_comp,
    ← eval_map_algebraMap, minp D.hz, show (P).L1.T = sb E s.m from D.V.s1.T.symm.trans (toP_sN _), ← sk_eq, prod_eq,
    Finset.prod_range, D.ζ]
  simp only [eval_prod, eval_sub, eval_X, eval_C, sub_eq]
theorem w2_eq : w2 s t = (P).v2 c o (t.c s.iS 0) (fun u => t.m s.iS u) - (N.L2.B.fr ^ 2) (t.m s.iP s.mu) +
    t.c s.iP 0 * t.m s.iP s.mu - (N.L2.B.fr ^ 1) (t.m (s.iP + 1) 0) + t.c (s.iP + 1) 0 * t.m (s.iP + 1) 0 := by
  have f := fits D.fit
  rw [D.V.b2, fpow hφ, fpow hφ, v2_def, md_eq D.hz, D.h, ← hz_eq _ _ (by omega), pu front ck val W D, D.ζ, w2, sumF, ← fq_eq, ← fq_eq]
  simp only [ga_eq, Ms_eq front ck val W D, prm_eq, map_mul, sub_eq]
  ring
theorem ckh2 (h : (Lv.init s.m2 s.J2).la (t.sy (s.iP + 2) (8 * s.J2 - 1)) = w2 s t) :
    N.L2.ckh (hp (t.sy (s.iP + 2) (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) (w2 s t) := by
  have f := fits D.fit
  refine ⟨?_, (D.V.s2.la_eq t _ (by omega)).symm.trans h⟩
  rw [N.h2.2.2]
  exact natDegree_le_iff_coeff_eq_zero.2 fun k l => coeff_eq_zero_of_degree_lt ((hp_deg ..).trans_le (by
    exact_mod_cast (by omega : 8 * s.J2 - 1 ≤ k)))
lemma tG_XX {e} (l : e < s.Kmid) : (P).tG c (XX E e) = (nov (ze s t) 9)[e / s.mu]! * t.m s.iP (e % s.mu) := by
  have f := fits D.fit
  have m : 0 < s.mu := Nat.two_pow_pos _
  have : e / s.mu < 4 * s.J + 4 := Nat.div_lt_of_lt_mul (by rw [Sh.Kmid] at l; linarith)
  show N.L1.top c.ζ (Ring.inverse (N.L1.el c.ζ c.c.2) * aeval (Fold.th N.L1.T c.ζ) (XX E e)) = _
  rw [← one_mul (Ring.inverse _), ← D.un, mul_assoc _ (N.L1.el _ _), Ring.mul_inverse_cancel _ (.of_mul_eq_one_right _ D.un),
    mul_one, XX_split s.m, ← toP_sN, D.V.s1.T, map_mul (aeval _), aeval_cmp, ← mul_assoc, mul_comm, ← Algebra.smul_def, map_smul,
    nov_eq _ (by omega), ← D.ζ, ← D.V.s1.hb, ← D.V.s1.Xc ⟨_, Nat.mod_lt e m⟩]
  exact congrArg _ (N.L1.hS.psi c.ζ _ _)
lemma W2_eq (p : Pl (Fin s.rE ⊕ Fin s.rL) s.M2 s.J2) (a : Fin 4) : (P).W2 c o (t.c s.iS 0) p a =
    let i := ix2 _ _ p.1; let n := p.2.1 + s.M2 * p.2.2
    if i < s.rE then (if i * s.G2 + n < s.p then sum s.q fun u => (ga s t)[u]! * (Ms s t)[u]! *
      prm (((gx s t)[u]!)[i * s.G2 + n]! * KA[a.1]!) else 0)
    else let e := 4 * ((i - s.rE) * s.G2 + n) + a; if e < s.Kmid then (sum s.q fun u => (ga s t)[u]! *
      (nov (om (x1 s t u)) 13)[e]!) + (nov (ze s t) 9)[e / s.mu]! * t.m s.iP (e % s.mu) else 0 := by
  have f := fits D.fit
  have y : ∀ w j, (P).yof w j = nth E .inl j w := fun w j => by
    show nth E id j _ = _
    unfold nth; split <;> rfl
  have g : ∀ w, (P).dG w = ∑ e ∈ Finset.range s.Kmid, N.L2.B.e.repr (nth E .inr (e / 4) w) ⟨e % 4, by omega⟩ • XX E e :=
    fun w => LinearMap.sum_apply _ _ _
  obtain ⟨i | i, k⟩ := p <;> simp only [W2_def, y, g, nth_single, ix2, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, false_and, exists_false, ite_false, exists_eq_left, i.2, ite_true, px front ck val W D,
    pu front ck val W D, Nat.add_sub_cancel_left, Nat.not_lt.2 (Nat.le_add_right s.rE _), sumF, ga_eq, ← Sh.G2.eq_1]
  · simp only [map_zero, Finsupp.zero_apply, zero_smul, sum_const_zero, eval_zero, zero_add, T3.tG, mul_zero, add_zero,
      map_mul, ← prm_eq, Ms_eq front ck val W D, mul_assoc]
    split
    · rename_i l
      refine sum_congr rfl fun u _ => ?_
      rw [sum_eq_single ⟨_, l⟩ (fun j _ e => by rw [if_neg fun z => e (Fin.ext z)]; simp) (by simp), if_pos rfl, gx,
        TerminalVerifier.FieldLiftQuotients.pmap_get _ u.2, tab_get _ l, D.γ, D.ω, sub_eq, D.V.b2, e2, div_eq_mul_inv,
        mul_right_comm, mul_assoc]
      rfl
    · rename_i l
      refine sum_eq_zero fun u _ => ?_
      rw [sum_eq_zero fun j _ => by rw [if_neg (by omega)]; simp, prm_eq]; simp [prj]
  · have : ∑ e ∈ Finset.range s.Kmid, N.L2.B.e.repr (if e / 4 = i * s.G2 + (k.1 + s.M2 * k.2) then N.L2.B.e a else 0)
        ⟨e % 4, by omega⟩ • XX E e = ∑ e ∈ Finset.range s.Kmid, if e = 4 * (i * s.G2 + (k.1 + s.M2 * k.2)) + a then XX E e else 0 :=
      sum_congr rfl fun e _ => by
        have := a.2
        split
        · rw [N.L2.B.e.repr_self, Finsupp.single_apply]
          simp only [Fin.ext_iff]
          split_ifs <;> first | omega | simp
        · rw [if_neg (by omega)]; simp
    simp only [this, sum_ite_eq', mem_range, zero_div, mul_zero, sum_const_zero, prj, map_zero, add_zero]
    split
    · rename_i l
      rw [tG_XX front ck val W D l]
      simp only [← aeval_algebraMap_apply_eq_algebraMap_eval, px front ck val W D]
      exact congrArg (· + _) (sum_congr rfl fun u _ => by rw [nov_eq _ (by omega)])
    · simp [T3.tG]
omit D in
lemma Nw (L : Lv) (z : F) (r) (w : Fin 4 → F) : ∑ a : Fin 4, (tab 4 fun a => lin fun w => L.br z (sum 4 fun k =>
    (cof t 32 2 r)[k]! * fq (4 - k) (w * fq k UA[a]!)))[a.1]!.ap (w a) = L.br z (bit2.wt ![t.c r 0, t.c (r + 1) 0] w) := by
  let br : F →+ F := .mk' _ (br_add L z)
  have e : ![t.c r 0, t.c (r + 1) 0] = fun b : Fin 2 => t.c (r + b) 0 := by funext b; fin_cases b <;> rfl
  rw [BitD.wt, e]
  simp only [BitD.ga, map_sum, mul_sum]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun a _ => ?_) (map_sum br _ _).symm
  rw [tab_get _ a.2, lin_eq fun x y => by
    simp only [← br_add, sum_eq, fq_eq, add_mul, add_pow_char_pow, mul_add, sum_add_distrib], sum_eq]
  refine congrArg (L.br z) (sum_congr rfl fun k l => ?_)
  have l := mem_range.1 l
  rw [(cof_eq hφ t 2 r le_rfl).2 k l, finv hφ (by omega), fpow hφ, fq_eq, fq_eq, show 32 * (4 - k) = 128 - 32 * k by omega]
  rfl
attribute [local irreducible] Lv.bh Lv.init lin Lv.br in
theorem B2_eq (i : Fin s.rE ⊕ Fin s.rL) (e : Fin s.M2) : ((B2 s t (.init s.m2 s.J2) (gx s t))[ix2 _ _ i]!)[e.1]! =
    aeval (z2 s t) (N.L2.BF (fun p => N.L2.B.wt ![t.c s.iP 0, t.c (s.iP + 1) 0] ((P).W2 c o (t.c s.iS 0) p)) i e) := by
  refine D.V.s2.bh_eq _ _ i (by rcases i with i | i <;> simp [ix2] <;> omega) _ (fun e k => ?_) e
  rw [D.V.b2, ← Nw]
  refine (sumF _ _).trans (sum_congr rfl fun a _ => congrArg _ ?_)
  rw [W2_eq front ck val W D]
  simp only [sumF, Fin.is_lt, tab_get, TerminalVerifier.FieldLiftQuotients.pmap_get]
attribute [local irreducible] Lv.kx Lv.init Lv.dx B2 KA pows in
theorem last_ok {col : Array A} (h : last s (T2 s t (.init s.m2 s.J2) (B2 s t (.init s.m2 s.J2) (gx s t))) col = true)
    (u : Fin s.q2) (x : E) (hx : algebraMap E F x = om (x2 s t u)) (v : Fin s.rE ⊕ Fin s.rL → E)
    (hv : ∀ i, algebraMap E F (v i) = (col[u.1]!)[ix2 _ _ i]!) (l : Fin 2) :
    (hp (t.sy (s.iP + 4) (2 * (4 * s.G2 - 1))) (l * (4 * s.G2 - 1)) (4 * s.G2 - 1)).eval x = prj E (P).u0
      (N.L2.Tv ((P).ξ2 (dPin _ t.C[1]!) (dPin _ t.C[s.iZ + 1]!)) ((P).φ2 (dPin _ t.C[1]!) (dPin _ t.C[s.iZ + 1]!))
        (Sum.elim (t.m 2 ·) (t.m (s.iZ + 2) ·)) (z2 s t)
        (N.L2.psi (fun p => N.L2.B.wt ![t.c s.iP 0, t.c (s.iP + 1) 0] ((P).W2 c o (t.c s.iS 0) p)) (z2 s t))
        (dY N (z2 s t) (hp (t.sy (s.iP + 2) (8 * s.J2 - 1)) 0 (8 * s.J2 - 1)) t.M[s.iP + 3]!)
        (dGam _ (ix2 s.pE s.pL) s.np s.M2 (8 + l * (s.np + s.M2)) t.C[s.iP + 3]!) x v) := by
  have f := fits D.fit
  have j2 := Nat.le_mul_of_pos_left s.J2 (Nat.two_pow_pos s.m2)
  have g2 : s.G2 = 2 ^ s.m2 * s.J2 := rfl
  have hl := l.2
  have hu := u.2
  simp only [last, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq,
    Fin.forall_iff] at h
  have h := h (2 * u + l) (by omega)
  rw [T2, TerminalVerifier.FieldLiftQuotients.pmap_get _ (by omega), show (2 * u.1 + l.1) / 2 = u.1 by omega, show (2 * u.1 + l.1) % 2 = l.1 by omega] at h
  refine (algebraMap E F).injective ?_
  rw [pu front ck val W D, ← prm_eq, ← aeval_algebraMap_apply_eq_algebraMap_eval, hp_ev (k := 8) (fun i h => sy_mem _ _ (by
    have := Nat.mul_le_mul_right (4 * s.G2 - 1) (Nat.le_of_lt_succ hl); omega)) (by omega), hx]
  refine h.trans (congrArg _ ?_)
  have lt : ∀ {a b} (j : Fin a ⊕ Fin b), ix2 a b j < a + b := by rintro a b (j | j) <;> simp [ix2] <;> omega
  have pn : ∀ j, pin2 s t (ix2 _ _ j) 0 = (P).ξ2 (dPin _ t.C[1]!) (dPin _ t.C[s.iZ + 1]!) j := by
    rintro (j | j) <;> simp [pin2, ix2] <;> rfl
  dsimp only
  rw [Tv2, dY, tab_get _ hl, ← hx, hz_eq _ _ (by omega)]
  simp only [CommitFirst.Lv.psi, Sh.np, sum2, tab_get _ (lt _), pn, ← hv]
  refine congrArg₂ _ (congrArg₂ _ (sum_congr rfl fun j _ => congrArg₂ _ rfl ?_) ((sumF _ _).trans (D.V.s2.kxc _ _ x _)))
    (sum_congr rfl fun i _ => congrArg (· * _) (congrArg₂ _ ?_ ((sumF _ _).trans ?_)))
  · rcases j with j | j <;> simp [ix2]
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have b : ∀ a k, pk4 N.L2.B.e a k = a ^ (k / 4) * KA[k % 4]! := fun a k => by rw [pk4, D.V.b2, e2]
    rcases j with j | j <;> rcases i with i | i <;> have := i.2 <;>
      simp only [ix2, T3.φ2, Env.t3, raw, b, Sum.elim_inl, Sum.elim_inr, pin2, i.2, j.2, ite_true, true_and,
        Nat.not_lt.2 (Nat.le_add_right _ _), Nat.le_add_right, Nat.not_le.2 i.2, ite_false, false_and, Nat.add_sub_cancel_left,
        Pi.zero_apply, mul_zero] <;>
      rw [pows_eq _ (by unfold Sh.gT Sh.gE; omega), mul_comm, mul_assoc, add_right_comm 8 _ 1] <;>
      simp only [dGam, dPin, Tx.c, ix2, Sum.elim_inl, Sum.elim_inr, Nat.reduceAdd]
  · simp only [B2_eq front ck val W D]
    exact D.V.s2.kxs _ _ x _
end CommitFirst.ByteVerifier
#print axioms CommitFirst.ByteVerifier.last_ok
#print axioms CommitFirst.ByteVerifier.w2_eq
