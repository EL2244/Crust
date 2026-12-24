import Mathlib
import KernelDivisibility
/-! Extraction theorem (one group), with an explicit deterministic extractor, over any check ring in which 2 and the nonzero small integer combinations of the th a are units (Q, or a product E1 × E2 of fields). -/
open Finset Polynomial
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace ScalarFoldExtractor
section scan
variable {Ω : Type*} [AddCommGroup Ω] [Fintype Ω] [DecidableEq Ω] (X : Finset Ω) (d : Ω)
/-- runs spent scanning c+d, c+2d, ... until a point of X -/
noncomputable def gap (c : Ω) : ℕ := sInf {t | 0 < t ∧ c + t • d ∈ X}
noncomputable def st (c : Ω) : Ω := c + gap X d c • d
variable {X}
lemma gap_spec {c} (h : c ∈ X) : 0 < gap X d c ∧ st X d c ∈ X :=
  Nat.sInf_mem (s := {t | 0 < t ∧ c + t • d ∈ X}) ⟨Fintype.card Ω, Fintype.card_pos, by simpa using h⟩
lemma inj1 {c c' t t'} (h : c ∈ X) (t0 : 0 < t) (le : t ≤ t') (h' : t' ≤ gap X d c') (e : c + t • d = c' + t' • d) :
    t = t' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rcases k.eq_zero_or_pos with rfl | k0
  · rfl
  have : c' + k • d = c := by rw [add_comm t, add_nsmul, ← add_assoc] at e; exact (add_right_cancel e).symm
  have : gap X d c' ≤ k := Nat.sInf_le ⟨k0, this ▸ h⟩
  omega
lemma inj2 {c c' t t'} (h : c ∈ X) (h' : c' ∈ X) (t0 : 0 < t) (t0' : 0 < t') (g : t ≤ gap X d c) (g' : t' ≤ gap X d c')
    (e : c + t • d = c' + t' • d) : c = c' ∧ t = t' := by
  have : t = t' := by
    rcases le_total t t' with l | l
    · exact inj1 d h t0 l g' e
    · exact (inj1 d h' t0' l g e.symm).symm
  subst this; exact ⟨add_right_cancel e, rfl⟩
lemma st_inj : Set.InjOn (st X d) X := fun _ h _ h' e =>
  (inj2 d h h' (gap_spec d h).1 (gap_spec d h').1 le_rfl le_rfl e).1
variable (X)
theorem cost1 : ∑ c ∈ X, gap X d c ≤ Fintype.card Ω := by
  have : ∑ c ∈ X, gap X d c = #(X.sigma fun c => Icc 1 (gap X d c)) := by simp
  rw [this, ← card_univ]
  refine card_le_card_of_injOn (fun x => x.1 + x.2 • d) (by simp) ?_
  rintro ⟨c, t⟩ h ⟨c', t'⟩ h' e
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Icc] at h h'
  obtain ⟨rfl, rfl⟩ := inj2 d h.1 h'.1 h.2.1 h'.2.1 h.2.2 h'.2.2 e
  rfl
theorem cost2 : ∑ c ∈ X, (gap X d c + gap X d (st X d c)) ≤ 2 * Fintype.card Ω := by
  have a := cost1 X d
  have : ∑ c ∈ X, gap X d (st X d c) ≤ ∑ c ∈ X, gap X d c := by
    rw [← sum_image (st_inj d)]
    exact sum_le_sum_of_subset fun y hy => by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hy; exact (gap_spec d hc).2
  rw [sum_add_distrib]; omega
variable {X d}
lemma back1 {N : ℕ} (hN : ∀ t, 0 < t → t • d = 0 → N ≤ t) {c} (h : c ∈ X) (e : st X d c = c) : N ≤ gap X d c :=
  hN _ (gap_spec d h).1 (by simpa [st] using e)
lemma back2 {N : ℕ} (hN : ∀ t, 0 < t → t • d = 0 → N ≤ t) {c} (h : c ∈ X) (e : st X d (st X d c) = c) :
    N ≤ gap X d c + gap X d (st X d c) := by
  refine hN _ (by have := (gap_spec d h).1; omega) ?_
  rw [st] at e; nth_rewrite 1 [st] at e
  rw [add_assoc, ← add_nsmul] at e; simpa using e
lemma markov (X : Finset Ω) (P : Ω → Prop) [DecidablePred P] (f : Ω → ℕ) (N : ℕ) (h : ∀ c ∈ X, P c → N ≤ f c) :
    N * #(X.filter P) ≤ ∑ c ∈ X, f c := by
  rw [mul_comm, ← smul_eq_mul]
  exact (card_nsmul_le_sum _ _ _ fun c hc => h c (mem_filter.1 hc).1 (mem_filter.1 hc).2).trans
    (sum_le_sum_of_subset (filter_subset _ _))
end scan

/-- Scheme, first message and a deterministic prover. O = Z[ζ_p], M = O^(H+n) with the norm of the embeddings, Nq = (O/q)^n;
symbols of a column are indexed by ZMod N (N = p^e, or the filtered count); R the ring of the quadratic checks. -/
structure Sch (N : ℕ) (O M Nq R Z Y K Ea U : Type*) [CommRing O] [NormedAddCommGroup M] [Module O M] [AddCommGroup Nq]
    [Module O Nq] [CommRing R] [AddCommGroup Z] [Module R Z] [AddCommGroup Y] [Module R Y] [Fintype Ea] where
  p' : ℕ
  hp' : p'.Prime
  hp : (2 * p' + 1).Prime
  ζ : O
  hζ : aeval ζ (cyclotomic (2 * p' + 1) ℤ) = 0
  dg : ZMod N → Ea → ℤ
  dg_inj : Function.Injective dg
  dg_le : ∀ s a, |dg s a| ≤ p'
  code : ZMod N → ℤ[X]
  code_deg : ∀ s s', (code s' - code s).natDegree < p'
  code_one : ∀ s s', s ≠ s' → ∃ i, (code s' - code s).coeff i = 1 ∨ (code s' - code s).coeff i = -1
  Tb : ℝ
  bs : ℝ
  br : ℝ
  two_le_Tb : 2 ≤ Tb
  hT : ∀ s s' (x : M), ‖aeval ζ (code s' - code s) • x‖ ≤ Tb * ‖x‖
  /-- O a domain, M torsion-free, 2 not a unit of O -/
  dom : ∀ (r : O) (x : M), r • x = 0 → r = 0 ∨ x = 0
  nu : ¬ IsUnit (2 : O)
  nz : ∀ (n : ℤ) (x : M), ‖n • x‖ = |n| * ‖x‖
  /-- the norm of the coefficients, which bounds the norm of M -/
  ns : M → ℝ
  ns_sub : ∀ x y, ns (x - y) ≤ ns x + ns y
  ns_z : ∀ (n : ℤ) (x : M), ns (n • x) = |n| * ns x
  le_ns : ∀ x, ‖x‖ ≤ ns x
  A : M →ₗ[O] Nq
  tf : ∀ (n : ℤ) (x : Nq), n ≠ 0 → |n| ≤ 2 * p' → n • x = 0 → x = 0
  th : Ea → R
  /-- the only facts used on R (R = Q with th_a = p^a, or a product of two fields as in QuarticPacking) -/
  reg : ∀ nb : Ea → ℤ, nb ≠ 0 → (∀ a, |nb a| ≤ 2 * p') → IsUnit (∑ a, nb a • th a)
  two : IsUnit (2 : R)
  ι : M →+ Z
  B : U → (Z × (K → R)) →ₗ[R] (Z × (K → R)) →ₗ[R] R
  sym : ∀ u a b, B u a b = B u b a
  l : U → Z →ₗ[R] R
  L : (Z × (K → R)) →ₗ[R] Y
  T : K → Nq
  w : Ea → Nq
  wr : Nq
  v : U → R
  uh : Y
  z : (K → ZMod N) → Ea → M
  zr : (K → ZMod N) → M

variable {N : ℕ} [NeZero N] {O M Nq R Z Y K Ea U : Type*} [CommRing O] [NormedAddCommGroup M] [Module O M] [AddCommGroup Nq]
  [Module O Nq] [CommRing R] [AddCommGroup Z] [Module R Z] [AddCommGroup Y] [Module R Y] [Fintype Ea] [Fintype K]
  [DecidableEq K] (P : Sch N O M Nq R Z Y K Ea U)
namespace Sch
noncomputable def g (s : ZMod N) : O := aeval P.ζ (P.code s)
def hat (s : ZMod N) : R := ∑ a, P.dg s a • P.th a
def om (c : K → ZMod N) : Z × (K → R) := (∑ a, P.th a • P.ι (P.z c a), fun j => P.hat (c j))
def Check (c : K → ZMod N) : Prop :=
  (∀ a, P.ns (P.z c a) ≤ P.bs) ∧ ‖P.zr c‖ ≤ P.br ∧ (∀ a, P.A (P.z c a) = P.w a + ∑ j, P.dg (c j) a • P.T j) ∧
  P.A (P.zr c) = P.wr + ∑ j, P.g (c j) • P.T j ∧ P.L (P.om c) = P.uh ∧
  ∀ u, P.B u (P.om c) (P.om c) - P.l u (P.om c).1 = P.v u
open Classical in
noncomputable def Acc : Finset (K → ZMod N) := univ.filter P.Check
def Rad : ℝ := 2 * ((2 * P.p' + 1) * P.br + P.Tb * P.bs)
def Sol (x : M) : Prop := x ≠ 0 ∧ P.A x = 0 ∧ ‖x‖ ≤ P.Rad
def nb (c c' : K → ZMod N) (j : K) (a : Ea) : ℤ := P.dg (c' j) a - P.dg (c j) a
noncomputable def cross (c c' : K → ZMod N) (j : K) (a : Ea) : M :=
  P.nb c c' j a • (P.zr c' - P.zr c) - (P.g (c' j) - P.g (c j)) • (P.z c' a - P.z c a)
/-- the common quotient (z c' a - z c a) / nb a -/
noncomputable def op (c c' : K → ZMod N) (j : K) : M :=
  Classical.epsilon fun w => ∀ a, P.z c' a - P.z c a = P.nb c c' j a • w
def Om (j : K) (w : M) : Z × (K → R) := (P.ι w, Pi.single j 1)
def Opens (j : K) (w : M) : Prop := P.A w = P.T j ∧ P.ns w ≤ 2 * P.bs ∧ P.L (P.Om j w) = 0
def Line (j : K) (c c' : K → ZMod N) : Prop := c ≠ c' ∧ ∀ i, i ≠ j → c i = c' i

lemma Line.ne {j : K} {c c' : K → ZMod N} (h : Line j c c') : c j ≠ c' j := fun e =>
  h.1 (funext fun i => by by_cases hi : i = j; exacts [hi ▸ e, h.2 i hi])
lemma dsum {G : Type*} [AddCommGroup G] (F : K → ZMod N → G) {j c c'} (h : Line j c c') :
    ∑ i, F i (c' i) - ∑ i, F i (c i) = F j (c' j) - F j (c j) := by
  rw [← sum_sub_distrib, sum_eq_single j]
  · intro i _ hi; rw [h.2 i hi, sub_self]
  · simp
lemma nb_le (c c' j a) : |P.nb c c' j a| ≤ 2 * P.p' := by
  have := P.dg_le (c' j) a; have := P.dg_le (c j) a; have := abs_sub (P.dg (c' j) a) (P.dg (c j) a); unfold nb; omega
lemma hat_unit {s s'} (h : s ≠ s') : IsUnit (P.hat s' - P.hat s) := by
  have := P.reg (fun a => P.dg s' a - P.dg s a) (fun e => h (P.dg_inj (funext fun a => (sub_eq_zero.1 (congrFun e a)).symm)))
    (fun a => by have := P.dg_le s' a; have := P.dg_le s a; have := abs_sub (P.dg s' a) (P.dg s a); omega)
  simpa only [hat, sub_smul, sum_sub_distrib] using this

/-- **Lemma D2.** Two accepted challenges on a line give a Module-SIS solution among the cross products, or else op is the
exact quotient of the differences of the responses and a short opening of column j. -/
theorem line_extract {j c c'} (h : Line j c c') (hc : P.Check c) (hc' : P.Check c') :
    (∃ a, P.Sol (P.cross c c' j a)) ∨
      P.Opens j (P.op c c' j) ∧ P.om c' = P.om c + (P.hat (c' j) - P.hat (c j)) • P.Om j (P.op c c' j) ∧
        ∀ a, P.z c' a - P.z c a = P.nb c c' j a • P.op c c' j := by
  have za : ∀ a, P.A (P.z c' a - P.z c a) = P.nb c c' j a • P.T j := fun a => by
    rw [map_sub, hc.2.2.1, hc'.2.2.1, add_sub_add_left_eq_sub, dsum (fun i s => P.dg s a • P.T i) h, ← sub_smul]; rfl
  have zr : P.A (P.zr c' - P.zr c) = (P.g (c' j) - P.g (c j)) • P.T j := by
    rw [map_sub, hc.2.2.2.1, hc'.2.2.2.1, add_sub_add_left_eq_sub, dsum (fun i s => P.g s • P.T i) h, ← sub_smul]
  have gd : P.g (c' j) - P.g (c j) = aeval P.ζ (P.code (c' j) - P.code (c j)) := by rw [map_sub]; rfl
  have n0 : ∀ a, P.ns (P.z c' a - P.z c a) ≤ 2 * P.bs := fun a => by
    linarith [P.ns_sub (P.z c' a) (P.z c a), hc.1 a, hc'.1 a]
  have n1 : ∀ a, ‖P.z c' a - P.z c a‖ ≤ 2 * P.bs := fun a => (P.le_ns _).trans (n0 a)
  have n2 : ‖P.zr c' - P.zr c‖ ≤ 2 * P.br := by linarith [norm_sub_le (P.zr c') (P.zr c), hc.2.1, hc'.2.1]
  by_cases z : ∀ a, P.cross c c' j a = 0
  swap
  · left; push Not at z; obtain ⟨a, ha⟩ := z
    refine ⟨a, ha, ?_, ?_⟩
    · rw [cross, map_sub, map_zsmul, map_smul, za, zr, smul_comm, sub_self]
    · refine (norm_sub_le _ _).trans ?_
      rw [P.nz, gd]
      have h1 := P.hT (c j) (c' j) (P.z c' a - P.z c a)
      have h2 : ((|P.nb c c' j a| : ℤ) : ℝ) ≤ 2 * P.p' + 1 := by have := P.nb_le c c' j a; exact_mod_cast (by omega)
      have h3 := mul_le_mul h2 n2 (norm_nonneg _) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left (n1 a) (by linarith [P.two_le_Tb] : 0 ≤ P.Tb)
      unfold Rad; linarith
  right
  obtain ⟨a0, h0⟩ : ∃ a, P.nb c c' j a ≠ 0 := by
    by_contra n; push Not at n
    exact h.ne (P.dg_inj (funext fun a => (sub_eq_zero.1 (n a)).symm))
  obtain ⟨i, hi⟩ := P.code_one _ _ h.ne
  have un : ∀ l : ℕ, l.Prime → l < 2 * P.p' + 1 → IsCoprime (l : O) (P.g (c' j) - P.g (c j)) := fun l hl lt =>
    gd ▸ ScalarFoldAlgebra.cyclotomic_unit P.p' l P.hp' P.hp hl lt P.ζ P.hζ _ (P.code_deg _ _) i hi
  have tfM : ∀ (n : ℤ) (x : M), n ≠ 0 → n • x = 0 → x = 0 := fun n x n0 e => by
    have := P.nz n x; rw [e, norm_zero] at this
    exact norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast abs_ne_zero.2 n0))
  obtain ⟨w, hw, hr⟩ := ScalarFoldAlgebra.unit_divisibility _ h0 _ (fun l hl dv => un l hl (by
    have := Int.le_abs_of_dvd h0 dv; have := P.nb_le c c' j a0; omega)) (P.z c' a0 - P.z c a0) (P.zr c' - P.zr c)
    (by rw [Int.cast_smul_eq_zsmul]; exact sub_eq_zero.1 (z a0))
  have all : ∀ a, P.z c' a - P.z c a = P.nb c c' j a • w := fun a => by
    have e := sub_eq_zero.1 (z a); rw [hr, smul_comm] at e
    refine sub_eq_zero.1 ((P.dom (P.g (c' j) - P.g (c j)) _ (by rw [smul_sub _ (_ - _), e, sub_self])).resolve_left fun g0 => ?_)
    have := un 2 Nat.prime_two (by have := P.hp'.two_le; omega)
    rw [g0, isCoprime_zero_right] at this; exact P.nu (by exact_mod_cast this)
  have sp : ∀ a, P.z c' a - P.z c a = P.nb c c' j a • P.op c c' j :=
    Classical.epsilon_spec (p := fun w => ∀ a, P.z c' a - P.z c a = P.nb c c' j a • w) ⟨w, all⟩
  have mv : P.om c' = P.om c + (P.hat (c' j) - P.hat (c j)) • P.Om j (P.op c c' j) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [om, Om, Prod.fst_add, Prod.smul_fst]
      simp only [hat, ← sum_sub_distrib, sum_smul, ← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [eq_add_of_sub_eq' (sp a), map_add, map_zsmul, smul_add, ← sub_smul, smul_assoc, smul_comm]; rfl
    · by_cases hi : i = j
      · subst hi; simp [om, Om]
      · simp [om, Om, hi, h.2 i hi]
  refine ⟨⟨?_, ?_, ?_⟩, mv, sp⟩
  · refine sub_eq_zero.1 (P.tf _ _ h0 (P.nb_le c c' j a0) ?_)
    rw [smul_sub, ← map_zsmul, ← sp, za, sub_self]
  · have := n0 a0; rw [sp, P.ns_z] at this
    have o : (1:ℝ) ≤ (|P.nb c c' j a0| : ℤ) := by exact_mod_cast Int.one_le_abs h0
    nlinarith [(norm_nonneg _).trans (P.le_ns (P.op c c' j))]
  · have := hc'.2.2.2.2.1; rw [mv, map_add, hc.2.2.2.2.1, map_smul] at this
    exact (P.hat_unit h.ne).smul_eq_zero.1 (by simpa using this)

def e (j : K) : K → ZMod N := Pi.single j 1
lemma e_ord (j : K) : ∀ t, 0 < t → t • (e j : K → ZMod N) = 0 → N ≤ t := fun t t0 h => by
  have := congrFun h j
  simp only [e, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at this
  exact Nat.le_of_dvd t0 ((ZMod.natCast_eq_zero_iff _ _).1 this)
lemma st_off (X : Finset (K → ZMod N)) (j c i) (h : i ≠ j) : c i = st X (e j) c i := by simp [st, e, h]
def E (W : K → M) (u : U) (i j : K) : R := P.B u (P.Om i (W i)) (P.Om j (W j))
def D (W : K → M) (u : U) (j : K) (c : K → ZMod N) : R := 2 * P.B u (P.om c) (P.Om j (W j)) - P.l u (P.ι (W j))
/-- exact short openings, linear rows, all E = 0 (the relation follows via the unpacking of packed defects) -/
def Wit (W : K → M) : Prop := (∀ j, P.Opens j (W j)) ∧ ∀ u i j, P.E W u i j = 0
/-- the pair (x,y) gives an MSIS solution: a cross product, or its opening minus W_j -/
def Brk (W : K → M) (j : K) (x y : K → ZMod N) : Prop :=
  x ≠ y ∧ ((∃ a, P.Sol (P.cross x y j a)) ∨ P.Sol (P.op x y j - W j))
lemma acc {c} : c ∈ P.Acc ↔ P.Check c := by simp [Acc]

lemma move {W : K → M} {j x y} (h : Line j x y) (hx : P.Check x) (hy : P.Check y) (o : P.Opens j (W j))
    (n : ¬ P.Brk W j x y) : P.om y = P.om x + (P.hat (y j) - P.hat (x j)) • P.Om j (W j) := by
  rcases P.line_extract h hx hy with s | ⟨s, m, -⟩
  · exact absurd ⟨h.1, .inl s⟩ n
  by_cases q : P.op x y j - W j = 0
  · rwa [sub_eq_zero.1 q] at m
  refine absurd ⟨h.1, .inr ⟨q, by rw [map_sub, s.1, o.1, sub_self], ?_⟩⟩ n
  have := norm_sub_le (P.op x y j) (W j)
  have b0 : 0 ≤ P.bs := by linarith [norm_nonneg (W j), o.2.1, P.le_ns (W j)]
  have r0 : 0 ≤ (2 * P.p' + 1) * P.br := mul_nonneg (by positivity) ((norm_nonneg _).trans hx.2.1)
  have := mul_le_mul_of_nonneg_right P.two_le_Tb b0
  unfold Rad; linarith [s.2.1, o.2.1, P.le_ns (W j), P.le_ns (P.op x y j)]
/-- **Line lemma** over R. -/
lemma lineL {W : K → M} {j x y} (h : Line j x y) (hx : P.Check x) (hy : P.Check y) (o : P.Opens j (W j))
    (n : ¬ P.Brk W j x y) (u : U) :
    P.D W u j x + (P.hat (y j) - P.hat (x j)) * P.E W u j j = 0 ∧
    ∀ i, P.D W u i y = P.D W u i x + 2 * (P.hat (y j) - P.hat (x j)) * P.E W u j i := by
  have m := P.move h hx hy o n
  have a := hy.2.2.2.2.2 u; have b := hx.2.2.2.2.2 u
  constructor
  · rw [m] at a
    refine (P.hat_unit h.ne).mul_right_eq_zero.1 ?_
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      P.sym u (P.Om j (W j)) (P.om x)] at a
    have : (P.Om j (W j)).1 = P.ι (W j) := rfl
    rw [this] at a; unfold D E; linear_combination a - b
  · intro i; unfold D E; rw [m]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

open Classical in
noncomputable def A0 (W : K → M) (u : U) (j : K) := P.Acc.filter fun c => P.D W u j c = 0
open Classical in
/-- terminal step at a fresh accepted point c -/
def Term (W : K → M) (s : U × K × K) (c : K → ZMod N) : Prop :=
  if P.E W s.1 s.2.2 s.2.2 ≠ 0 then
    P.Brk W s.2.2 c (st P.Acc (e s.2.2) c) ∨ P.Brk W s.2.2 c (st P.Acc (e s.2.2) (st P.Acc (e s.2.2) c))
  else if P.D W s.1 s.2.2 c = 0 then P.Brk W s.2.1 c (st (P.A0 W s.1 s.2.2) (e s.2.1) c)
  else P.Brk W s.2.2 c (st P.Acc (e s.2.2) c)
open Classical in
/-- prover runs of the terminal step -/
noncomputable def tcost (W : K → M) (s : U × K × K) (c : K → ZMod N) : ℕ :=
  if P.E W s.1 s.2.2 s.2.2 ≠ 0 then gap P.Acc (e s.2.2) c + gap P.Acc (e s.2.2) (st P.Acc (e s.2.2) c)
  else if P.D W s.1 s.2.2 c = 0 then gap (P.A0 W s.1 s.2.2) (e s.2.1) c else gap P.Acc (e s.2.2) c

lemma tcost_le (W s) : ∑ c ∈ P.Acc, P.tcost W s c ≤ 2 * Fintype.card (K → ZMod N) := by
  classical
  unfold tcost; split_ifs
  · exact cost2 _ _
  · rw [sum_ite]
    have a := cost1 (P.A0 W s.1 s.2.2) (e s.2.1)
    have b := (sum_le_sum_of_subset (f := gap P.Acc (e s.2.2))
      (filter_subset (fun c => ¬ P.D W s.1 s.2.2 c = 0) P.Acc)).trans (cost1 P.Acc (e s.2.2))
    rw [two_mul]; exact add_le_add a b

lemma term_fail {W : K → M} (o : ∀ j, P.Opens j (W j)) (s : U × K × K) (hE : P.E W s.1 s.2.1 s.2.2 ≠ 0) {c} (hc : c ∈ P.Acc)
    (n : ¬ P.Term W s c) : N ≤ P.tcost W s c := by
  classical
  obtain ⟨u, i, j⟩ := s
  unfold Term at n; unfold tcost
  simp only at *
  have s1 := (gap_spec (e j) hc).2
  split_ifs at n ⊢ with h1 h2
  · by_cases q : st P.Acc (e j) (st P.Acc (e j) c) = c
    · exact back2 (e_ord j) hc q
    exfalso
    have q1 : st P.Acc (e j) c ≠ c := fun z => q (by rw [z, z])
    have q2 : st P.Acc (e j) c ≠ st P.Acc (e j) (st P.Acc (e j) c) := fun z => q1 (st_inj _ hc s1 z).symm
    have s2 := (gap_spec (e j) s1).2
    push Not at n
    have a := (P.lineL ⟨q1.symm, st_off _ _ _⟩ (P.acc.1 hc) (P.acc.1 s1) (o j) n.1 u).1
    have b := (P.lineL ⟨Ne.symm q, fun i hi => (st_off _ _ _ i hi).trans (st_off _ _ _ i hi)⟩
      (P.acc.1 hc) (P.acc.1 s2) (o j) n.2 u).1
    exact h1 ((P.hat_unit (Line.ne ⟨q2, st_off _ _ _⟩)).mul_right_eq_zero.1 (by linear_combination b - a))
  · have c0 : c ∈ P.A0 W u j := by simp [A0, hc, h2]
    refine back1 (e_ord i) c0 (by_contra fun q => hE ?_)
    have s0 := (gap_spec (e i) c0).2
    rw [A0, mem_filter, ← A0] at s0
    have l : Line i c _ := ⟨Ne.symm q, st_off _ _ _⟩
    have a := (P.lineL l (P.acc.1 hc) (P.acc.1 s0.1) (o i) n u).2 j
    rw [s0.2, h2, zero_add] at a
    exact (P.two.mul (P.hat_unit l.ne)).mul_right_eq_zero.1 a.symm
  · refine back1 (e_ord j) hc (by_contra fun q => h2 ?_)
    have a := (P.lineL ⟨Ne.symm q, st_off _ _ _⟩ (P.acc.1 hc) (P.acc.1 s1) (o j) n u).1
    rwa [not_not.1 h1, mul_zero, add_zero] at a

noncomputable def W1 (c : K → ZMod N) (j : K) : M := P.op c (st P.Acc (e j) c) j
/-- Extractor: first point c (uniform), one scan per column; if W is no witness, a fresh accepted c' and the terminal. -/
def Win (sel : (K → M) → U × K × K) (c c' : K → ZMod N) : Prop :=
  (∀ j, st P.Acc (e j) c ≠ c) ∧
    ((∃ j a, P.Sol (P.cross c (st P.Acc (e j) c) j a)) ∨ P.Wit (P.W1 c) ∨ P.Term (P.W1 c) (sel (P.W1 c)) c')

open Classical in
theorem fail_count (sel : (K → M) → U × K × K)
    (hsel : ∀ W, P.E W (sel W).1 (sel W).2.1 (sel W).2.2 = 0 → ∀ u i j, P.E W u i j = 0) :
    N * ∑ c ∈ P.Acc, #(P.Acc.filter fun c' => ¬ P.Win sel c c') ≤
      (Fintype.card K + 2) * Fintype.card (K → ZMod N) * #P.Acc := by
  have pt : ∀ c ∈ P.Acc, N * #(P.Acc.filter fun c' => ¬ P.Win sel c c') ≤
      (∑ j, gap P.Acc (e j) c) * #P.Acc + 2 * Fintype.card (K → ZMod N) := fun c hc => by
    by_cases q : ∀ j, st P.Acc (e j) c ≠ c
    · refine le_add_left (le_trans (markov _ _ _ _ fun c' hc' n => ?_) (P.tcost_le (P.W1 c) (sel (P.W1 c))))
      have n' := not_or.1 fun h => n ⟨q, h⟩
      have o : ∀ j, P.Opens j (P.W1 c j) := fun j =>
        ((P.line_extract ⟨(q j).symm, st_off _ _ _⟩ (P.acc.1 hc) (P.acc.1 (gap_spec _ hc).2)).resolve_left
          fun h => n'.1 ⟨j, h⟩).1
      exact P.term_fail o _ (fun z => n'.2 (.inl ⟨o, hsel _ z⟩)) hc' fun t => n'.2 (.inr t)
    · push Not at q; obtain ⟨j, q⟩ := q
      refine le_add_right (Nat.mul_le_mul ((back1 (e_ord j) hc q).trans ?_) (card_filter_le _ _))
      exact single_le_sum (f := fun j => gap P.Acc (e j) c) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [mul_sum]; refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_comm, sum_const, smul_eq_mul, mul_comm (#P.Acc), ← add_mul, add_mul (Fintype.card K)]
  gcongr
  exact (sum_le_card_nsmul _ _ _ fun j _ => cost1 _ _).trans (by simp)

open Classical in
/-- **accepted_pair_win**: Pr over c uniform, c' uniform among accepted coins, of [c accepted and Win] ≥ ε - (K+2)/N. -/
theorem accepted_pair_win (sel : (K → M) → U × K × K)
    (hsel : ∀ W, P.E W (sel W).1 (sel W).2.1 (sel W).2.2 = 0 → ∀ u i j, P.E W u i j = 0) :
    (#P.Acc : ℝ) / Fintype.card (K → ZMod N) - (Fintype.card K + 2) / N ≤
      (∑ c ∈ P.Acc, (#(P.Acc.filter fun c' => P.Win sel c c') : ℝ) / #P.Acc) / Fintype.card (K → ZMod N) := by
  have n0 : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have o0 : (0:ℝ) < Fintype.card (K → ZMod N) := by exact_mod_cast Fintype.card_pos
  rcases (#P.Acc).eq_zero_or_pos with z | z
  · rw [card_eq_zero.1 z]; simp; positivity
  have a0 : (0:ℝ) < #P.Acc := by exact_mod_cast z
  have h : (N:ℝ) * ∑ c ∈ P.Acc, (#(P.Acc.filter fun c' => ¬ P.Win sel c c') : ℝ) ≤
      (Fintype.card K + 2) * Fintype.card (K → ZMod N) * #P.Acc := by exact_mod_cast P.fail_count sel hsel
  have s : ∑ c ∈ P.Acc, (#(P.Acc.filter fun c' => P.Win sel c c') : ℝ) =
      #P.Acc * #P.Acc - ∑ c ∈ P.Acc, (#(P.Acc.filter fun c' => ¬ P.Win sel c c') : ℝ) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun c _ => by exact_mod_cast card_filter_add_card_filter_not _
  rw [← sum_div, s]
  generalize ∑ c ∈ P.Acc, (#(P.Acc.filter fun c' => ¬ P.Win sel c c') : ℝ) = x at *
  rw [div_sub_div _ _ o0.ne' n0.ne', div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h o0.le]

/-- Expected runs: 1, the K scans, 1/ε reruns for c' (mean of the geometric law), the terminal: ≤ K + 4. -/
theorem runs (sel : (K → M) → U × K × K) :
    1 + (∑ c ∈ P.Acc, ((∑ j, gap P.Acc (e j) c : ℕ) + (Fintype.card (K → ZMod N) : ℝ) / #P.Acc +
      (∑ c' ∈ P.Acc, P.tcost (P.W1 c) (sel (P.W1 c)) c' : ℕ) / #P.Acc)) / Fintype.card (K → ZMod N)
      ≤ Fintype.card K + 4 := by
  have o0 : (0:ℝ) < Fintype.card (K → ZMod N) := by exact_mod_cast Fintype.card_pos
  have a : ∑ c ∈ P.Acc, ∑ j, gap P.Acc (e j) c ≤ Fintype.card K * Fintype.card (K → ZMod N) := by
    rw [sum_comm]; exact (sum_le_card_nsmul _ _ _ fun j _ => cost1 _ _).trans (by simp)
  have a' : ∑ c ∈ P.Acc, ((∑ j, gap P.Acc (e j) c : ℕ) : ℝ) ≤ Fintype.card K * Fintype.card (K → ZMod N) := by
    exact_mod_cast a
  have b : ∑ c ∈ P.Acc, ((Fintype.card (K → ZMod N) : ℝ) / #P.Acc +
      (∑ c' ∈ P.Acc, P.tcost (P.W1 c) (sel (P.W1 c)) c' : ℕ) / #P.Acc) ≤ 3 * Fintype.card (K → ZMod N) := by
    refine (sum_le_card_nsmul _ _ ((3:ℝ) * Fintype.card (K → ZMod N) / #P.Acc) fun c _ => ?_).trans ?_
    · have : ((∑ c' ∈ P.Acc, P.tcost (P.W1 c) (sel (P.W1 c)) c' : ℕ) : ℝ) ≤ 2 * Fintype.card (K → ZMod N) := by
        exact_mod_cast P.tcost_le _ _
      rw [← add_div]; gcongr; linarith
    · rw [nsmul_eq_mul, mul_div_left_comm]; exact mul_le_of_le_one_right (by positivity) (div_self_le_one _)
  simp only [add_assoc]; rw [sum_add_distrib, ← le_sub_iff_add_le', div_le_iff₀ o0]; linarith
/-- When the extractor wins, its candidate openings are quotients of differences of accepted responses, unless a cross product
is already a solution. -/
theorem Win.exact {sel : (K → M) → U × K × K} {c c'} (hc : c ∈ P.Acc) (w : P.Win sel c c') :
    (∃ j a, P.Sol (P.cross c (st P.Acc (e j) c) j a)) ∨ ∀ j, Line j c (st P.Acc (e j) c) ∧
      ∀ a, P.z (st P.Acc (e j) c) a - P.z c a = P.nb c (st P.Acc (e j) c) j a • P.W1 c j := by
  refine or_iff_not_imp_left.2 fun n j => ?_
  have l : Line j c (st P.Acc (e j) c) := ⟨(w.1 j).symm, st_off _ j c⟩
  exact ⟨l, ((P.line_extract l (P.acc.1 hc) (P.acc.1 (gap_spec _ hc).2)).resolve_left fun ⟨a, s⟩ => n ⟨j, a, s⟩).2.2⟩

/-- **Lemma D1, last step.** A prover that answers from columns W with all E = 0, masks Ym and Yr, and the slots l filled with the
cross terms, meets the verifier's equations at every challenge. -/
theorem complete (W : K → M) (Ym : Ea → M) (Yr : M) (Yh : Z × (K → R)) (hY : Yh = (∑ a, P.th a • P.ι (Ym a), 0))
    (hT : ∀ j, P.A (W j) = P.T j) (hL : ∀ j, P.L (P.Om j (W j)) = 0) (hE : ∀ u i j, P.E W u i j = 0)
    (hl : ∀ u j, P.l u (P.ι (W j)) = 2 * P.B u Yh (P.Om j (W j)))
    (hw : ∀ a, P.w a = P.A (Ym a)) (hwr : P.wr = P.A Yr) (hu : P.uh = P.L Yh) (hv : ∀ u, P.v u = P.B u Yh Yh - P.l u Yh.1)
    (c : K → ZMod N) (hz : ∀ a, P.z c a = Ym a + ∑ j, P.dg (c j) a • W j) (hzr : P.zr c = Yr + ∑ j, P.g (c j) • W j)
    (n1 : ∀ a, P.ns (P.z c a) ≤ P.bs) (n2 : ‖P.zr c‖ ≤ P.br) : P.Check c := by
  have o : P.om c = Yh + ∑ j, P.hat (c j) • P.Om j (W j) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [om, hY, hz, Om, hat, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, map_add, map_sum, map_zsmul, smul_add,
        sum_add_distrib, smul_sum, sum_smul]
      rw [sum_comm]
      congr 1
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [smul_comm, smul_assoc]
    · simp [om, hY, Om, Prod.snd_sum, Pi.single_apply]
  refine ⟨n1, n2, fun a => by simp [hz, hw, hT], by simp [hzr, hwr, hT], by simp [o, hu, hL], fun u => ?_⟩
  have e : ∀ i j, P.B u (P.Om i (W i)) (P.Om j (W j)) = 0 := hE u
  have f : ∀ j, (P.Om j (W j)).1 = P.ι (W j) := fun _ => rfl
  simp only [o, hv, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, e, smul_eq_mul,
    Prod.fst_add, Prod.fst_sum, Prod.smul_fst, f, hl, mul_zero, sum_const_zero, add_zero, fun j => P.sym u (P.Om j (W j)) Yh]
  rw [sum_congr rfl fun j _ => mul_left_comm (P.hat (c j)) 2 _, ← mul_sum]; ring
end Sch
end ScalarFoldExtractor
#print axioms ScalarFoldExtractor.Sch.line_extract
#print axioms ScalarFoldExtractor.Sch.accepted_pair_win
#print axioms ScalarFoldExtractor.Sch.runs
#print axioms ScalarFoldExtractor.Sch.Win.exact
#print axioms ScalarFoldExtractor.Sch.complete
