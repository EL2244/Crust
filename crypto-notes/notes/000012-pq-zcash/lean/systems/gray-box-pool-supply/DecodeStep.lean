import Mathlib
open Finset Polynomial
namespace CurveDecoding
variable {L M : Type*} [Field L] [DecidableEq L] [AddCommGroup M] [Module L M]
  (k s : ℕ) (S0 : Finset L) (wd : M →ₗ[L] (L → L))
/-- p (rho.v) = h on S0. wd rho is the word rho.v; M = L^r. -/
def Rep (ρ : M) (p h : L[X]) : Prop :=
  p ≠ 0 ∧ p.natDegree ≤ s ∧ h.degree < (k + s : ℕ) ∧ ∀ x ∈ S0, p.eval x * wd ρ x = h.eval x
/-- The fraction of rho is the polynomial f, of degree < k. -/
def Dec (ρ : M) (f : L[X]) : Prop := f.degree < k ∧ ∃ p, Rep k s S0 wd ρ p (p * f)

omit [DecidableEq L] in
theorem dm {p h : L[X]} {a b : ℕ} (hp : p.natDegree ≤ a) (hh : h.degree < b) : (p * h).degree < (b + a : ℕ) := by
  refine (degree_mul_le _ _).trans_lt ?_
  rw [add_comm, Nat.cast_add]
  by_cases z : p = 0
  · simp [z, ← Nat.cast_add, WithBot.bot_lt_iff_ne_bot]
  · rw [degree_eq_natDegree z]
    exact WithBot.add_lt_add_of_lt_of_le (by simp) hh (by exact_mod_cast hp)

variable {k s S0 wd}
/-- The identity that makes the fraction h/p well defined and L-linear in rho. -/
theorem three (hS : k + 3 * s ≤ S0.card) {ρ ρ' : M} {c : L} {p p' p'' h h' h'' : L[X]} (a : Rep k s S0 wd ρ p h)
    (b : Rep k s S0 wd ρ' p' h') (d : Rep k s S0 wd (ρ + c • ρ') p'' h'') :
    p' * (p'' * h) + C c * (p * (p'' * h')) = p * (p' * h'') := by
  have n : ((k + s + s + s : ℕ) : WithBot ℕ) ≤ S0.card := by exact_mod_cast by omega
  refine eq_of_degrees_lt_of_eval_finset_eq S0 ((degree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_ fun x hx => ?_
  · exact (dm b.2.1 (dm d.2.1 a.2.2.1)).trans_le n
  · exact (dm (natDegree_C c).le (dm a.2.1 (dm d.2.1 b.2.2.1))).trans_le n
  · exact (dm a.2.1 (dm b.2.1 d.2.2.1)).trans_le n
  · have e := d.2.2.2 x hx
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [eval_add, eval_mul, eval_C, ← a.2.2.2 x hx, ← b.2.2.2 x hx, ← e]; ring

theorem dec_lin (hS : k + 3 * s ≤ S0.card) (pin : ∀ ρ, ∃ p h, Rep k s S0 wd ρ p h) {ρ ρ' : M} (c : L) {f f'}
    (a : Dec k s S0 wd ρ f) (b : Dec k s S0 wd ρ' f') : Dec k s S0 wd (ρ + c • ρ') (f + C c * f') := by
  obtain ⟨a1, p, a⟩ := a
  obtain ⟨b1, p', b⟩ := b
  obtain ⟨p'', h, d⟩ := pin (ρ + c • ρ')
  have : h = p'' * (f + C c * f') :=
    mul_left_cancel₀ (mul_ne_zero a.1 b.1) (by linear_combination -three hS a b d)
  exact ⟨(degree_add_le _ _).trans_lt (max_lt a1 (dm (natDegree_C c).le b1)), p'', this ▸ d⟩

theorem dec_uniq (hS : k + 3 * s ≤ S0.card) {ρ : M} {f f'} (a : Dec k s S0 wd ρ f) (b : Dec k s S0 wd ρ f') :
    f = f' := by
  obtain ⟨-, p, a⟩ := a
  obtain ⟨-, p', b⟩ := b
  have := three (c := 0) hS a a (by simpa using b)
  exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero a.1 a.1) b.1) (by rw [C_0] at this; linear_combination this)

omit [DecidableEq L] in
theorem dec_zero : Dec k s S0 wd 0 0 := ⟨by simp, 1, one_ne_zero, by simp, by simp [← Nat.cast_add], by simp⟩

/-- The hypothesis pin holds for all words that are codewords outside one set of at most s points. -/
theorem pin_of_errors (T : Finset L) (hT : T.card ≤ s)
    (h : ∀ ρ, ∃ f : L[X], f.degree < k ∧ ∀ x ∈ S0, x ∉ T → f.eval x = wd ρ x) (ρ : M) :
    ∃ p h, Rep k s S0 wd ρ p h := by
  obtain ⟨f, d, e⟩ := h ρ
  have n : (Lagrange.nodal T id).natDegree ≤ s := by rw [Lagrange.natDegree_nodal]; exact hT
  refine ⟨Lagrange.nodal T id, _, Lagrange.nodal_ne_zero, n, dm n d, fun x hx => ?_⟩
  rw [eval_mul]
  by_cases m : x ∈ T
  · rw [show (Lagrange.nodal T id).eval x = 0 from Lagrange.eval_nodal_at_node (v := id) m, zero_mul, zero_mul]
  · rw [e x hx m]

/-- u agrees with the word on k+s points of S0. -/
def Fit (k s : ℕ) (S0 : Finset L) (wd : M →ₗ[L] (L → L)) (ρ : M) (u : L[X]) : Prop :=
  u.degree < k ∧ k + s ≤ (S0.filter fun x => u.eval x = wd ρ x).card

theorem fit_dec (pin : ∀ ρ, ∃ p h, Rep k s S0 wd ρ p h) {ρ u} (a : Fit k s S0 wd ρ u) : Dec k s S0 wd ρ u := by
  obtain ⟨p, h, r⟩ := pin ρ
  have n : ((k + s : ℕ) : WithBot ℕ) ≤ (S0.filter fun x => u.eval x = wd ρ x).card := by exact_mod_cast a.2
  have : h = p * u := eq_of_degrees_lt_of_eval_finset_eq _ (r.2.2.1.trans_le n) ((dm r.2.1 a.1).trans_le n)
    fun x hx => by rw [mem_filter] at hx; rw [eval_mul, hx.2, r.2.2.2 x hx.1]
  exact ⟨a.1, p, this ▸ r⟩

theorem dec_agree {ρ f} (a : Dec k s S0 wd ρ f) : S0.card ≤ (S0.filter fun x => f.eval x = wd ρ x).card + s := by
  obtain ⟨-, p, r⟩ := a
  rw [← card_filter_add_card_filter_not (s := S0) fun x => f.eval x = wd ρ x]
  refine Nat.add_le_add_left ((card_le_degree_of_subset_roots fun x hx => ?_).trans r.2.1) _
  have hx : x ∈ S0 ∧ ¬ f.eval x = wd ρ x := by simpa using hx
  rw [mem_roots r.1]
  by_contra n
  exact hx.2 (mul_left_cancel₀ n (by rw [r.2.2.2 x hx.1, eval_mul]))

/-- The polynomial that interpolates m + 1 vectors lies in a subspace at ≤ m points, or all the vectors lie in it. -/
theorem curve (m : ℕ) (w : Fin (m + 1) → L) (hw : w.Injective) (e : Fin (m + 1) → M) (U : Submodule L M)
    (T : Finset L) (hT : m < T.card) (h : ∀ a ∈ T, ∑ l, (Lagrange.basis univ w l).eval a • e l ∈ U) (l) :
    e l ∈ U := by
  by_contra n
  obtain ⟨φ, h1, h2⟩ := U.exists_dual_map_eq_bot_of_notMem n inferInstance
  have z : Lagrange.interpolate univ w (fun j => φ (e j)) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero T
      ((Lagrange.degree_interpolate_lt _ hw.injOn).trans_le (by simp; exact_mod_cast hT)) fun a ha => ?_
    have : φ _ ∈ U.map φ := Submodule.mem_map_of_mem (h a ha)
    rw [h2, Submodule.mem_bot] at this
    simpa [Lagrange.interpolate_apply, eval_finsetSum, mul_comm] using this
  have := Lagrange.eval_interpolate_at_node (r := fun j => φ (e j)) hw.injOn (mem_univ l)
  rw [z, eval_zero] at this
  exact h1 this.symm

/-- Alpha step: either at most m values of alpha admit a fitting u, or there are rows f*_l, fixed by
(S0, word) alone, each within s errors of its word, and every fitting u is sum_l L_l(alpha) * f*_l. -/
theorem alpha_step (hS : k + 3 * s ≤ S0.card) (pin : ∀ ρ, ∃ p h, Rep k s S0 wd ρ p h)
    (m : ℕ) (w : Fin (m + 1) → L) (hw : w.Injective) (e : Fin (m + 1) → M) :
    (∀ T : Finset L, (∀ a ∈ T, ∃ u, Fit k s S0 wd (∑ l, (Lagrange.basis univ w l).eval a • e l) u) → T.card ≤ m) ∨
    ∃ f : Fin (m + 1) → L[X], (∀ l, Dec k s S0 wd (e l) (f l)) ∧ ∀ a u,
      Fit k s S0 wd (∑ l, (Lagrange.basis univ w l).eval a • e l) u →
        u = ∑ l, C ((Lagrange.basis univ w l).eval a) * f l := by
  let U : Submodule L M := ⟨⟨⟨{ρ | ∃ f, Dec k s S0 wd ρ f}, fun ⟨_, a⟩ ⟨_, b⟩ =>
    ⟨_, by simpa only [one_smul] using dec_lin hS pin 1 a b⟩⟩, _, dec_zero⟩,
    fun c _ ⟨_, b⟩ => ⟨_, by simpa only [zero_add] using dec_lin hS pin c dec_zero b⟩⟩
  refine or_iff_not_imp_left.mpr fun n => ?_
  simp only [not_forall, not_le] at n
  obtain ⟨T, h, hT⟩ := n
  choose f hf using fun l => (curve m w hw e U T hT (fun a ha => (h a ha).imp fun _ => fit_dec pin) l :
    ∃ f, Dec k s S0 wd (e l) f)
  refine ⟨f, hf, fun a u hu => dec_uniq hS (fit_dec pin hu) ?_⟩
  have : ∀ (c : Fin (m + 1) → L) (I : Finset (Fin (m + 1))),
      Dec k s S0 wd (∑ l ∈ I, c l • e l) (∑ l ∈ I, C (c l) * f l) := fun c I => by
    induction I using Finset.cons_induction with
    | empty => simpa using dec_zero
    | cons l I hl ih => rw [sum_cons, sum_cons, add_comm, add_comm (C _ * _)]; exact dec_lin hS pin _ ih (hf l)
  exact this _ _

/-- Rationality: a decoded row of an F-valued word on F-points has its coefficients in F. -/
theorem rational {F : Type*} [Field F] (φ : F →+* L) (hS : k + s ≤ S0.card) {ρ f} (a : Dec k s S0 wd ρ f)
    (h : ∀ x ∈ S0, x ∈ φ.range ∧ wd ρ x ∈ φ.range) : ∃ f0 : F[X], f0.map φ = f := by
  classical
  have := dec_agree a
  obtain ⟨T, hT, c⟩ := exists_subset_card_eq (show k ≤ (S0.filter fun x => f.eval x = wd ρ x).card by omega)
  let i := Function.invFun φ
  have hi : ∀ x ∈ φ.range, φ (i x) = x := fun x hx => Function.invFun_eq hx
  have m : ∀ x ∈ T, x ∈ S0 ∧ f.eval x = wd ρ x := fun x hx => mem_filter.mp (hT hx)
  have inj : Set.InjOn i T := fun x hx y hy e => by
    rw [← hi x (h x (m x hx).1).1, e, hi y (h y (m y hy).1).1]
  refine ⟨Lagrange.interpolate T i fun x => i (wd ρ x), eq_of_degrees_lt_of_eval_finset_eq T ?_ (c ▸ a.1) fun x hx => ?_⟩
  · rw [degree_map]; exact Lagrange.degree_interpolate_lt _ inj
  · conv_lhs => rw [← hi x (h x (m x hx).1).1]
    rw [eval_map, eval₂_at_apply, Lagrange.eval_interpolate_at_node _ inj hx, hi _ (h x (m x hx).1).2, (m x hx).2]

/-- The common set S' of Lemma 7: rows that decode agree with their words on one subset that misses at most s points. -/
theorem common_set [Fintype L] (hS : k + 3 * s ≤ S0.card) (hL : S0.card < Fintype.card L)
    (pin : ∀ ρ, ∃ p h, Rep k s S0 wd ρ p h) {I : Type*} [Fintype I] (e : I → M) (f : I → L[X])
    (hf : ∀ l, Dec k s S0 wd (e l) (f l)) :
    S0.card ≤ (S0.filter fun x => ∀ l, (f l).eval x = wd (e l) x).card + s := by
  classical
  let ε : L → I → L := fun x l => (f l).eval x - wd (e l) x
  let φ : L → (I → L) →ₗ[L] L := fun x => ∑ l, ε x l • LinearMap.proj l
  have φa : ∀ x κ, φ x κ = ∑ l, ε x l * κ l := fun x κ => by simp [φ]
  let H : L → Submodule L (I → L) := fun x => if ε x = 0 then ⊥ else LinearMap.ker (φ x)
  by_cases z : ∀ x ∈ S0, ε x = 0
  · rw [filter_true_of_mem fun x hx l => sub_eq_zero.mp (congrFun (z x hx) l)]; omega
  simp only [not_forall] at z
  obtain ⟨x0, -, h0⟩ := z
  obtain ⟨l0, -⟩ := Function.ne_iff.mp h0
  have : Nonempty I := ⟨l0⟩
  have top : ∀ x, H x ≠ ⊤ := fun x => by
    simp only [H]; split_ifs with h
    · exact bot_ne_top
    · obtain ⟨l, hl⟩ := Function.ne_iff.mp h
      intro t
      have : Pi.single l (1 : L) ∈ LinearMap.ker (φ x) := t ▸ Submodule.mem_top
      rw [LinearMap.mem_ker, φa, sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)] at this
      exact hl (by simpa using this)
  obtain ⟨κ, -, hκ⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt S0 H top (by simpa using hL))
  have d : ∀ J : Finset I, Dec k s S0 wd (∑ l ∈ J, κ l • e l) (∑ l ∈ J, C (κ l) * f l) := fun J => by
    induction J using Finset.cons_induction with
    | empty => simpa using dec_zero
    | cons l J hl ih => rw [sum_cons, sum_cons, add_comm, add_comm (C _ * _)]; exact dec_lin hS pin _ ih (hf l)
  refine (dec_agree (d univ)).trans (Nat.add_le_add_right (card_le_card fun x hx => ?_) _)
  rw [mem_filter] at hx ⊢
  refine ⟨hx.1, fun l => by_contra fun n => hκ ?_⟩
  have ne : ε x ≠ 0 := fun e => n (sub_eq_zero.mp (congrFun e l))
  refine Set.mem_iUnion₂.mpr ⟨x, hx.1, ?_⟩
  simp only [H, if_neg ne, SetLike.mem_coe, LinearMap.mem_ker, φa, ε, sub_mul, sum_sub_distrib]
  have := hx.2
  simp only [eval_finsetSum, eval_mul, eval_C, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  simp only [mul_comm _ (κ _)]
  exact sub_eq_zero.mpr this

/-- Failure event 5. Ψ f is the polynomial (Φ + Ω)(W(Z), Z) of the rows f, and chk u α is (Φ + Ω)(u, α).
Once P is sent, there is a set T of at most d values such that, for α outside T, a fitting u that passes the
check at α forces the decoded rows to exist, u = W(α) and P = Ψ f. -/
theorem alpha_event (hS : k + 3 * s ≤ S0.card) (pin : ∀ ρ, ∃ p h, Rep k s S0 wd ρ p h)
    (m : ℕ) (w : Fin (m + 1) → L) (hw : w.Injective) (e : Fin (m + 1) → M) (d : ℕ) (hd : m ≤ d)
    (Ψ : (Fin (m + 1) → L[X]) → L[X]) (chk : L[X] → L → L) (hΨ : ∀ f, (Ψ f).natDegree ≤ d)
    (hc : ∀ f a, (Ψ f).eval a = chk (∑ l, C ((Lagrange.basis univ w l).eval a) * f l) a)
    (P : L[X]) (hP : P.natDegree ≤ d) [Fintype L] :
    ∃ T : Finset L, T.card ≤ d ∧ ∀ a ∉ T, ∀ u, Fit k s S0 wd (∑ l, (Lagrange.basis univ w l).eval a • e l) u →
      P.eval a = chk u a → ∃ f : Fin (m + 1) → L[X], (∀ l, Dec k s S0 wd (e l) (f l)) ∧
        u = ∑ l, C ((Lagrange.basis univ w l).eval a) * f l ∧ P = Ψ f := by
  classical
  rcases alpha_step hS pin m w hw e with h | ⟨f, hf, hu⟩
  · refine ⟨univ.filter fun a => ∃ u, Fit k s S0 wd (∑ l, (Lagrange.basis univ w l).eval a • e l) u,
      (h _ fun a ha => (mem_filter.mp ha).2).trans hd, fun a ha u fit _ => absurd ?_ ha⟩
    exact mem_filter.mpr ⟨mem_univ _, u, fit⟩
  · by_cases q : P = Ψ f
    · exact ⟨∅, by simp, fun a _ u fit _ => ⟨f, hf, hu a u fit, q⟩⟩
    · refine ⟨(P - Ψ f).roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        ((natDegree_sub_le _ _).trans (max_le hP (hΨ f)))), fun a ha u fit c => absurd ?_ ha⟩
      rw [Multiset.mem_toFinset, mem_roots (sub_ne_zero.mpr q), IsRoot, eval_sub, c, hc, ← hu a u fit, sub_self]

/-- Failure event 4. The weights are distinct monomials of degree 1 or 2 in the challenges β, c₀ is the share of the
masks, and v lists the values of the constraints. If one is violated, the weighted sum vanishes for a fraction
at most 2/|L| of the challenges. -/
theorem beta_event [Fintype L] {n : ℕ} {J : Type*} [Fintype J] (mon : J → (Fin n →₀ ℕ)) (hm : mon.Injective)
    (h1 : ∀ j, mon j ≠ 0) (h2 : ∀ j, (mon j).degree ≤ 2) (c₀ : L) (v : J → L) (hv : v ≠ 0) :
    ((univ.filter fun β : Fin n → L => c₀ + ∑ j, ((mon j).prod fun i r => β i ^ r) * v j = 0).card : ℚ≥0)
      / Fintype.card L ^ n ≤ 2 / Fintype.card L := by
  classical
  let p : MvPolynomial (Fin n) L := MvPolynomial.C c₀ + ∑ j, MvPolynomial.monomial (mon j) (v j)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have p0 : p ≠ 0 := fun z => hj (by
    have := congrArg (fun q : MvPolynomial (Fin n) L => q.coeff (mon j)) z
    simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, hm.eq_iff, (h1 j).symm]
      using this)
  have pd : p.totalDegree ≤ 2 := (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
    (MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (h2 j)))
  have := MvPolynomial.schwartz_zippel_totalDegree p0 (univ : Finset L)
  simp only [Fintype.piFinset_univ, card_univ] at this
  refine le_trans (le_of_eq ?_) (this.trans (by gcongr; exact_mod_cast pd))
  congr 3
  ext β
  simp [p, MvPolynomial.eval_monomial, mul_comm]
end CurveDecoding
#print axioms CurveDecoding.pin_of_errors
#print axioms CurveDecoding.alpha_step
#print axioms CurveDecoding.common_set
#print axioms CurveDecoding.rational
#print axioms CurveDecoding.alpha_event
#print axioms CurveDecoding.beta_event
