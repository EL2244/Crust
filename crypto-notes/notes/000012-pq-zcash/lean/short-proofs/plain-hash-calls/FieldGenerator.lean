import Fields
import HalfFieldChains
/-! The generator: any root x of X^64 + X^4 + X^3 + X + 1 has degree 64; σ_6; interpolants. -/
open Finset Polynomial
namespace HashRowRounds
variable {F : Type} [Field F]
def ev (x : F) (n N : ℕ) : F := ∑ i ∈ range n, if N.testBit i then x ^ i else 0
def mulx (N : ℕ) : ℕ := 2 * N ^^^ if N.testBit 63 then 27 else 0
def hn : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, N => mulx (mulx (hn n (N / 2))) ^^^ N % 2
def sqr (N : ℕ) : ℕ := hn 64 N % 2 ^ 64
def trc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, N => trc n (sqr N) ^^^ N

lemma ev_succ (x : F) (n N : ℕ) : ev x (n + 1) N = x * ev x n (N / 2) + if N % 2 = 1 then 1 else 0 := by
  simp [ev, sum_range_succ', Nat.testBit_succ, mul_sum, pow_succ']
lemma ev_zero (x : F) (n : ℕ) : ev x n 0 = 0 := by simp [ev]
variable [CharP F 2] {x : F}
lemma ev_xor (n a b : ℕ) : ev x n (a ^^^ b) = ev x n a + ev x n b := by
  simp only [ev, ← sum_add_distrib, Nat.testBit_xor]
  exact sum_congr rfl fun i _ => by cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

section
variable (hx : x ^ 64 = x ^ 4 + x ^ 3 + x + 1)
include hx
lemma ev_mulx (N : ℕ) : ev x 64 (mulx N) = x * ev x 64 N := by
  have e : ev x 64 27 = x ^ 64 := by
    rw [hx, ev_succ, ev_succ, ev_succ, ev_succ, ev_succ]; norm_num [ev_zero]; ring
  rw [mulx, ev_xor, ev_succ x 63 (2 * N), Nat.mul_div_cancel_left _ two_pos, if_neg (by omega), ev.eq_1 x 64 N, sum_range_succ, ← ev]
  split_ifs
  · rw [e]; ring
  · simp [ev_zero]
lemma ev_hn (n : ℕ) : ∀ N, ev x 64 (hn n N) = ev x n N ^ 2 := by
  induction n with
  | zero => intro N; simp [hn, ev]
  | succ n ih =>
    intro N
    rw [hn, ev_xor, ev_mulx hx, ev_mulx hx, ih, ev_succ x n, ev_succ x 63, CharTwo.add_sq, show N % 2 / 2 = 0 by omega, ev_zero,
      Nat.mod_mod]
    split_ifs <;> ring
lemma ev_sqr (N : ℕ) : ev x 64 (sqr N) = ev x 64 N ^ 2 := by
  rw [← ev_hn hx]
  exact sum_congr rfl fun i hi => by rw [sqr, Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hi), Bool.true_and]
lemma ev_iter (n : ℕ) : ∀ N, ev x 64 (sqr^[n] N) = ev x 64 N ^ 2 ^ n ∧ ev x 64 (trc n N) = tr n (ev x 64 N) := by
  induction n with
  | zero => intro N; simp [trc, tr, ev_zero]
  | succ n ih =>
    intro N
    rw [Function.iterate_succ_apply, (ih _).1, trc, ev_xor, (ih _).2, ev_sqr hx, tr, tr, sum_range_succ']
    simp only [← pow_mul, ← pow_succ', pow_zero, pow_one, and_self]
lemma frob : x ^ 2 ^ 64 = x ∧ x ^ 2 ^ 32 ≠ x := by
  have e2 : ev x 64 2 = x := by rw [ev_succ, ev_succ]; norm_num [ev_zero]
  have e1 : ev x 64 1 = 1 := by rw [ev_succ]; norm_num [ev_zero]
  have c1 : sqr^[64] 2 = 2 := by decide +kernel
  have c2 : trc 64 (2 ^ 61) = 1 := by decide +kernel
  refine ⟨by rw [← e2, ← (ev_iter hx 64 2).1, c1], fun h => ?_⟩
  have := (ev_iter hx 64 (2 ^ 61)).2
  rw [c2, e1, trace_half (N := 32)] at this
  · exact one_ne_zero this
  · rw [ev, sum_pow_char_pow]
    exact sum_congr rfl fun i _ => by split_ifs; exacts [by rw [pow_right_comm, h], zero_pow (by positivity)]

open IntermediateField in
lemma root_deg [Algebra (ZMod 2) F] : IsIntegral (ZMod 2) x ∧ (minpoly (ZMod 2) x).natDegree = 64 := by
  have hm : (X ^ 64 - (X ^ 4 + X ^ 3 + X + 1) : (ZMod 2)[X]).Monic := by monicity!
  have hd : (X ^ 64 - (X ^ 4 + X ^ 3 + X + 1) : (ZMod 2)[X]).natDegree = 64 := by compute_degree!
  have h0 : aeval x (X ^ 64 - (X ^ 4 + X ^ 3 + X + 1) : (ZMod 2)[X]) = 0 := by simp [hx]
  have hi : IsIntegral (ZMod 2) x := ⟨_, hm, h0⟩
  have le := (natDegree_le_natDegree (minpoly.min _ x hm h0)).trans hd.le
  have pos := minpoly.natDegree_pos hi
  have := adjoin.finiteDimensional hi
  have := Module.finite_of_finite (ZMod 2) (M := (ZMod 2)⟮x⟯)
  have := Fintype.ofFinite (ZMod 2)⟮x⟯
  have e := congrArg Subtype.val (FiniteField.pow_card (AdjoinSimple.gen (ZMod 2) x))
  rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, adjoin.finrank hi] at e
  generalize (minpoly (ZMod 2) x).natDegree = d at *
  have p : ∀ n, Function.IsPeriodicPt (· ^ 2) n x ↔ x ^ 2 ^ n = x := fun n => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, pow_iterate]
  have k : ∀ d < 64, 0 < d → Nat.gcd d 64 ∣ 32 := by decide +kernel
  refine ⟨hi, le.antisymm (not_lt.mp fun h => (frob hx).2 ((p _).mp ?_))⟩
  exact (((p d).mpr e).gcd ((p 64).mpr (frob hx).1)).trans_dvd (k d h pos)

open IntermediateField in
/-- Both hypotheses on x (independence; H invertible over F_2) hold for the modulus X^64 + X^4 + X^3 + X + 1. -/
theorem modulus [Algebra (ZMod 2) F] : (LinearIndependent (ZMod 2) fun j : Fin 64 => x ^ (j : ℕ)) ∧
    ∃ Hi : ℕ → ℕ → F, (∀ i k, Hi i k = 0 ∨ Hi i k = 1) ∧ Dual 6 x Hi := by
  obtain ⟨hi, hd⟩ := root_deg hx
  have := adjoin.finiteDimensional hi
  have := Module.finite_of_finite (ZMod 2) (M := (ZMod 2)⟮x⟯)
  exact ⟨hd ▸ linearIndependent_pow x, dual_of_basis (algebraMap (ZMod 2)⟮x⟯ F) (adjoin.powerBasis hi) hd⟩
end

open IntermediateField in
theorem root_192 : ∃ x : GaloisField 2 192, x ^ 64 = x ^ 4 + x ^ 3 + x + 1 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ 64 - (X ^ 4 + X ^ 3 + X + 1) : (AlgebraicClosure (ZMod 2))[X])
    (degree_ne_of_natDegree_ne (n := 0) (ne_of_eq_of_ne (b := 64) (by compute_degree!) (by norm_num)))
  have hx : x ^ 64 = x ^ 4 + x ^ 3 + x + 1 := by simpa [sub_eq_zero] using hx
  obtain ⟨hi, hd⟩ := root_deg hx
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := (ZMod 2)⟮x⟯) (L := GaloisField 2 192)
    (by rw [adjoin.finrank hi, hd, GaloisField.finrank 2 (by norm_num)]; norm_num)
  let g := AdjoinSimple.gen (ZMod 2) x
  have e : g ^ 64 = g ^ 4 + g ^ 3 + g + 1 := Subtype.ext hx
  exact ⟨f g, by simpa using congrArg f e⟩

omit [CharP F 2] in
/-- σ_6 as the verifier computes it -/
theorem sigma6 {D : Finset F} (hD : D.card = 64) (h : ∀ u ∈ D, u ^ 64 + u ^ 16 + u ^ 4 + u = 0) (z : F) :
    ∏ u ∈ D, (z - u) = z ^ 64 + z ^ 16 + z ^ 4 + z := by
  have e : (X ^ 64 + X ^ 16 + X ^ 4 + X : F[X]) = ∏ u ∈ D, (X - C u) :=
    eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun u _ => monic_X_sub_C u) (by monicity!)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab => pairwise_coprime_X_sub_C Function.injective_id hab)
        fun u k => dvd_iff_isRoot.mpr (by simpa using h u k))
      (le_trans (by compute_degree) ((natDegree_finset_prod_X_sub_C_eq_card D id).trans hD).ge)
  simpa [eval_prod] using (congrArg (eval z) e).symm

omit [CharP F 2] in
theorem interp {D : Finset F} (hD : D.card = 64) (f : F → F) : ∃ p : F[X], p.natDegree ≤ 63 ∧ ∀ u ∈ D, p.eval u = f u := by
  classical
  refine ⟨Lagrange.interpolate D id f, natDegree_le_of_degree_le ?_, fun u hu => Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hu⟩
  simpa [hD] using Lagrange.degree_interpolate_le (s := D) (v := id) f (Set.injOn_id _)
end HashRowRounds
