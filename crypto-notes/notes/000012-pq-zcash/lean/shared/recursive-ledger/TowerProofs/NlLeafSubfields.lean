import TowerProofs.BuiltBasis
import TowerProofs.BuiltConstants
import TowerProofs.LaurentKeccakStages
/-! The fields of the NL leaf inside Q: F = GF(2^16), k = GF(2^64); symbol basis, cell basis, coordinates in powers of zeta; the skip basis of RK. -/
open Finset Classical Polynomial
namespace TowerProofs
attribute [local irreducible] instFintypeQ
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
/-- the elements fixed by the n-th power of Frobenius -/
def fix (K : Type) [Field K] [CharP K 2] (n : ℕ) : Subfield K := RingHom.eqLocusField (iterateFrobenius K 2 n) (RingHom.id K)
theorem mem_fix {n} {x : K} : x ∈ fix K n ↔ x ^ 2 ^ n = x := Iff.rfl
theorem fix_mul {n} (m) {x : K} (h : x ∈ fix K n) : x ∈ fix K (n * m) := by
  induction m with
  | zero => simp [mem_fix]
  | succ m ih => rw [mem_fix, Nat.mul_succ, pow_add, pow_mul, mem_fix.mp ih, mem_fix.mp h]
variable {cb : ℕ → K} (hC : Cantor cb)
include hC
theorem om16 {x} (h : x < 2 ^ 16) : om cb x ∈ fix K 16 := by
  have a : ∀ n x, x < 2 ^ 32 → (fun y : K => y * y + y)^[n] (om cb x) = om cb (x / 2 ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro x l; rw [Function.iterate_succ_apply, om_shift hC l, ih _ (by omega), Nat.div_div_eq_div_mul, pow_succ']
  have b : ∀ j (y : K), (fun y : K => y * y + y)^[2 ^ j] y = y ^ 2 ^ 2 ^ j + y := fun j => by
    induction j with
    | zero => intro y; simp [sq]
    | succ j ih => intro y; rw [pow_succ, mul_two, Function.iterate_add_apply, ih, ih, add_pow_char_pow, ← pow_mul, ← pow_add]; linear_combination y ^ 2 ^ 2 ^ j * two0 (K := K)
  have := (b 4 _).symm.trans (a (2 ^ 4) x (by omega))
  rw [show 2 ^ 4 = 16 from rfl, Nat.div_eq_of_lt h, show om cb 0 = 0 by simp [om]] at this
  exact CharTwo.add_eq_zero.mp this
theorem fix16 {a : K} (h : a ∈ fix K 16) : ∃ x < 2 ^ 16, om cb x = a := by
  by_contra n; push Not at n
  have := fun x (l : x < 2 ^ 16) => mem_fix.mp (om16 hC l)
  have i : Set.InjOn (om cb) (range (2 ^ 16)) := fun a x b y => om_inj hC 16 (by norm_num) a (mem_range.mp x) b (mem_range.mp y)
  rw [mem_fix] at h
  have N1 : 1 < 2 ^ 16 := by norm_num
  generalize 2 ^ 16 = N at *
  refine FiniteField.X_pow_card_sub_X_ne_zero K N1 (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert a ((range N).image (om cb))) ?_ ?_)
  · simp only [mem_insert, mem_image, mem_range, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rintro _ (rfl | ⟨x, l, rfl⟩); exacts [h, this x l]
  · rw [card_insert_of_notMem (by simpa using n), card_image_of_injOn i, card_range, FiniteField.X_pow_card_sub_X_natDegree_eq K N1]; omega
theorem card16 : Fintype.card (fix K 16) = 2 ^ 16 := ((Fintype.card_fin _).symm.trans (Fintype.card_of_bijective (f := fun x : Fin (2 ^ 16) => (⟨_, om16 hC x.2⟩ : fix K 16))
  ⟨fun a b e => Fin.ext (om_inj hC 16 (by norm_num) _ a.2 _ b.2 (congrArg Subtype.val e)), fun a => let ⟨x, l, e⟩ := fix16 hC a.2; ⟨⟨x, l⟩, Subtype.ext e⟩⟩)).symm
/-- NL.OK.cd and bs -/
theorem cd16 : (∃ cd : fix K 16 → ℕ → K, (∀ a c, Bit (cd a c)) ∧ ∀ a, algebraMap _ K a = ∑ c ∈ range 16, cb c * cd a c) := by
  choose x l e using fun a : fix K 16 => fix16 hC a.2
  refine ⟨fun a c => if (x a).testBit c then 1 else 0, fun a c => by unfold Bit; dsimp only; split_ifs <;> simp, fun a => (e a).symm.trans ?_⟩
  rw [om, ← sum_subset (range_mono (show 16 ≤ 32 by norm_num)) fun c _ m => if_neg (by
    rw [Nat.testBit_lt_two_pow ((l a).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp (mt mem_range.mpr m))))]; simp)]
  simp
/-- SP.OK.crd and NL.OK.xj: outside GF(2^64) the powers 0..7 are a basis over GF(2^16) -/
theorem basis8 (q : Fintype.card K = 2 ^ 128) {z : K} (h : z ∉ fix K 64) : ∃ b : Module.Basis (Fin 8) (fix K 16) K, ∀ a, b a = z ^ (a : ℕ) := by
  have r : Module.finrank (fix K 16) K = 8 := by
    have := Module.card_eq_pow_finrank (K := fix K 16) (V := K); rw [q, card16 hC, ← pow_mul] at this
    have := Nat.pow_right_injective (le_refl 2) this; omega
  have i : IsIntegral (fix K 16) z := Algebra.IsIntegral.isIntegral z
  have d : (minpoly (fix K 16) z).natDegree = 8 := by
    by_contra n
    have dv : (minpoly (fix K 16) z).natDegree ∣ 8 := r ▸ minpoly.degree_dvd i
    have := Fintype.ofFinite (IntermediateField.adjoin (fix K 16) {z})
    have c := Module.card_eq_pow_finrank (K := fix K 16) (V := IntermediateField.adjoin (fix K 16) {z})
    have p := congrArg Subtype.val (FiniteField.pow_card (IntermediateField.AdjoinSimple.gen (fix K 16) z))
    rw [c, IntermediateField.adjoin.finrank i, card16 hC, ← pow_mul] at p
    generalize (minpoly (fix K 16) z).natDegree = d at *
    have := Nat.le_of_dvd (by norm_num) dv
    have := fix_mul (4 / d) (mem_fix.mpr (show z ^ 2 ^ (16 * d) = z by simpa using p))
    interval_cases d <;> first | exact h this | omega
  have li := linearIndependent_pow (K := fix K 16) z
  rw [d] at li
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [r]), fun a => by simp⟩
theorem crd8 (q : Fintype.card K = 2 ^ 128) : ∃ crd : K → Fin 8 → K →ₗ[fix K 16] fix K 16, ∀ z, z ∉ fix K 64 → ∀ y, ∑ a, algebraMap _ K (crd z a y) * z ^ (a : ℕ) = y := by
  choose b hb using fun z (h : z ∉ fix K 64) => basis8 hC q h
  exact ⟨fun z a => if h : z ∉ fix K 64 then (b z h).coord a else 0, fun z h y => by simpa only [dif_pos h, ← hb z h, ← Algebra.smul_def, Module.Basis.coord_apply] using (b z h).sum_repr y⟩
/-- RK.OK.XB -/
theorem xb_ok : ∀ i < 382, Deg 381 (fun z : K => (XP i).eval z) ∧ ∑ d ∈ range 128, (XP i).eval (om cb d) = if i = 127 then 1 else 0 := fun i l => by
  refine ⟨⟨_, (XP_mon i).2.le.trans (by omega), fun _ => rfl⟩, ?_⟩
  have : ∀ n ≤ 31, ∀ i, ∑ d ∈ range (2 ^ n), (XP i).eval (om cb d) = if i + 1 = 2 ^ n then (1 : K) else 0 := fun n => by
    induction n with
    | zero =>
      intro _ i; induction i using Nat.strong_induction_on with | _ i ih => ?_
      rw [XP]; split_ifs with a b b <;> try omega
      · simp
      · have := ih (i / 2) (by omega)
        rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [om, e, eval_comp, show i % 2 = 0 → i / 2 ≠ 0 by omega] at this ⊢
        exact this
    | succ n ih =>
      intro m i
      have p := Nat.pow_le_pow_right two_pos m
      rw [sum_pow, sum_congr rfl (g := fun d => if i % 2 = 1 then (XP (i / 2)).eval (om cb d) else 0) fun d k => ?_]
      · split_ifs with a b b <;> simp only [ih (by omega), sum_const_zero] <;> first | omega | (rw [if_pos (by omega)]) | (rw [if_neg (by omega)])
      · have k := mem_range.mp k
        have q : (2 * d + 1) / 2 = d := by omega
        have b : om cb (2 * d + 1) = om cb (2 * d) + 1 := by simp only [om, sum_range_succ' _ 31, Nat.testBit_succ, q, Nat.mul_div_cancel_left _ two_pos]; simp [hC.1]
        simp only [XP_eq i, eval_mul, eval_comp, eval_add, eval_pow, eval_X, sq, om_shift hC (show 2 * d < 2 ^ 32 by omega), om_shift hC (show 2 * d + 1 < 2 ^ 32 by omega), q, Nat.mul_div_cancel_left _ two_pos]
        rw [b]; rcases Nat.mod_two_eq_zero_or_one i with e | e <;> simp [e, ← add_mul, ← add_assoc, CharTwo.add_self_eq_zero]
  exact (this 7 (by norm_num) i).trans (if_congr (by omega) rfl rfl)
omit hC in
theorem X_out : Q.of 2 ∉ fix Q 64 := fun h => by
  have : ∀ n (x : Q), @Eq Q (x ^ 2 ^ n) (Q.ksq n x) := fun n => by
    induction n with
    | zero => exact pow_one
    | succ n ih => intro x; rw [pow_succ' 2, pow_mul, ih, sq, mul_k]; rfl
  exact Q.cert64.1 (by rw [show Q.ksq 64 2#128 = 2#128 from (this 64 _).symm.trans h]; rfl)
#print axioms crd8
#print axioms xb_ok
end TowerProofs
