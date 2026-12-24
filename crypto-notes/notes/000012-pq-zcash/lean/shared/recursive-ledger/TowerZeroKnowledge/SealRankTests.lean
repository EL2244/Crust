import TowerZeroKnowledge.MaskedSealZk
import TowerZeroKnowledge.MaskedTopRankTest
/-! The rank tests of the code give the tests of the model. -/
open Finset Classical
namespace TowerProofs.ReferenceVerifier.AP
open VO Vs
attribute [local irreducible] instFintypeQ
variable (L : Lu) (η : ℕ → List Q) (X : List ℕ)
/-- conjugate j.2 of pin j.1 on the first 1,024 coefficients -/
noncomputable def cj (j : Fin L.np × Fin 4) (c : ℕ) : Q := (iterateFrobenius Q 2 32)^[j.2] (eqT (((η j.1).drop 8).take 10) c)
/-- the opened points and the conjugates of the pins are independent -/
def Rk : Prop := ∀ (a : ℕ → Q) (b : _ → Q), (∀ c < 1024, ∑ x ∈ X.toFinset, a x * (rs cbQ (L.N + 1) L.k L.nv).gen x c + ∑ j, b j * cj L η j c = 0) → (∀ x ∈ X, a x = 0) ∧ ∀ j, b j = 0
variable {L η X}
/-- if Rk holds for X, and all rows of X and the pin conjugates kill F but row y does not, then y ∉ X and Rk holds for y :: X -/
theorem Rk.cons (r : Rk L η X) {F : ℕ → Q} {y} (a : ∀ x ∈ X, ∑ c ∈ range 1024, (rs cbQ (L.N + 1) L.k L.nv).gen x c * F c = 0) (b : ∀ j, ∑ c ∈ range 1024, cj L η j c * F c = 0)
    (n : ∑ c ∈ range 1024, (rs cbQ (L.N + 1) L.k L.nv).gen y c * F c ≠ 0) : y ∉ X ∧ Rk L η (y :: X) := by
  refine ⟨fun m => n (a y m), fun u v e => ?_⟩
  rw [List.toFinset_cons] at e; simp only [sum_insert (mt List.mem_toFinset.1 fun m => n (a y m))] at e
  have := sum_eq_zero (s := range 1024) fun c m => mul_eq_zero_of_left (e c (mem_range.1 m)) (F c)
  simp only [add_mul, sum_add_distrib, sum_mul, mul_assoc] at this
  rw [sum_comm (s := range 1024), sum_comm (s := range 1024)] at this
  simp only [← mul_sum, b, mul_zero, sum_const_zero, add_zero] at this
  rw [sum_eq_zero (s := X.toFinset) fun x m => by rw [a x (List.mem_toFinset.1 m), mul_zero], add_zero, mul_eq_zero_iff_right n] at this
  exact (r u v fun c l => by simpa only [this, zero_mul, zero_add] using e c l).imp_left fun z => List.forall_mem_cons.2 ⟨this, z⟩
theorem Rk.rank_full (r : Rk L η X) (k : 1024 ≤ L.k) (l : ∀ q < L.np, 18 ≤ (η q).length ∧ 1 ∉ (η q).drop 18) : TsZero L η X := fun a b h => by
  have nz : ∀ z : List Q, 1 ∉ z → eqT z 0 ≠ 0 := fun z => by
    induction z with | nil => simp [eqT] | cons x z i => exact fun n => mul_ne_zero (sub_ne_zero.2 (List.ne_of_not_mem_cons n)) (i (List.not_mem_of_not_mem_cons n))
  obtain ⟨g, f, e1, e2⟩ := descend (m := 1024) (iterateFrobenius Q 2 32) (fun x => by simp only [iterateFrobenius_def, ← pow_mul]; rw [show 2 ^ 32 * 2 ^ 32 * 2 ^ 32 * 2 ^ 32 = 2 ^ 128 by norm_num, ← card_Q, FiniteField.pow_card]) (θ := Q.of 2) (by
    have : ∀ n (x : Q), x ^ 2 ^ n = (fun y => y * y)^[n] x := fun n x => by induction n with | zero => simp | succ n ih => rw [pow_succ, pow_mul, ih, Function.iterate_succ_apply', pow_two]
    simp only [iterateFrobenius_def, this]; decide +kernel) (fun y : X.toFinset => (rs cbQ (L.N + 1) L.k L.nv).gen y) (fun y c => rs_fix cantorQ ..) (fun q : Fin L.np => eqT (((η q).drop 8).take 10))
    (Fintype.linearIndependent_iff.2 fun g e => by
      have := r (fun x => if m : x ∈ X.toFinset then g (.inl ⟨x, m⟩) else 0) (fun j => g (.inr j)) fun c l => by
        rw [← sum_coe_sort]; simpa only [Fintype.sum_sum_type, coe_mem, dite_true, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, cj] using congrFun e ⟨c, l⟩
      rintro (x | j); exacts [(dif_pos x.2).symm.trans (this.1 x (List.mem_toFinset.1 x.2)), this.2 j]) (a ·) (h ·) fun q => b q / eqT ((η q).drop 18) 0
  have s : ∀ n, 1024 ≤ n → ∀ v : ℕ → Q, ∑ c ∈ range n, v c * ex0 g c = ∑ c : Fin 1024, v c * g c := fun n l v => by
    rw [← sum_subset (range_mono l) fun c _ y => by rw [ex0, dif_neg (mt mem_range.2 y), mul_zero], sum_range]; exact sum_congr rfl fun c _ => by rw [ex0, dif_pos c.2]
  refine ⟨ex0 g, fun c => ⟨by unfold ex0; split; exacts [f _, zero_pow (by positivity)], fun n => dif_neg (by omega)⟩, fun y m => by rw [← e1 ⟨y, List.mem_toFinset.2 m⟩, ← s _ k]; simp only [enc, Code.enc, mul_comm]; rfl, fun q m => ?_⟩
  have := l q m; have t : (((η q).drop 8).take 10).length = 10 := by simp; omega
  rw [prw, mle_eq, TowerProofs.ip, s _ (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (show 10 ≤ _ by simp; omega))), ← div_mul_cancel₀ (b q) (nz _ this.2), ← e2 ⟨q, m⟩, sum_mul]
  refine sum_congr rfl fun c _ => ?_
  conv_lhs => rw [← List.take_append_drop 10 ((η q).drop 8), eqT_app, t, show 2 ^ 10 = 1024 from rfl, Nat.mod_eq_of_lt c.2, Nat.div_eq_of_lt c.2, List.drop_drop]
  ring
/-- if the products eq(z, ρ) TF_c span K over F2, then TsField z -/
theorem eq_tf_span {z} (h : ∀ a, ∃ β : T2 Q, (∀ ρ c, Bit (β ρ c)) ∧ ∑ ρ ∈ range 128, ∑ c ∈ range 32, eqT z ρ * tfQ c * β ρ c = a) : TsField z := fun a =>
  have ⟨β, u, v⟩ := h a; ⟨sy β, sy_fq u, by simpa only [sy, mul_sum, mul_assoc] using v⟩
#print axioms Rk.cons
#print axioms Rk.rank_full
end TowerProofs.ReferenceVerifier.AP
