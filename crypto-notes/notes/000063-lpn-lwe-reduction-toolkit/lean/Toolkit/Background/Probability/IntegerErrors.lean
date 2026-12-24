import Toolkit.Background.Probability.HammingWeight
import Toolkit.Background.Probability.Independence
/-! Errors that are uniform on an interval or binomial, and their images modulo an integer. -/
namespace Toolkit
noncomputable section
open Classical Law

theorem inRing_conv (R : Type) [Ring R] (μ ν : Law ℤ) : inRing R (conv μ ν) = conv (inRing R μ) (inRing R ν) :=
  Law.ext' fun F => by simp [conv, inRing]

variable {Q p : ℕ}

theorem int_val [NeZero Q] (x : ZMod Q) : (((x.val : ℤ) : ℤ) : ZMod Q) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ## Intervals -/

theorem ex_interval (a : ℤ) (w : ℕ) [NeZero w] (f : ℤ → ℝ) :
    (interval a w).ex f = (∑ k ∈ Finset.range w, f (a + (k : ℤ))) / w := by
  rw [interval, ex_map, ex_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range fun k => f (a + (k : ℤ))]

/-- Any `p` consecutive integers are uniform modulo `p`. -/
theorem interval_uniform [NeZero p] (a : ℤ) : inRing (ZMod p) (interval a p) = unif (ZMod p) := by
  rw [inRing, interval, Law.map_map]
  refine law_bijective ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun x => ?_, by simp [ZMod.card]⟩)
  refine ⟨⟨(x - a).val, ZMod.val_lt _⟩, ?_⟩
  simp only [Int.cast_add, int_val, add_sub_cancel]

/-! ## Binomial errors -/

theorem ex_hammingNorm_add (a b : ℕ) {N : ℕ} (hN : N = a + b) (F : ℕ → ℝ) :
    ((unif (Fin N → ZMod 2)).ex fun v => F (hammingNorm v))
      = (unif (Fin a → ZMod 2)).ex fun u => (unif (Fin b → ZMod 2)).ex fun v => F (hammingNorm u + hammingNorm v) := by
  subst hN
  have split := congrArg (·.ex fun v => F (hammingNorm v))
    (uniform_comp (α := ZMod 2) (finSumFinEquiv (m := a) (n := b)).injective)
  simp only [ex_map, hammingNorm_comp_equiv] at split
  rw [split, unif_fun, iid, pi_sumElim]
  simp only [unif_fun, ex_bind, ex_map, hammingNorm_elim]

/-- Centered binomial distributions add exactly. -/
theorem Bin_add (a b : ℕ) : Bin (a + b) = conv (Bin a) (Bin b) := Law.ext' fun F => by
  simp only [Bin, conv, ex_bind', ex_map, ex_pure']
  rw [ex_hammingNorm_add _ _ (mul_add 2 a b) fun k => F ((k : ℤ) - (a + b : ℕ))]
  refine ex_congr _ fun u => ex_congr _ fun v => congrArg F ?_
  push_cast; ring

theorem ex_hammingNorm_one (F : ℕ → ℝ) : ((unif (Fin 1 → ZMod 2)).ex fun v => F (hammingNorm v)) = (F 0 + F 1) / 2 := by
  simp only [hammingNorm_eq_sum, Fin.sum_univ_one]
  rw [unif_fun, ex_pi_apply (fun _ => unif (ZMod 2)) 0 fun x => F (if x = 0 then 0 else 1), ex_unif_F2]
  simp

theorem ex_Bin_zero (F : ℤ → ℝ) : (Bin 0).ex F = F 0 := by
  rw [Bin, ex_map]
  refine (ex_congr _ fun v => ?_).trans (ex_const _ _)
  have : hammingNorm v = 0 := Nat.le_zero.1 ((Finset.card_le_univ _).trans (by simp))
  simp [this]

theorem ex_Bin_succ (a : ℕ) (F : ℤ → ℝ) :
    (Bin (a + 1)).ex F = (Bin a).ex fun x => (F (x - 1) + 2 * F x + F (x + 1)) / 4 := by
  rw [Bin_add, conv, ex_bind']
  refine ex_congr _ fun x => ?_
  simp only [Bin, ex_bind', ex_map, ex_pure']
  refine (ex_hammingNorm_add 1 1 rfl fun k => F (x + ((k : ℤ) - (1 : ℕ)))).trans ?_
  rw [ex_hammingNorm_one fun j => (unif (Fin 1 → ZMod 2)).ex fun v => F (x + ((j + hammingNorm v : ℕ) - (1 : ℕ))),
    ex_hammingNorm_one fun j => F (x + ((0 + j : ℕ) - (1 : ℕ))),
    ex_hammingNorm_one fun j => F (x + ((1 + j : ℕ) - (1 : ℕ)))]
  norm_num [sub_eq_add_neg]
  ring

/-- The smallest binomial is a bit less a bit. -/
theorem Bin_one : Bin 1 = conv (interval 0 2) (interval (-1) 2) := Law.ext' fun F => by
  rw [ex_Bin_succ, ex_Bin_zero]
  simp only [conv, ex_bind', ex_pure', ex_interval, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num; ring

theorem Bin_neg (η : ℕ) : (Bin η).map Neg.neg = Bin η := by
  induction η with
  | zero => exact Law.ext' fun f => by simp [ex_Bin_zero]
  | succ η ih =>
    refine Law.ext' fun f => ?_
    rw [ex_map, ex_Bin_succ, ex_Bin_succ]
    conv => lhs; rw [← ih, ex_map]
    exact ex_congr _ fun x => by simp only [neg_sub, neg_neg, neg_add_rev, sub_neg_eq_add]; ring_nf

theorem Bin_abs {η : ℕ} {x : ℤ} (drawn : x ∈ (Bin η).support) : |x| ≤ η := by
  obtain ⟨v, -, rfl⟩ := mem_support_map.1 drawn
  have : hammingNorm v ≤ 2 * η := by simpa using hammingNorm_le_card_fintype (x := v)
  exact abs_le.2 (by omega)

end
end Toolkit
