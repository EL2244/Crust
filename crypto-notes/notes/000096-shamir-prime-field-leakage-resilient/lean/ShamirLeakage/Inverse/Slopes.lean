import ShamirLeakage.Inverse.Directions

/-!
# Two facts about affine coefficients (Lemma 16.7, Steps 2 to 4)

If `c h + c'` is a linear relation for many directions `h`, then `c` is orthogonal to products of one more factor, so it
can be the top coefficient of a relation of one degree more. And a function can be close to only a few affine ones.
-/

noncomputable section

namespace ShamirLeakage.Inverse

open Finset Polynomial

variable {p : ℕ} [Fact p.Prime] {I : Finset (ZMod p)} {Z : (ZMod p)[X]} {d k : ℕ}

/-- A set of polynomials of density more than `p ^ (-m)` has differences of nearly every degree. -/
theorem exists_difference {G : (ZMod p)[X] → Prop} {m b r : ℕ} (dense : (p : ℝ)⁻¹ ^ m < (randomPoly (ZMod p) r).pr G)
    (hm : m ≤ b) (hb : b ≤ r) : ∃ f u, G f ∧ G (f + u) ∧ u ≠ 0 ∧ b ≤ u.natDegree + m ∧ u.natDegree < b := by
  classical
  have shift {n : ℕ} {w : (ZMod p)[X]} (hw : w ∈ degreeLT (ZMod p) n) (E : (ZMod p)[X] → Prop) :
      (randomPoly (ZMod p) n).pr (fun f => E (f + w)) = (randomPoly (ZMod p) n).pr E := by
    rw [← Law.pr_map _ (· + w), randomPoly_map_add hw]
  have average : (randomPoly (ZMod p) r).ex (fun f => (randomPoly (ZMod p) b).pr fun w => G (f + w)) =
      (randomPoly (ZMod p) r).pr G := by
    rw [← Law.ex_const (randomPoly (ZMod p) b) (Law.pr _ G),
      ← Law.ex_congr_support _ fun w hw => shift (degreeLT_mono hb (mem_support_randomPoly.1 hw)) G]
    simp only [Law.pr_eq]
    exact Law.ex_comm _ _ _
  obtain ⟨f, coset⟩ := (randomPoly (ZMod p) r).exists_ex_le fun f => (randomPoly (ZMod p) b).pr fun w => G (f + w)
  have dense := dense.trans_le (average ▸ coset)
  obtain ⟨w, hw, base⟩ := Law.pr_pos_iff.1 (lt_of_le_of_lt (by positivity) dense)
  have rare := pr_mem_degreeLT (F := ZMod p) (b.sub_le m)
  rw [ZMod.card, Nat.sub_sub_self hm] at rare
  rw [← shift (mem_support_randomPoly.1 hw), ← rare] at dense
  obtain ⟨u, hu, mem, high⟩ := Law.exists_of_pr_lt _ dense
  have ne : u ≠ 0 := by rintro rfl; exact high (Submodule.zero_mem _)
  have := mt mem_degreeLT_of_natDegree_lt high
  exact ⟨f + w, u, base, by rwa [add_assoc, add_comm w], ne, by omega,
    natDegree_lt_of_mem_degreeLT (mem_support_randomPoly.1 hu) ne⟩

/-- If the slopes are orthogonal in one degree more, then `c h` is a linear relation for every direction. -/
theorem Setting.orthogonal_mul (setting : Setting I Z d k) {c : ZMod p → ZMod p} {Q h : (ZMod p)[X]} {s : ℕ}
    (hc : Orthogonal I c (Z * Q) (k + s)) (hh : h ∈ (directions Z k).support) :
    Orthogonal I (fun z => c z * h.eval z) Q s :=
  hc.mul_eval (mul_dvd_mul_right (dvd_of_mem_randomMultiple hh) Q)
    (Nat.add_le_add_right (natDegree_le_of_mem_degreeLT (setting.mem_degreeLT hh)) s)

/-- **Steps 2 and 3,** a converse: it is enough that `c h + c'` be a linear relation for many directions. -/
theorem Setting.orthogonal_slopes (setting : Setting I Z d k) {c c' : ZMod p → ZMod p} {Q : (ZMod p)[X]} {s : ℕ}
    (ne : Q ≠ 0) (deg : Q.natDegree < s) (dense : (p : ℝ)⁻¹ ^ spare d k <
      (directions Z k).pr fun h => Orthogonal I (fun z => c z * h.eval z + c' z) Q (s + 2 * spare d k)) :
    ∃ g : (ZMod p)[X], g ≠ 0 ∧ g.natDegree ≤ spare d k ∧
      Orthogonal I c (Z * (Q * g)) (k + s) ∧ Orthogonal I c' (Q * g) s := by
  let Ξ : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
    { toFun g := ∑ z ∈ I, c z * (Z * Q * g).eval z
      map_add' f g := by simp only [mul_add, eval_add, sum_add_distrib]
      map_smul' a g := by simp [Finset.mul_sum, mul_left_comm] }
  have room : spare d k ≤ k - k / 8 := by have := mul_spare_le d k; omega
  have every (b) (lower : spare d k ≤ b) (upper : b ≤ k - k / 8) : ∃ u : (ZMod p)[X], u ≠ 0 ∧
      b ≤ u.natDegree + spare d k ∧ u.natDegree < b ∧
      ∀ g : (ZMod p)[X], g.natDegree < s + 2 * spare d k - Q.natDegree → Ξ (u * g) = 0 := by
    obtain ⟨f, u, first, second, ne, high, low⟩ := exists_difference (dense.trans_eq (Law.pr_map _ _ _)) lower upper
    refine ⟨u, ne, high, low, fun g hg => Eq.trans (sum_congr rfl fun z _ => ?_)
      (second.sub first (Q * g) (dvd_mul_right _ _) (natDegree_mul_le.trans_lt (by omega)))⟩
    simp only [eval_mul, eval_add]
    ring
  obtain ⟨g, hg, -, low, first⟩ := every _ le_rfl room
  have slopes : Orthogonal I c (Z * (Q * g)) (k + s) := by
    rintro _ ⟨v, rfl⟩ small
    obtain rfl | hv := eq_or_ne v 0
    · simp
    rw [natDegree_mul (by simp [setting.ne_zero, ne, hg]) hv, natDegree_mul setting.ne_zero (by simp [ne, hg]),
      natDegree_mul ne hg, setting.natDegree_eq] at small
    rw [show Z * (Q * g) * v = Z * Q * (g * v) by ring]
    exact hankel Ξ room (by omega) low first every v (by omega)
  obtain ⟨h, hh, relation⟩ := Law.pr_pos_iff.1 (lt_of_le_of_lt (by positivity) dense)
  exact ⟨g, hg, low.le, slopes, ((relation.mono (dvd_mul_right Q g) (s.le_add_right _)).sub
    (setting.orthogonal_mul slopes hh)).congr fun z _ _ => by ring⟩

/-- The affine functions, as slope and intercept, that agree with `top` on a `2 ^ (-A)` fraction of the field. -/
def popularLines (A : ℕ) (top : ZMod p → ZMod p) : Finset (ZMod p × ZMod p) :=
  {l ∈ univ | 2⁻¹ ^ A ≤ (unif (ZMod p)).pr fun y => top y = l.1 * y + l.2}

/-- There are few of them, since two lines meet in at most one point. -/
theorem card_popularLines_le {A : ℕ} (large : (2 * 2 ^ A) ^ 2 < p) (top : ZMod p → ZMod p) :
    #(popularLines A top) ≤ 2 * 2 ^ A := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have meet (l l' : ZMod p × ZMod p) (ne : l ≠ l') :
      (unif (ZMod p)).pr (fun y => l.1 * y + l.2 = l'.1 * y + l'.2) ≤ (p : ℝ)⁻¹ := by
    refine pr_le_inv_of_unique fun y y' hy hy' => by_contra fun two => ne ?_
    have slope : l.1 = l'.1 := mul_right_cancel₀ (sub_ne_zero.2 two) (by linear_combination hy - hy')
    exact Prod.ext slope (by linear_combination hy - y * slope)
  have union (S : Finset (ZMod p × ZMod p)) (hS : S ⊆ popularLines A top) :
      #S * 2⁻¹ ^ A - #S ^ 2 * (p : ℝ)⁻¹ ≤ (unif (ZMod p)).pr fun y => ∃ l ∈ S, top y = l.1 * y + l.2 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert l S new ih =>
      obtain ⟨popular, hS⟩ := insert_subset_iff.1 hS
      have overlap :
          (unif (ZMod p)).pr (fun y => top y = l.1 * y + l.2 ∧ ∃ l ∈ S, top y = l.1 * y + l.2) ≤ #S * (p : ℝ)⁻¹ :=
        (Law.pr_mono _ fun y ⟨on, l', mem, on'⟩ => ⟨l', mem, on.symm.trans on'⟩).trans
          (Law.pr_exists_mem_le_card_mul _ S fun l' mem => meet l l' fun same => new (same ▸ mem))
      have := (unif (ZMod p)).pr_or_add_pr_and (fun y => top y = l.1 * y + l.2) fun y => ∃ l ∈ S, top y = l.1 * y + l.2
      simp only [exists_mem_insert, card_insert_of_notMem new, Nat.cast_succ]
      have : 0 ≤ (#S + 1) * (p : ℝ)⁻¹ := by positivity
      linarith [ih hS, (mem_filter.1 popular).2]
  by_contra! many
  obtain ⟨S, hS, size⟩ := exists_subset_card_eq many.le
  have small : (#S : ℝ) ^ 2 * (p : ℝ)⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hp, size]; exact_mod_cast large
  have two : (#S : ℝ) * 2⁻¹ ^ A = 2 := by simp [size]
  linarith [(union S hS).trans (Law.pr_le_one _ _)]

end ShamirLeakage.Inverse
