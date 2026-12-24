import EkexMemory.Pass.Tolerant
import EkexMemory.Pass.Locate
import EkexMemory.Pass.Parameters

/-! # A steady gap contradicts the assumption

By Chebyshev's inequality a given pair of coordinates has a low contrast on few codes. So most codes have few ambiguous coordinates, the
tolerant pass works at them, and the fingerprint search turns it into a solver. -/

noncomputable section
namespace EkexMemory
open Complexity EKEX Geometry Masks Finset
open Equiv (Perm)
open Classical
set_option exponentiation.threshold 3000
variable {G : GateSet} {p N H P c u : ℕ} [Modulus p] {I : Type} [Coordinates I] {A : Finset I} {T y : ℝ} {f : Pointed p I → Pointed p I → ℝ}

theorem pr_faint_le {o o' : I} {Δ g : Code p I → ℝ} {β scale z : ℝ} (h : Steady H A o o' Δ β y g scale z) :
    ((randomCode p I H).pr fun Y => averageOn A (fun Y => Δ Y ^ 2) Y < y ^ 2) ≤ β := by
  have z0 : 0 < z := lt_of_lt_of_le (by positivity) h.deviation
  exact ((Law.pr_mono _ fun Y low => le_of_mul_le_mul_left ((h.below Y).trans (low.le.trans h.mean)) h.scale_pos).trans
    (Law.chebyshev_lower _ g z0)).trans ((div_le_iff₀ (by positivity)).2 h.variance)

namespace Numbering
variable (e : Numbering A N c)

/-- Some other coordinate has a low contrast with `o`. -/
def Ambiguous (f : Pointed p I → Pointed p I → ℝ) (y : ℝ) (Y : Code p (Fin N)) (o : Fin c) : Prop := ∃ o', o ≠ o' ∧ e.contrast f Y o o' < y ^ 2

/-- The codes at which the pass works. `B` is any set of `S₀` coordinates. -/
def Good (f : Pointed p I → Pointed p I → ℝ) (y : ℝ) (π : Pass) [NeZero c] (B : Finset (Fin c)) (Y : Code p (Fin N)) : Prop :=
  (unif (Fin c)).pr (e.Ambiguous f y Y) ≤ π.x ∧ FewZeros Y.dual univ (N - 2 * π.E₁) ∧
    ((unif (Perm (Fin c))).pr fun σ => ¬FewZeros Y (withMarked e.le (B.map σ.toEmbedding)) (N - c + π.S₀ - (π.E₀ + 2))) ≤ 1 / π.K

variable [NeZero c] {π : Pass} {B : Finset (Fin c)}

theorem good_restrict {O : Observers} (d : O.Distinguisher T A f) (τ : Perm (Fin N)) (g : Perm (Fin c)) (Y : Code p (Fin N))
    (h : ∀ i, τ (i.castLE e.le) = (g i).castLE e.le) (good : e.Good f y π B Y) : e.Good f y π B (Y.restrict τ) := by
  refine ⟨le_trans ?_ ((pr_unif_equiv g _).trans_le good.1), ?_, le_trans ?_ ((pr_unif_comp (law_mul_left g) _).trans_le good.2.2)⟩
  · exact Law.pr_mono _ fun o ⟨o', ne, low⟩ => ⟨g o', g.injective.ne ne, e.contrast_restrict d h Y o o' ▸ low⟩
  · rw [show (Y.restrict τ).dual = Y.dual.restrict τ from Submodule.ext fun _ => (mem_dual_permuted (κ := τ⁻¹)).trans (mem_restrict_equiv τ).symm]
    exact .restrict (by rw [map_univ_equiv]; exact good.2.1)
  · refine Law.pr_mono _ fun σ => mt fun fine => .restrict ?_
    rwa [← eq_of_subset_of_card_le (s := withMarked e.le (B.map (g * σ).toEmbedding)) (t := Finset.map τ.toEmbedding _) (fun i mem => ?_)
      (by simp [card_withMarked])]
    refine mem_map.2 ⟨τ.symm i, (mem_withMarked _).2 fun o ho => ?_, τ.apply_symm_apply i⟩
    obtain ⟨b, inside, hb⟩ := mem_map.1 ((mem_withMarked _).1 mem (g o) ((h o).symm.trans (τ.eq_symm_apply.1 ho)))
    exact mem_map.2 ⟨b, inside, g.injective hb⟩

theorem pr_not_good {β : ℝ} (β0 : 0 ≤ β) (x0 : 0 < (π.x : ℝ)) (even : 2 * H ≤ N) (long : 130 ≤ N) (size : #B = π.S₀)
    (faint : ∀ o o', o ≠ o' → ((randomCode p (Fin N) H).pr fun Y => e.contrast f Y o o' < y ^ 2) ≤ β)
    (dual : tailFits N (N - 2 * π.E₁) (1 / p) (2 * p ^ (N - H + 1) * 2 ^ 20 : ℕ))
    (distance : tailFits (N - c + π.S₀) (N - c + π.S₀ - (π.E₀ + 2)) (1 / p) (2 * p ^ (H + 1) * (2 ^ 20 * π.K) : ℕ)) :
    (randomCode p (Fin N) H).pr (¬e.Good f y π B ·) ≤ c * β / π.x + (1 / (2 ^ 20 : ℕ) + 1 / 2 ^ 20) := by
  have K0 : (0 : ℝ) < π.K := Nat.cast_pos.2 (Nat.succ_pos _)
  simp only [Good, not_and_or, not_le]
  refine (Law.pr_or_le _ _ _).trans (add_le_add ?_ ((Law.pr_or_le _ _ _).trans (add_le_add ?_ ?_)))
  · refine (Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) x0).trans (div_le_div_of_nonneg_right ?_ x0.le)
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun o => (Law.pr_exists_le_card_mul_const (p := β) _ fun o' => ?_).trans (by simp))
    by_cases same : o = o'
    exacts [(Law.pr_eq_zero _ fun _ h => h.1 same).trans_le β0, (Law.pr_mono _ fun _ h => h.2).trans (faint o o' same)]
  · exact pr_not_fewZeros_dual (by simpa) (by simpa) (by rw [card_univ, Fintype.card_fin]; exact dual)
  · refine (Law.pr_gt_le _ (fun _ => Law.pr_nonneg _ _) (by positivity)).trans ((div_le_iff₀ (by positivity)).2 ?_)
    refine (Law.ex_comm _ _ _).trans_le (Law.ex_le_const _ fun σ =>
      (pr_not_fewZeros (M := 2 ^ 20 * π.K) (by simpa) (by simpa) (by rwa [card_withMarked, card_map, size])).trans_eq ?_)
    push_cast; field_simp; norm_num

end Numbering

/-- **The tolerant pass and the fingerprint search together.** -/
theorem Pass.refutes {π : Pass} {β : ℚ} (fits : π.fits p N H P u β) (hard : PCE G p N H P) (large : 2 ^ 135 ≤ T) :
    (observers G).Refutes p T N H u β (T / π.size) := by
  intro I _ A f o o' size count d ho ho' ne g scale z steady
  simp only [Pass.fits, Pass.passes, Bool.and_eq_true, decide_eq_true_eq] at fits
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨sizes, ⟨needed, few, range⟩, A1, A100, size0, size1⟩, x0, β1, wrong0, precise, small⟩, stored⟩, dual⟩, distance⟩, tail₁⟩, tail₂⟩,
    tail₃⟩, chain⟩ := fits
  obtain ⟨c, rfl⟩ : ∃ c, N = c + u := ⟨N - u, by omega⟩
  rw [Nat.add_sub_cancel] at sizes few small chain
  have short := sizes.2.1
  have : NeZero c := ⟨by omega⟩
  obtain ⟨e⟩ := Numbering.nonempty (A := A) (c := c) size (by omega)
  obtain ⟨B, -, sampled⟩ := exists_subset_card_eq (s := (univ : Finset (Fin c))) (n := π.S₀) (by simp; omega)
  have size0 : (0 : ℝ) < π.size := mod_cast size0
  have size1 : (π.size : ℝ) ≤ 2 ^ 397 := mod_cast size1
  obtain ⟨y, rfl⟩ : ∃ y, T = y * π.size := ⟨T / π.size, by field_simp⟩
  rw [mul_div_cancel_right₀ _ size0.ne'] at steady
  have y0 : 0 < y := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) large) size0.le
  have le_two : y ≤ 2 := not_lt.1 fun big => not_le.2 (mod_cast β1 : (β : ℝ) < 1) <| (Law.pr_eq_one _ fun Y =>
    lt_of_le_of_lt (Law.ex_le_const _ fun γ => sq_le_sq.2 <| (abs_sub _ _).trans <|
      (add_le_add ((observers G).abs_le d.bias (_, _)) ((observers G).abs_le d.bias (_, _))).trans (by norm_num))
      (pow_lt_pow_left₀ big zero_le_two two_ne_zero)).ge.trans (pr_faint_le steady)
  have audible := mul_le_mul_of_nonneg_left size1 y0.le
  obtain ⟨coin, tosses, works⟩ := e.exists_coin (y := y) d short large (by linarith)
  obtain ⟨search, searches, finds⟩ := exists_locate (a := 0.4999 * y) tosses (by linarith) (by linarith) (by linarith) (by linarith) (by omega) (by omega)
    A1 A100 (by circuit) π.r
  have rare := e.pr_not_good (f := f) (y := y) (H := H) ((Law.pr_nonneg _ _).trans (pr_faint_le steady)) (mod_cast x0) (by omega) (by omega) sampled
    (fun i i' ne' => by
      obtain ⟨_, there⟩ := Inverter.steady_everywhere d steady ho ho' ne (e.point_free i) (e.point_free i') (e.point_injective.ne ne')
      have := pr_faint_le there
      rwa [← randomCode_restrict e.equiv] at this) dual (by rw [Nat.add_sub_cancel_left]; exact distance)
  refine not_PCE_of_pass ⟨sizes, stored⟩ e.le ((quantum_tolerantPass e.le few searches short).mono ?_) (mod_cast small) (by push_cast; positivity)
    (e.good_restrict (y := y) (π := π) (B := B) d) (by push_cast at rare ⊢; linarith) (works.mono fun O works Y g good => ?_) chain hard
  · have each : (2.2 * √c + 14.01 + 1.01 * π.A) * (2.002 * (y * π.size) / (0.4999 * y)) ≤ (2.2 * root c + 14.01 + 1.01 * π.A) * (4.005 * π.size) :=
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (by linarith)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (by linarith [sqrt_natCast_le_root c]) (by positivity))
    have : (π.S : ℝ) ≤ 2 ^ 14 := mod_cast (by omega : π.S ≤ 2 ^ 14)
    rw [Pass.gates]; push_cast
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left each π.r.cast_nonneg) π.S.cast_nonneg]
  have bound i (clear : ¬e.Ambiguous f y Y i) := finds O _ (g i) ((works Y g i i).1 rfl) <|
    g.surjective.forall.2 fun j ne => (works Y g i j).2 (not_lt.1 fun low => clear ⟨j, fun same => ne (same ▸ rfl), low⟩)
  have precise := (Rat.cast_le (K := ℝ)).2 precise
  refine (add_le_add (tolerantPass_fails_le e.le few range (mod_cast wrong0) good.1 good.2.1 (fun B' size' => ?_)
    (fun i clear => (bound i clear _ (by simp)).trans_eq ?_) (fun i clear => (bound i clear _ (by simp)).trans_eq ?_) tail₁ tail₂ tail₃) le_rfl).trans
    (by push_cast at precise ⊢; linarith)
  · obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq B B' (sampled.trans size'.symm)
    simp only [Finset.map_map, Rat.cast_natCast]
    exact (pr_unif_comp (law_mul_right τ) _).trans_le good.2.2
  all_goals simp [Law.pr_pure, Pass.miss, Pass.wrong]

end EkexMemory
