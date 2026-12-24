import EKEX.Ends.Plans

/-! # With a valid plan, every listener is deaf -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Complexity
variable {p : ℕ} [Modulus p] {G : GateSet} {A : Plan} {C : Case p} {a : ℚ} {T T₁ u : ℝ}

namespace Plan

theorem Sizes.mean_eq (sizes : A.Sizes C) : #(A.eligible C) / (p : ℝ) ^ A.h C = A.mean C := by
  classical
  rw [mean]; push_cast; rw [← sizes.num_eligible, num_eq_sum, sum_boole, eligible]

/-- Most codes have what the solver needs. -/
theorem Valid.pr_not_fine (V : A.Valid C a) :
    ((randomCode p (A.Coord C) (A.h C)).pr fun X => ¬Fine (A.eligible C) (A.g + C.K) A.s A.w A.r A.high X) ≤
      (2 * A.mean C + 1) / (A.gap : ℝ) ^ 2 + 3 / 1000 := by
  obtain ⟨sizes, kinds, ⟨related, ⟨spread0, spread⟩, crowded, -⟩, ⟨⟨few, gap0, below, above⟩, -⟩, -⟩ := V
  obtain ⟨μ, mass, family⟩ := sizes.family kinds
  obtain ⟨⟨-, -, short, -, -, -, s1⟩, ⟨long, large, light⟩, -⟩ := id sizes
  have length := card_coord A C
  have : A.N C = A.g + (C.K + C.n) := rfl
  have collision : μ.collision = ∑ x, (A.frequency C (C.kind x) : ℝ) ^ 2 := by simp only [Law.collision, Law.ex_eq_sum_mass, mass, sq]
  have free := family.sumFree (A := (C.kind · = A.usual)) (ζ := A.ζ) (fun z m => mem_eligible.1 m A.usual) fun x y w x0 y0 => by
    rcases kinds.2.2 with ⟨zero, le⟩ | ⟨one, le⟩
    · exact ((Law.pr_mono _ fun _ => zero _).trans (pr_combination_zero x0 y0 w)).trans (by rw [collision]; exact_mod_cast le)
    · refine ((Law.pr_mono _ fun _ e => ?_).trans (pr_combination_sign (by rw [mass, mass, kinds.1.1.1]) x0 y0 w)).trans
        (by rw [mass, ← one]; exact_mod_cast le)
      rcases kinds.1.1.2.1 _ (e.trans one) with k | k <;> simp [k]
  replace related := Rat.cast_mono (K := ℝ) related; replace crowded := Rat.cast_mono (K := ℝ) crowded
  rw [roughMean] at related crowded; push_cast at related crowded
  generalize ∏ a, (A.frequency C a : ℝ) ^ A.shape C a = ω at *
  refine family.pr_not_fine sizes.mean_eq (by exact_mod_cast few) (by omega) large (by omega) (by omega) ?_ ?_ (by exact_mod_cast gap0)
    (by exact_mod_cast below) (by exact_mod_cast above)
  · refine (sum_le_sum fun j m => free.pr_related (by have := mem_range.1 m; omega) (by have := mem_range.1 m; omega)).trans
      (le_of_eq_of_le ?_ related)
    rw [← sum_mul, sizes.mean_eq, length]; ring
  · refine (family.pr_crowded (q := A.spread) (by exact_mod_cast spread0) (by rw [length, collision]; exact_mod_cast spread) (by omega) s1).trans
      (le_of_eq_of_le ?_ crowded)
    rw [length, div_pow, div_pow, one_pow]; ring

/-- A listener who heard this well would solve code equivalence. -/
theorem Valid.deaf (V : A.Valid C a) (hard : PCE G p (A.N C) (A.h C) A.P) (large : 2 ^ 135 ≤ T) (small : T * 2 ^ 50 ≤ 2 ^ A.P) (u0 : 0 < u)
    (good : (5.27 * A.L * T) ^ 2 ≤ ((2 : ℝ) ^ A.P) ^ 2 * (A.rate C * u)) : Deaf G C.openings C.k T (0.998 * (A.root : ℝ) ^ 2) u := by
  intro Λ cost hears
  have fine := V.pr_not_fine
  obtain ⟨sizes, kinds, ⟨-, -, -, matching⟩, ⟨-, ⟨share0, rare, θ0, θ1, common⟩, total⟩, -⟩ := V
  obtain ⟨μ, -, family⟩ := sizes.family kinds
  obtain ⟨⟨-, -, -, -, -, wide, -⟩, ⟨long, -⟩, counts⟩ := id sizes
  have finds := sizes.finds share0
  have fits := sizes.fits share0 kinds.1.1
  have L0 : (0 : ℝ) < A.L := Nat.cast_pos.2 counts.2.1
  have L1 : (A.L : ℝ) ≤ 1000 := by exact_mod_cast counts.2.2.1
  have T0 : 0 < T := by linarith only [large]
  have p1 : (0 : ℝ) ≤ p - 1 := by linarith only [p_large (p := p)]
  replace θ0 : (0 : ℝ) ≤ A.θ := by exact_mod_cast θ0
  rw [← card_coord] at hard
  rw [show C.k = C.k - (A.t + 1) + A.t + 1 by omega] at hears
  refine finds.not_PCE (M := 0.49 * 2 ^ A.P / (A.L * T)) (L := A.L) (s := A.s) (w := A.w) (r := A.r) (high := A.high) (faint := A.faint) fits family
    (fun z m π => mem_eligible.2 ((mem_eligible.1 m).comp π)) cost large ?_ (by simpa only [Fintype.card_fin] using counts)
    (le_of_eq (by field_simp)) (by rwa [Nat.choose_eq_descFactorial_div_factorial]) ?_ ?_ ?_
    (le_of_eq_of_le (by simp only [Fintype.card_fin]) fine)
    (hears.mono fun H hears => finds.pr_many_faint (θ := A.θ) (b := C.k - (A.t + 1)) fits family sizes.mean_eq hears (by simp [h, search]) (by omega)
      (by simp [search]; omega) (by have := Rat.cast_mono (K := ℝ) common; push_cast at this; linarith only [this]) u0 (by exact_mod_cast θ1)) ?_ hard
  · rw [le_div_iff₀ (by positivity)]; linarith only [small, T0, mul_le_mul_of_nonneg_right L1 T0.le]
  · unfold luck; positivity
  · have := Rat.cast_mono (K := ℝ) rare; push_cast at this; linarith only [this]
  · rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [rate] at good; push_cast at good
    simp only [luck, search, show (0.999 : ℝ) = 999 / 1000 by norm_num]
    generalize (999 / 1000 : ℝ) ^ A.d * (999 / 1000 / p) ^ A.t = Q at *
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left good (sq_nonneg 0.49)).trans_eq (by ring))
    linarith only [sq_nonneg (A.L * T)]
  · have := Rat.cast_mono (K := ℝ) total; push_cast at this
    simp only [forgetting, search, pow_one, Nat.reduceSub, show (0.287 : ℝ) = 287 / 1000 by norm_num, show (1.1 : ℝ) = 11 / 10 by norm_num,
      show (1.2 : ℝ) = 12 / 10 by norm_num, show (1.001 : ℝ) = 1001 / 1000 by norm_num, show (1.002 : ℝ) = 1002 / 1000 by norm_num,
      show (0.998 : ℝ) = 998 / 1000 by norm_num]
    linarith only [this]

theorem Valid.quiet (V : A.Valid C a) (hard : PCE G p (A.N C) (A.h C) A.P) (a0 : 0 < a) (large : 2 ^ 135 ≤ T) (le : T + overhead ≤ T₁)
    (small : T₁ * 2 ^ 52 ≤ 2 ^ A.P) : 0 < A.price ∧ Quiet G C.openings C.k a T ((A.root : ℝ) ^ 2) (A.price * T₁) := by
  have more := Masks.overhead_nonneg
  have T0 : 0 < T₁ := by linarith only [large, le, more]
  have price0 : 0 < A.price := (div_pos (by norm_num) (pow_pos two_pos _)).trans_le V.2.2.2.2.2.1
  have enough := Rat.cast_mono (K := ℝ) V.2.2.2.2.2.2; push_cast at enough
  refine ⟨price0, V.deaf hard (by linarith only [large, more]) (by linarith only [small, le, T0]) (by positivity) ?_, ?_⟩
  · refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith only [large, more]))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le (by norm_num)) (by positivity)) 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right enough (sq_nonneg T₁), sq_nonneg (A.L * T₁)]
  · have key (e : ℕ) (k : 1000 / 2 ^ e ≤ A.price) : 1000 * ((T + overhead) / 2 ^ e) ≤ A.price * T₁ := by
      have := Rat.cast_mono (K := ℝ) k; push_cast at this
      exact le_of_eq_of_le (by ring) (mul_le_mul this le (by linarith only [large, more]) (by positivity))
    exact key _ V.2.2.2.2.2.1

end Plan

/-! ## Several plans, each for a rarer and louder part of the codes

The list has the rarest part first. -/

/-- The square root of the share of the codes about which the plans say nothing. -/
def rootOf : List Plan → ℚ
  | [] => 1
  | A :: _ => A.root

/-- The mean amplitude on the others, divided by the observer's size. -/
def priceOf : List Plan → ℚ
  | [] => 0
  | A :: rest => priceOf rest + rootOf rest * A.price

/-- Each plan is valid, code equivalence is hard at its size, and the observer is much smaller than the solver. -/
def Apply (G : GateSet) (C : Case p) (a : ℚ) (T₁ : ℝ) (plans : List Plan) : Prop :=
  ∀ A ∈ plans, A.Valid C a ∧ A.root ≤ 1 ∧ PCE G p (A.N C) (A.h C) A.P ∧ T₁ * 2 ^ 52 ≤ 2 ^ A.P

theorem Apply.layers {plans : List Plan} (all : Apply G C a T₁ plans) (a0 : 0 < a) (large : 2 ^ 135 ≤ T) (le : T + overhead ≤ T₁) :
    0 ≤ rootOf plans ∧ Layers (Quiet G C.openings C.k a T) 1 ((rootOf plans : ℝ) ^ 2) (priceOf plans * T₁) := by
  induction plans with
  | nil => exact ⟨zero_le_one, by simpa [rootOf, priceOf] using Layers.start⟩
  | cons A rest ih =>
    obtain ⟨⟨V, root1, hard, small⟩, others⟩ := List.forall_mem_cons.1 all
    obtain ⟨price0, quiet⟩ := V.quiet hard a0 large le small
    refine ⟨V.2.2.2.2.1, ?_⟩
    rw [priceOf, Rat.cast_add, Rat.cast_mul, add_mul, mul_assoc]
    exact (ih others).2.layer quiet (sq_nonneg _) (by exact_mod_cast pow_le_one₀ V.2.2.2.2.1 root1)
      (mul_nonneg (by positivity) (by linarith only [large, le, Masks.overhead_nonneg])) (by exact_mod_cast (ih others).1) le_rfl

end EKEX.Ends
