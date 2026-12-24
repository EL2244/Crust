import ManyRounds.Cipher.RandomSBox
import ManyRounds.Hint.Plenty.Fourier
import ManyRounds.Hint.SpecialColumns

/-! # Equidistribution after one round (Lemma 9.2)

A character that involves few outputs of a column involves most of its S-boxes, by the property (MDS). Each of these
S-boxes lowers the bias by a factor of about √N, unless the inputs often collide there. That more than makes up for the
number of such characters. -/

noncomputable section
namespace ManyRounds.Plenty
open Pke Finset Function Classical

variable {D u j k : ℕ} {α : Type} (C : Design D u)

/-- On the unrestricted cells of any m ordinary columns, no value has more than N^(mD/2) times its fair share of X. -/
def Dense (j : ℕ) (X : Finset α) (x : α → State D C.K) : Prop :=
  ∀ U : Finset (Fin D), U.Nonempty → (∀ c ∈ U, ¬Special c) →
    ∀ T : Finset (Cell D), (∀ γ ∈ T, C.column j γ ∈ U ∧ Unrestricted γ) →
      ∀ z, #(agreeing X x (T ×ˢ univ) z) * (4 ^ u) ^ #T ≤ (4 ^ u) ^ (#U * (D / 2)) * #X

/-! ## Characters and the linear layer -/

/-- The character ξ, pulled back to the output of the S-box γ. -/
def pullback (j : ℕ) (ξ : Half D → C.K) (γ : Cell D) : Word C.K :=
  fun s => ∑ ν, ξ (Cell.fedBy s (C.column j γ) ν, s) * C.matrix j (C.column j γ) s ν (γ 0)

theorem fedBy_halves (β : Cell D) (s : Fin 2) : Cell.fedBy s (β s) (β (s + 1)) = β :=
  halves_ext s (Cell.fedBy_self ..) (Cell.fedBy_other ..)

theorem character_mix (ξ : Half D → C.K) (y : State D C.K) :
    character ξ (C.mix j y) = ∏ γ, ψ (∑ s, pullback C j ξ γ s * y γ s) := by
  rw [← ψ_sum, character, Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset (Cell D)))]
  refine congrArg ψ (sum_congr rfl fun s _ => ?_)
  let cells : Fin D × Fin D ≃ Cell D := ⟨fun p => Cell.fedBy s p.1 p.2, fun β => (β s, β (s + 1)),
    fun p => Prod.ext (Cell.fedBy_self ..) (Cell.fedBy_other ..), fun β => fedBy_halves β s⟩
  rw [← Equiv.sum_comp cells, Fintype.sum_prod_type, ← sum_fiberwise univ (C.column j)]
  refine sum_congr rfl fun c _ => ?_
  show ∑ ν, ξ (Cell.fedBy s c ν, s) * C.mix j y (Cell.fedBy s c ν) s = _
  simp only [Design.mix, Cell.fedBy_self, Cell.fedBy_other, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun γ hγ => by simp only [pullback, (mem_filter.1 hγ).2, sum_mul, mul_assoc]

/-- A nontrivial combination of n rows has fewer than n zeros. -/
theorem card_zeros_lt {K : Type} [Field K] {M : Matrix (Fin D) (Fin D) K} (suitable : IsSuitable M) {v : Fin D → K}
    {ν : Fin D} (nonzero : v ν ≠ 0) :
    #(univ.filter fun l => ∑ i, v i * M i l = 0) < #(univ.filter fun i => v i ≠ 0) := by
  refine not_le.1 fun many => ?_
  let columns := orderEmbOfCardLe _ many
  let rows := (univ.filter fun i => v i ≠ 0).orderEmbOfFin rfl
  have := suitable.rows_independent rows.injective columns.injective (v := fun i => v (rows i)) fun l => by
    rw [← sum_image (f := fun i => v i * M i (columns l)) rows.injective.injOn, image_orderEmbOfFin_univ,
      sum_filter_of_ne fun _ _ => left_ne_zero_of_mul]
    exact (mem_filter.1 (orderEmbOfCardLe_mem _ many l)).2
  have some : 0 < #(univ.filter fun i => v i ≠ 0) := card_pos.2 ⟨ν, mem_filter.2 ⟨mem_univ _, nonzero⟩⟩
  exact (mem_filter.1 (orderEmbOfFin_mem _ rfl ⟨0, some⟩)).2 (congrFun this _)

/-- The columns whose outputs a character involves. -/
def sources (ξ : Half D → C.K) : Finset (Fin D) := (active ξ).image fun y => y.1 y.2

/-- The unrestricted cells whose S-boxes it involves. -/
def activeCells (j : ℕ) (ξ : Half D → C.K) : Finset (Cell D) :=
  univ.filter fun γ => (C.column j γ ∈ sources C ξ ∧ Unrestricted γ) ∧ pullback C j ξ γ ≠ 0

variable {C} {ξ : Half D → C.K}

theorem card_active_le (light : Light k (active ξ)) : #(active ξ) ≤ #(sources C ξ) * (2 * k) := by
  have column (c : Fin D) : #(univ.biUnion fun s : Fin 2 =>
      (univ.filter fun ν => (Cell.fedBy s c ν, s) ∈ active ξ).image fun ν => (Cell.fedBy s c ν, s)) ≤ 2 * k :=
    (card_biUnion_le_card_mul _ _ k fun s _ => card_image_le.trans (light.few c s)).trans (by simp)
  refine (card_le_card fun y hy => ?_).trans (card_biUnion_le_card_mul _ _ _ fun c _ => column c)
  exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hy, mem_biUnion.2 ⟨y.2, mem_univ _,
    mem_image.2 ⟨y.1 (y.2 + 1), mem_filter.2 ⟨mem_univ _, by rwa [fedBy_halves]⟩, by rw [fedBy_halves]⟩⟩⟩

theorem le_card_activeCells (light : Light k (active ξ)) : #(sources C ξ) * (D - (k + 6)) ≤ #(activeCells C j ξ) := by
  rw [card_eq_sum_card_fiberwise (s := activeCells C j ξ) (f := C.column j) (t := sources C ξ)
    fun γ hγ => (mem_filter.1 hγ).2.1.1, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨⟨β, s⟩, hy, source⟩ := mem_image.1 hc
  let zeros := univ.filter fun l => ∑ ν, ξ (Cell.fedBy s c ν, s) * C.matrix j c s ν l = 0
  have few : #zeros ≤ k := by
    refine (card_zeros_lt (C.suitable j c s) (ν := β (s + 1)) ?_).le.trans (by simpa only [mem_active] using light.few c s)
    rwa [← source, fedBy_halves, ← mem_active]
  have cover : (univ.filter fun γ => C.column j γ = c) ⊆ (activeCells C j ξ).filter (C.column j · = c) ∪
      (zeros.image (C.cell j c 0) ∪ univ.filter fun γ => C.column j γ = c ∧ ¬Unrestricted γ) := by
    intro γ hγ
    obtain rfl := (mem_filter.1 hγ).2
    by_cases zero : pullback C j ξ γ = 0
    · exact mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨γ 0, mem_filter.2 ⟨mem_univ _, congrFun zero s⟩, C.cell_column j 0 γ⟩))
    by_cases free : Unrestricted γ
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ⟨hc, free⟩, zero⟩, rfl⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, rfl, free⟩))
  exact Nat.sub_le_of_le_add ((C.card_column j c).ge.trans ((card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans few) (C.card_restricted_le j c))) _))))

/-! ## The second moment of a bias -/

/-- Two states are almost uncorrelated at every active cell in which they differ. -/
theorem correlation_le (four : 4 ≤ 4 ^ u) (x z : State D C.K) :
    (unif (Layer D C.K)).ex (fun S => character ξ (C.round j S z) * character ξ (C.round j S x)) ≤
      ∏ γ ∈ activeCells C j ξ, ((if x γ = z γ then 1 else 0) + 4 / 4 ^ u : ℝ) := by
  let g (γ : Cell D) (w : Word C.K) := ψ (∑ s, pullback C j ξ γ s * w s)
  let e (γ : Cell D) := (unif (SBox C.K)).ex fun S => g γ (S.1 (z γ)) * g γ (S.1 (x γ))
  have bounded (γ : Cell D) : |e γ| ≤ 1 := by
    rw [← sub_zero (e γ)]
    exact Law.abs_ex_sub_const_le _ fun S => by simp only [g, sub_zero, abs_mul, abs_ψ, mul_one, le_refl]
  simp only [Design.round, character_mix, ← prod_mul_distrib]
  refine (ex_unif_prod fun γ (S : SBox C.K) => g γ (S.1 (z γ)) * g γ (S.1 (x γ))).trans_le ((le_abs_self _).trans ?_)
  rw [Finset.abs_prod, activeCells, prod_filter]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun γ _ => ?_
  split
  · next h =>
    split
    · exact (bounded γ).trans (le_add_of_nonneg_right (by positivity))
    · next differ =>
      obtain ⟨s, hs⟩ : ∃ s, pullback C j ξ γ s ≠ 0 := ne_iff.1 h.2
      rw [zero_add]
      refine SBox.abs_correlation_le four (g := g γ) (fun _ => abs_ψ _) ?_ differ
      refine sum_ψ_eq_zero univ _ (fun s' => if s' = s then (pullback C j ξ γ s)⁻¹ else 0) (by simp) fun w => ?_
      simp only [Pi.add_apply, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
        mul_inv_cancel₀ hs]
  · exact bounded γ

/-- States that are dense on the cells B seldom collide in many of them. -/
theorem collisions_le {X : Finset α} {x : α → State D C.K} {B : Finset (Cell D)} {z : State D C.K} {M : ℕ}
    (dense : ∀ T ⊆ B, #(agreeing X x (T ×ˢ univ) z) * (4 ^ u) ^ #T ≤ M) :
    ∑ a ∈ X, ∏ γ ∈ B, ((if x a γ = z γ then 1 else 0) + 4 / 4 ^ u : ℝ) ≤ M * (5 / 4 ^ u) ^ #B := by
  rw [← prod_const, show (5 / 4 ^ u : ℝ) = 1 / 4 ^ u + 4 / 4 ^ u by ring]
  simp only [prod_add]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun T hT => ?_
  rw [← sum_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)
  have count : ∑ a ∈ X, ∏ γ ∈ T, (if x a γ = z γ then 1 else 0 : ℝ) = #(agreeing X x (T ×ˢ univ) z) := by
    rw [agreeing, natCast_card_filter]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_boole]
    congr! 1
    exact ⟨fun h y hy => congrFun (h y.1 (mem_product.1 hy).1) y.2,
      fun h γ hγ => funext fun s => h (γ, s) (mem_product.2 ⟨hγ, mem_univ s⟩)⟩
  rw [count, prod_const, div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
  exact_mod_cast dense T (mem_powerset.1 hT)

variable {X : Finset α} {x : α → State D C.K}

theorem ex_abs_bias_le (wide : 6 * k + 16 ≤ D) (long : 5 ^ D ^ 2 ≤ 4 ^ u) (dense : Dense C j X x) (nonzero : ξ ≠ 0)
    (light : Light k (active ξ)) :
    (unif (Layer D C.K)).ex (fun S => |bias X (fun a => C.round j S (x a)) ξ|) ≤ #X / (2 ^ u) ^ (#(active ξ) + 1) := by
  have four : 4 ≤ 4 ^ u :=
    le_trans (by decide) ((Nat.le_self_pow (Nat.ne_of_gt (Nat.pow_pos (by omega))) 5).trans long)
  obtain ⟨y, hy⟩ : ∃ y, ξ y ≠ 0 := ne_iff.1 nonzero
  have some : (sources C ξ).Nonempty := ⟨_, mem_image_of_mem _ (mem_active.2 hy)⟩
  have ordinary (c) (hc : c ∈ sources C ξ) : ¬Special c := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hc
    exact light.free y hy
  have exponents : (4 ^ u) ^ (#(sources C ξ) * (D / 2)) * 5 ^ #(activeCells C j ξ) * (4 ^ u) ^ (#(active ξ) + 1) ≤
      (4 ^ u) ^ #(activeCells C j ξ) := by
    have five : 5 ^ #(activeCells C j ξ) ≤ 4 ^ u :=
      (Nat.pow_le_pow_right (by decide) ((card_le_univ _).trans_eq Design.card_cell)).trans long
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ five)).trans ?_
    rw [← pow_succ, ← pow_add]
    have room := (Nat.mul_le_mul_left #(sources C ξ) (show D / 2 + 2 * k + 2 ≤ D - (k + 6) by omega)).trans
      (le_card_activeCells (j := j) light)
    rw [Nat.mul_add, Nat.mul_add] at room
    have := card_active_le light
    have := card_pos.2 some
    exact Nat.pow_le_pow_right (by omega) (by omega)
  refine le_of_sq_le_sq ((Law.ex_sq_le _ _).trans ?_) (by positivity)
  calc _ = ∑ a ∈ X, ∑ b ∈ X, (unif (Layer D C.K)).ex fun S =>
          character ξ (C.round j S (x a)) * character ξ (C.round j S (x b)) := by
        simp only [← Law.ex_sum, sq_abs]
        simp only [sq, bias, sum_mul_sum]
    _ ≤ ∑ _a ∈ X, (((4 ^ u) ^ (#(sources C ξ) * (D / 2)) * #X : ℕ) * (5 / 4 ^ u) ^ #(activeCells C j ξ) : ℝ) :=
        sum_le_sum fun a _ => (sum_le_sum fun b _ => correlation_le four _ _).trans
          (collisions_le fun T sub => dense _ some ordinary T (fun γ hγ => (mem_filter.1 (sub hγ)).2.1) _)
    _ ≤ _ := by
        have square (n : ℕ) : (((2 : ℝ) ^ u) ^ n) ^ 2 = (4 ^ u) ^ n := by rw [sq, ← mul_pow, ← mul_pow]; norm_num
        have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 exponents) (sq_nonneg (#X : ℝ))
        rw [sum_const, nsmul_eq_mul, div_pow, div_pow, square, ← mul_div_assoc, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at this ⊢
        exact le_trans (le_of_eq (by ring)) this

theorem sum_inv_pow_active_le : ∑ ξ : Half D → C.K, (1 / 2 ^ u : ℝ) ^ #(active ξ) ≤ 2 ^ (D ^ 2 * 2) := by
  have one : ∑ t : C.K, (if t ≠ 0 then 1 / 2 ^ u else 1 : ℝ) ≤ 2 := by
    refine (sum_le_sum (g := fun t => 1 / 2 ^ u + if t = 0 then 1 else 0) fun t _ => ?_).trans ?_
    · by_cases h : t = 0
      · rw [ite_eq_right (not_not.2 h), ite_eq_left h]; exact le_add_of_nonneg_left (by positivity)
      · rw [ite_eq_left h, ite_eq_right h, add_zero]
    · rw [sum_add_distrib, sum_const, card_univ, C.K.card, nsmul_eq_mul, sum_ite_eq', ite_eq_left (mem_univ _)]
      push_cast
      rw [mul_one_div, div_self (by positivity)]
      norm_num
  simp only [active, ← prod_const (1 / 2 ^ u : ℝ), prod_filter]
  rw [← Fintype.prod_sum fun (_ : Half D) (t : C.K) => (if t ≠ 0 then 1 / 2 ^ u else 1 : ℝ), prod_const, card_univ,
    Fintype.card_prod, Design.card_cell, Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg fun t _ => by split <;> positivity) one _

/-- **Lemma 9.2.** A round with random S-boxes makes a dense set of states equidistributed. -/
theorem round_equidistributes (wide : 6 * k + 16 ≤ D) (long : 5 ^ D ^ 2 ≤ 4 ^ u) (dense : Dense C j X x)
    (some : 0 < #X) :
    (unif (Layer D C.K)).pr (fun S => ¬Equidistributed k X fun a => C.round j S (x a)) ≤ 2 ^ (D ^ 2 * 2 + 1) / 2 ^ u := by
  refine le_trans (Law.pr_mono _ fun S h => (not_le.1 (h ∘ equidistributed_of_small_bias)).le)
    ((Law.pr_ge_le _ (fun S => sum_nonneg fun _ _ => abs_nonneg _) (c := #X / 2) (by positivity)).trans ?_)
  rw [div_le_iff₀ (by positivity), Law.ex_sum]
  calc _ ≤ ∑ ξ : Half D → C.K, #X / 2 ^ u * (1 / 2 ^ u : ℝ) ^ #(active ξ) := by
        refine le_trans (sum_le_sum fun ξ h => ?_)
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)
        rw [div_pow, one_pow, div_mul_div_comm, mul_one, ← pow_succ']
        exact ex_abs_bias_le wide long dense (mem_filter.1 h).2.1 (mem_filter.1 h).2.2
    _ ≤ #X / 2 ^ u * 2 ^ (D ^ 2 * 2) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left sum_inv_pow_active_le (by positivity)
    _ = _ := by ring

end ManyRounds.Plenty
