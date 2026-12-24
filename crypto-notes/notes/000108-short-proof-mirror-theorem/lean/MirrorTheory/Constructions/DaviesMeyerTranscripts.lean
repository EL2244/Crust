import MirrorTheory.Systems.GluingHelps
import MirrorTheory.Constructions.TwoWorlds
/-!
# The transcripts of one instance of Encrypted Davies–Meyer (Section 6.2)

A query `x` with the answer `z` is the equation `π₁(x) = π₂⁻¹(z) x⁻¹`, so the queries with a common answer form a star. By the
mirror theorem for two permutations, the transcript is almost as likely as for a random function. The error is governed by the
sum of the cubes of the sizes of the stars, so that a rare large star does no harm.
-/
noncomputable section
open Finset
open Fintype (card)

namespace MirrorTheory.DaviesMeyer
variable {G I J : Type} [Group G]

/-- The query `x i` has the answer number `answer i`. The point `inl i` is the value of `π₁` at that query, and the point `inr j`
is the value of `π₂⁻¹` at the answer number `j`. -/
def stars (x : I → G) (answer : I → J) : Glued G (I ⊕ J) J := ⟨Sum.elim answer id, Sum.elim (fun i => (x i)⁻¹) fun _ => 1⟩

variable [Fintype G] [Fintype I] [Fintype J] {x : I → G} {z : J → G} {answer : I → J}

/-- Each placement of the stars without a collision inside a class prescribes values of the two permutations. -/
theorem placements_le_pr (hx : x.Injective) (hz : z.Injective) :
    ((unif (J → G)).pr fun g =>
        ∀ a b, a.isLeft = b.isLeft → (stars x answer).throw g a = (stars x answer).throw g b → a = b) *
      (card G : ℝ) ^ card J * (1 / (card G).descFactorial (card I) * (1 / (card G).descFactorial (card J))) ≤
    (unif (Equiv.Perm G × Equiv.Perm G)).pr fun key => ∀ i, encryptedDaviesMeyer key (x i) = z (answer i) := by
  classical
  rw [← Nat.cast_pow, ← Fintype.card_fun]
  refine count_mul_le_pr (fun key j => key.2.symm (z j)) fun g hg => ?_
  have first : Function.Injective fun i => g (answer i) * (x i)⁻¹ := fun i i' h => Sum.inl.inj (hg (.inl i) (.inl i') rfl h)
  have second : g.Injective := fun j j' h => Sum.inr.inj (hg (.inr j) (.inr j') rfl (congrArg (· * 1) h))
  rw [← pr_perm_forall_eq hx first, ← pr_perm_forall_eq second hz, ← Law.pr_prod_and, unif_prod_unif]
  exact Law.pr_mono _ fun key ⟨h₁, h₂⟩ => ⟨funext fun j => by simp [← h₂], fun i => by simp [encryptedDaviesMeyer, h₁, h₂]⟩

/-- Inequality (6.1), from Corollary 6.1. -/
theorem ratio_ge_of_small [DecidableEq J] (hx : x.Injective) (hz : z.Injective) (onto : answer.Surjective) {s : ℝ}
    (hs : s = (∑ j, (#{i | answer i = j} + 1 : ℝ) ^ 3) / card G) (small : s ≤ 1 / 8) :
    1 - 8 * (card I / card G) * s ≤ (card G : ℝ) ^ card I *
      (unif (Equiv.Perm G × Equiv.Perm G)).pr fun key => ∀ i, encryptedDaviesMeyer key (x i) = z (answer i) := by
  have N_pos : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨a, ha⟩ : ∃ a : J → ℝ, ∀ j, #{i | answer i = j} = a j := ⟨_, fun _ => rfl⟩
  simp only [ha] at hs
  have answered (j : J) : 1 ≤ #{i | answer i = j} := card_pos.2 ((onto j).imp fun _ => by simp)
  have a_pos (j : J) : 1 ≤ a j := ha j ▸ Nat.one_le_cast.2 (answered j)
  have total : (card I : ℝ) = ∑ j, a j := by
    simp only [← ha]
    exact_mod_cast card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := answer) fun _ _ => mem_univ _
  have size (j : J) : #((stars x answer).points j) = #{i | answer i = j} + 1 := by
    rw [Glued.points, card_filter, card_filter, Fintype.sum_sum_type]
    exact congrArg _ ((sum_ite_eq' univ j fun _ => 1).trans (ite_eq_left (mem_univ j)))
  have class_size (j : J) (c : Bool) :
      #{v ∈ (stars x answer).points j | v.isLeft = c} = if c then #{i | answer i = j} else 1 := by
    rw [Glued.points, filter_filter, card_filter, Fintype.sum_sum_type]
    cases c <;> simp [stars]
  let m' : ℝ := (∑ j, a j * (a j - 1)) / card G
  have mirror := (stars x answer).several_classes Sum.isLeft (s := s) (m := m' + 2 * (card I / card G)) (m' := m')
    (by rintro (i | j) (i' | j') <;> simp [stars, hx.eq_iff])
    (by rw [filter_true_of_mem fun j _ => size j ▸ Nat.succ_le_succ (answered j)]; simp [hs, size, ha])
    (by simp only [m', total, size, Nat.cast_succ, ha, sum_div, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring)
    (by simp [m', class_size, ha]) small
  have classes : ∏ c, (card G).descFactorial #{v : I ⊕ J | v.isLeft = c} =
      (card G).descFactorial (card I) * (card G).descFactorial (card J) := by
    simp only [card_filter, Fintype.sum_sum_type]
    simp
  have fits : card I ≤ card G := by
    have : ∑ j, a j ≤ ∑ j, (a j + 1) ^ 3 := sum_le_sum fun j _ =>
      (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (by linarith [a_pos j]) three_ne_zero)
    rw [hs, div_le_iff₀ N_pos] at small
    exact_mod_cast (by linarith : (card I : ℝ) ≤ card G)
  have : (0 : ℝ) < (card G).descFactorial (card I) := Nat.cast_pos.2 (Nat.descFactorial_pos.2 fits)
  have : (0 : ℝ) < (card G).descFactorial (card J) :=
    Nat.cast_pos.2 (Nat.descFactorial_pos.2 ((Fintype.card_le_of_surjective _ onto).trans fits))
  have m'_nonneg : 0 ≤ m' :=
    div_nonneg (sum_nonneg fun j _ => mul_nonneg (by linarith [a_pos j]) (by linarith [a_pos j])) N_pos.le
  calc 1 - 8 * (card I / card G) * s ≤ Real.exp (m' / 2 - 4 * s * (m' + 2 * (card I / card G))) :=
        le_trans (by linarith [mul_le_mul_of_nonneg_right small m'_nonneg]) (Real.add_one_le_exp _)
    _ ≤ _ := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (placements_le_pr hx hz) (pow_pos N_pos _).le)
        rw [classes, Nat.cast_mul, mul_div_assoc, ← le_div_iff₀ (by positivity)] at mirror
        refine mirror.trans_eq ?_
        rw [Fintype.card_sum, pow_add]
        field_simp

/-- A bound on how far the cube of a star with `a` leaves exceeds the cubes of `a` rods. -/
def excess (a : ℕ) : ℕ := a.descFactorial 3 + 6 * a.descFactorial 2

theorem cube_le_excess {a : ℕ} (ha : 0 < a) : (a + 1) ^ 3 ≤ 8 * a + excess a := by
  obtain _ | _ | a := a
  · omega
  · decide
  · simp only [excess, Nat.succ_descFactorial_succ, Nat.descFactorial_one, Nat.descFactorial_zero]
    nlinarith

/-- The paper's bound `64 ρ² + (16 + 8 ρ) ζ` on the error, when `a z` of the at most `ρ N` queries have the answer `z`. -/
def error {G : Type} [Fintype G] (ρ : ℝ) (a : G → ℕ) : ℝ := 64 * ρ ^ 2 + (16 + 8 * ρ) * ((∑ z, (excess (a z) : ℝ)) / card G)

theorem error_nonneg {G : Type} [Fintype G] {ρ : ℝ} (hρ : 0 ≤ ρ) (a : G → ℕ) : 0 ≤ error ρ a := by
  rw [error, ← Nat.cast_sum]
  positivity

/-- The answers `f x` to the queries `X` are almost as likely as for a random function. If the cubes are too large for the mirror
theorem, then the error exceeds one and there is nothing to prove. -/
theorem ratio_ge [DecidableEq G] (X : Finset G) (f : G → G) {ρ : ℝ} (few : #X / card G ≤ ρ) (hρ : ρ ≤ 1 / 128) :
    1 - error ρ (fun z => #{x ∈ X | f x = z}) ≤ (card G : ℝ) ^ #X *
      (unif (Equiv.Perm G × Equiv.Perm G)).pr fun key => ∀ x ∈ X, encryptedDaviesMeyer key x = f x := by
  have N_pos : (0 : ℝ) < card G := Nat.cast_pos.2 Fintype.card_pos
  have ρ_nonneg : 0 ≤ ρ := (div_nonneg (Nat.cast_nonneg _) N_pos.le).trans few
  let s : ℝ := (∑ z ∈ X.image f, (#{x ∈ X | f x = z} + 1) ^ 3 : ℕ) / card G
  let ζ : ℝ := (∑ z, excess #{x ∈ X | f x = z} : ℕ) / card G
  have s_nonneg : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) N_pos.le
  have ζ_nonneg : 0 ≤ ζ := div_nonneg (Nat.cast_nonneg _) N_pos.le
  have cubes : s ≤ 8 * ρ + ζ := by
    have : ∑ z ∈ X.image f, (#{x ∈ X | f x = z} + 1) ^ 3 ≤ 8 * #X + ∑ z, excess #{x ∈ X | f x = z} := by
      refine le_trans ?_ (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ (X.image f))) _)
      rw [card_eq_sum_card_image f X, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun z hz => cube_le_excess (card_pos.2 (filter_nonempty_iff.2 (mem_image.1 hz)))
    have := div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 this) N_pos.le
    rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc, Nat.cast_ofNat] at this
    linarith
  rw [error, ← Nat.cast_sum]
  change 1 - (64 * ρ ^ 2 + (16 + 8 * ρ) * ζ) ≤ _
  by_cases small : s ≤ 1 / 8
  · let answer (x : X) : X.image f := ⟨f x, mem_image_of_mem f x.2⟩
    have fibre (z : X.image f) : #{x | answer x = z} = #{x ∈ X | f x = z} := by
      simp only [card_filter, answer, Subtype.ext_iff]
      exact sum_coe_sort X fun x => if f x = z then 1 else 0
    have ratio := ratio_ge_of_small (answer := answer) (s := s) Subtype.val_injective Subtype.val_injective
      (fun z => let ⟨x, hx, e⟩ := mem_image.1 z.2; ⟨⟨x, hx⟩, Subtype.ext e⟩)
      (by simp only [s, fibre]; rw [← sum_coe_sort]; push_cast; rfl) small
    simp only [Fintype.card_coe, Subtype.forall, answer] at ratio
    exact le_trans (by linarith [mul_le_mul few cubes s_nonneg ρ_nonneg]) ratio
  · refine le_trans ?_ (mul_nonneg (pow_pos N_pos _).le (Law.pr_nonneg _ _))
    linarith [mul_nonneg ρ_nonneg ζ_nonneg, sq_nonneg ρ, not_le.1 small]

end MirrorTheory.DaviesMeyer
