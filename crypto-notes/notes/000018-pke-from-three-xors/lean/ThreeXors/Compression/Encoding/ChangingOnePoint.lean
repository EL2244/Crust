import ThreeXors.Compression.Encoding.GuessAndCheck

/-! # Changing the input at one point

Lemma 13.6. Modulo the multiples that the noise absorbs (`ideal`), the product σ₁σ₂ of two tables from Σ acts as the
indicator of a point y. So a switch at y between two inputs with the same output can be undone, modulo these multiples,
by a permutation of the guesses and multipliers (`Spaces.exists_equiv`).

The tables σ₁ and σ₂ are called `l₀` and `l₁`. The numbered steps are those of the paper's proof. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

variable {X ι : Type} [Fintype ι]

theorem Table.add_self (f : Table X) : f + f = 0 := funext fun _ => CharTwo.add_self_eq_zero _

section
variable [Fintype X] [DecidableEq X]

/-- The indicator of the points that agree with `y` on `S`. For the two parts of the cut, these are the indicators χ₁
and χ₂ of the row and the column of `y`. -/
def agree (S : Finset X) (y : X → F2) : Table X := fun x => if ∀ c ∈ S, x c = y c then 1 else 0

/-- The indicator depends only on the coordinates in `S`. -/
theorem agree_mem (S : Finset X) (y : X → F2) : agree S y ∈ Bl Sᶜ := fun x x' h =>
  if_congr (forall₂_congr fun c hc => by rw [h c (by simpa using hc)]) rfl rfl

theorem agree_mul_eq_zero {S : Finset X} {y : X → F2} {f : Table X} (h : ∀ x, (∀ c ∈ S, x c = y c) → f x = 0) :
    agree S y * f = 0 := funext fun x => by
  by_cases hx : ∀ c ∈ S, x c = y c
  · simp [h x hx]
  · simp [agree, hx]

end

namespace Shape
variable (P : Shape ι)

/-- On tables, the quadratic form is evaluated point by point. -/
theorem gate_apply (z : ι → Table X) (w : ι) (x : X → F2) : P.gate z w x = P.gate (fun i => z i x) w := by
  simp [gate, Finset.sum_apply]

/-- The form of a wire reads only wires of lower rank. -/
theorem gate_congr {z z' : ι → F2} {w : ι} (h : ∀ i, P.rk i < P.rk w → z i = z' i) : P.gate z w = P.gate z' w :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    by_cases hc : P.coef w i j = 0
    · simp [hc]
    · rw [h i (P.lower w i j hc).1, h j (P.lower w i j hc).2]

theorem gate_mem {S : Submodule F2 (Table X)} {z : ι → Table X} (h : ∀ i, z i ∈ S) (w : ι) : P.gate z w ∈ S * S :=
  sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.mul_mem_mul (h i) (h j))

/-- If the arguments of a quadratic form are shifted by constants, its change is affine in them. This is why b_i lies in
V + Γ in Step 3. -/
theorem gate_add_mem {S : Submodule F2 (Table X)} (one : 1 ∈ S) {z : ι → Table X} (h : ∀ i, z i ∈ S) (γ : ι → F2)
    (w : ι) : P.gate (fun i => z i + γ i • 1) w + P.gate z w ∈ S := by
  rw [gate, gate, ← Finset.sum_add_distrib]
  refine sum_mem fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_mem fun j _ => ?_
  have e : (z i + γ i • 1) * (z j + γ j • 1) + z i * z j = γ j • z i + γ i • z j + (γ i * γ j) • 1 := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    linear_combination CharTwo.add_self_eq_zero (z i x * z j x)
  rw [← smul_add, e]
  exact S.smul_mem _ (add_mem (add_mem (S.smul_mem _ (h i)) (S.smul_mem _ (h j))) (S.smul_mem _ one))

/-- The choice in Step 4, for the guesses `z` at one point. The vector `s` indicates a first wrong guess k, which has
b_k = 0 and e_k = 1. If no guess is wrong, then `s` is 0 and all the b_i vanish. -/
theorem exists_first_wrong_guess {v v' t t' : ι → F2} (run : ∀ w, t w = v w + P.gate t w)
    (run' : ∀ w, t' w = v' w + P.gate t' w) (z : ι → F2) :
    ∃ s : ι → F2,
      ∑ w, s w * (t w + t' w + (v w + v' w) + (P.gate (fun i => z i + (t i + t' i)) w + P.gate z w)) = 0 ∧
      (∑ w, s w * (z w + v w + P.gate z w) = 1 ∨
        ∀ w, t w + t' w + (v w + v' w) + (P.gate (fun i => z i + (t i + t' i)) w + P.gate z w) = 0) := by
  classical
  -- If all earlier guesses are right, then b_w = 0.
  have zero (w : ι) (h : ∀ i, P.rk i < P.rk w → z i = t i) :
      t w + t' w + (v w + v' w) + (P.gate (fun i => z i + (t i + t' i)) w + P.gate z w) = 0 := by
    rw [P.gate_congr h,
      P.gate_congr (z' := t') fun i hi => by rw [h i hi, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]]
    linear_combination run w + run' w + CharTwo.add_self_eq_zero (v w + v' w + P.gate t w + P.gate t' w)
  by_cases all : ∀ i, z i = t i
  · exact ⟨0, by simp, .inr fun w => zero w fun i _ => all i⟩
  · push Not at all
    -- Take a wrong guess of least rank.
    obtain ⟨w, hw, least⟩ := (Finset.univ.filter fun i => z i ≠ t i).exists_min_image P.rk
      (all.imp fun i hi => by simpa using hi)
    have low (i : ι) (hi : P.rk i < P.rk w) : z i = t i := by
      by_contra ne
      exact (least i (by simpa using ne)).not_gt hi
    refine ⟨Pi.single w 1, by simpa [Pi.single_apply] using zero w low, .inl ?_⟩
    -- Its form reads only right guesses, so its check is 1.
    have ne : z w ≠ t w := by simpa using hw
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [P.gate_congr low, add_assoc, ← run w]
    exact F2.eq_one_of_ne_zero fun h => ne (CharTwo.add_eq_zero.1 h)

end Shape

namespace NoiseSystem
variable [Fintype X] [DecidableEq X] (B : NoiseSystem X) (y : X → F2) (l₀ l₁ : Table X)

/-- The space m₁Π₁ + m₂Π₂ of the multiples that the two noises absorb when their arguments are m_j = σ_j + χ_j. -/
def ideal : Submodule F2 (Table X) :=
  (B.cof 0).map (LinearMap.mulLeft F2 (l₀ + agree B.C y)) ⊔ (B.cof 1).map (LinearMap.mulLeft F2 (l₁ + agree B.Cᶜ y))

variable {B y l₀ l₁} (sp : B.Spaces) (h₀ : l₀ ∈ B.mark) (h₁ : l₁ ∈ B.mark)
include sp

/-- (Cofactors) for the first noise, applied to single tables. -/
theorem Spaces.mem_cof_zero {a G d : Table X} (ha : a ∈ B.mark) (hG : G ∈ B.guess * (B.word ⊔ B.guess))
    (hd : d ∈ Bl B.Cᶜ) : a * G * d ∈ B.cof 0 :=
  sp.cof_zero (Submodule.mul_mem_mul ((mul_assoc B.mark _ _).ge (Submodule.mul_mem_mul ha hG)) hd)

/-- (Cofactors) for the second noise, applied to single tables. -/
theorem Spaces.mem_cof_one {a G d : Table X} (ha : a ∈ B.mark) (hG : G ∈ B.guess * B.word) (hd : d ∈ Bl B.C) :
    a * G * d ∈ B.cof 1 :=
  sp.cof_one (Submodule.mul_mem_mul ((mul_assoc B.mark _ _).ge (Submodule.mul_mem_mul ha hG)) hd)

/-- V lies in ΓV, because Γ contains 1. -/
theorem Spaces.word_mem {f : Table X} (h : f ∈ B.word) : f ∈ B.guess * B.word :=
  one_mul f ▸ Submodule.mul_mem_mul sp.one_guess h

omit sp in
/-- ΓV lies in Γ(V + Γ). -/
theorem mul_word_le : B.guess * B.word ≤ B.guess * (B.word ⊔ B.guess) := mul_le_mul_right le_sup_left _

/-- The space Γ(V + Γ) is closed under the map G ↦ G^y, which copies the row of `y` to all rows. -/
theorem Spaces.subst_mem {G : Table X} (hG : G ∈ B.guess * (B.word ⊔ B.guess)) (y : X → F2) :
    (fun x => G (B.C.piecewise y x)) ∈ B.guess * (B.word ⊔ B.guess) := by
  refine Submodule.mul_induction_on hG (fun f hf g hg => ?_) fun f g hf hg => add_mem hf hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg
  exact Submodule.mul_mem_mul (sp.subst_guess f hf y)
    (add_mem (Submodule.mem_sup_left (sp.subst_word a ha y)) (Submodule.mem_sup_right (sp.subst_guess b hb y)))

omit sp in
/-- If a cofactor η vanishes on the row of `y`, then σ₁η = m₁η is absorbed. -/
theorem mem_ideal_of_zero_on_row {η : Table X} (h : η ∈ B.cof 0) (van : ∀ x, (∀ c ∈ B.C, x c = y c) → η x = 0) :
    l₀ * η ∈ B.ideal y l₀ l₁ :=
  Submodule.mem_sup_left ⟨η, h, by rw [LinearMap.mulLeft_apply, add_mul, agree_mul_eq_zero van, add_zero]⟩

omit sp in
/-- If a cofactor η vanishes on the column of `y`, then σ₂η = m₂η is absorbed. -/
theorem mem_ideal_of_zero_on_column {η : Table X} (h : η ∈ B.cof 1) (van : ∀ x, (∀ c ∈ B.Cᶜ, x c = y c) → η x = 0) :
    l₁ * η ∈ B.ideal y l₀ l₁ :=
  Submodule.mem_sup_right ⟨η, h, by rw [LinearMap.mulLeft_apply, add_mul, agree_mul_eq_zero van, add_zero]⟩

include h₀ h₁

/-- Step 1: σ₁σ₂ G ≡ G(y) σ₁σ₂ for G in Γ(V + Γ). -/
theorem Spaces.acts_as_indicator {G : Table X} (hG : G ∈ B.guess * (B.word ⊔ B.guess)) :
    l₀ * l₁ * G + G y • (l₀ * l₁) ∈ B.ideal y l₀ l₁ := by
  -- Split G + G(y) with the help of `G'`, the table G^y.
  let G' : Table X := fun x => G (B.C.piecewise y x)
  have blind : G' ∈ Bl B.C := by simpa using Bl.comp_piecewise (W := ∅) (f := G) (by simp) B.C y
  -- G + G^y vanishes on the row of `y`.
  have first : l₀ * (l₁ * (G + G') * 1) ∈ B.ideal y l₀ l₁ :=
    mem_ideal_of_zero_on_row (sp.mem_cof_zero h₁ (add_mem hG (sp.subst_mem hG y)) one_mem_Bl) fun x hx => by
      have : B.C.piecewise y x = x := funext fun c => by by_cases hc : c ∈ B.C <;> simp [hc, hx]
      simp [G', this, CharTwo.add_self_eq_zero]
  -- G^y + G(y) is a function of the column, and vanishes on the column of `y`.
  have second : l₁ * (l₀ * 1 * (G' + G y • 1)) ∈ B.ideal y l₀ l₁ :=
    mem_ideal_of_zero_on_column
      (sp.mem_cof_one h₀ (sp.word_mem sp.one_word) (add_mem blind (Submodule.smul_mem _ _ one_mem_Bl))) fun x hx => by
        have : B.C.piecewise y x = y := funext fun c => by by_cases hc : c ∈ B.C <;> simp [hc, hx]
        simp [G', this, CharTwo.add_self_eq_zero]
  convert add_mem first second using 1
  funext x
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  linear_combination -CharTwo.add_self_eq_zero (l₀ x * l₁ x * G' x)

/-- **Lemma 13.6.** A hybrid uses the input `v'` where g = 1 and `v` elsewhere. Adding the point `y` to g = c₀ + σ₁c₁
can be undone, modulo the absorbed multiples, by a permutation of the guesses and multipliers. -/
theorem Spaces.exists_equiv {P : Shape ι} {v v' t t' : ι → Table X} (hv : ∀ w, v w ∈ B.word) (hv' : ∀ w, v' w ∈ B.word)
    (run : P.Runs v t) (run' : P.Runs v' t') (same : t P.out = t' P.out) {c₀ c₁ : Table X} (hc₀ : c₀ ∈ Bl B.Cᶜ)
    (hc₁ : c₁ ∈ Bl B.C) (van₀ : ∀ x, (∀ c ∈ B.C, x c = y c) → c₀ x = 0)
    (van₁ : ∀ x, (∀ c ∈ B.Cᶜ, x c = y c) → c₁ x = 0) :
    ∃ Φ : Equiv.Perm ((ι → B.guess) × (ι → B.guess)), ∀ p,
      P.body (fun w => v w + (c₀ + l₀ * (c₁ + agree B.Cᶜ y)) * (v w + v' w)) (fun w => (Φ p).1 w) (fun w => (Φ p).2 w) +
        P.body (fun w => v w + (c₀ + l₀ * c₁) * (v w + v' w)) (fun w => p.1 w) (fun w => p.2 w) ∈ B.ideal y l₀ l₁ := by
  -- The paper's notation. The table θ stands in for the indicator of `y`, and δ is the difference of the two solutions
  -- at `y`. Switching the input and shifting the guesses by δ changes the check of the wire `w` by `b μ w`, and the
  -- whole sum at `y` by the bit β.
  let θ : B.guess := ⟨l₀ * l₁, sp.mark_mul (Submodule.mul_mem_mul h₀ h₁)⟩
  let δ (w : ι) : F2 := t w y + t' w y
  let b (μ : ι → B.guess) (w : ι) : Table X :=
    δ w • 1 + (v w + v' w) + (P.gate (fun i => (μ i : Table X) + δ i • 1) w + P.gate (fun i => (μ i : Table X)) w)
  let check (μ : ι → B.guess) (w : ι) : Table X := μ w + v w + P.gate (fun i => (μ i : Table X)) w
  let β (μ φ : ι → B.guess) : F2 := ∑ w, (φ w : Table X) y * b μ w y
  -- Let `s μ` indicate the first wrong guess at `y`.
  have at_y {v t : ι → Table X} (run : P.Runs v t) (w : ι) : t w y = v w y + P.gate (fun i => t i y) w := by
    rw [← P.gate_apply]
    exact congrFun (run w) y
  choose s hs ha using fun μ : ι → B.guess =>
    P.exists_first_wrong_guess (at_y run) (at_y run') fun i => (μ i : Table X) y
  have b_at_y (μ w) : b μ w y = t w y + t' w y + (v w y + v' w y) +
      (P.gate (fun i => (μ i : Table X) y + (t i y + t' i y)) w + P.gate (fun i => (μ i : Table X) y) w) := by
    simp [b, δ, P.gate_apply]
  -- Add βθ to the multiplier of this guess. That does not change β, so it is an involution.
  let turn (p : (ι → B.guess) × (ι → B.guess)) : (ι → B.guess) × (ι → B.guess) :=
    (p.1, fun w => p.2 w + (β p.1 p.2 * s p.1 w) • θ)
  have same_β (p) : β (turn p).1 (turn p).2 = β p.1 p.2 := by
    have := hs p.1
    simp only [← b_at_y] at this
    simp only [turn, β, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, add_eq_left]
    rw [← mul_zero ((∑ w, (p.2 w : Table X) y * b p.1 w y) * (θ : Table X) y), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring
  have inv : Function.Involutive turn := fun p => Prod.ext rfl (funext fun w => by
    change p.2 w + _ + (β (turn p).1 (turn p).2 * s p.1 w) • θ = _
    rw [same_β, add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero])
  -- The permutation applies this involution and shifts the guesses by θδ.
  refine ⟨inv.toPerm.trans ((Equiv.addRight fun w => δ w • θ).prodCongr (.refl _)), fun p => ?_⟩
  obtain ⟨⟨μ, φ⟩, rfl⟩ := inv.surjective p
  have hΔ (w) : v w + v' w ∈ B.word := add_mem (hv w) (hv' w)
  -- Step 2: adding σ₁χ₂ to g is congruent to adding θ.
  have input_switch : (l₁ + agree B.Cᶜ y) * (l₀ * (∑ w, (φ w : Table X) * (v w + v' w)) * 1) ∈ B.ideal y l₀ l₁ :=
    Submodule.mem_sup_right ⟨_, sp.mem_cof_one h₀ (sum_mem fun w _ => Submodule.mul_mem_mul (φ w).2 (hΔ w))
      one_mem_Bl, rfl⟩
  -- Step 3: adding θ to g and θδ to the guesses changes the table by βθ, up to congruence.
  have guess_shift := sp.acts_as_indicator (y := y) h₀ h₁ (G := ∑ w, (φ w : Table X) * b μ w) <| sum_mem fun w _ =>
    Submodule.mul_mem_mul (φ w).2 (add_mem (Submodule.mem_sup_left (add_mem (B.word.smul_mem _ sp.one_word) (hΔ w)))
      (Submodule.mem_sup_right (P.gate_add_mem sp.one_guess (fun i => (μ i).2) δ w)))
  -- Step 4: so does the shift of the multiplier, since its check is 1 at `y`.
  have multiplier_shift := (B.ideal y l₀ l₁).smul_mem (β μ φ) <|
    sp.acts_as_indicator (y := y) h₀ h₁ (G := ∑ w, s μ w • check μ w) <|
    sum_mem fun w _ => Submodule.smul_mem _ _ (add_mem (add_mem
      (mul_one (μ w : Table X) ▸ Submodule.mul_mem_mul (μ w).2 (Submodule.mem_sup_right sp.one_guess))
      (mul_word_le (sp.word_mem (hv w)))) (mul_le_mul_right le_sup_right B.guess (P.gate_mem (fun i => (μ i).2) w)))
  -- The shift of the multiplier also adds a multiple of θg. It is absorbed, because `c₀` vanishes on the row of `y` and
  -- `c₁` on its column.
  have hΔs : ∑ w, (β μ φ * s μ w) • (v w + v' w) ∈ B.guess * B.word :=
    sp.word_mem (sum_mem fun w _ => B.word.smul_mem _ (hΔ w))
  have earlier_rows := mem_ideal_of_zero_on_row (y := y) (l₀ := l₀) (l₁ := l₁)
    (sp.mem_cof_zero h₁ (mul_word_le hΔs) hc₀) fun x hx => by simp [van₀ x hx]
  have earlier_columns := mem_ideal_of_zero_on_column (y := y) (l₀ := l₀) (l₁ := l₁)
    (sp.mem_cof_one h₀ hΔs hc₁) fun x hx => by simp [van₁ x hx]
  have β_check : β μ φ * (∑ w, s μ w • check μ w) y = β μ φ := by
    rcases ha μ with e | e
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, check, Pi.add_apply, P.gate_apply, e, mul_one]
    · simp [β, b_at_y, e]
  have δ_out : δ P.out = 0 := by simp [δ, same, CharTwo.add_self_eq_zero]
  rw [smul_add, smul_smul, β_check] at multiplier_shift
  -- The two terms βθ cancel, and the difference of the two hybrids is the sum of these five members of the ideal. The
  -- rest is a calculation at each point `x`.
  convert add_mem (add_mem (add_mem (add_mem input_switch guess_shift) multiplier_shift) earlier_rows)
    earlier_columns using 1
  funext x
  have β_eq : (∑ w, (φ w : Table X) * b μ w) y = β μ φ := by simp [β, Finset.sum_apply]
  rw [β_eq]
  simp only [Equiv.trans_apply, Function.Involutive.coe_toPerm, inv (μ, φ), Equiv.prodCongr_apply, Prod.map,
    Equiv.coe_addRight, Equiv.coe_refl, id, turn, Shape.body, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
    Finset.sum_apply, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul, θ, b, check, δ_out, P.gate_apply,
    Pi.one_apply, mul_one, zero_mul, add_zero]
  generalize β μ φ = k
  have sq (z : F2) : z * z = z := by rcases F2.eq_zero_or_one z with e | e <;> simp [e]
  have gate (w : ι) : P.gate (fun i => (μ i : Table X) x + δ i * (l₀ x * l₁ x)) w =
      P.gate (fun i => (μ i : Table X) x) w + l₀ x * l₁ x *
        (P.gate (fun i => (μ i : Table X) x + δ i) w + P.gate (fun i => (μ i : Table X) x) w) := by
    rcases F2.eq_zero_or_one (l₀ x * l₁ x) with e | e
    · simp [e]
    · rw [e, one_mul, add_comm (P.gate _ w) (P.gate (fun i => (μ i : Table X) x) w), ← add_assoc,
        CharTwo.add_self_eq_zero, zero_add]
      simp
  simp only [gate, Finset.mul_sum, Finset.sum_mul]
  have two : ∀ z : F2, z + z = 0 := CharTwo.add_self_eq_zero
  have glue (a k S₁ S₂ S₃ S₄ S₅ S₆ S₇ : F2) (h : S₁ + S₂ = S₃ + S₄ + S₅ + S₆ + S₇) :
      a + S₁ + (a + S₂) = S₃ + (S₄ + k) + (S₅ + k) + S₆ + S₇ := by linear_combination h + two a - two k
  refine glue _ _ _ _ _ _ _ _ _ ?_
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  linear_combination two ((φ w : Table X) x * ((μ w : Table X) x + v w x + (c₀ x + l₀ x * c₁ x) * (v w x + v' w x) +
    P.gate (fun i => (μ i : Table X) x) w)) - two (l₀ x * l₁ x * (φ w : Table X) x * (v w x + v' w x)) +
    k * s μ w * l₁ x * c₁ x * (v w x + v' w x) * sq (l₀ x)

end NoiseSystem

end Pke.Keys.W
