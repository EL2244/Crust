import PolynomialFactoring.Fourier.Gowers

/-!
# Quadratic phases (Section 14.3)

Here `V` is a finite vector space over a prime field, so additive maps are linear, and a bilinear form is a map
`V →+ V →+ ZMod ℓ`.
-/

noncomputable section

namespace PolynomialFactoring

open BigOperators Classical ComplexConjugate Finset

variable {ℓ : ℕ} [Fact ℓ.Prime] {V U : Type} [AddCommGroup V] [AddCommGroup U]

/-- The character `c ↦ exp (2πi c / ℓ)`. -/
scoped notation "ψ" => ZMod.stdAddChar

/-- Equation (14.2): `χ` is a quadratic phase with the polar form `β`. -/
structure IsPhase (χ : V → ℂ) (β : V →+ V →+ ZMod ℓ) : Prop where
  norm : ∀ x, ‖χ x‖ = 1
  add : ∀ x t, χ (x + t) = χ x * χ t * ψ (β t x)

namespace IsPhase

variable {χ χ' : V → ℂ} {β β' : V →+ V →+ ZMod ℓ}

theorem functional (ω : V →+ ZMod ℓ) : IsPhase (fun x => ψ (ω x)) (0 : V →+ V →+ ZMod ℓ) :=
  ⟨by simp, by simp [AddChar.map_add_eq_mul]⟩

theorem diagonal (γ : V →+ V →+ ZMod ℓ) : IsPhase (fun x => ψ (γ x x)) (γ + γ.flip) :=
  ⟨by simp, fun x t => by
    simp only [map_add, AddMonoidHom.add_apply, AddMonoidHom.flip_apply, AddChar.map_add_eq_mul]; ring⟩

theorem mul (h : IsPhase χ β) (h' : IsPhase χ' β') : IsPhase (fun x => χ x * χ' x) (β + β') :=
  ⟨by simp [h.norm, h'.norm], fun x t => by
    simp only [h.add, h'.add, AddMonoidHom.add_apply, AddChar.map_add_eq_mul]; ring⟩

theorem conjugate (h : IsPhase χ β) : IsPhase (fun x => conj (χ x)) (-β) :=
  ⟨fun x => by rw [Complex.norm_conj, h.norm], fun x t => by
    simp only [h.add, map_mul, AddMonoidHom.neg_apply, AddChar.map_neg_eq_conj]⟩

theorem mul_conj (h : IsPhase χ β) (x : V) : χ x * conj (χ x) = 1 := mul_conj_of_norm (h.norm x)

theorem ne_zero (h : IsPhase χ β) (x : V) : χ x ≠ 0 := left_ne_zero_of_mul_eq_one (h.mul_conj x)

theorem zero (h : IsPhase χ β) : χ 0 = 1 := mul_left_cancel₀ (h.ne_zero 0) (by simpa using (h.add 0 0).symm)

theorem symmetric (h : IsPhase χ β) (x y : V) : β x y = β y x :=
  ZMod.injective_stdAddChar <| mul_left_cancel₀ (mul_ne_zero (h.ne_zero y) (h.ne_zero x)) <| by
    rw [← h.add, add_comm, h.add, mul_comm (χ x)]

theorem derivative (h : IsPhase χ β) (t : V) : Δ t χ = fun x => χ t * ψ (β t x) :=
  funext fun x => by rw [Δ, h.add]; linear_combination χ t * ψ (β t x) * h.mul_conj x

variable [Fintype V]

theorem U3_mul (h : IsPhase χ β) (f : V → ℂ) : U3 (fun x => χ x * f x) = U3 f := expect_congr rfl fun t _ => by
  rw [Δ_mul, h.derivative]
  exact U2_char_mul (h.norm t) ((ψ).compAddMonoidHom (β t)) _

/-- A function with a small `U³` norm correlates with no quadratic phase. -/
theorem norm_mean_le (h : IsPhase χ β) {f : V → ℂ} {ε : ℝ} (pos : 0 ≤ ε) (small : U3 f ≤ ε ^ 8) :
    ‖𝔼 x, χ x * f x‖ ≤ ε :=
  le_of_pow_le_pow_left₀ (by omega) pos ((norm_mean_le_U3 _).trans ((h.U3_mul f).trans_le small))

end IsPhase

theorem mean_functional [Fintype V] (ω : V →+ ZMod ℓ) : 𝔼 x, ψ (ω x) = if ω = 0 then 1 else 0 :=
  (AddChar.expect_eq_ite ((ψ).compAddMonoidHom ω)).trans
    (if_congr (by simp [DFunLike.ext_iff, ZMod.stdAddChar_eq_one_iff]) rfl rfl)

/-- The bias of a form is the density of its kernel. -/
theorem mean_form [Fintype V] (β : V →+ V →+ ZMod ℓ) : (𝔼 t, ‖𝔼 x, ψ (β t x)‖ ^ 2) * β.ker.index = 1 := by
  have (t : V) : ‖𝔼 x, ψ (β t x)‖ ^ 2 = if t ∈ β.ker then 1 else 0 := by
    rw [mean_functional]
    by_cases h : β t = 0 <;> simp [h]
  simp only [this]
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_mul_eq_mul_div,
    div_eq_one_iff_eq (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact_mod_cast β.ker.card_mul_index

variable [Module (ZMod ℓ) V] [Module (ZMod ℓ) U]

variable (ℓ) in
include ℓ in
/-- An additive relation contains the graph of an additive map. -/
theorem exists_selection (Γ : AddSubgroup (V × U)) :
    ∃ φ : V →+ U, (∀ x y, (x, y) ∈ Γ → (x, φ x) ∈ Γ) ∧ ∀ x, ∃ x', (x', φ x) ∈ Γ := by
  let first := LinearMap.fst (ZMod ℓ) V U ∘ₗ (AddSubgroup.toZModSubmodule ℓ Γ).subtype
  obtain ⟨back, inverse⟩ := first.rangeRestrict.exists_rightInverse_of_surjective first.range_rangeRestrict
  obtain ⟨g, extend⟩ := back.exists_extend
  refine ⟨.mk' (fun x => (g x).1.2) (by simp), fun x y h => ?_, fun x => ⟨_, (g x).2⟩⟩
  let z : LinearMap.range first := ⟨x, ⟨(x, y), h⟩, rfl⟩
  have : (g x).1.1 = x := by
    rw [show g x = back z from LinearMap.congr_fun extend z]
    exact congrArg Subtype.val (LinearMap.congr_fun inverse z)
  have mem : ((g x).1.1, (g x).1.2) ∈ Γ := (g x).2
  rwa [this] at mem

variable (ℓ) in
include ℓ in
theorem exists_projection (G : AddSubgroup V) : ∃ π : V →+ V, (∀ x ∈ G, π x = x) ∧ ∀ x, π x ∈ G := by
  obtain ⟨H, complement⟩ := (AddSubgroup.toZModSubmodule ℓ G).exists_isCompl
  exact ⟨(Submodule.projection _ H complement).toAddMonoidHom,
    fun x h => Submodule.projection_apply_left complement ⟨x, h⟩, Submodule.projection_apply_mem complement⟩

/-- A form that is symmetric on a subgroup agrees there with a symmetric form. -/
theorem exists_symmetric {β : V →+ V →+ ZMod ℓ} {G : AddSubgroup V} (h : ∀ x ∈ G, ∀ y ∈ G, (β.flip - β) x y = 0) :
    ∃ β' : V →+ V →+ ZMod ℓ, (∀ x y, β' x y = β' y x) ∧ ∀ x ∈ G, ∀ y ∈ G, β' x y = β x y :=
  let ⟨π, on, range⟩ := exists_projection ℓ G
  ⟨(β.comp π).compl₂ π, fun x y => sub_eq_zero.1 (h _ (range y) _ (range x)), fun x hx y hy => by
    simp [on x hx, on y hy]⟩

/-- Two phases with the same polar form on a subgroup differ there by a character. -/
theorem IsPhase.exists_char {χ χ' : V → ℂ} {β β' : V →+ V →+ ZMod ℓ} (h : IsPhase χ β) (h' : IsPhase χ' β')
    {G : AddSubgroup V} (agree : ∀ x ∈ G, ∀ y ∈ G, β x y = β' x y) : ∃ ξ : AddChar V ℂ, ∀ x ∈ G, χ' x = ξ x * χ x := by
  obtain ⟨π, on, range⟩ := exists_projection ℓ G
  have ratio := h'.mul h.conjugate
  refine ⟨⟨fun x => χ' (π x) * conj (χ (π x)), by simp [h.zero, h'.zero], fun x y => ?_⟩, fun x hx => ?_⟩
  · simpa [agree _ (range y) _ (range x)] using ratio.add (π x) (π y)
  · rw [AddChar.coe_mk, on x hx]
    linear_combination -χ' x * h.mul_conj x

variable [Fintype V]

variable (ℓ) in
include ℓ in
/-- A function with a small `U²` norm has a small sum over every subgroup. -/
theorem norm_mean_subgroup_le (G : AddSubgroup V) {f : V → ℂ} {ε : ℝ} (pos : 0 ≤ ε) (small : U2 f ≤ ε ^ 4) :
    ‖𝔼 x, (if x ∈ G then 1 else 0) * f x‖ ≤ ε := by
  obtain ⟨π, on, range⟩ := exists_projection ℓ G
  refine norm_mean_le_of_average (s := univ) (w := fun (ξ : AddChar V ℂ) x => ξ (x - π x)) ⟨1, mem_univ _⟩ (fun x => ?_)
    fun ξ _ => le_of_pow_le_pow_left₀ (by omega) pos ((norm_mean_le_U2 _).trans (le_of_eq_of_le ?_ small))
  · have : x - π x = 0 ↔ x ∈ G := sub_eq_zero.trans ⟨fun e => e ▸ range x, fun h => (on x h).symm⟩
    simp [AddChar.sum_apply_eq_ite, this]
  · exact Eq.trans (congrArg U2 (funext fun x => by rw [one_mul]; rfl))
      (U2_char_mul norm_one (ξ.compAddMonoidHom (AddMonoidHom.id V - π)) f)

variable (ℓ V) in
/-- There are finitely many phases, since their values are roots of unity. -/
theorem finite_phases : {χ : V → ℂ | ∃ β : V →+ V →+ ZMod ℓ, IsPhase χ β}.Finite := by
  refine (Set.Finite.pi' fun _ : V => (Polynomial.nthRootsFinset (ℓ * ℓ) (1 : ℂ)).finite_toSet).subset ?_
  rintro χ ⟨β, h⟩ x
  let ξ : AddChar V ℂ := ⟨fun x => χ x ^ ℓ, by simp [h.zero], fun x y => by
    simp [h.add, mul_pow, ← AddChar.map_nsmul_eq_pow]⟩
  refine (Polynomial.mem_nthRootsFinset (NeZero.pos _) _).2 ?_
  rw [pow_mul, show χ x ^ ℓ = ξ x from rfl, ← AddChar.map_nsmul_eq_pow, ZModModule.char_nsmul_eq_zero,
    AddChar.map_zero_eq_one]

omit [Fintype V] in
variable (ℓ) in
/-- Every character comes from a functional. -/
theorem exists_functional (ξ : AddChar V ℂ) : ∃ ω : V →+ ZMod ℓ, ∀ x, ξ x = ψ (ω x) := by
  have (x : V) : ∃ c : ZMod ℓ, ξ x = ψ c := by
    obtain ⟨c, e⟩ := (ZMod.isPrimitive_stdAddChar ℓ).mulShift_bijective.2
      (ξ.compAddMonoidHom (.mk' (· • x) fun c d => add_smul c d x))
    exact ⟨c, by simpa using (DFunLike.congr_fun e 1).symm⟩
  choose ω hω using this
  exact ⟨.mk' ω fun x y => ZMod.injective_stdAddChar (by simp only [AddChar.map_add_eq_mul, ← hω]), hω⟩

private theorem bit : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Every symmetric form is the polar form of a phase. In a basis it is a sum of products `x_i y_i` and of forms
`γ(x, y) + γ(y, x)`. -/
theorem exists_phase (β : V →+ V →+ ZMod ℓ) (symmetric : ∀ x y, β x y = β y x) : ∃ χ, IsPhase χ β := by
  let Polar (γ : V → V → ZMod ℓ) := ∃ (χ : V → ℂ) (β : V →+ V →+ ZMod ℓ), IsPhase χ β ∧ ∀ x y, β x y = γ x y
  have congr {γ γ'} (h : Polar γ) (e : ∀ x y, γ x y = γ' x y) : Polar γ' := (funext₂ e : γ = γ') ▸ h
  have add {γ γ'} : Polar γ → Polar γ' → Polar fun x y => γ x y + γ' x y :=
    fun ⟨_, _, h, e⟩ ⟨_, _, h', e'⟩ => ⟨_, _, h.mul h', by simp [e, e']⟩
  let product (μ ν : V →+ ZMod ℓ) : V →+ V →+ ZMod ℓ := (AddMonoidHom.mul.comp μ).compl₂ ν
  have cross (μ ν : V →+ ZMod ℓ) : Polar fun x y => μ x * ν y + μ y * ν x :=
    ⟨_, _, .diagonal (product μ ν), fun _ _ => rfl⟩
  have zero : Polar fun _ _ => 0 := congr (cross 0 0) (by simp)
  have square (c : ZMod ℓ) (μ : V →+ ZMod ℓ) : Polar fun x y => c * μ x * μ y := by
    by_cases two : (2 : ZMod ℓ) = 0
    · obtain rfl : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 ℓ).1 (by exact_mod_cast two))
      rcases bit c with rfl | rfl
      · exact congr zero (by simp)
      have minus : ψ (1 : ZMod 2) = -1 := by
        have sq : ψ (1 : ZMod 2) * ψ (1 : ZMod 2) = 1 := by
          rw [← AddChar.map_add_eq_mul, one_add_one_eq_two, two, AddChar.map_zero_eq_one]
        exact (mul_self_eq_one_iff.1 sq).resolve_left fun e => one_ne_zero (ZMod.stdAddChar_eq_one_iff.1 e)
      refine ⟨fun x => if μ x = 0 then 1 else Complex.I, product μ μ, ⟨fun x => by split_ifs <;> simp, fun x t => ?_⟩,
        by simp [product]⟩
      rcases bit (μ x) with hx | hx <;> rcases bit (μ t) with ht | ht <;>
        simp [product, hx, ht, one_add_one_eq_two, two, minus]
    · refine congr (cross μ (.mk' (fun x => c / 2 * μ x) (by simp [mul_add]))) fun x y => ?_
      change μ x * (c / 2 * μ y) + μ y * (c / 2 * μ x) = _
      linear_combination μ x * μ y * div_mul_cancel₀ c two
  let e := Module.finBasis (ZMod ℓ) V
  let coord (i) : V →+ ZMod ℓ := .mk' (e.repr · i) (by simp)
  have part (s : Finset _) : Polar fun x y => ∑ i ∈ s, ∑ j ∈ s, coord i x * (coord j y * β (e i) (e j)) := by
    induction s using Finset.induction_on with
    | empty => exact congr zero (by simp)
    | insert a s fresh ih =>
      let ν : V →+ ZMod ℓ := .mk' (fun y => ∑ j ∈ s, coord j y * β (e a) (e j)) (by simp [add_mul, sum_add_distrib])
      refine congr (add ih (add (square (β (e a) (e a)) (coord a)) (cross (coord a) ν))) fun x y => ?_
      have : ∑ i ∈ s, coord i x * (coord a y * β (e i) (e a)) = coord a y * ν x :=
        (sum_congr rfl fun i _ => by rw [symmetric, mul_left_comm]).trans (mul_sum ..).symm
      simp only [sum_insert fresh, sum_add_distrib, this, show coord a x * ν y = _ from mul_sum ..]
      ring
  have expand (ω : V →+ ZMod ℓ) (x : V) : ∑ i, coord i x * ω (e i) = ω x := by
    conv_rhs => rw [← e.sum_repr x, map_sum]
    exact sum_congr rfl fun i _ => (ZMod.map_smul ω (e.repr x i) (e i)).symm
  obtain ⟨χ, β', h, equal⟩ := part univ
  obtain rfl : β' = β := AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => by
    simpa only [equal, ← mul_sum, expand, AddMonoidHom.flip_apply] using expand (β.flip y) x
  exact ⟨χ, h⟩

end PolynomialFactoring
