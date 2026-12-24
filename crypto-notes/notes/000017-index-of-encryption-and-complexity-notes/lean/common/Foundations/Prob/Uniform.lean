import Foundations.Bits.Basic
import Foundations.Prob.Law

/-! The uniform law and laws of functions of uniform coins: changing the coins, products, additive maps
and counting. -/

noncomputable section

namespace Pke

open scoped BigOperators

variable {α β γ Ω Ω' Ξ : Type}

/-- The uniform distribution on a finite nonempty type. -/
noncomputable def unif (Ω : Type) [Finite Ω] [Nonempty Ω] : Law Ω where
  ex := letI := Fintype.ofFinite Ω
    ⟨⟨fun φ => 𝔼 ω, φ ω, fun φ ψ => Finset.expect_add_distrib _ φ ψ⟩, fun c φ => (Finset.smul_expect c _ φ).symm⟩
  ex_nonneg _ h := Finset.expect_nonneg fun ω _ => h ω
  ex_one := letI := Fintype.ofFinite Ω; Fintype.expect_const 1

/-- The distribution of a function applied to uniform coins. -/
noncomputable def law [Finite Ω] [Nonempty Ω] (X : Ω → α) : Law α := (unif Ω).map X

section Uniform
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

theorem ex_unif (Ω : Type) [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : (unif Ω).ex φ = 𝔼 ω, φ ω := by
  change @Finset.expect Ω ℝ _ _ (@Finset.univ Ω (Fintype.ofFinite Ω)) φ = _
  congr!
attribute [irreducible] unif

theorem ex_law {Ω : Type} [Fintype Ω] [Nonempty Ω] (X : Ω → α) (φ : α → ℝ) : (law X).ex φ = 𝔼 ω, φ (X ω) :=
  ex_unif Ω _
theorem pr_unif (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    (unif Ω).pr E = (Finset.univ.filter E).card / Fintype.card Ω := by
  rw [Law.pr_eq, ex_unif, Finset.expect_eq_sum_div_card, Finset.sum_boole, Finset.card_univ]

theorem pr_unif_eq {Ω : Type} [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).pr (· = a) = 1 / Fintype.card Ω := by
  classical
  rw [pr_unif, Finset.card_eq_one.2 ⟨a, by ext; simp⟩, Nat.cast_one]
@[simp] theorem pr_law (X : Ω → α) (E : α → Prop) : (law X).pr E = (unif Ω).pr fun ω => E (X ω) :=
  rfl
@[simp] theorem law_id : (law fun ω : Ω => ω) = unif Ω := rfl
@[simp] theorem unif_map (X : Ω → α) : (unif Ω).map X = law X := rfl
@[simp] theorem law_map (X : Ω → α) (f : α → β) : (law X).map f = law fun ω => f (X ω) := rfl
@[simp] theorem law_bind (X : Ω → α) (f : α → Law β) : (law X).bind f = (unif Ω).bind fun ω => f (X ω) := rfl
@[simp] theorem law_const (a : α) : (law fun _ : Ω => a) = Law.pure a :=
  (unif Ω).map_const a
theorem law_congr {X Y : Ω → α} (h : ∀ ω, X ω = Y ω) : law X = law Y :=
  congrArg law (funext h)

/-- A uniform value equals a fixed guess with probability one over the number of values. -/
theorem pr_eq_of_unif {A : Type} [Fintype A] [Nonempty A] {Y : Ω → A} (h : law Y = unif A) (a : A) :
    ((unif Ω).pr fun ω => Y ω = a) = 1 / Fintype.card A :=
  (congrArg (·.pr (· = a)) h).trans (pr_unif_eq a)

/-- Changing the coins: a bijection sends uniform coins to uniform coins. -/
theorem law_bijective {e : Ω → Ω'} (h : Function.Bijective e) : law e = unif Ω' := by
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ω'
  refine Law.ext' fun φ => ?_
  rw [ex_law, ex_unif]
  exact Fintype.expect_bijective e h _ _ fun _ => rfl
theorem law_equiv (e : Ω' ≃ Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) (law_bijective e.bijective)
theorem law_comp {e : Ω' → Ω} (h : law e = unif Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) h
/-- Applying the same function to two variables with equal laws gives equal laws. -/
theorem law_comp_congr {X : Ω → α} {Y : Ω' → α} (h : law X = law Y) (f : α → β) :
    (law fun ω => f (X ω)) = law fun ω => f (Y ω) :=
  congrArg (·.map f) h
theorem law_prod (X : Ξ × Ω → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ξ, ω) := by
  have := Fintype.ofFinite Ω
  have := Fintype.ofFinite Ξ
  refine Law.ext' fun φ => ?_
  simp only [Law.ex_bind, ex_law, ex_unif]
  rw [← Finset.univ_product_univ, Finset.expect_product]
theorem law_prod' (X : Ω × Ξ → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ω, ξ) :=
  (law_equiv (Equiv.prodComm Ξ Ω) X).symm.trans (law_prod _)

/-- Swapping the first two of three coins leaves the law unchanged. -/
theorem law_left_comm (X : Ω × Ξ × Ω' → α) : law X = law fun p : Ξ × Ω × Ω' => X (p.2.1, p.1, p.2.2) :=
  (law_equiv ⟨_, fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ X).symm
theorem law_right_comm (X : (Ω × Ξ) × Ω' → α) : law X = law fun p : (Ω × Ω') × Ξ => X ((p.1.1, p.2), p.1.2) :=
  (law_equiv ⟨_, fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ X).symm
theorem unif_prod : unif (Ξ × Ω) = (unif Ξ).bind fun ξ => (unif Ω).map fun ω => (ξ, ω) := law_prod fun p => p
theorem law_pair (X : Ω → α) (Y : Ω' → β) : (law fun p : Ω × Ω' => (X p.1, Y p.2)) = (law X).prod (law Y) :=
  law_prod _
/-- With `n + 1` coins, one may draw the first coin and then the remaining `n`. -/
theorem law_finCons {n : ℕ} (X : (Fin (n + 1) → Ω) → α) :
    law X = (unif Ω).bind fun a => law fun ρ => X (Fin.cons a ρ) :=
  (law_equiv (Fin.consEquiv fun _ => Ω) X).symm.trans (law_prod _)

/-- The mean over a pair of independent coins is an iterated mean. -/
theorem ex_unif_pair (φ : Ξ × Ω → ℝ) :
    (unif (Ξ × Ω)).ex φ = (unif Ξ).ex fun ξ => (unif Ω).ex fun ω => φ (ξ, ω) := by
  rw [unif_prod]
  rfl

theorem pr_unif_prod (E : Ξ × Ω → Prop) :
    (unif (Ξ × Ω)).pr E = (unif Ξ).ex fun ξ => (unif Ω).pr fun ω => E (ξ, ω) :=
  ex_unif_pair _
theorem law_prod_congr {X : Ξ × Ω → α} {Y : Ξ × Ω' → α} (h : ∀ ξ, (law fun ω => X (ξ, ω)) = law fun ω => Y (ξ, ω)) :
    law X = law Y := by
  rw [law_prod X, law_prod Y, funext h]

/-- If the law of `X` is `μ` for every fixed first part of the coins, then the law of `X` is `μ`. -/
theorem law_prod_const {X : Ξ × Ω → α} {μ : Law α} (h : ∀ ξ, (law fun ω => X (ξ, ω)) = μ) : law X = μ := by
  simp only [law_prod X, h, Law.bind_const]

theorem law_comp_fst {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ω × Ξ → α) :
    (law fun p : Ω' × Ξ => X (e p.2 p.1, p.2)) = law X := by
  rw [law_prod', law_prod' X]
  exact Law.bind_congr _ fun ξ => law_comp (h ξ) fun ω => X (ω, ξ)

theorem law_comp_snd {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ξ × Ω → α) :
    (law fun p : Ξ × Ω' => X (p.1, e p.1 p.2)) = law X :=
  law_prod_congr (Y := X) fun ξ => law_comp (h ξ) fun ω => X (ξ, ω)
@[simp] theorem law_fst (X : Ω → α) : (law fun p : Ω × Ξ => X p.1) = law X :=
  (law_prod' fun p : Ω × Ξ => X p.1).trans ((unif Ξ).bind_const (law X))
@[simp] theorem law_snd (X : Ω → α) : (law fun p : Ξ × Ω => X p.2) = law X :=
  (law_prod fun p : Ξ × Ω => X p.2).trans ((unif Ξ).bind_const (law X))
theorem pr_unif_fst (E : Ω → Prop) : ((unif (Ω × Ξ)).pr fun p => E p.1) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_fst fun ω => ω)
theorem pr_unif_snd (E : Ω → Prop) : ((unif (Ξ × Ω)).pr fun p => E p.2) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_snd fun ω => ω)
/-- For a bijection onto a product, the first component is uniformly distributed. -/
theorem law_fst_of_bijective {e : Ξ → Ω × Ω'} (h : Function.Bijective e) : (law fun ξ => (e ξ).1) = unif Ω :=
  (law_comp (law_bijective h) Prod.fst).trans (law_fst fun ω => ω)
/-- The pair `(X, Y)` is uniform when `X` is uniform and `Y` is uniform for each fixing of the coins of `X`. -/
theorem law_pair_unif [Finite α] [Nonempty α] [Finite β] [Nonempty β] {X : Ξ → α} {Y : Ξ → Ω → β}
    (hX : law X = unif α) (hY : ∀ ξ, law (Y ξ) = unif β) : (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2)) = unif (α × β) :=
  calc (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2))
      = law fun p : Ξ × β => (X p.1, p.2) := law_prod_congr fun ξ => law_comp (hY ξ) fun b => (X ξ, b)
    _ = (unif β).bind fun b => law fun a : α => (a, b) :=
      (law_prod' _).trans (congrArg _ (funext fun b => law_comp hX fun a => (a, b)))
    _ = unif (α × β) := (law_prod' fun p : α × β => p).symm
/-- One-time pad: a constant plus a uniform group element is uniform. -/
theorem law_add_left [AddGroup Ω] (c : Ω) : (law fun ω : Ω => c + ω) = unif Ω :=
  law_bijective (Equiv.addLeft c).bijective
theorem law_add_right [AddGroup Ω] (c : Ω) : (law fun ω : Ω => ω + c) = unif Ω :=
  law_bijective (Equiv.addRight c).bijective
theorem law_of_surjective [AddGroup Ω] [AddGroup Ω'] (f : Ω →+ Ω') (h : Function.Surjective f) : law f = unif Ω' := by
  have shift : ∀ y, (law fun ω => f ω + y) = law f := fun y => by
    obtain ⟨c, rfl⟩ := h y
    exact (law_congr fun ω => (map_add f ω c).symm).trans (law_comp (law_add_right c) f)
  calc law f = (unif Ω').bind fun y => law fun ω => f ω + y := by simp only [shift, Law.bind_const]
    _ = law fun p : Ω × Ω' => f p.1 + p.2 := (law_prod' fun p : Ω × Ω' => f p.1 + p.2).symm
    _ = unif Ω' := by simp only [law_prod fun p : Ω × Ω' => f p.1 + p.2, law_add_left, Law.bind_const]
/-- Two additive maps whose ranges agree have equal laws. -/
theorem law_eq_of_range_eq [AddGroup Ω] [AddGroup Ω'] [AddGroup α] (f : Ω →+ α) (g : Ω' →+ α) (h : f.range = g.range) :
    law f = law g := by
  have : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  have hf : Function.Surjective (f.codRestrict g.range fun ω => h ▸ ⟨ω, rfl⟩) := fun ⟨y, hy⟩ => by
    obtain ⟨ω, rfl⟩ : y ∈ f.range := h ▸ hy
    exact ⟨ω, rfl⟩
  exact law_comp_congr ((law_of_surjective _ hf).trans (law_of_surjective _ g.rangeRestrict_surjective).symm)
    Subtype.val
/-- If `X` and `Y` on the same coins have the same law, they differ by a permutation of the coins. -/
theorem exists_perm_of_law_eq {X Y : Ω → β} (h : law X = law Y) : ∃ e : Equiv.Perm Ω, ∀ ω, Y (e ω) = X ω := by
  classical
  have := Fintype.ofFinite Ω
  have card (b : β) : Fintype.card {ω // X ω = b} = Fintype.card {ω // Y ω = b} := by
    have e := congrArg (Law.pr · (· = b)) h
    simp only [pr_law, pr_unif] at e
    rw [div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at e
    simpa only [Fintype.card_subtype] using e
  exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (card b), Equiv.ofFiberEquiv_map _⟩
end Uniform

/-- For functions of independent coordinates, the expectation of the product is the product of the expectations. -/
theorem ex_unif_prod {ι : Type} [Fintype ι] {Ω : ι → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]
    (φ : ∀ i, Ω i → ℝ) :
    ((unif (∀ i, Ω i)).ex fun ω => ∏ i, φ i (ω i)) = ∏ i, (unif (Ω i)).ex (φ i) := by
  classical
  have := fun i => Fintype.ofFinite (Ω i)
  simp only [ex_unif, Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_pi,
    Nat.cast_prod]

/-- The probability that `E` holds at each of the independent coordinates is a power of the probability of `E`. -/
theorem pr_unif_forall {ι Ω : Type} [Fintype ι] [Finite Ω] [Nonempty Ω] (E : Ω → Prop) :
    ((unif (ι → Ω)).pr fun ω => ∀ i, E (ω i)) = (unif Ω).pr E ^ Fintype.card ι := by
  classical
  simp only [Law.pr_eq, ← Finset.card_univ, ← Finset.prod_const, ← ex_unif_prod (Ω := fun _ : ι => Ω),
    Finset.prod_boole, Finset.mem_univ, forall_const]

theorem ex_unif_F2 (φ : F2 → ℝ) : (unif F2).ex φ = (φ 0 + φ 1) / 2 := by
  rw [ex_unif, Fintype.expect_eq_sum_div_card, F2.sum_univ, ZMod.card, Nat.cast_ofNat]

/-- A uniform string lies in the range of `f` only with small probability. -/
theorem pr_mem_range_le {X Y : Type} [Bits X] [Faithful X] [Finite X] [Bits Y] [AddCommGroup Y] [LinearBits Y]
    [Finite Y] {δ : ℝ} (h : (2 : ℝ) ^ len X ≤ δ * 2 ^ len Y) (f : X → Y) :
    ((unif Y).pr fun y => ∃ x, y = f x) ≤ δ := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have count : (Finset.univ.filter fun y => ∃ x, y = f x).card ≤ 2 ^ len X := by
    refine le_trans ?_ card_le_two_pow_len
    refine (Finset.card_le_card fun y hy => ?_).trans (Finset.card_image_le (s := Finset.univ) (f := f))
    obtain ⟨x, rfl⟩ := (Finset.mem_filter.1 hy).2
    exact Finset.mem_image_of_mem f (Finset.mem_univ x)
  rw [pr_unif, card_eq_two_pow_len, div_le_iff₀ (by positivity)]
  push_cast
  exact le_trans (by exact_mod_cast count) h

/-- For `v ≠ 0`, the inner product of `v` with a uniform vector is a uniform bit. -/
theorem law_dotProduct {I : Type} [Fintype I] {v : I → F2} (hv : v ≠ 0) : (law fun w => v ⬝ᵥ w) = unif F2 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  exact law_of_surjective (AddMonoidHom.mk' (v ⬝ᵥ ·) (dotProduct_add v))
    fun b => ⟨Pi.single i b, by simp [F2.eq_one_of_ne_zero hi]⟩

/-- A linear combination of uniform vectors with coefficients not all zero is uniform. -/
theorem law_sum_smul {P W : Type} [Fintype P] [Finite W] {c : P → F2} (hc : c ≠ 0) :
    (law fun B : P → W → F2 => ∑ q, c q • B q) = unif (W → F2) := by
  classical
  obtain ⟨q₀, hq⟩ := Function.ne_iff.1 hc
  have hq' : c q₀ = 1 := F2.eq_one_of_ne_zero hq
  refine law_of_surjective (AddMonoidHom.mk' (fun B : P → W → F2 => ∑ q, c q • B q) fun B B' => by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]) fun z => ⟨Pi.single q₀ z, ?_⟩
  exact (Finset.sum_eq_single q₀ (fun q _ h => by simp [h]) (by simp)).trans (by simp [hq'])

/-- A union bound taken over the values of the second coordinate. -/
theorem pr_exists_le_card_mul {Ξ Ω : Type} [Finite Ξ] [Nonempty Ξ] [Fintype Ω] [Nonempty Ω] (E : Ξ × Ω → Prop) :
    ((unif Ξ).pr fun ξ => ∃ ω, E (ξ, ω)) ≤ Fintype.card Ω * (unif (Ξ × Ω)).pr E := by
  rw [← law_id (Ω := Ξ × Ω), law_prod', Law.pr_bind, ex_unif, Fintype.card_mul_expect]
  exact Law.pr_exists_le _ _

end Pke
