import PolynomialFactoring.Group.Conjugates
import PolynomialFactoring.Linear.Hidden

/-!
# From a group to a vector space (Section 13)

Pass to the subgroup of elements with few conjugates, then to its quotient by the definable elements, which is abelian,
and then to the elements of one prime order.

The middle step is the second half of Lemma 13.2. A commutator is determined by each of its two arguments, so it is
definable when they are independent, and they can be taken to be independent.
-/

noncomputable section

namespace PolynomialFactoring.Coloring

open Classical Finset

variable {Ω : Type} [Fintype Ω] (M : Coloring Ω) (G : Type) [Coding Ω G]

/-- The elements with few conjugates form a subgroup, the paper's `F`: the conjugacy class of a product lies in the
product of the classes. -/
def fewConjugatesSubgroup [Group G] [Fintype G] [M.HidesGroup G] : Subgroup G where
  carrier := {g | ∀ h, M.Determines g (h⁻¹ * g * h)}
  one_mem' h := by simpa using Determines.refl M (1 : G)
  inv_mem' {g} hg h := by
    have : M.Determines g⁻¹ g := invariantMap_group_inv.determines_argument inv_injective g
    simpa [mul_assoc] using show M.Determines g⁻¹ (h⁻¹ * g * h)⁻¹ by determined [hg h]
  mul_mem' {g k} hg hk := M.fewConjugates_iff.1 <| card_le_of_determines (M := M) (b := (g, k)) fun c hc => by
    obtain ⟨h, rfl⟩ := isConj_iff_right.1 (mem_filter.1 hc).2
    simpa [mul_assoc] using show M.Determines (g, k) (h⁻¹ * g * h * (h⁻¹ * k * h)) by determined [hg h, hk h]

/-- There is an invariant group of rank one in which every element determines its conjugates. -/
theorem exists_group_fewConjugates [Group G] [M.HidesGroup G] (deep : rounds Ω ≤ M.depth) :
    ∃ (F : Type) (_ : Group F) (_ : Coding Ω F), M.HidesGroup F ∧ ∀ g h : F, M.Determines g (h⁻¹ * g * h) := by
  have := Coding.finite Ω G
  have := Fintype.ofFinite G
  obtain ⟨g, few, generic⟩ := exists_generic_fewConjugates G M deep
  obtain ⟨coding, hidden, map⟩ := hidesGroup_subgroup (M := M) (M.fewConjugatesSubgroup G)
    (show M.Invariant () fun g : G => ∀ h, M.Determines g (h⁻¹ * g * h) by invariant)
    (M.fewConjugates_iff.1 few) generic
  exact ⟨_, _, coding, hidden, fun g h => ((show M.Determines g g.val by determined).trans (g.2 h)).trans
    (map.determines_argument Subtype.val_injective (h⁻¹ * g * h))⟩

variable {M G} in
/-- In such a group all commutators are definable. -/
theorem commutator_definable [Group G] [hidden : M.HidesGroup G] (few : ∀ g h : G, M.Determines g (h⁻¹ * g * h))
    (a b : G) : M.Determines () (a⁻¹ * (b⁻¹ * a * b)) := by
  -- Two independent elements `g` and `k` conjugate `a` alike.
  obtain ⟨g, generic⟩ := exists_generic_in_group G M a
  have := few a g
  obtain ⟨k, alike, further⟩ := M.exists_generic_with (fun k => k⁻¹ * a * k = g⁻¹ * a * g) a (b, g) g rfl
  -- So `c` conjugates `a` as `b` does, and is independent from `a`. Each of `a` and `c` determines the commutator.
  obtain ⟨c, hc⟩ : ∃ c, c = k * g⁻¹ * b := ⟨_, rfl⟩
  rw [show b⁻¹ * a * b = c⁻¹ * a * c by simpa [hc, mul_assoc] using congrArg (b⁻¹ * g * · * g⁻¹ * b) alike.symm]
  have : M.Determines (c, b, g) k := by
    rw [show k = c * b⁻¹ * g by simp [hc]]
    determined
  have : M.Determines c (a⁻¹ * (c⁻¹ * a * c)) := by
    simpa [mul_assoc] using show M.Determines c ((a⁻¹ * c * a)⁻¹ * c) by determined [few c a]
  ranks [few a c, hidden.rank_le c]

/-- There is an invariant abelian group of rank one. -/
theorem exists_commGroup [Group G] [M.HidesGroup G] (deep : rounds Ω ≤ M.depth) :
    ∃ (A : Type) (_ : CommGroup A) (_ : Coding Ω A), M.HidesGroup A := by
  obtain ⟨F, _, _, _, few⟩ := M.exists_group_fewConjugates G deep
  let D := definableSubgroup F M
  have : D.Normal := ⟨fun g (hg : M.Determines () g) h => by simpa using mem_definableSubgroup.2 (hg.trans (few g h⁻¹))⟩
  have comm (x y : F ⧸ D) : x * y = y * x := by
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := QuotientGroup.mk_surjective x, QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.2 (by simpa [mul_assoc] using mem_definableSubgroup.2 (commutator_definable few b a))
  exact ⟨F ⧸ D, { mul_comm := comm },
    hidesGroup_quotient (QuotientGroup.mk' D) QuotientGroup.mk_surjective fun _ _ => QuotientGroup.eq⟩

/-- In an abelian group of rank one, some generic element has prime order. -/
theorem exists_generic_of_prime_order [CommGroup G] [hidden : M.HidesGroup G] :
    ∃ (ℓ : ℕ) (a : G), ℓ.Prime ∧ M.rank a = 1 ∧ a ^ ℓ = 1 := by
  have := Coding.finite Ω G
  obtain ⟨a, generic⟩ := hidden.exists_rank_eq
  obtain ⟨m, positive, order⟩ : ∃ m, 0 < m ∧ a ^ m = 1 := ⟨Nat.card G, Nat.card_pos, pow_card_eq_one'⟩
  -- Take a prime `ℓ` that divides `m`. If `a ^ ℓ` is still generic, go on with it.
  induction m using Nat.strong_induction_on generalizing a with | _ m ih => ?_
  obtain ⟨ℓ, prime, k, rfl⟩ := Nat.exists_prime_and_dvd (n := m) <| by
    rintro rfl
    obtain rfl : a = 1 := by simpa using order
    ranks only [generic, one_definable G M]
  have power := invariantMap_group_pow (M := M) (G := G) ℓ
  by_cases large : M.rank (a ^ ℓ) = 1
  · have : 0 < k := Nat.pos_of_mul_pos_left positive
    exact ih k (lt_mul_of_one_lt_left this prime.one_lt) _ large this (by rwa [← pow_mul])
  -- Otherwise the power is definable, and two independent elements share it.
  have : M.Determines () (a ^ ℓ) := by ranks only [large, hidden.rank_le (a ^ ℓ)]
  obtain ⟨b, alike, further⟩ := M.exists_generic_with (fun b => b ^ ℓ = a ^ ℓ) () a a rfl
  have : M.Determines (a, b * a⁻¹) b := by simpa using show M.Determines (a, b * a⁻¹) (b * a⁻¹ * a) by determined
  exact ⟨ℓ, b * a⁻¹, prime, by ranks only [generic, further, hidden.rank_le (b * a⁻¹)], by
    rw [mul_pow, alike, inv_pow, mul_inv_cancel]⟩

/-- **Section 13.** A coloring that hides a group hides a vector space over a prime field. -/
theorem exists_vectorSpace_in_group [Group G] [M.HidesGroup G] (deep : rounds Ω ≤ M.depth) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (V : Type) (_ : Fintype V) (_ : AddCommGroup V) (_ : Module (ZMod ℓ) V)
      (_ : Coding Ω V), M.Hides V := by
  obtain ⟨A, _, _, _⟩ := M.exists_commGroup G deep
  obtain ⟨ℓ, a, prime, generic, order⟩ := M.exists_generic_of_prime_order A
  have := Fact.mk prime
  let V := (powMonoidHom ℓ : A →* A).ker
  obtain ⟨coding, hidden, -⟩ := hidesGroup_subgroup (M := M) V (show M.Invariant () fun g : A => g ^ ℓ = 1 by
    invariant [invariantMap_group_pow (M := M) (G := A) ℓ, one_definable A M]) (g := a) order generic
  have := Coding.finite Ω V
  have space := AddCommGroup.zmodModule (G := Additive V) (n := ℓ) fun v => Subtype.ext (Additive.toMul v).2
  exact ⟨ℓ, ‹_›, Additive V, Fintype.ofFinite V, inferInstance, space, coding,
    @Hides.mk _ _ M (Additive V) coding _ hidden.short hidden.mul hidden.rank_le hidden.exists_rank_eq⟩

end PolynomialFactoring.Coloring
