import PolynomialFactoring.Examples.Configurations
import PolynomialFactoring.Schemes.ConstantWidth

/-!
# The schemes conjecture says something

For every `m ≥ 2` there are homogeneous antisymmetric `m`-schemes with a matching: the orbits of the translations modulo
a prime. And a matching is not automatic, for the Paley tournament on seven points is a `2`-scheme without one.
-/

noncomputable section

namespace PolynomialFactoring

variable {Ω β : Type} [Fintype Ω] {m s : ℕ}

/-- The permutations that preserve a function of two points. -/
def symmetries (d : Ω → Ω → β) : Subgroup (Equiv.Perm Ω) where
  carrier := {g | ∀ x y, d (g x) (g y) = d x y}
  one_mem' _ _ := rfl
  mul_mem' hg hk x y := (hg _ _).trans (hk x y)
  inv_mem' {g} hg x y := by simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

/-- The scheme whose classes are the orbits of those permutations. -/
def Scheme.ofSymmetries (m : ℕ) (d : Ω → Ω → β) : Scheme Ω m :=
  Configuration.IsPart.scheme (X := .ofGroup _ (symmetries d)) ⟨Function.injective_id, fun _ => ⟨_, rfl⟩⟩
    (Nat.lt_succ_self _)

theorem Scheme.ofSymmetries_color {d : Ω → Ω → β} {u v : Fin s ↪ Ω} :
    (ofSymmetries m d).color u = (ofSymmetries m d).color v ↔
      ∃ g : Equiv.Perm Ω, (∀ x y, d (g x) (g y) = d x y) ∧ ∀ i, g (u i) = v i :=
  orbitNumber_eq_iff.trans (exists_congr fun _ => and_congr Iff.rfl funext_iff)

/-- The hypotheses of the conjecture can be met for every `m`, and so can its conclusion. -/
theorem exists_scheme_with_matching (two : 2 ≤ m) : ∃ (Ω : Type) (_ : Fintype Ω) (S : Scheme Ω m),
    m ≤ Fintype.card Ω ∧ S.IsHomogeneous ∧ S.IsAntisymmetric ∧ S.HasMatching := by
  obtain ⟨p, large, prime⟩ := Nat.exists_infinite_primes (m + 1)
  have := Fact.mk prime
  let S := Scheme.ofSymmetries m fun x y : ZMod p => x - y
  have color {s} {u v : Fin s ↪ ZMod p} : S.color u = S.color v ↔ ∃ c, ∀ i, u i + c = v i :=
    Scheme.ofSymmetries_color.trans ⟨fun ⟨g, hg, e⟩ => ⟨g 0, fun i => by linear_combination e i - hg (u i) 0⟩,
      fun ⟨c, e⟩ => ⟨Equiv.addRight c, fun x y => add_sub_add_right_eq_sub x y c, e⟩⟩
  refine ⟨ZMod p, inferInstance, S, by rw [ZMod.card]; omega,
    fun u v => color.2 ⟨v 0 - u 0, Fin.forall_fin_one.2 (by ring)⟩, fun s hs u σ alike => Equiv.ext fun i => ?_, ?_⟩
  · -- A translation that permutes the entries of a tuple preserves their sum, so it is trivial.
    obtain ⟨c, hc⟩ : ∃ c, ∀ i, u (σ i) + c = u i := color.1 alike
    have sum : (s : ZMod p) * c = 0 := by
      have := Finset.sum_congr (s₁ := .univ) rfl fun i _ => hc i
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ u] at this
      simpa using this
    have few : (s : ZMod p) ≠ 0 := fun h =>
      absurd (Nat.le_of_dvd i.pos ((ZMod.natCast_eq_zero_iff s p).1 h)) (by omega)
    exact u.injective (by simpa [(mul_eq_zero.1 sum).resolve_left few] using hc i)
  -- The pairs `(a, a + 1)` form a matching.
  let u : Fin 2 ↪ ZMod p := ⟨![0, 1], by simp [Function.Injective, Fin.forall_fin_two]⟩
  let entry (i : Fin 2) : Fin 1 ↪ Fin 2 := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have onto (i : Fin 2) : (entry i).trans '' {v | S.color v = S.color u} = Set.univ :=
    Set.eq_univ_of_forall fun x => ⟨u.trans (Equiv.addRight (x 0 - u i)).toEmbedding, (color.2 ⟨_, fun _ => rfl⟩).symm,
      DFunLike.ext _ _ (Fin.forall_fin_one.2 (add_sub_cancel (u i) (x 0)))⟩
  refine ⟨2, two, u, 1, entry 0, entry 1, Subsingleton.strictMono _, Subsingleton.strictMono _,
    fun h => absurd (show (0 : Fin 2) = 1 from DFunLike.congr_fun h 0) (by decide), (onto 0).trans (onto 1).symm,
    Set.InjOn.ncard_image fun x hx y hy h => ?_⟩
  obtain ⟨c, hc⟩ := color.1 (Eq.trans hx (Eq.symm hy))
  have first : x 0 = y 0 := DFunLike.congr_fun h 0
  exact DFunLike.ext _ _ fun i => by linear_combination hc i - hc 0 + first

/-- The conjecture fails for `m = 2`. -/
theorem exists_scheme_without_matching :
    ∃ S : Scheme (ZMod 7) 2, S.IsHomogeneous ∧ S.IsAntisymmetric ∧ ¬ S.HasMatching := by
  -- Modulo seven, the cube of a number is its quadratic character.
  refine ⟨.ofSymmetries 2 fun x y => (x - y) ^ 3, fun u v => Scheme.ofSymmetries_color.2
    ⟨Equiv.addRight (v 0 - u 0), fun x y => by simp, Fin.forall_fin_one.2 (add_sub_cancel (u 0) (v 0))⟩, ?_, ?_⟩
  · -- No symmetry exchanges two points, because `-1` is not a square.
    refine fun s hs u σ alike => Equiv.ext fun i => u.injective ?_
    obtain ⟨g, hg, e⟩ := Scheme.ofSymmetries_color.1 alike.symm
    have e (i : Fin s) : g (u i) = u (σ i) := e i
    have twice : σ (σ i) = i := by
      have := σ.injective.eq_iff (a := σ i) (b := i)
      omega
    have oriented : ∀ x y : ZMod 7, (y - x) ^ 3 = (x - y) ^ 3 → y = x := by decide
    exact oriented (u i) _ (by simpa only [e, twice] using hg (u i) (u (σ i)))
  · -- Doubling about one entry of a tuple is a symmetry, and it moves every other entry.
    rintro ⟨s, hs, u, t, π, ρ, hπ, hρ, ne, -, count⟩
    obtain ⟨k, differ⟩ := DFunLike.ne_iff.1 ne
    have only (j : Fin t) : j = k := by
      have := hπ.lt_iff_lt (a := j) (b := k); have := hπ.lt_iff_lt (a := k) (b := j)
      have := hρ.lt_iff_lt (a := j) (b := k); have := hρ.lt_iff_lt (a := k) (b := j)
      omega
    have doubling (a : ZMod 7) :
        ∃ g : Equiv.Perm (ZMod 7), (∀ x y, (g x - g y) ^ 3 = (x - y) ^ 3) ∧ ∀ x, g x = x ↔ x = a := by
      refine ⟨⟨fun x => 2 * x - a, fun x => 4 * (x + a), fun x => ?_, fun x => ?_⟩, ?_⟩
      · revert a x; decide
      · revert a x; decide
      · simp only [Equiv.coe_fn_mk]; revert a; decide
    obtain ⟨g, hg, fixed⟩ := doubling (u (π k))
    have equal : u.trans g.toEmbedding = u := Set.injOn_of_ncard_image_eq count (Set.toFinite _)
      (Scheme.ofSymmetries_color.2 ⟨g, hg, fun _ => rfl⟩).symm rfl
      (DFunLike.ext _ _ fun j => (fixed (u (π j))).2 (by rw [only j]))
    exact differ (u.injective ((fixed (u (ρ k))).1 (DFunLike.congr_fun equal (ρ k)))).symm

end PolynomialFactoring
