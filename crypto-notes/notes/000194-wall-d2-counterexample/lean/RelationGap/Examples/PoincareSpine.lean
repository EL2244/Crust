import RelationGap.Theorems

/-!
# A test of Howie's proposition

Proposition 5.1 is about elements of order two in the fundamental groups of almost acyclic 2-complexes. There are such
elements: the spine of the Poincaré sphere is the complex of ⟨x, y | xyx = yxy, xy²x = y³⟩, and y⁵ has order two.
-/

open scoped MatrixGroups

namespace RelationGap

namespace Poincare

def x : FreeGroup (Fin 2) := .of 0
def y : FreeGroup (Fin 2) := .of 1

def relators : Fin 2 → FreeGroup (Fin 2)
  | 0 => x * y * x * (y * x * y)⁻¹
  | 1 => x * y * y * x * (y * y * y)⁻¹

/-- The binary icosahedral group. -/
abbrev P : Type := PresentedGroup (Set.range relators)

def X : P := .of 0
def Y : P := .of 1

theorem first : Braid X Y := mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Set.mem_range_self (f := relators) 0))

theorem second : X * Y * Y * X = Y * Y * Y :=
  mul_inv_eq_one.1 (PresentedGroup.one_of_mem (Set.mem_range_self (f := relators) 1))

/-- The element y⁵ has square one, because it is both central and conjugate to its inverse. -/
theorem fifth_power_sq {Γ : Type} [Group Γ] {x y : Γ} (braid : Braid x y) (h : x * y * y * x = y * y * y) :
    (y ^ 5) ^ 2 = 1 := by
  -- It is the central element (xy)³ of Lemma 3.1, and so it equals its conjugate x⁵.
  have cube : (x * y) ^ 3 = y ^ 5 := by
    rw [braid.cube_comm, braid.symm.cube_eq_sq]
    simpa [pow_succ, mul_assoc] using h
  have hx : Commute x (y ^ 5) := cube ▸ braid.commute
  have hy : Commute y (y ^ 5) := .self_pow y 5
  have same : x ^ 5 = y ^ 5 := by rw [← braid.symm.conj, conj_pow, (hy.mul_left hx).mul_inv_cancel]
  -- The element w conjugates x to its inverse.
  let w := y * y * x⁻¹ * y
  have hw : Commute w (y ^ 5) := ((hy.mul_left hy).mul_left hx.inv_left).mul_left hy
  have square : x * (y * x⁻¹ * y) * x = y * y :=
    calc x * (y * x⁻¹ * y) * x = y⁻¹ * (y * x * y) * x⁻¹ * y * x := by group
      _ = y⁻¹ * (x * y * y * x) := by rw [← braid.eq]; group
      _ = y * y := by rw [h]; group
  have inverts : w * x * w⁻¹ = x⁻¹ := mul_inv_eq_iff_eq_mul.2 <|
    calc y * y * x⁻¹ * y * x = y * x⁻¹ * (x * (y * x⁻¹ * y) * x) := by group
      _ = y * x⁻¹ * (y * y) := by rw [square]
      _ = x⁻¹ * (x * (y * x⁻¹ * y) * x * x⁻¹ * y) := by group
      _ = x⁻¹ * w := by rw [square]
  calc (y ^ 5) ^ 2 = x ^ 5 * (w * x * w⁻¹) ^ 5 := by rw [conj_pow, same, hw.mul_inv_cancel, pow_two]
    _ = 1 := by rw [inverts, inv_pow, mul_inv_cancel]

/-- It is not trivial, because it maps to −1 in SL₂(𝔽₅). -/
theorem orderOf_fifth_power : orderOf (Y ^ 5) = 2 := by
  let m : Fin 2 → SL(2, ZMod 5) := ![⟨!![4, 0; 1, 4], by decide +kernel⟩, ⟨!![4, 4; 0, 4], by decide +kernel⟩]
  have relations : ∀ j, FreeGroup.lift m (relators j) = 1 := by decide +kernel
  refine orderOf_eq_prime (fifth_power_sq first second) fun h => (by decide +kernel : m 1 ^ 5 ≠ 1) ?_
  simpa [Y] using congrArg (PresentedGroup.toGroup (Set.forall_mem_range.2 relations)) h

theorem independent : IndependentModPrimes relators := by
  intro p _ m h
  have h₀ := h 0; have h₁ := h 1
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, relators, x, y] at h₀ h₁
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro h₀ h₁
  exact fun | 0 => ⟨-a - 2 * b, by linear_combination -ha - 2 * hb⟩ | 1 => ⟨a + b, by linear_combination ha + hb⟩

instance : Subsingleton (Abelianization P) := by
  have same : Abelianization.of X = .of Y := (first.map Abelianization.of).eq_of_commute (.all _ _)
  have one : Abelianization.of Y = 1 := by simpa [same] using congrArg Abelianization.of second
  have : Abelianization.of (G := P) = 1 := PresentedGroup.ext fun | 0 => same.trans one | 1 => one
  exact subsingleton_of_forall_eq 1 (Quot.ind (DFunLike.congr_fun this))

end Poincare

/-- The hypotheses of Proposition 5.1 can be met. -/
theorem poincare_spine :
    ∃ Y : CWSpace, Y.DimLE 2 ∧ AlmostAcyclic Y ∧ ∃ (y : Y) (g : FundamentalGroup Y y), orderOf g = 2 := by
  obtain ⟨K⟩ := nonempty_presentationComplex Poincare.relators
  have group := K.spells.hasFundamentalGroup K.dimLE
  have h₁ : Subsingleton (Homology K.K 1) := group.homology_one.some.subsingleton
  have h₂ := K.dimLE.looksLike.homology_two K.spells (e := id) K.spells.attachment_two Poincare.independent
  obtain ⟨connected, y, ⟨e⟩⟩ := group
  exact ⟨K.K, K.dimLE, ⟨connected, h₂, inferInstance⟩, y, _, (e.symm.orderOf_eq _).trans Poincare.orderOf_fifth_power⟩

end RelationGap
