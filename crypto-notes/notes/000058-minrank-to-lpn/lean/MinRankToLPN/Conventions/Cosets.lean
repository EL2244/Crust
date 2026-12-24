import MinRankToLPN.Conventions.Reductions

/-!
# Uniform elements of a coset

Write a linear equation, with its right-hand side, as one vector. A random equation with a given error is then a uniform element of a
coset of a hidden subspace, the subspace of the correct equations.
-/

noncomputable section
namespace MinRankToLPN.Conditioning
open PlainMinRank Submodule

variable {K R V C : Type} [Field K] [AddCommGroup R] [Module K R] [Finite R] [AddCommGroup V] {U : Submodule K R}

/-- A uniform element of `x + U`. -/
def coset (U : Submodule K R) (x : R) : Law R := law fun u : U => x + u

theorem law_add_eq_coset [Finite V] (f : V → R) (add : ∀ a b, f (a + b) = f a + f b) (range : ∀ r, r ∈ U ↔ ∃ v, f v = r)
    (x : R) : (law fun v => x + f v) = coset U x :=
  law_comp (law_of_surjective (AddMonoidHom.mk' (fun v => (⟨f v, (range _).2 ⟨v, rfl⟩⟩ : U)) fun a b => Subtype.ext (add a b))
    fun u => ((range u).1 u.2).imp fun _ h => Subtype.ext h) fun u : U => x + u

theorem law_eq_coset [Finite V] (f : V → R) (add : ∀ a b, f (a + b) = f a + f b) (range : ∀ r, r ∈ U ↔ ∃ v, f v = r) :
    law f = coset U 0 := by
  simpa only [zero_add] using law_add_eq_coset f add range 0

theorem coset_top (x : R) : coset (⊤ : Submodule K R) x = unif R :=
  (law_add_eq_coset (fun r : R => r) (fun _ _ => rfl) (by simp) x).symm.trans (law_add_left x)

theorem sub_mem_of_mem_coset {x y : R} (h : y ∈ (coset U x).support) : y - x ∈ U := by
  obtain ⟨u, rfl⟩ := mem_support_law.1 h
  simp

theorem coset_bind (U U' : Submodule K R) (x : R) : (coset U x).bind (coset U') = coset (U ⊔ U') x := by
  rw [← law_add_eq_coset (U := U ⊔ U') (fun p : U × U' => (p.1 + p.2 : R)) (fun _ _ => add_add_add_comm _ _ _ _)
    (fun r => by simp [Submodule.mem_sup]) x, law_prod]
  simp only [← add_assoc]
  rfl

theorem coset_span [Finite K] [Fintype C] (v : C → R) (x : R) :
    coset (span K (Set.range v)) x = law fun υ : C → K => x + ∑ c, υ c • v c :=
  (law_add_eq_coset (fun υ : C → K => ∑ c, υ c • v c) (fun _ _ => by simp [add_smul, Finset.sum_add_distrib])
    (fun _ => Submodule.mem_span_range_iff_exists_fun K) x).symm

theorem RandomAffine.coset (U : Submodule K R) {x : V → R} (hx : Affine x) : RandomAffine fun v => coset U (x v) :=
  .of_coins (unif U) (fun v u => x v + u) fun _ => hx.add (.const _)

/-- Adding a random combination of parts of the input is an affine operation. -/
theorem RandomAffine.coset_span [Finite K] [Fintype C] {y : V → C → R} {x : V → R} (hy : ∀ c, Affine fun v => y v c)
    (hx : Affine x) : RandomAffine fun v => Conditioning.coset (span K (Set.range (y v))) (x v) := by
  simp only [Conditioning.coset_span]
  exact .of_coins (unif (C → K)) (fun v υ => x v + ∑ c, υ c • y v c) fun υ =>
    hx.add (.sum _ fun c => (hy c).additive (υ c • ·) (smul_add _))

end MinRankToLPN.Conditioning
