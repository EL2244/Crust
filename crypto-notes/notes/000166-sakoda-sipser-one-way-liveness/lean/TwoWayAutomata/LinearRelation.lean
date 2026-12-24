import TwoWayAutomata.Codimension

/-!
# Linear relations, their fixed spaces, and loss (Sections 3.3 and 4.1)

The paper works over `𝔽₂`. All that it needs from this field is that there are finitely many relations, so from here to
the lower bound, `V` is any finite vector space.
-/

namespace TwoWayAutomata

/-! ## Idempotent powers -/

section
variable {M : Type} [Monoid M] [Finite M]

/-- In a finite monoid, every element has a positive power that is idempotent, since these powers form a compact
semigroup. -/
theorem exists_idempotent_pow (x : M) : ∃ m, IsIdempotentElem (x ^ (m + 1)) := by
  let _ : TopologicalSpace M := ⊥
  have := discreteTopology_bot M
  obtain ⟨_, ⟨m, rfl⟩, idempotent⟩ := exists_idempotent_in_compact_subsemigroup
    (fun _ => continuous_of_discreteTopology) (.range fun m : ℕ => x ^ (m + 1)) (Set.range_nonempty _)
    (Set.toFinite _).isCompact (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact ⟨i + 1 + j, pow_add x (i + 1) (j + 1)⟩)
  exact ⟨m, idempotent⟩

/-- The idempotent power `x^ω`. -/
noncomputable def idempotentPow (x : M) : M := x ^ ((exists_idempotent_pow x).choose + 1)

@[inherit_doc] scoped postfix:max "^ω" => idempotentPow

theorem idempotent_omega (x : M) : IsIdempotentElem x^ω := (exists_idempotent_pow x).choose_spec

end

/-! ## The monoid of linear relations -/

/-- A linear relation on `V` is a subspace of `V × V`. -/
structure LinearRelation (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  pairs : Submodule F (V × V)

namespace LinearRelation

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {e x y : LinearRelation F V} {ξ η ζ : V}

/-- `(ξ, η) ∈ x` says that the vector `ξ` at the left end can go with the vector `η` at the right end. -/
instance : SetLike (LinearRelation F V) (V × V) where
  coe x := x.pairs
  coe_injective _ _ h := congrArg mk (SetLike.coe_injective h)

instance : PartialOrder (LinearRelation F V) := .ofSetLike _ (V × V)

/-- Relations compose from left to right. -/
instance : Mul (LinearRelation F V) where
  mul x y := ⟨{
    carrier := SetRel.comp (x : Set (V × V)) (y : Set (V × V))
    zero_mem' := ⟨0, x.pairs.zero_mem, y.pairs.zero_mem⟩
    add_mem' := fun ⟨η, hx, hy⟩ ⟨η', hx', hy'⟩ => ⟨η + η', x.pairs.add_mem hx hx', y.pairs.add_mem hy hy'⟩
    smul_mem' := fun c _ ⟨η, hx, hy⟩ => ⟨c • η, x.pairs.smul_mem c hx, y.pairs.smul_mem c hy⟩ }⟩

instance : Monoid (LinearRelation F V) where
  one := ⟨LinearMap.eqLocus (LinearMap.fst F V V) (LinearMap.snd F V V)⟩
  one_mul _ := SetLike.coe_injective (SetRel.id_comp _)
  mul_one _ := SetLike.coe_injective (SetRel.comp_id _)
  mul_assoc _ _ _ := SetLike.coe_injective (SetRel.comp_assoc ..)

/-! ## Fixed spaces -/

/-- **Definition 4.1.** The vectors that can stand at both ends of `x`. -/
def fix (x : LinearRelation F V) : Submodule F V where
  carrier := {ξ | (ξ, ξ) ∈ x}
  zero_mem' := x.pairs.zero_mem
  add_mem' := x.pairs.add_mem
  smul_mem' c _ := x.pairs.smul_mem c

/-- **Definition 4.1.** The number of independent equations that a vector fixed by `e` must satisfy to be fixed
by `x`. -/
noncomputable abbrev loss (e x : LinearRelation F V) : ℕ := codim (fix e) (fix x)

/-- **Lemma 4.2 (a).** -/
theorem mem_fix_mul (hx : ξ ∈ fix x) (hy : ξ ∈ fix y) : ξ ∈ fix (x * y) := ⟨ξ, hx, hy⟩

/-- **Lemma 4.2 (b).** By linearity, whatever can appear between two copies of an idempotent is fixed by it. -/
theorem mem_fix_of_between (he : IsIdempotentElem e) (h₁ : (ξ, η) ∈ e) (h₂ : (η, ζ) ∈ e) : η ∈ fix e := by
  have h₃ : (ξ, ζ) ∈ e := he.eq ▸ ⟨η, h₁, h₂⟩
  have sum : (ξ, η) + (η, ζ) - (ξ, ζ) = (η, η) := by simp
  exact show (η, η) ∈ e.pairs from sum ▸ e.pairs.sub_mem (e.pairs.add_mem h₁ h₂) h₃

/-- **Lemma 4.2 (c).** Inserting anything between two copies of an idempotent can only shrink the fixed space. -/
theorem fix_sandwich_le (he : IsIdempotentElem e) (x : LinearRelation F V) : fix (e * x * e) ≤ fix e :=
  fun _ ⟨_, ⟨_, first, _⟩, last⟩ => mem_fix_of_between he last first

theorem fix_sandwich_pow_le (he : IsIdempotentElem e) (x : LinearRelation F V) :
    ∀ m, fix ((e * x * e) ^ (m + 1)) ≤ fix e
  | 0 => by simpa using fix_sandwich_le he x
  | m + 1 => by
    rw [pow_succ, pow_succ']
    simpa only [mul_assoc] using fix_sandwich_le he (x * e * (e * x * e) ^ m * e * x)

/-- **Lemma 4.2 (d),** the second inclusion. -/
theorem fix_sandwich_omega_le [Finite V] (he : IsIdempotentElem e) (x : LinearRelation F V) :
    fix (e * x * e)^ω ≤ fix e :=
  fix_sandwich_pow_le he x _

theorem mem_fix_pow (h : ξ ∈ fix x) : ∀ m : ℕ, ξ ∈ fix (x ^ m)
  | 0 => (rfl : ξ = ξ)
  | m + 1 => pow_succ x m ▸ mem_fix_mul (mem_fix_pow h m) h

/-- **Lemma 4.2 (d),** the first inclusion. -/
theorem mem_fix_sandwich_omega [Finite V] (he : ξ ∈ fix e) (hx : ξ ∈ fix x) : ξ ∈ fix (e * x * e)^ω :=
  mem_fix_pow (mem_fix_mul (mem_fix_mul he hx) he) _

/-- **Lemma 4.2 (e).** A relation of loss zero can be spliced in unnoticed. -/
theorem le_sandwich_of_loss_eq_zero [Finite V] (he : IsIdempotentElem e) (h : loss e x = 0) : e ≤ e * x * e := by
  intro (ξ, ζ) hξζ
  obtain ⟨η, h₁, h₂⟩ : (ξ, ζ) ∈ e * e := he.eq.symm ▸ hξζ
  exact ⟨η, ⟨η, h₁, codim_eq_zero.1 h (mem_fix_of_between he h₁ h₂)⟩, h₂⟩

/-- The linear algebra of Lemma 4.3. A vector `ξ` fixed by `x y` goes out to a vector `η` fixed by `y x`, and comes
back. If `a` fixes `η`, then `x a y` fixes `ξ`. We count equations on the space of all such round trips `(ξ, η)`, which
spares us the paper's choice of a basis. -/
theorem loss_conj_le [Finite V] (x a y : LinearRelation F V) : loss (x * y) (x * a * y) ≤ loss (y * x) a := by
  let trips : Submodule F (V × V) := x.pairs ⊓ y.pairs.comap (LinearEquiv.prodComm F V V).toLinearMap
  have out : fix (x * y) = trips.map (LinearMap.fst F V V) :=
    Submodule.ext fun ξ => ⟨fun ⟨η, h⟩ => ⟨(ξ, η), h, rfl⟩, fun ⟨p, h, hp⟩ => hp ▸ ⟨p.2, h⟩⟩
  have back : fix (y * x) = trips.map (LinearMap.snd F V V) :=
    Submodule.ext fun η => ⟨fun ⟨ξ, h⟩ => ⟨(ξ, η), h.symm, rfl⟩, fun ⟨p, h, hp⟩ => hp ▸ ⟨p.1, And.symm h⟩⟩
  rw [loss, loss, out, back, codim_map, codim_map]
  exact codim_anti_right fun p ⟨⟨hx, hy⟩, ha⟩ => ⟨p.2, ⟨p.2, hx, ha⟩, hy⟩

end TwoWayAutomata.LinearRelation
