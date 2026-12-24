import BeyondAlekhnovich.Conventions.Sums

/-!
# Fresh uniform parts

Several statements of the paper are about `Λ(H) + F`, where `Λ` and `F` are secret and dependent, and `H` is fresh and
uniform. Such an element is uniform on the random coset `F + S`, where `S` is the image of `Λ`. It is easier to keep
track of `S` than of `H`, since the subspaces simply add when independent elements are added.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

section
variable {ι A V W : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup W] [Module F2 W] [Finite W]

/-- The uniform law on the coset `F + S`. -/
def uniformCoset (S : Submodule F2 V) (F : V) : Law V := law fun s : S => s + F

theorem law_eq_uniformCoset (Λ : W →ₗ[F2] V) (F : V) : (law fun H => Λ H + F) = uniformCoset (LinearMap.range Λ) F :=
  law_comp (law_of_surjective Λ.rangeRestrict.toAddMonoidHom Λ.surjective_rangeRestrict)
    fun s : LinearMap.range Λ => s + F

theorem uniformCoset_add (S S' : Submodule F2 V) (F F' : V) :
    uniformCoset S F + uniformCoset S' F' = uniformCoset (S ⊔ S') (F + F') := by
  rw [Submodule.sup_eq_range, ← law_eq_uniformCoset]
  exact Law.ext' fun φ => by simp [uniformCoset, ex_add_law, ex_law, ex_unif_pair, add_add_add_comm]

theorem uniformCoset_map (S : Submodule F2 V) (F : V) (Λ : V →ₗ[F2] W) :
    (uniformCoset S F).map Λ = uniformCoset (S.map Λ) (Λ F) := by
  have : S.map Λ = LinearMap.range (Λ ∘ₗ S.subtype) := Submodule.ext fun _ => by simp
  rw [this, ← law_eq_uniformCoset, uniformCoset, law_map]
  exact law_congr fun _ => map_add ..

theorem uniformCoset_shift {S : Submodule F2 V} {v : V} (h : v ∈ S) (F : V) : uniformCoset S (v + F) = uniformCoset S F :=
  (law_congr fun _ => (add_assoc ..).symm).trans (law_comp (law_add_right (⟨v, h⟩ : S)) fun s : S => s + F)

theorem uniformCoset_bot (F : V) : uniformCoset ⊥ F = Law.pure F :=
  (law_congr fun s => by rw [(Submodule.mem_bot F2).1 s.2, zero_add]).trans (law_const F)

/-- `ν` is the law of a uniform element of a random coset `F + S` that always satisfies `P S F`. -/
def RandomCoset (ν : Law V) (P : Submodule F2 V → V → Prop) : Prop :=
  ∃ ρ : Law (Submodule F2 V × V), (∀ x ∈ ρ.support, P x.1 x.2) ∧ ν = ρ.bind fun x => uniformCoset x.1 x.2

namespace RandomCoset
variable {μ ν : Law V} {P Q R : Submodule F2 V → V → Prop}

theorem single {S : Submodule F2 V} {F : V} (h : P S F) : RandomCoset (uniformCoset S F) P :=
  ⟨Law.pure (S, F), by simpa using h, rfl⟩

theorem bind (ρ : Law A) {ν : A → Law V} (h : ∀ a ∈ ρ.support, RandomCoset (ν a) P) : RandomCoset (ρ.bind ν) P := by
  choose! σ form eq using h
  refine ⟨ρ.bind σ, fun x hx => ?_, (ρ.bind_congr_support eq).trans (Law.bind_bind ..).symm⟩
  obtain ⟨a, ha, hx⟩ := Law.mem_support_bind.1 hx
  exact form a ha x hx

theorem mono (h : RandomCoset ν P) (imp : ∀ S F, P S F → Q S F) : RandomCoset ν Q :=
  let ⟨ρ, form, eq⟩ := h
  ⟨ρ, fun x hx => imp _ _ (form x hx), eq⟩

theorem of_support (h : ∀ F ∈ ν.support, P ⊥ F) : RandomCoset ν P :=
  ν.bind_pure ▸ bind ν fun F hF => uniformCoset_bot F ▸ single (h F hF)

variable (ν P) in
/-- The law of the random coset can be named before it is known to satisfy `P`. -/
theorem exists_law : ∃ ρ : Law (Submodule F2 V × V), (ν = ρ.bind fun x => uniformCoset x.1 x.2) ∧
    (RandomCoset ν P → ∀ x ∈ ρ.support, P x.1 x.2) := by
  by_cases h : RandomCoset ν P
  · exact Exists.imp (fun _ h => ⟨h.2, fun _ => h.1⟩) h
  · exact Exists.imp (fun _ e => ⟨e.2, fun h' => (h h').elim⟩) (of_support (ν := ν) (P := fun _ _ => True) fun _ _ => trivial)

theorem add (h : RandomCoset μ P) (h' : RandomCoset ν Q) (imp : ∀ S F S' F', P S F → Q S' F' → R (S ⊔ S') (F + F')) :
    RandomCoset (μ + ν) R := by
  obtain ⟨ρ, form, rfl⟩ := h
  obtain ⟨ρ', form', rfl⟩ := h'
  have : (ρ.bind fun x => uniformCoset x.1 x.2) + (ρ'.bind fun y => uniformCoset y.1 y.2) =
      ρ.bind fun x => ρ'.bind fun y => uniformCoset x.1 x.2 + uniformCoset y.1 y.2 :=
    Law.ext' fun φ => by simp only [ex_add_law, Law.ex_bind]; exact ρ.ex_congr fun x => Law.ex_comm ..
  simp only [this, uniformCoset_add]
  exact bind ρ fun x hx => bind ρ' fun y hy => single (imp _ _ _ _ (form x hx) (form' y hy))

theorem map {Q : Submodule F2 W → W → Prop} (h : RandomCoset ν P) (Λ : V →ₗ[F2] W)
    (imp : ∀ S F, P S F → Q (S.map Λ) (Λ F)) : RandomCoset (ν.map Λ) Q := by
  obtain ⟨ρ, form, rfl⟩ := h
  simp only [Law.bind_map, uniformCoset_map]
  exact bind ρ fun x hx => single (imp _ _ (form x hx))

end RandomCoset
end

/-- A uniform element of some secret random coset `F + S`, which always satisfies `P`, is pseudorandom. -/
def CosetCanLookUniform {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)]
    [∀ n, Finite (V n)] (P : ∀ n, Submodule F2 (V n) → V n → Prop) : Prop :=
  ∃ ν : ∀ n, Law (V n), LooksUniform ν ∧ ∀ᶠ n in atTop, RandomCoset (ν n) (P n)

end BeyondAlekhnovich
