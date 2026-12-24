import SymmetricActions.Calculus.Gates

/-! # What one round can do

Some implications need no round at all, since a sharing under the premise already is one under the conclusion
(`Entails`). Others multiply the shares of two sharings (`Give`). Both kinds compose freely inside a single step. -/

noncomputable section
namespace SymmetricActions
open Complexity Formula

variable {n : ℕ} {A B C D : Formula n} {ι κ : Type} [Fintype ι] [Coded ι] [Fintype κ] [Coded κ] {Z Z' : ι → Formula n}
  {ρ ρ' τ : Claim n}

/-- Whatever `A` carries, `B` carries too. -/
structure Entails (A B : Formula n) : Prop where
  carries : ∀ {M : Type} [AddCommGroup M] [Module F2 M] {J : Claim n → Submodule F2 M} {s : M}, A.Carries J s → B.Carries J s

namespace Entails
theorem rfl : Entails A A := ⟨id⟩
theorem trans (h : Entails A B) (h' : Entails B C) : Entails A C := ⟨h'.carries ∘ h.carries⟩
theorem all (h : ∀ i, Entails A (Z i)) : Entails A (all Z) := ⟨fun hs => carries_all.2 fun i => (h i).carries hs⟩
theorem at' (i : ι) : Entails (Formula.all Z) (Z i) := ⟨fun h => carries_all.1 h i⟩
theorem at_subtype (Z : ι → Formula n) {P : ι → Prop} [Fintype {i // P i}] {i : ι} (h : P i) :
    Entails (⋀ i : {i // P i}, Z i.1) (Z i) := at' (Z := fun i : {i // P i} => Z i.1) ⟨i, h⟩
theorem any (i : ι) (h : Entails A (Z i)) : Entails A (any Z) := ⟨fun hs => .any i (h.carries hs)⟩
theorem cases (h : ∀ i, Entails (Z i) A) : Entails (Formula.any Z) A := ⟨fun hs => by
  obtain ⟨t, ⟨⟩, ht⟩ := carries_any.1 hs
  exact .sum fun i _ => (h i).carries (ht i)⟩
theorem and (h : Entails A B) (h' : Entails A C) : Entails A (B ⋏ C) := all fun | true => h | false => h'
theorem left : Entails (A ⋏ B) A := ⟨fun h => (carries_and.1 h).1⟩
theorem right : Entails (A ⋏ B) B := ⟨fun h => (carries_and.1 h).2⟩
theorem inl : Entails A (A ⋎ B) := any true rfl
theorem inr : Entails B (A ⋎ B) := any false rfl
theorem or (h : Entails A C) (h' : Entails B C) : Entails (A ⋎ B) C := cases fun | true => h | false => h'
end Entails

namespace Round
variable {M M' : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M'] {J : Claim n → Submodule F2 M}
  {K : Claim n → Submodule F2 M'} (r : Round J K) {s : M}

/-- In characteristic 2, squaring is linear. -/
def square : M →ₗ[F2] M' := AddMonoidHom.toZModLinearMap 2 <| .mk' (fun s => r.mul s s) fun s t => by
  simp only [map_add, AddMonoidHom.add_apply, r.comm t s, ZModModule.add_add_add_cancel]

/-- Multiplying every share by `t` multiplies the secret by `t`. -/
theorem carries_mul (h : A.Carries J s) (t : M) : A.Carries K (r.mul s t) := by
  obtain ⟨c, hc, rfl, held⟩ := h
  refine ⟨r.mul t ∘ c, fun q hq => ?_, r.comm _ _, fun _ ρ => ?_⟩
  · rw [← List.map_map, ← map_list_sum, hc q hq, map_zero]
  · rw [Function.comp_apply, r.comm]
    exact r.scale ρ ρ subset_rfl _ (held _ _) t

end Round

/-- The products of the shares under `A` with those under `B` give a sharing under `C`. -/
structure Give (A B C : Formula n) : Prop where
  carries : ∀ {M M' : Type} [AddCommGroup M] [Module F2 M] [AddCommGroup M'] [Module F2 M'] {J : Claim n → Submodule F2 M}
    {K : Claim n → Submodule F2 M'} (r : Round J K) {s t : M}, A.Carries J s → B.Carries J t → C.Carries K (r.mul s t)

namespace Give
theorem symm (h : Give A B C) : Give B A C := ⟨fun r s t hs ht => r.comm t s ▸ h.carries r ht hs⟩
theorem left (h : Entails A C) : Give A B C := ⟨fun r _ t hs _ => r.carries_mul (h.carries hs) t⟩
theorem right (h : Entails B C) : Give A B C := (left h).symm
theorem widen (h : τ ⊆ ρ) : Give A (claim ρ) (claim τ) :=
  symm ⟨fun r s t hs _ => carries_claim.2 (r.scale ρ τ h s (carries_claim.1 hs) t)⟩
theorem and (h : Give A B C) (h' : Give A B D) : Give A B (C ⋏ D) :=
  ⟨fun r _ _ hs ht => carries_and.2 ⟨h.carries r hs ht, h'.carries r hs ht⟩⟩
theorem all (h : ∀ i, Give A B (Z i)) : Give A B (all Z) := ⟨fun r _ _ hs ht => carries_all.2 fun i => (h i).carries r hs ht⟩
theorem at' (i : ι) (h : Give (Z i) B C) : Give (Formula.all Z) B C := ⟨fun r _ _ hs => h.carries r (carries_all.1 hs i)⟩
theorem both : Give A B (A ⋏ B) := (left .rfl).and (right .rfl)
theorem any (i : ι) (h : Give A B (Z i)) : Give A B (any Z) := ⟨fun r _ _ hs ht => .any i (h.carries r hs ht)⟩

/-- The distributive law. -/
theorem cases (h : ∀ i, Give A (Z i) C) : Give A (Formula.any Z) C := ⟨fun r _ _ hs ht => by
  obtain ⟨t, rfl, each⟩ := carries_any.1 ht
  rw [map_sum]
  exact .sum fun i _ => (h i).carries r hs (each i)⟩

/-- The rule "distribute", for any gate. -/
theorem gate {coef : κ → ι → F2} {target : κ → F2} (h : ∀ i, Give A (Z i) (Z' i)) :
    Give A (gate coef target Z) (gate coef target Z') := ⟨fun r s _ hs ht => by
  obtain ⟨t, eq, ht⟩ := carries_gate.1 ht
  refine carries_gate.2 ⟨fun i => r.mul s (t i), fun k => ?_, fun i => (h i).carries r hs (ht i)⟩
  simpa only [map_sum, ZMod.map_smul] using congrArg (r.mul s) (eq k)⟩

theorem step (h : Give A B C) : Step (A ⋏ B) C := fun _ _ _ _ _ _ _ _ r _ hs =>
  h.carries r (carries_and.1 hs).1 (carries_and.1 hs).2

end Give

theorem Entails.step (h : Entails A B) : Step A B := fun _ _ _ _ _ _ _ _ r s hs => r.carries_mul (h.carries hs) s

/-- Steps may be taken at all the inputs of a gate at once. -/
theorem Step.gate {coef : κ → ι → F2} {target : κ → F2} (h : ∀ i, Step (Z i) (Z' i)) :
    Step (gate coef target Z) (gate coef target Z') := fun _ _ _ _ _ _ _ _ r _ hs => by
  obtain ⟨t, eq, ht⟩ := carries_gate.1 hs
  refine carries_gate.2 ⟨fun i => r.square (t i), fun k => ?_, fun i => h i _ _ _ _ r _ (ht i)⟩
  simpa only [map_sum, map_smul] using! congrArg r.square (eq k)

theorem Step.identity (h : ∀ p q, (p, q) ∈ τ → p = q) : Step A (claim τ) := fun _ _ _ _ _ _ _ _ r s _ =>
  carries_claim.2 (r.identity τ h s)

theorem Step.quotient (h : ∀ p q, (p, q) ∈ τ → ∃ o, (o, p) ∈ ρ ∧ (o, q) ∈ ρ') : Step (claim ρ ⋏ claim ρ') (claim τ) :=
  fun _ _ _ _ _ _ _ _ r s hs => by
    simp only [carries_and, carries_claim] at hs ⊢
    exact r.quotient ρ ρ' τ h s hs.1 hs.2

theorem Step.extend (ρ : Claim n) (v : Fin n) : Step (claim ρ) (⋁ p, claim (insert (v, p) ρ)) :=
  fun _ _ _ _ _ _ _ _ r s hs => by
    simp only [carries_any, carries_claim] at hs ⊢
    exact r.extend ρ v s hs

end SymmetricActions
