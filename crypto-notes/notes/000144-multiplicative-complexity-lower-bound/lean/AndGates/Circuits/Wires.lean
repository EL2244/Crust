import AndGates.Definitions
import Shared.Complexity.Math.F2

/-!
# Circuits as sequences of products

Since XOR gates are free, all that matters about a circuit is the vector space of the functions that it provides: the
affine functions of its inputs and of its AND gates. We call these functions its *wires*. An AND gate adds the product
of two wires to the space. This is the form (2.1) of the paper.
-/

namespace AndGates

open Complexity

variable {X Y : Type}

/-- `Reaches W₀ A W`: starting from the wires `W₀`, some `A` AND gates give the wires `W`. -/
inductive Reaches (W₀ : Submodule 𝔽₂ (X → 𝔽₂)) : ℕ → Submodule 𝔽₂ (X → 𝔽₂) → Prop
  | start : Reaches W₀ 0 W₀
  | gate {A W u v} : Reaches W₀ A W → u ∈ W → v ∈ W → Reaches W₀ (A + 1) (W ⊔ 𝔽₂ ∙ u * v)

/-- After a new gate `g`, a wire is an old wire plus a multiple of `g`. -/
theorem exists_eq_add_smul {W : Submodule 𝔽₂ (X → 𝔽₂)} {g w : X → 𝔽₂} (h : w ∈ W ⊔ 𝔽₂ ∙ g) :
    ∃ w' ∈ W, ∃ c : 𝔽₂, w = w' + c • g := by
  obtain ⟨w', hw', _, hg, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hg
  exact ⟨w', hw', c, rfl⟩

theorem gate_mem (W : Submodule 𝔽₂ (X → 𝔽₂)) (g : X → 𝔽₂) : g ∈ W ⊔ 𝔽₂ ∙ g :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self g)

namespace Reaches

variable {W₀ W₁ W : Submodule 𝔽₂ (X → 𝔽₂)} {A B : ℕ}

theorem le (h : Reaches W₀ A W) : W₀ ≤ W := by
  induction h with
  | start => exact le_rfl
  | gate _ _ _ ih => exact ih.trans le_sup_left

theorem trans (h : Reaches W₀ A W₁) (h' : Reaches W₁ B W) : Reaches W₀ (A + B) W := by
  induction h' with
  | start => exact h
  | gate _ hu hv ih => exact ih.gate hu hv

/-- A circuit can be cut into early and late gates. -/
theorem split (h : Reaches W₀ (A + B) W) : ∃ W₁, Reaches W₀ A W₁ ∧ Reaches W₁ B W := by
  induction B generalizing W with
  | zero => exact ⟨W, h, start⟩
  | succ B ih =>
    cases h with
    | gate h hu hv =>
      obtain ⟨W₁, early, late⟩ := ih h
      exact ⟨W₁, early, late.gate hu hv⟩

/-- Unused gates can be added. -/
theorem mono (h : Reaches W₀ A W) (le : A ≤ B) : Reaches W₀ B W := by
  induction le with
  | refl => exact h
  | step _ ih => simpa using ih.gate W.zero_mem W.zero_mem

/-- The same gates can be run on the outputs of another circuit. -/
theorem subst (h : Reaches W₀ A W) (φ : Y → X) {V₀ : Submodule 𝔽₂ (Y → 𝔽₂)} (h₀ : ∀ w ∈ W₀, w ∘ φ ∈ V₀) :
    ∃ V, Reaches V₀ A V ∧ ∀ w ∈ W, w ∘ φ ∈ V := by
  induction h with
  | start => exact ⟨V₀, start, h₀⟩
  | @gate _ W u v _ hu hv ih =>
    obtain ⟨V, hV, mem⟩ := ih
    refine ⟨_, hV.gate (mem u hu) (mem v hv), fun w hw => ?_⟩
    obtain ⟨w, old, c, rfl⟩ := exists_eq_add_smul hw
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mem w old)) (Submodule.smul_mem _ c (gate_mem V (u ∘ φ * v ∘ φ)))

end Reaches

variable [AddCommGroup X] [Module 𝔽₂ X] [AddCommGroup Y] [Module 𝔽₂ Y]

variable (X) in
/-- The affine functions, which are the wires of a circuit without AND gates. -/
def affine : Submodule 𝔽₂ (X → 𝔽₂) where
  carrier := {w | ∃ (l : X →ₗ[𝔽₂] 𝔽₂) (c : 𝔽₂), w = fun x => l x + c}
  zero_mem' := ⟨0, 0, rfl⟩
  add_mem' := by
    rintro _ _ ⟨l, c, rfl⟩ ⟨l', c', rfl⟩
    exact ⟨l + l', c + c', funext fun x => add_add_add_comm ..⟩
  smul_mem' := by
    rintro a _ ⟨l, c, rfl⟩
    exact ⟨a • l, a * c, funext fun x => mul_add ..⟩

theorem linear_mem_affine (l : X →ₗ[𝔽₂] 𝔽₂) : ⇑l ∈ affine X := ⟨l, 0, by simp⟩

theorem const_mem_affine (c : 𝔽₂) : (fun _ => c) ∈ affine X := ⟨0, c, by simp⟩

theorem mem_affine_iff {n : ℕ} {w : Vec n → 𝔽₂} : w ∈ affine (Vec n) ↔ ∃ (a : Vec n) (c : 𝔽₂), ∀ x, w x = a ⬝ᵥ x + c := by
  constructor
  · rintro ⟨l, c, rfl⟩
    obtain ⟨a, rfl⟩ := (dotProductEquiv 𝔽₂ (Fin n)).surjective l
    exact ⟨a, c, fun _ => rfl⟩
  · rintro ⟨a, c, h⟩
    exact ⟨dotProductEquiv 𝔽₂ (Fin n) a, c, funext h⟩

/-- `HasAnds f A`: a circuit with `A` AND gates computes `f`, which is any map between vector spaces over `𝔽₂`. No bases
are needed, since linear maps are free. -/
def HasAnds (f : X → Y) (A : ℕ) : Prop := ∃ W, Reaches (affine X) A W ∧ ∀ l : Y →ₗ[𝔽₂] 𝔽₂, l ∘ f ∈ W

/-- For a single output bit, this says that `f` is a wire. -/
theorem hasAnds_iff {f : X → 𝔽₂} {A : ℕ} : HasAnds f A ↔ ∃ W, Reaches (affine X) A W ∧ f ∈ W := by
  refine exists_congr fun W => and_congr_right fun _ => ⟨fun h => h .id, fun h l => ?_⟩
  have : l ∘ f = l 1 • f := funext fun x => by simpa [mul_comm] using l.map_smul (f x) 1
  exact this ▸ W.smul_mem _ h

/-- For a string of output bits, it says that each of them is a wire. -/
theorem hasAnds_pi_iff {ι : Type} [Fintype ι] {f : X → ι → 𝔽₂} {A : ℕ} :
    HasAnds f A ↔ ∃ W, Reaches (affine X) A W ∧ ∀ i, (f · i) ∈ W := by
  classical
  refine exists_congr fun W => and_congr_right fun _ => ⟨fun h i => h (.proj i), fun h l => ?_⟩
  have : l ∘ f = ∑ i, (l fun j => if i = j then 1 else 0) • (f · i) :=
    funext fun x => by simp [l.pi_apply_eq_sum_univ (f x), Finset.sum_apply, mul_comm]
  exact this ▸ W.sum_mem fun i _ => W.smul_mem _ (h i)

end AndGates
