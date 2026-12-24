import Shared.Algebra.MvPolynomial.Functions
import Shared.ProofSystems.Algebraic.Monomials
/-!
# Derived rules of multilinear polynomial calculus

Sums, products with any polynomial, and restrictions. The system is sound, and it is complete when the degree may be as large
as the number of variables.
-/
noncomputable section
namespace ProofSystems.PolynomialCalculus
open Classical
variable {V W K : Type} [Field K] {Φ : CNF V} {a b d e : ℕ} {f g : (V → Bool) → K}

theorem degree_term (T : Finset V) : HasCubeDegreeLE (term K T) T.card := by
  induction T using Finset.induction_on with
  | empty => exact term_empty (K := K) (V := V) ▸ HasDegreeLEIn.const 1
  | insert v T hv ih =>
    rw [← coordinate_mul_term, Finset.card_insert_of_notMem hv, add_comm]
    exact HasDegreeLEIn.mul (hasCubeDegreeLE_bit v) ih

/-- The degree of a function is the degree of its multilinear form. -/
theorem degree_iff : HasCubeDegreeLE f d ↔ f ∈ spanOf K fun T => T.card ≤ d :=
  ⟨mem_spanOf_of_degree, fun h =>
    mem_of_mem_spanOf (M := lowDegreeIn cubePoint d) h fun T hT => HasDegreeLEIn.mono (degree_term T) hT⟩

theorem degree_falsity (C : Clause V) : HasCubeDegreeLE (C.falsity K) C.length := by
  by_cases hC : ∀ x, C.Holds x
  · exact (HasDegreeLEIn.const 0).congr fun x => (ite_eq_left (hC x)).symm
  obtain ⟨x, hx⟩ := not_forall.1 hC
  rw [falsity_eq_subcube hx, degree_iff]
  exact spanOf_mono (subcube_mem _ x) fun T hT =>
    (Finset.card_le_card hT).trans ((List.toFinset_card_le _).trans_eq (List.length_map _))

namespace Derives

theorem degree (h : Derives K Φ d f) : HasCubeDegreeLE f d := by
  induction h with
  | zero => exact HasDegreeLEIn.const 0
  | clause _ h => exact h
  | combine a b _ _ hf hg => exact (HasDegreeLEIn.const_mul a hf).add (HasDegreeLEIn.const_mul b hg)
  | multiply _ _ h => exact h

theorem congr (h : Derives K Φ d f) (e : ∀ x, f x = g x) : Derives K Φ d g := funext e ▸ h

theorem mono (h : Derives K Φ d f) (hd : d ≤ e) : Derives K Φ e f := by
  induction h with
  | zero => exact zero
  | clause hC h => exact clause hC (HasDegreeLEIn.mono h hd)
  | combine a b _ _ hf hg => exact combine a b hf hg
  | multiply v _ h ih => exact multiply v ih (HasDegreeLEIn.mono h hd)

theorem of_mem {C : Clause V} (hC : C ∈ Φ) (width : C.length ≤ d) : Derives K Φ d (C.falsity K) :=
  clause hC (HasDegreeLEIn.mono (degree_falsity C) width)

theorem add (hf : Derives K Φ d f) (hg : Derives K Φ d g) : Derives K Φ d (f + g) := by simpa using combine 1 1 hf hg

theorem smul (a : K) (hf : Derives K Φ d f) : Derives K Φ d (a • f) := by simpa using combine a 0 hf hf

variable (K) in
/-- The derivable functions form a vector space. -/
def space (Φ : CNF V) (d : ℕ) : Submodule K ((V → Bool) → K) where
  carrier := {f | Derives K Φ d f}
  zero_mem' := zero
  add_mem' := add
  smul_mem' a _ := smul a

theorem sum {ι : Type} {s : Finset ι} {f : ι → (V → Bool) → K} (h : ∀ i ∈ s, Derives K Φ d (f i)) :
    Derives K Φ d (∑ i ∈ s, f i) :=
  (space K Φ d).sum_mem h

/-- Multiply by each monomial of `g`, one variable at a time. -/
theorem mul_of_monomials (h : Derives K Φ d f) (hg : HasCubeDegreeLE g b)
    (low : ∀ T : Finset V, T.card ≤ b → HasCubeDegreeLE (term K T * f) d) : Derives K Φ d (g * f) := by
  refine map_mem_of_mem_spanOf (M := space K Φ d) (LinearMap.mulRight K f) (degree_iff.1 hg) fun T hT => ?_
  show Derives K Φ d (term K T * f)
  induction T using Finset.induction_on with
  | empty => rwa [term_empty, one_mul]
  | insert v T _ ih =>
    have := low _ hT
    rw [← coordinate_mul_term, mul_assoc] at this ⊢
    exact multiply v (ih ((Finset.card_le_card (Finset.subset_insert v T)).trans hT)) this

/-- A line can be multiplied by any polynomial, if their degrees add up to at most `d`. -/
theorem mul (h : Derives K Φ d f) (hf : HasCubeDegreeLE f a) (hg : HasCubeDegreeLE g b) (hd : a + b ≤ d) :
    Derives K Φ d (g * f) :=
  h.mul_of_monomials hg fun T _ => (HasDegreeLEIn.mul (degree_term T) hf).mono (by omega)

/-- Substituting constants and variables for the variables preserves a derivation, provided that the clauses stay
derivable. -/
theorem comp {Ψ : CNF W} {π : (W → Bool) → V → Bool} (h : Derives K Φ d f)
    (hπ : ∀ v, (∃ b, ∀ y, π y v = b) ∨ ∃ w, ∀ y, π y v = y w) (clauses : ∀ C ∈ Φ, Derives K Ψ d (C.falsity K ∘ π)) :
    Derives K Ψ d (f ∘ π) := by
  have affine (v : V) : HasCubeDegreeLE (fun y => (cubePoint (π y) v : K)) 1 := by
    rcases hπ v with ⟨b, e⟩ | ⟨w, e⟩ <;> simp only [cubePoint, e]
    · exact HasDegreeLEIn.const _
    · exact hasCubeDegreeLE_bit w
  induction h with
  | zero => exact zero
  | clause hC _ => exact clauses _ hC
  | combine a b _ _ hf hg => exact combine a b hf hg
  | @multiply f v _ low ih =>
    rcases hπ v with ⟨b, e⟩ | ⟨w, e⟩
    · exact (ih.smul (if b then 1 else 0)).congr fun y => by cases b <;> simp [coordinate, e]
    · have same : (coordinate K v * f) ∘ π = coordinate K w * f ∘ π := funext fun y => by simp [coordinate, e]
      have low : HasCubeDegreeLE ((coordinate K v * f) ∘ π) d := HasDegreeLEIn.comp_affine (g := π) low affine
      rw [same] at low ⊢
      exact multiply w ih low

/-- **Soundness.** A derived function vanishes on all solutions. -/
theorem sound (h : Derives K Φ d f) {x : V → Bool} (hx : Φ.Holds x) : f x = 0 := by
  induction h with
  | zero => rfl
  | clause hC _ => exact ite_eq_left (hx _ hC)
  | combine a b _ _ hf hg => simp [hf, hg]
  | multiply v _ _ ih => simp [ih]

end Derives

/-- A CNF in `n` variables has a refutation of degree `n` exactly when it is unsatisfiable. -/
theorem derives_one_iff [Fintype V] : Derives K Φ (Fintype.card V) 1 ↔ ¬Φ.Satisfiable := by
  refine ⟨fun h ⟨x, hx⟩ => one_ne_zero (h.sound hx), fun h => ?_⟩
  have low (f : (V → Bool) → K) : HasCubeDegreeLE f (Fintype.card V) :=
    degree_iff.2 (spanOf_mono (mem_spanOf_all f) fun T _ => Finset.card_le_univ T)
  have point (y : V → Bool) : Derives K Φ (Fintype.card V) fun x => if x = y then 1 else 0 := by
    obtain ⟨C, hC, hy⟩ := not_forall₂.1 fun hy : Φ.Holds y => h ⟨y, hy⟩
    refine ((Derives.clause hC (low _)).mul_of_monomials (low fun x => if x = y then 1 else 0) fun _ _ => low _).congr
      fun x => ?_
    by_cases e : x = y <;> simp [Clause.falsity, e, hy]
  exact (Derives.sum (s := Finset.univ) fun y _ => point y).congr fun x => by simp [Finset.sum_apply]

end ProofSystems.PolynomialCalculus
