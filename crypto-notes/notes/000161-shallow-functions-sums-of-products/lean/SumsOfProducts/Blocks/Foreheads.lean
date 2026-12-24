import SumsOfProducts.Blocks.Tree
import SumsOfProducts.Products

/-!
# Into the large field and out again

Each block has a player, who knows the functions that ignore it. A view is a sum of the contributions of some blocks and
of the rest of the input, so a function of a view is a factor for any set of players. At the end, a product with values
in the field is turned into products of bits by summing over the values of its factors.
-/

noncomputable section

namespace SumsOfProducts.Blocks

open Degrees
open scoped Function

variable {k X P : Type} [Field k]

variable (k) in
/-- The functions into `k` that do not depend on the variables in `B`. -/
def blind (B : Set X) : Subalgebra k ((X → 𝔽₂) → k) where
  carrier := {f | DependsOn f Bᶜ}
  one_mem' _ _ _ := rfl
  zero_mem' _ _ _ := rfl
  mul_mem' hf hg _ _ h := congrArg₂ (· * ·) (hf h) (hg h)
  add_mem' hf hg _ _ h := congrArg₂ (· + ·) (hf h) (hg h)
  algebraMap_mem' _ _ _ _ := rfl

/-- A function of a sum is a sum of products of functions of the summands. -/
theorem comp_sum_mem {Ω M : Type} [AddCommMonoid M] [Fintype M] {U₀ : Submodule k (Ω → k)} {U : P → Submodule k (Ω → k)}
    (rest : Ω → M) (part : P → Ω → M) (h₀ : ∀ χ : M → k, (fun ω => χ (rest ω)) ∈ U₀)
    (h : ∀ v (χ : M → k), (fun ω => χ (part v ω)) ∈ U v) (G : Finset P) (χ : M → k) :
    (fun ω => χ (rest ω + ∑ v ∈ G, part v ω)) ∈ U₀ * ∏ v ∈ G, U v := by
  classical
  induction G using Finset.induction_on generalizing χ with
  | empty => simpa using h₀ χ
  | insert v G hv ih =>
    have expand : (fun ω => χ (rest ω + ∑ u ∈ insert v G, part u ω)) =
        ∑ ξ : M, (fun ω => χ (rest ω + ∑ u ∈ G, part u ω + ξ)) * fun ω => if part v ω = ξ then 1 else 0 :=
      funext fun ω => by
        rw [Finset.sum_insert hv, add_comm (part v ω), ← add_assoc]
        simp
    rw [expand, Finset.prod_insert hv, mul_comm (U v), ← mul_assoc]
    exact Submodule.sum_mem _ fun ξ _ =>
      Submodule.mul_mem_mul (ih fun a => χ (a + ξ)) (h v fun a => if a = ξ then 1 else 0)

variable [Fintype k]

/-- A function of `σ` parities is a factor with vectors of length `σ`, for any players `G`. -/
theorem view_mem_factors [Algebra 𝔽₂ k] {σ : ℕ} {B : P → Set X} (disjoint : Pairwise (Disjoint on B))
    (V : (X → 𝔽₂) →ₗ[𝔽₂] (Fin σ → 𝔽₂)) (χ : (Fin σ → 𝔽₂) → k) (S G : Finset P) :
    (fun x => χ (V x)) ∈ factors (fun v => blind k (B v)) σ S G := by
  classical
  let part (v : P) (x : X → 𝔽₂) : X → 𝔽₂ := (B v).indicator x
  have seen {u v : P} (ne : u ≠ v) {x y : X → 𝔽₂} (agree : ∀ i ∉ B u, x i = y i) : part v x = part v y :=
    Set.indicator_congr fun i hi => agree i (Set.disjoint_right.1 (disjoint ne) hi)
  have rest_seen {v : P} (hv : v ∈ G) {x y : X → 𝔽₂} (agree : ∀ i ∉ B v, x i = y i) :
      x - ∑ u ∈ G, part u x = y - ∑ u ∈ G, part u y := by
    have own : x - part v x = y - part v y := by
      simpa only [Set.indicator_compl] using Set.indicator_congr (s := (B v)ᶜ) agree
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ _ hv, ← sub_sub, ← sub_sub, own,
      Finset.sum_congr rfl fun u hu => seen (Finset.ne_of_mem_erase hu).symm agree]
  have square : ∀ b : 𝔽₂, b * b = b := by decide
  refine ⟨fun v i x => algebraMap 𝔽₂ k (V (part v x) i), fun v u _ ne i x y agree => by simp only [seen ne agree],
    fun v i => funext fun x => by simp only [Pi.mul_apply, ← map_mul, square], ?_⟩
  obtain ⟨decode, inverse⟩ := (algebraMap 𝔽₂ k).injective.hasLeftInverse
  have split := comp_sum_mem (U₀ := (knownTo (fun v => blind k (B v)) G).toSubmodule)
    (U := fun v => alg k fun i x => algebraMap 𝔽₂ k (V (part v x) i))
    (fun x => V (x - ∑ u ∈ G, part u x)) (fun v x => V (part v x))
    (fun χ => mem_knownTo.2 fun v hv x y agree => by simp only [rest_seen hv agree])
    (fun v χ => by
      simpa only [inverse _] using
        comp_mem_alg (fun i x => algebraMap 𝔽₂ k (V (part v x) i)) fun ξ => χ fun i => decode (ξ i)) G χ
  simpa only [map_sub, map_sum, sub_add_cancel] using split

/-- One bit of a product over the field is a short sum of products of bits. -/
theorem comp_mem_sumsOf_products [Fintype P] {T : ℕ} {B : Fin T → Set X} (block : P → Fin T) (ψ : k → 𝔽₂)
    {f : (X → 𝔽₂) → k} (hf : f ∈ cylinders fun v => blind k (B (block v))) :
    (fun x => ψ (f x)) ∈ sumsOf (Fintype.card k ^ Fintype.card P) (products B) := by
  classical
  obtain ⟨φ, known, rfl⟩ := hf
  have expand : (fun x => ψ ((∏ v, φ v) x)) = ∑ ξ ∈ Finset.univ.filter fun ξ : P → k => ψ (∏ v, ξ v) = 1,
      ∏ v, fun x => if φ v x = ξ v then (1 : 𝔽₂) else 0 := funext fun x => by
    have bit : ∀ b : 𝔽₂, b = if b = 1 then 1 else 0 := by decide
    simpa [Fintype.prod_boole, ← funext_iff] using bit _
  rw [expand]
  refine sum_mem_sumsOf ((Finset.card_le_univ _).trans_eq Fintype.card_fun) fun ξ _ => ?_
  exact Finset.prod_induction _ (· ∈ products B) (fun _ _ => mul_mem_products) one_mem_products fun v _ =>
    mem_products_of_ignores (i := block v) fun x y agree => by simp only [known v agree]

end SumsOfProducts.Blocks
