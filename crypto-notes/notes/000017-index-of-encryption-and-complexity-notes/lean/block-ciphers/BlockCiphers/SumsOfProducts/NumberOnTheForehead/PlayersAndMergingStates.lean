import BlockCiphers.SumsOfProducts.NumberOnTheForehead.MergingParameters
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.OperationsOnSizedFamilies

/-! Each player knows a subalgebra of functions, and `known` consists of the functions known to every player in a
set. The classes of families that arise during merging are `unit`, `load` and `store`. A `Stage` records the
vectors, masks and degrees of an intermediate state, with a bound on its potential. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Forehead

open scoped Pointwise

variable {K Y R P : Type} [Field K] [CommRing R] [Algebra K R] (μ : Gauge K Y R) (C : P → Subalgebra K R)

/-- The functions that every player in `S` knows. -/
def known (S : Set P) : Subalgebra K R := ⨅ u ∈ S, C u

variable {C} in
theorem mem_known {S : Set P} {f : R} : f ∈ known C S ↔ ∀ u ∈ S, f ∈ C u := by simp [known, Algebra.mem_iInf]

theorem known_anti {S S' : Set P} (h : S ⊆ S') : known C S' ≤ known C S :=
  fun _ hf => mem_known.2 fun u hu => mem_known.1 hf u (h hu)

theorem known_le {S : Set P} {u : P} (h : u ∈ S) : known C S ≤ C u := fun _ hf => mem_known.1 hf u h

/-- The units of length `V` for the group `G`, when the set of players is `S`. -/
def unit (S : Set P) (G : Finset P) (V : ℕ) : Set (Sized (Y → R)) :=
  ⋃ (w : P → Fin V → R) (_ : ∀ v ∈ G, ∀ i, IsIdempotentElem (w v i) ∧ w v i ∈ known C (S \ {v})),
    μ.atom ((known C G).toSubmodule * ∏ v ∈ G, (alg K (w v)).toSubmodule)

/-- The families that have degree `e` in a vector known to the players other than `b`, over the functions
that `b` knows. -/
def load (S : Set P) (b : P) (V e : ℕ) : Set (Sized (Y → R)) :=
  ⋃ (β : Fin V → R) (_ : ∀ i, β i ∈ known C (S \ {b})), μ.atom ((C b).toSubmodule * aff K β ^ e)

/-- Over the functions known to `G`, the space with degree `e` in the masks `d` and degree `e'` in
every `α v`. -/
def storeSpace {q L V : ℕ} (G : Finset P) (α : P → Fin V → R) (d : P → Fin q → MaskIdx L V → R) (e e' : ℕ) :
    Submodule K R :=
  (known C G).toSubmodule * (∏ v ∈ G, aff K (α v) ^ e') *
    aff K (fun k : G × Fin q × MaskIdx L V => d k.1 k.2.1 k.2.2) ^ e

/-- The merged family once `s` units have been treated; the players in `X` need not know the masks. -/
def store (p : Params) (S : Set P) (G : Finset P) (X : Set P) (V s : ℕ) : Set (Sized (Y → R)) :=
  ⋃ (α : P → Fin V → R) (d : P → Fin p.q → MaskIdx p.L V → R) (_ : ∀ v ∈ G, ∀ i, α v i ∈ known C (S \ {v}))
    (_ : ∀ v ∈ G, ∀ j k, d v j k ∈ known C (S \ insert v X)),
    μ.atom (storeSpace C G α d (s * (p.q * p.E)) (s * p.D p.Λ))

theorem load_mono (S : Set P) (b : P) (V : ℕ) {e e' : ℕ} (h : e ≤ e') : load μ C S b V e ⊆ load μ C S b V e' :=
  Set.iUnion₂_mono fun β _ => μ.atom_mono (mul_le_mul_right (aff_pow_mono β h) _)

theorem one_subset_load (S : Set P) (b : P) (V e : ℕ) : 1 ⊆ load μ C S b V e :=
  Set.subset_iUnion₂_of_subset 0 (fun _ => zero_mem _)
    (μ.one_subset_atom (one_le_mul (one_le_toSubmodule _) (one_le_pow_of_one_le' (one_le_aff _) e)))

theorem one_subset_store (p : Params) (S : Set P) (G : Finset P) (X : Set P) (V s : ℕ) : 1 ⊆ store μ C p S G X V s := by
  refine Set.subset_iUnion₂_of_subset 0 0 (Set.subset_iUnion₂_of_subset (fun _ _ _ => zero_mem _)
    (fun _ _ _ _ => zero_mem _) (μ.one_subset_atom ?_))
  exact one_le_mul (one_le_mul (one_le_toSubmodule _)
    (Finset.one_le_prod₀ fun _ _ => one_le_pow_of_one_le' (one_le_aff _) _)) (one_le_pow_of_one_le' (one_le_aff _) _)

/-- A group `G` of old players together with a row `B` of new players that avoids the set `X` formed by
the rows already used. -/
structure Seating (p : Params) (S : Set P) (G : Finset P) (X : Set P) (B : Fin p.q → P) : Prop where
  subset : ↑G ⊆ S
  card_le : G.card ≤ p.g
  inj : Function.Injective B
  mem (j) : B j ∈ S
  notMem_group (j) : B j ∉ G
  notMem_used (j) : B j ∉ X

/-- The data of a `j`-state. The old players have vectors `α` and masks `d`, the new players have words `w`,
and `n v` counts how often the degree in `α v` has been lowered. -/
structure Stage (p : Params) (S : Set P) (G : Finset P) (X : Set P) (B : Fin p.q → P) (V j : ℕ) where
  α : P → Fin V → R
  d : P → Fin p.q → MaskIdx p.L V → R
  w : Fin p.q → Fin V → R
  n : P → ℕ
  α_mem : ∀ v ∈ G, ∀ i, α v i ∈ known C (S \ {v})
  d_mem : ∀ v ∈ G, ∀ (j' : Fin p.q) k, d v j' k ∈ known C (S \ insert v (if j' < j then insert (B j') X else X))
  w_mem : ∀ j' i, IsIdempotentElem (w j' i) ∧ w j' i ∈ known C (S \ {B j'})
  n_le : ∀ v ∈ G, n v ≤ p.Λ
  potential : (∑ v ∈ G, (p.Λ - n v)) * (2 * p.Λ) ^ j ≤ p.g * p.Λ * (2 * p.Λ - 1) ^ j

variable {C} {p : Params} {S : Set P} {G : Finset P} {X : Set P} {B : Fin p.q → P} {V j : ℕ}

/-- The space attached to the unit in a `j`-state. -/
def Stage.space (t : Stage C p S G X B V j) : Submodule K R :=
  (known C (G ∪ B '' {j' | j ≤ j'})).toSubmodule * (∏ j' : Fin p.q with j ≤ j'.val, (alg K (t.w j')).toSubmodule) *
    aff K (fun k : G × {j' : Fin p.q // j' < j} × MaskIdx p.L V => t.d k.1 k.2.1 k.2.2) ^ (j * p.E) *
      ∏ v ∈ G, aff K (t.α v) ^ p.D (t.n v)

/-- The unit together with the merged family in a `j`-state, once `s` units have been treated. -/
def Stage.state (t : Stage C p S G X B V j) (s : ℕ) : Set (Sized (Y → R)) :=
  μ.atom t.space * μ.atom (storeSpace C G t.α t.d (s * (p.q * p.E)) (s * p.D p.Λ))

end Pke.Keys.Forehead
