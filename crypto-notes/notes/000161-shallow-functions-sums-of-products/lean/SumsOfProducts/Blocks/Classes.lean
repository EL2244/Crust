import SumsOfProducts.Blocks.Parameters
import SumsOfProducts.Blocks.Rewriting

/-!
# The kinds of factors (Definition 14.3)

The player `v` knows the functions in a subalgebra `C v`. A product under way has three kinds of factors: those that are
still to be merged (`factors`), the result of the merging so far (`merged`), and the terms that a member of a team has
taken over (`taken`). While one more factor is being merged, the pair of it and the result so far is a `state`.

The set `S` holds the players who must still see the vectors on the other foreheads. A member of a team leaves it after
their turn, so `S` here does the work of the paper's `S \ Z`.
-/

noncomputable section

namespace SumsOfProducts.Blocks

open Degrees

variable {k R P ι : Type} [Field k] [CommRing R] [Algebra k R]

section Players

variable (C : P → Subalgebra k R)

/-- What all the players in `S` know. -/
def knownTo (S : Finset P) : Subalgebra k R := ⨅ v ∈ S, C v

/-- The vector `x` is on the forehead of `v`: all other players in `S` know it. -/
def OnForehead (S : Finset P) (v : P) (x : ι → R) : Prop := ∀ u ∈ S, u ≠ v → ∀ i, x i ∈ C u

/-- The set `𝒰`. A factor for the players `G` is a function of what they all know, and of `V` bits on each of their
foreheads. -/
def factors (V : ℕ) (S G : Finset P) : Set R :=
  {f | ∃ w : P → Fin V → R, (∀ v, OnForehead C S v (w v)) ∧ (∀ v i, IsIdempotentElem (w v i)) ∧
    f ∈ (knownTo C G).toSubmodule * ∏ v ∈ G, alg k (w v)}

/-- The set `ℋ`. The player `b` knows these functions up to one vector, in which they have degree `e`. -/
def taken (V : ℕ) (S : Finset P) (b : P) (e : ℕ) : Set R :=
  {f | ∃ β : Fin V → R, OnForehead C S b β ∧ f ∈ (C b).toSubmodule * aff k β ^ e}

variable {C} {S S' : Finset P} {v : P} {x y : ι → R}

theorem mem_knownTo {f : R} : f ∈ knownTo C S ↔ ∀ v ∈ S, f ∈ C v := by simp only [knownTo, Algebra.mem_iInf]

theorem knownTo_le (hv : v ∈ S) : (knownTo C S).toSubmodule ≤ (C v).toSubmodule :=
  fun _ h => (mem_knownTo (C := C)).1 h v hv

theorem knownTo_anti (h : S ⊆ S') : (knownTo C S').toSubmodule ≤ (knownTo C S).toSubmodule :=
  fun _ hf => (mem_knownTo (C := C)).2 fun _ hv => knownTo_le (h hv) hf

theorem OnForehead.mono (hx : OnForehead C S' v x) (h : S ⊆ S') : OnForehead C S v x := fun u hu => hx u (h hu)

theorem OnForehead.zero : OnForehead C S v (0 : ι → R) := fun u _ _ _ => (C u).zero_mem

theorem OnForehead.add_smul (hx : OnForehead C S v x) (hy : OnForehead C S v y) (μ : k) :
    OnForehead C S v (x + μ • y) :=
  fun u hu ne i => (C u).add_mem (hx u hu ne i) ((C u).smul_mem (hy u hu ne i) μ)

theorem one_mem_taken {V e : ℕ} : 1 ∈ taken C V S v e :=
  ⟨0, .zero, Submodule.one_le.1 (one_le_mul one_le_subalgebra one_le_aff_pow)⟩

end Players

variable [Fintype k]

variable (k R P) in
/-- What stays fixed while a batch of factors is merged into one factor for the players `G`. -/
structure Batch where
  C : P → Subalgebra k R
  G : Finset P
  (ℓ V : ℕ)
  fits : Fits ℓ V
  card_field : Fintype.card k = 2 ^ fieldBits ℓ
  card_group : G.card ≤ groupSize ℓ

namespace Batch

variable (B : Batch k R P)

theorem lt_card {n : ℕ} (h : n ≤ 2 ^ (8 * B.ℓ)) : n + 1 < Fintype.card k := by
  have := B.fits.pos
  have two : 2 ^ 1 ≤ 2 ^ (8 * B.ℓ) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have twice : 2 ^ (8 * B.ℓ + 1) ≤ 2 ^ (9 * B.ℓ) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [pow_succ] at twice
  rw [B.card_field, fieldBits]
  omega

/-- A sum over the nonzero scalars costs one element of the field. -/
theorem card_units_le [DecidableEq k] : Fintype.card kˣ ≤ 2 ^ fieldBits B.ℓ :=
  (Fintype.card_le_of_injective _ Units.val_injective).trans B.card_field.le

/-- The digests of a batch. On each forehead there is the vector `α` into which the factors are merged, and there are
the masks `d` of one chain for each place in a team. Their lengths do not depend on the number of factors. -/
structure Digests (S : Finset P) where
  α : P → Fin B.V → R
  d : P → Fin (teamSize B.ℓ) × Slot (rounds B.ℓ) B.V → R
  α_on : ∀ v, OnForehead B.C S v (α v)
  d_on : ∀ v, OnForehead B.C S v (d v)

namespace Digests

variable {B} {S : Finset P} (M : B.Digests S)

/-- The polynomials of the degrees `deg v` in the vectors `α v`. -/
def ofDegrees (deg : P → ℕ) : Submodule k R := ∏ v ∈ B.G, aff k (M.α v) ^ deg v

/-- The masks for the places from `j` on. The places are used from the last to the first. -/
def masks (j : ℕ) (z : {z : P × Fin (teamSize B.ℓ) × Slot (rounds B.ℓ) B.V // z.1 ∈ B.G ∧ j ≤ z.2.1.val}) : R :=
  M.d z.1.1 z.1.2

/-- The space `M_s(α, d)`, which holds a product of `s` merged factors. -/
def store (s : ℕ) : Submodule k R :=
  (knownTo B.C B.G).toSubmodule * M.ofDegrees (fun _ => s * lowDegree B.ℓ) *
    aff k (M.masks 0) ^ (s * (teamSize B.ℓ * maskDegree B.ℓ))

/-- The space `U(𝔱)`, which holds the current factor when `j` members of its team are still to take their turn. Its
coefficients lie in `Z`. -/
def current (Z : Submodule k R) (j : ℕ) (deg : P → ℕ) : Submodule k R :=
  Z * M.ofDegrees deg * aff k (M.masks j) ^ ((teamSize B.ℓ - j) * maskDegree B.ℓ)

theorem one_le_ofDegrees {deg : P → ℕ} : 1 ≤ M.ofDegrees deg := Finset.one_le_prod fun _ _ => one_le_aff_pow

end Digests

/-- The set `ℳ`, of the products of `s` merged factors. -/
def merged (S : Finset P) (s : ℕ) : Set R := {f | ∃ M : B.Digests S, f ∈ M.store s}

/-- The products of the current factor and `s` merged factors, all in the same digests. -/
def state (S : Finset P) (s : ℕ) (Z : Submodule k R) (j : ℕ) (deg : P → ℕ) : Set R :=
  {f | ∃ M : B.Digests S, ∃ u ∈ M.current Z j deg, ∃ u' ∈ M.store s, u * u' = f}

variable {B} {S : Finset P} {s j : ℕ} {Z Z' : Submodule k R} {deg deg' : P → ℕ}

theorem one_mem_merged : 1 ∈ B.merged S s :=
  ⟨⟨0, 0, fun _ => .zero, fun _ => .zero⟩,
    Submodule.one_le.1 (one_le_mul (one_le_mul one_le_subalgebra (Digests.one_le_ofDegrees _)) one_le_aff_pow)⟩

theorem state_mono (hZ : Z ≤ Z') (hdeg : ∀ v ∈ B.G, deg v ≤ deg' v) : B.state S s Z j deg ⊆ B.state S s Z' j deg' := by
  rintro f ⟨M, u, hu, rest⟩
  have larger : M.current Z j deg ≤ M.current Z' j deg' :=
    mul_le_mul_left (mul_le_mul' hZ (Finset.prod_le_prod fun v hv => aff_pow_mono (hdeg v hv))) _
  exact ⟨M, u, larger hu, rest⟩

theorem mul_mem_state {u u' : R} (hu : u ∈ Z) (hu' : u' ∈ B.merged S s) : u * u' ∈ B.state S s Z j deg := by
  obtain ⟨M, hu'⟩ := hu'
  have larger : Z ≤ M.current Z j deg :=
    (le_mul_of_one_le_right' M.one_le_ofDegrees).trans (le_mul_of_one_le_right' one_le_aff_pow)
  exact ⟨M, u, larger hu, u', hu', rfl⟩

/-- Step 2 of Lemma 14.4. Once its degrees are low, the current factor joins the merged ones. -/
theorem state_subset_merged :
    B.state S s (knownTo B.C B.G).toSubmodule 0 (fun _ => lowDegree B.ℓ) ⊆ B.merged S (s + 1) := by
  rintro _ ⟨M, u, hu, u', hu', rfl⟩
  suffices product :
      M.current (knownTo B.C B.G).toSubmodule 0 (fun _ => lowDegree B.ℓ) * M.store s ≤ M.store (s + 1) from
    ⟨M, product (Submodule.mul_mem_mul hu hu')⟩
  simp only [Digests.current, Digests.store, Digests.ofDegrees, Finset.prod_pow, Nat.sub_zero]
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left (mul_le_subalgebra le_rfl le_rfl) _) _)
  exact le_of_eq (by ring)

end Batch

end SumsOfProducts.Blocks
