import AndGates.Background.Subspaces
import AndGates.Circuits
import AndGates.Statements

/-!
# Two inputs at once (Section 2)

We work with the vector space of a circuit's wires (`Circuits/Wires`). It starts as the space `affine X`, and
`Reaches W₀ A W` says that `A` AND gates enlarge `W₀` to `W`. By `MC_le_iff` this measures multiplicative complexity.
The main argument has three steps.

1. `Reaches.make_affine`: the early gates can be made affine, at one equation each, while two given inputs are kept.
2. `Reaches.inactive`: if the late gates are inactive for one pair of inputs, they are so for a whole subspace of pairs.
3. `two_inputs`: the pigeonhole principle provides such a pair.
-/

namespace AndGates

open Complexity Module
open scoped fwdDiff

variable {X : Type} [AddCommGroup X] [Module 𝔽₂ X]

/-! ## The early gates are made affine -/

/-- The functions that are affine on the affine subspace `x + U`. -/
def affineOn (x : X) (U : Submodule 𝔽₂ X) : Submodule 𝔽₂ (X → 𝔽₂) where
  carrier := {w | ∃ l : X →ₗ[𝔽₂] 𝔽₂, ∀ u ∈ U, w (x + u) = w x + l u}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨l, h⟩ ⟨l', h'⟩ => ⟨l + l', fun u hu => by simp [h u hu, h' u hu, add_add_add_comm]⟩
  smul_mem' := fun c _ ⟨l, h⟩ => ⟨c • l, fun u hu => by simp [h u hu, mul_add]⟩

/-- One of `v`, `w` and `v + w` does not change in the direction `d`, and fixing it makes the product `v w` affine. -/
theorem exists_equation {x : X} {U : Submodule 𝔽₂ X} {v w : X → 𝔽₂} (hv : v ∈ affineOn x U) (hw : w ∈ affineOn x U)
    (d : X) : ∃ l : X →ₗ[𝔽₂] 𝔽₂, l d = 0 ∧ v * w ∈ affineOn x (U ⊓ LinearMap.ker l) := by
  obtain ⟨lv, hv⟩ := hv
  obtain ⟨lw, hw⟩ := hw
  -- The only term of `v w` that is not affine is `lv lw`. It becomes `0`, `0` or `lv`.
  obtain ⟨l, p, hd, product⟩ : ∃ l p : X →ₗ[𝔽₂] 𝔽₂, l d = 0 ∧ ∀ u, l u = 0 → lv u * lw u = p u := by
    obtain h | h | h := (by decide : ∀ a b : 𝔽₂, a = 0 ∨ b = 0 ∨ a + b = 0) (lv d) (lw d)
    · exact ⟨lv, 0, h, fun u hu => by simp [hu]⟩
    · exact ⟨lw, 0, h, fun u hu => by simp [hu]⟩
    · exact ⟨lv + lw, lv, h, fun u => (by decide : ∀ a b : 𝔽₂, a + b = 0 → a * b = a) _ _⟩
  refine ⟨l, hd, v x • lw + w x • lv + p, fun u hu => ?_⟩
  simp only [Pi.mul_apply, hv u hu.1, hw u hu.1, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ← product u hu.2]
  ring

/-- The classical method, keeping the two inputs `x` and `x + d`: a circuit with `a` AND gates is affine on an affine
subspace of codimension at most `a` that contains both. -/
theorem Reaches.make_affine [Finite X] {a : ℕ} {W : Submodule 𝔽₂ (X → 𝔽₂)} (early : Reaches (affine X) a W) (x d : X) :
    ∃ U : Submodule 𝔽₂ X, d ∈ U ∧ finrank 𝔽₂ X ≤ finrank 𝔽₂ U + a ∧ W ≤ affineOn x U := by
  induction early with
  | start =>
    refine ⟨⊤, trivial, by simp, ?_⟩
    rintro _ ⟨l, c, rfl⟩
    exact ⟨l, fun u _ => by simp [add_right_comm]⟩
  | gate _ hv hw ih =>
    obtain ⟨U, hd, dim, old⟩ := ih
    obtain ⟨l, hl, new⟩ := exists_equation (old hv) (old hw) d
    refine ⟨U ⊓ LinearMap.ker l, ⟨hd, hl⟩, by have := finrank_le_finrank_inf_ker U l; omega, sup_le ?_ ?_⟩
    · exact fun w hw => (old hw).imp fun _ h u hu => h u hu.1
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 new

/-! ## The late gates are inactive -/

/-- The functions whose derivative in direction `d` is constant on `x + U`. -/
def steadyOn (d x : X) (U : Submodule 𝔽₂ X) : Submodule 𝔽₂ (X → 𝔽₂) where
  carrier := {w | ∀ u ∈ U, Δ_[d] w (x + u) = Δ_[d] w x}
  zero_mem' _ _ := rfl
  add_mem' hv hw u hu := by simp [hv u hu, hw u hu]
  smul_mem' c _ hw u hu := by simp [hw u hu]

/-- A difference spreads through an affine circuit in the same way on every input. -/
theorem affineOn_le_steadyOn {d x : X} {U : Submodule 𝔽₂ X} (hd : d ∈ U) : affineOn x U ≤ steadyOn d x U := by
  rintro w ⟨l, h⟩ u hu
  simp [fwdDiff, add_assoc x, h u hu, h d hd, h _ (U.add_mem hu hd)]

/-- Suppose that the `2 t` incoming wires of `t` gates take the same values at `x` and at `x + d`. If the derivatives of
all wires before these gates are constant on `x + U`, then so are those of all wires after them. -/
theorem Reaches.inactive {t : ℕ} {W₀ W : Submodule 𝔽₂ (X → 𝔽₂)} (late : Reaches W₀ t W) :
    ∃ incoming : X → Fin t → 𝔽₂ × 𝔽₂,
      ∀ d x U, incoming x = incoming (x + d) → W₀ ≤ steadyOn d x U → W ≤ steadyOn d x U := by
  induction late with
  | start => exact ⟨0, fun _ _ _ _ h => h⟩
  | @gate t W v w _ hv hw ih =>
    obtain ⟨incoming, ih⟩ := ih
    refine ⟨fun x => Fin.cons (v x, w x) (incoming x), fun d x U same early => ?_⟩
    have old := ih d x U (congrArg Fin.tail same) early
    -- A wire that does not change at `x` changes nowhere on `x + U`.
    have unchanged {g} (hg : g ∈ W) (h : g x = g (x + d)) (u) (hu : u ∈ U) : g (x + u + d) = g (x + u) :=
      sub_eq_zero.1 ((old hg u hu).trans (sub_eq_zero.2 h.symm))
    have ⟨ev, ew⟩ := Prod.mk.inj (show (v x, w x) = (v (x + d), w (x + d)) from congrFun same 0)
    refine sup_le old ((Submodule.span_singleton_le_iff_mem _ _).2 fun u hu => ?_)
    simp only [fwdDiff, Pi.mul_apply, unchanged hv ev u hu, unchanged hw ew u hu, ← ev, ← ew, sub_self]

/-! ## The lower bound -/

/-- **Lemma 2.2.** -/
theorem two_inputs : TwoInputs := by
  intro n a t f gates few
  obtain ⟨W, circuit, output⟩ := hasAnds_iff.1 (MC_le_iff.1 gates)
  obtain ⟨W₁, early, late⟩ := circuit.split
  obtain ⟨incoming, inactive⟩ := late.inactive
  -- The late gates have too few incoming wires to tell all inputs apart.
  obtain ⟨x, y, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt incoming
    (by simpa [pow_mul] using Nat.pow_lt_pow_right one_lt_two few)
  obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by simp⟩
  obtain ⟨U, hd, dim, isAffine⟩ := early.make_affine x d
  have constant := inactive d x U same (isAffine.trans (affineOn_le_steadyOn hd)) output
  refine ⟨d, by simpa using ne, .mk' x U, inferInstance, ?_, Δ_[d] f x, fun y hy => by simpa using constant (y - x) hy⟩
  rw [AffineSubspace.direction_mk']
  simpa using dim

/-- No derivative of a disperser for dimension `k` is constant on a subspace of dimension `k` or more. -/
theorem IsDirectionalDisperser.finrank_lt {n k : ℕ} {f : Vec n → 𝔽₂} (h : IsDirectionalDisperser k f) {d : Vec n}
    {F : AffineSubspace 𝔽₂ (Vec n)} [Nonempty F] {b : 𝔽₂} (hd : d ≠ 0) (constant : ∀ x ∈ F, Δ_[d] f x = b) :
    finrank 𝔽₂ F.direction < k := by
  by_contra! large
  obtain ⟨x, hx⟩ := ‹Nonempty F›
  obtain ⟨V, -, le, dim⟩ := Submodule.exists_between_finrank_eq (bot_le : ⊥ ≤ F.direction) (by simp) large
  obtain ⟨y, hy, other⟩ := h d hd (.mk' x V) (by rwa [AffineSubspace.direction_mk']) (b + 1)
  simp [constant y ((F.vsub_right_mem_direction_iff_mem hx y).1 (le hy))] at other

/-- Conversely, this property makes a function a disperser. -/
theorem IsDirectionalDisperser.of_not_constant {n k : ℕ} {f : Vec n → 𝔽₂}
    (h : ∀ d ≠ 0, ∀ (x : Vec n) (U : Submodule 𝔽₂ (Vec n)), finrank 𝔽₂ U = k → ¬∀ u ∈ U, Δ_[d] f (x + u) = Δ_[d] f x) :
    IsDirectionalDisperser k f := by
  intro d hd F ⟨x, hx⟩ dim b
  by_contra! missed
  exact h d hd x _ dim fun u hu => (by decide : ∀ a c b : 𝔽₂, a ≠ b → c ≠ b → a = c) _ _ b
    (missed _ (add_comm u x ▸ F.vadd_mem_of_mem_direction hu hx)) (missed x hx)

/-- Theorem 1.2 in whole numbers. -/
theorem IsDirectionalDisperser.gates {n k : ℕ} {f : Vec n → 𝔽₂} (h : IsDirectionalDisperser k f) (hk : k ≤ n) :
    3 * n ≤ 2 * (MC f + k) := by
  obtain rfl | pos := n.eq_zero_or_pos
  · omega
  obtain ⟨d, hd, F, _, dim, b, constant⟩ := two_inputs n (MC f - (n - 1) / 2) ((n - 1) / 2) f (by omega) (by omega)
  have := h.finrank_lt hd constant
  omega

/-- **Theorem 1.2.** -/
theorem dispersers_need_gates : DispersersNeedGates := by
  intro n k f hk h
  have : (3 * n : ℝ) ≤ 2 * (MC f + k) := by exact_mod_cast h.gates hk
  rw [sub_le_iff_le_add, Int.ceil_le]
  push_cast
  linarith

end AndGates
