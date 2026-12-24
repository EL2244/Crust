import SumsOfProducts.Circuits
import SumsOfProducts.Tools.Roots

/-!
# Shallow functions are layered

A horizontal cut at every `log K` levels divides a formula into pieces that are functions of `K` arguments. This is the
only place where the proof uses logarithmic depth.
-/

noncomputable section

namespace SumsOfProducts

open Filter Set Real

variable {X X' : Type} {D D' r B B' K : ℕ} {f g : BoolFun X}

/-- The functions of depth at most `D`, for a whole number `D`. -/
def ofDepth (D : ℕ) : Set (BoolFun X) := {f | ∃ φ : Formula X, φ.depth ≤ D ∧ φ.eval = f}

theorem const_mem_ofDepth (b : 𝔽₂) : (fun _ : X → 𝔽₂ => b) ∈ ofDepth D := ⟨.const b, D.zero_le, rfl⟩

theorem var_mem_ofDepth (i : X) : (fun x : X → 𝔽₂ => x i) ∈ ofDepth D := ⟨.var i, D.zero_le, rfl⟩

theorem gate_mem_ofDepth (op : 𝔽₂ → 𝔽₂ → 𝔽₂) (hf : f ∈ ofDepth D) (hg : g ∈ ofDepth D) :
    (fun x => op (f x) (g x)) ∈ ofDepth (D + 1) := by
  obtain ⟨φ, hφ, rfl⟩ := hf
  obtain ⟨ψ, hψ, rfl⟩ := hg
  exact ⟨.gate op φ ψ, Nat.succ_le_succ (max_le hφ hψ), rfl⟩

theorem hasDepth_of_mem {d : ℝ} (h : f ∈ ofDepth D) (le : D ≤ d) : HasDepth f d :=
  h.imp fun _ h => ⟨(Nat.cast_le.2 h.1).trans le, h.2⟩

theorem HasDepth.mem {d : ℝ} (h : HasDepth f d) (le : d ≤ D) : f ∈ ofDepth D :=
  h.imp fun _ h => ⟨Nat.cast_le.1 (h.1.trans le), h.2⟩

/-- The top `k` levels of a formula are one gate with `2 ^ k` arguments. -/
theorem ofDepth_subset_gates (D k : ℕ) : (ofDepth (D + k) : Set (BoolFun X)) ⊆ gates (2 ^ k) ∅ (ofDepth D) := by
  induction k with
  | zero => exact subset_gates Nat.one_pos
  | succ k ih =>
    rintro _ ⟨i | b | ⟨op, φ, ψ⟩, shallow, rfl⟩
    · exact subset_gates (by positivity) (var_mem_ofDepth i)
    · exact subset_gates (by positivity) (const_mem_ofDepth b)
    rw [Formula.depth] at shallow
    obtain ⟨Γ, list, left⟩ := ih ⟨φ, by omega, rfl⟩
    obtain ⟨Γ', list', right⟩ := ih ⟨ψ, by omega, rfl⟩
    refine ⟨Γ ∪ Γ', (list.union list').mono (by omega) le_rfl, ?_⟩
    rw [empty_union] at left right ⊢
    exact fun x y same => congrArg₂ op (left x y fun g h => same g (.inl h)) (right x y fun g h => same g (.inr h))

theorem isGateOn_of_mem_gates {Ω : Type} {S : Set (Ω → 𝔽₂)} {g : Ω → 𝔽₂} (h : g ∈ gates K ∅ (affine S : Set (Ω → 𝔽₂))) :
    IsGateOn K S g := by
  obtain ⟨Γ, list, depends⟩ := h
  obtain ⟨arg, isAffine, listed⟩ := list.exists_tuple (zero_mem (affine S))
  obtain ⟨φ, eq⟩ := exists_comp_of_mem_determined (determined_mono (union_subset (empty_subset _) listed) depends)
  exact ⟨φ, arg, isAffine, eq⟩

/-- Any `N` functions of depth `r log K` are computed together in `r` layers. -/
theorem exists_layers {k N : ℕ} (hk : 2 ^ k ≤ K) {𝒯 : Set (BoolFun X)} (list : IsList N (ofDepth (r * k)) 𝒯)
    (size : N * K ^ r ≤ B) : ∃ S : Set (BoolFun X), HasLayers B K r S ∧ 𝒯 ⊆ affine S := by
  have K_pos : 0 < K := lt_of_lt_of_le (by positivity) hk
  induction r generalizing N 𝒯 with
  | zero =>
    refine ⟨_, .inputs, list.subset.trans ?_⟩
    rintro _ ⟨i | b | ⟨op, φ, ψ⟩, shallow, rfl⟩
    · exact subset_affine ⟨i, rfl⟩
    · obtain rfl | rfl := bit_cases b
      exacts [zero_mem (affine _), one_mem_affine]
    · simp [Formula.depth] at shallow
  | succ r ih =>
    obtain ⟨top, rfl⟩ := list.finite.exists_finset_coe
    have few : top.card ≤ N := by simpa using list.length_le
    rw [Nat.succ_mul] at list
    choose Γ arguments depends using fun g : top => ofDepth_subset_gates _ k (list.subset g.2)
    obtain ⟨S, layers, computes⟩ := ih (.iUnion arguments) <| size.trans' <| by
      rw [pow_succ', ← mul_assoc, Fintype.card_coe]
      gcongr
    refine ⟨_, layers.layer top (few.trans ((Nat.le_mul_of_pos_right N (by positivity)).trans size)) fun g hg => ?_,
      subset_union_right.trans subset_affine⟩
    exact isGateOn_of_mem_gates ⟨Γ ⟨g, hg⟩,
      ⟨(arguments _).finite, (arguments _).length_le.trans hk, (subset_iUnion Γ _).trans computes⟩, depends ⟨g, hg⟩⟩

/-- A function of depth `d log n` has a constant number of layers of polynomially many gates with `n ^ (1 / 10)`
arguments. -/
theorem shallow_is_layered (d : ℝ) : ∃ r : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ f : BoolFun (Fin n), HasDepth f (d * logb 2 n) → IsLayered r (n ^ r) (tenthRoot n) f := by
  refine ⟨⌈d⌉₊ * 22, ?_⟩
  filter_upwards [eventually_tenthRoot (eventually_ge_atTop 2)]
  rintro n ⟨hK, lower, upper⟩ f shallow
  generalize tenthRoot n = K at *
  have K_le : K ≤ n := (Nat.le_self_pow (by omega) K).trans lower
  have log_le : logb 2 n ≤ (22 * Nat.log 2 K : ℕ) := by
    have pos := Nat.log_pos (b := 2) (by omega) hK
    have : n ≤ 2 ^ (22 * Nat.log 2 K) := upper.trans <|
      (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (b := 2) (by omega) K).le 11).trans <| by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
    exact (logb_le_iff_le_pow one_lt_two (Nat.cast_pos.2 (by omega))).2 (by exact_mod_cast this)
  have depth : f ∈ ofDepth (⌈d⌉₊ * 22 * Nat.log 2 K) := shallow.mem <| by
    rw [mul_assoc, Nat.cast_mul]
    exact mul_le_mul (Nat.le_ceil d) log_le (logb_natCast_nonneg one_le_two n) (Nat.cast_nonneg _)
  obtain ⟨S, layers, computes⟩ := exists_layers (B := n ^ (⌈d⌉₊ * 22)) (Nat.pow_log_le_self 2 (x := K) (by omega))
    (.singleton Nat.one_pos depth) (by simpa using Nat.pow_le_pow_left K_le _)
  exact ⟨S, layers, computes rfl⟩

/-- Renaming the variables keeps a function layered. -/
theorem IsLayered.rename (h : IsLayered r B K f) (name : X → X') (le : B ≤ B') :
    IsLayered r B' K fun x => f (x ∘ name) := by
  classical
  let pull : BoolFun X →ₗ[𝔽₂] BoolFun X' := LinearMap.funLeft 𝔽₂ 𝔽₂ (· ∘ name)
  have onAffine {S S'} (h : ∀ f ∈ S, pull f ∈ S') : affine S ≤ (affine S').comap pull :=
    affine_le.2 ⟨one_mem_affine (S := S'), fun f hf => subset_affine (h f hf)⟩
  obtain ⟨S, layers, output⟩ := h
  suffices ∃ S', HasLayers B' K r S' ∧ ∀ f ∈ S, pull f ∈ S' from this.imp fun S' h => ⟨h.1, onAffine h.2 output⟩
  clear output
  induction layers with
  | inputs => exact ⟨_, .inputs, by rintro _ ⟨i, rfl⟩; exact ⟨name i, rfl⟩⟩
  | layer top _ few areGates ih =>
    obtain ⟨S', layers, maps⟩ := ih
    refine ⟨_, layers.layer (top.image pull) (Finset.card_image_le.trans (few.trans le)) fun g hg => ?_,
      fun f hf => hf.imp (maps f) (Finset.mem_image_of_mem pull)⟩
    obtain ⟨g, onTop, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨φ, arg, isAffine, eq⟩ := areGates g onTop
    exact ⟨φ, fun k => pull (arg k), fun k => onAffine maps (isAffine k), fun x => eq _⟩

/-- A layered function of `n` bits, in the form in which Theorem 6.3 takes it: with an empty second input. -/
theorem IsLayered.atScale {n A : ℕ} {f : BoolFun (Fin n)} (h : IsLayered r (n ^ A) K f) (upper : n ≤ K ^ 11)
    (K_pos : 0 < K) : IsLayered r (K ^ (11 * A + 11)) K fun z : Fin n ⊕ Fin 0 → 𝔽₂ => f (z ∘ .inl) :=
  h.rename _ ((Nat.pow_le_pow_left upper A).trans (pow_mul K 11 A ▸ Nat.pow_le_pow_right K_pos (by omega)))

end SumsOfProducts
