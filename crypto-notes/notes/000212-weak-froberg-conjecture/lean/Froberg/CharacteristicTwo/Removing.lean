import Froberg.CharacteristicTwo.SquareZeroTuples
import Froberg.Quadrics.ProductRule
/-!
# Removing a variable and a matrix (Section 7.1)

Each summand of the derivative has lost a variable. Instead of giving it back, we regard the derivative as a free
module over a ring with one variable fewer. By combining neighbours into Aₗ₋₁ ⊗ t^d + Aₗ ⊗ 1 we make it lose a matrix as
well. Modulo these maps, Aₗ b ⊗ tᵃ depends only on dl + a, and it vanishes when b lies in the image of any Aₖ.
-/
noncomputable section
namespace Froberg
open Module Submodule Polynomial
open scoped TensorProduct

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] {G : ℕ → Submodule F M} {n m d : ℕ}

/-! ## Step 1: a square-zero tuple over Rₙ -/

/-- The maps xⱼ + xₙ₊₁ still generate the module. On an element that xⱼ annihilates, xⱼ + xₙ₊₁ acts as xₙ₊₁. -/
theorem IsModuleModSquares.dropVariable [CharP F 2] {x : Fin (n + 1) → End F M} (hx : IsModuleModSquares G x)
    (split : IsSplit G x) : IsModuleModSquares G fun j : Fin n => x j.castSucc + x (Fin.last n) where
  raises _ := (hx.raises _).add (hx.raises _)
  commute _ _ := .add_left (.add_right (hx.commute _ _) (hx.commute _ _)) (.add_right (hx.commute _ _) (hx.commute _ _))
  mul_self _ := add_mul_self_eq_zero F (hx.commute _ _) (hx.mul_self _) (hx.mul_self _)
  spans e E h := by
    have last : G e ≤ E.comap (x (Fin.last n)) := split e _ fun j b hb killed => by
      cases j using Fin.lastCases with
      | last => simp [killed]
      | cast j => simpa [killed] using h j b hb
    refine hx.spans e E fun j b hb => ?_
    cases j using Fin.lastCases with
    | last => exact last hb
    | cast j => exact (E.add_mem_iff_left (last hb)).1 (h j b hb)

/-- The maps Aₗ₋₁ ⊗ t^d + Aₗ ⊗ 1 on the derivative. -/
def neighbours (A : Fin (m + 1) → End F M) (d : ℕ) (l : Fin m) : End F (M ⊗[F] F[X]) :=
  tensorMap (A l.castSucc) (X ^ d) + tensorMap (A l.succ) 1

variable {A : Fin (m + 1) → End F M}

theorem neighbours_raises (raises : ∀ l, Raises G (A l) d) (l : Fin m) : Raises (derived G) (neighbours A d l) d :=
  ((raises _).tensorMap (by simp)).add ((raises _).tensorMap (by simp))

theorem neighbours_commute_tensorMap {B : End F M} (h : ∀ l, Commute (A l) B) (l : Fin m) (q : F[X]) :
    Commute (neighbours A d l) (tensorMap B q) :=
  (commute_tensorMap (h _) _ _).add_left (commute_tensorMap (h _) _ _)

theorem neighbours_commute (comm : ∀ l k, Commute (A l) (A k)) (l k : Fin m) :
    Commute (neighbours A d l) (neighbours A d k) :=
  (neighbours_commute_tensorMap (comm · _) l _).add_right (neighbours_commute_tensorMap (comm · _) l _)

theorem neighbours_mul_self [CharP F 2] (comm : ∀ l k, Commute (A l) (A k)) (square : ∀ l, A l * A l = 0) (l : Fin m) :
    neighbours A d l * neighbours A d l = 0 :=
  add_mul_self_eq_zero F (commute_tensorMap (comm _ _) _ _) (by rw [tensorMap_mul, square, tensorMap_zero])
    (by rw [tensorMap_mul, square, tensorMap_zero])

/-! ## Steps 2 and 3: the cokernel -/

section
variable {e : ℕ} {E : Submodule F (M ⊗[F] F[X])} (hE : images (derived G) (neighbours A d) (fun _ => d) e ≤ E)
include hE

/-- **Congruence (7.2).** Modulo the new maps, Aₗ₋₁ b ⊗ t^(a+d) may be exchanged for Aₗ b ⊗ tᵃ. -/
theorem shift_iff {c a : ℕ} {b : M} (hb : b ∈ G c) (he : c + d = e + 1) (ha : a < c) (l : Fin m) :
    A l.castSucc b ⊗ₜ (X ^ (a + d)) ∈ E ↔ A l.succ b ⊗ₜ (X ^ a) ∈ E := by
  have sum := hE (apply_tmul_mem_images (d := fun _ => d) (neighbours A d) l hb (X_pow_mem_degreeLT ha) he)
  rw [neighbours, LinearMap.add_apply, tensorMap_tmul, tensorMap_tmul, one_mul, ← pow_add, add_comm d a] at sum
  exact ⟨fun h => (E.add_mem_iff_right h).1 sum, fun h => (E.add_mem_iff_left h).1 sum⟩

/-- Step 2: by such exchanges, Aₗ b ⊗ tᵃ can be brought to one of the dm + e + 1 positions with l = m or a < d. -/
theorem tmul_mem_of_positions {c : ℕ} {b : M} (hb : b ∈ G c) (he : c + d = e + 1)
    (last : ∀ a < e + 1, A (Fin.last m) b ⊗ₜ (X ^ a) ∈ E)
    (low : ∀ l : Fin m, ∀ a < d, A l.castSucc b ⊗ₜ (X ^ a) ∈ E) (l : Fin (m + 1)) :
    ∀ a < e + 1, A l b ⊗ₜ (X ^ a) ∈ E := by
  induction l using Fin.reverseInduction with
  | last => exact last
  | cast l ih =>
    intro a ha
    obtain lt | le := lt_or_ge a d
    · exact low l a lt
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' le
      exact (shift_iff hE hb he (by omega) l).2 (ih a (by omega))

/-- Step 3: in Aₗ Aₖ b ⊗ tᵃ, the exchanges can move l and k towards each other until they meet, and Aₗ² = 0. -/
theorem tmul_twice_mem (raises : ∀ l, Raises G (A l) d) (comm : ∀ l k, Commute (A l) (A k))
    (square : ∀ l, A l * A l = 0) {c : ℕ} {b : M} (hb : b ∈ G c) (he : c + d + d = e + 1) (l k : Fin (m + 1)) {a : ℕ}
    (ha : a < e + 1) : A l (A k b) ⊗ₜ (X ^ a) ∈ E := by
  have ordered (gap : ℕ) : ∀ l k : Fin (m + 1), k.1 = l.1 + gap → ∀ a < e + 1, A l (A k b) ⊗ₜ (X ^ a) ∈ E := by
    induction gap with
    | zero =>
      intro l k h a _
      rw [show k = l from Fin.ext h, ← End.mul_apply, square]
      simp
    | succ gap ih =>
      intro l k h a ha
      obtain ⟨l, rfl⟩ : ∃ l' : Fin m, l = l'.castSucc := ⟨⟨l, by omega⟩, rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k' : Fin m, k = k'.succ := ⟨⟨k - 1, by omega⟩, Fin.ext (show k.1 = k.1 - 1 + 1 by omega)⟩
      change k.1 + 1 = l.1 + (gap + 1) at h
      obtain lt | le := lt_or_ge a d
      · have := ih l.castSucc k.castSucc (show k.1 = l.1 + gap by omega) (a + d) (by omega)
        rw [(comm l.castSucc _).apply_comm] at this ⊢
        exact (shift_iff hE (raises _ c b hb) he (by omega) k).1 this
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' le
        exact (shift_iff hE (raises _ c b hb) he (by omega) l).2
          (ih l.succ k.succ (show k.1 + 1 = l.1 + 1 + gap by omega) a (by omega))
  obtain le | le := Nat.le_total l k
  · exact ordered (k - l) l k (by omega) a ha
  · exact (comm k l).apply_comm b ▸ ordered (l - k) k l (by omega) a ha
end

/-- Beyond e + 1 copies of the old cokernel in degree e + 1, the new cokernel is spanned by the images of dm + e + 1
maps, each of which factors through the old cokernel in degree e + 1 - d. -/
theorem cokerDim_neighbours_le [∀ e, FiniteDimensional F (G e)] (raises : ∀ l, Raises G (A l) d)
    (comm : ∀ l k, Commute (A l) (A k)) (square : ∀ l, A l * A l = 0) (e : ℕ) :
    cokerDim (derived G) (neighbours A d) (fun _ => d) e ≤ (e + 1) * cokerDim G A (fun _ => d) (e + 1) +
      if d ≤ e + 1 then (d * m + (e + 1)) * cokerDim G A (fun _ => d) (e + 1 - d) else 0 := by
  refine (cokerDim_derived_le raises _ _ e).trans (Nat.add_le_add_left ?_ _)
  split_ifs with h
  · let θ (l : Fin (m + 1)) (a : ℕ) : M →ₗ[F] M ⊗[F] F[X] := tensorWith (X ^ a) ∘ₗ A l
    have factors (l) {a v} (ha : a < e + 1) (hv : v ∈ images G A (fun _ => d) (e + 1 - d)) :
        θ l a v ∈ images (derived G) (neighbours A d) (fun _ => d) e :=
      map_mem_of_mem_images _ hv fun k c (he : c + d = _) b hb =>
        tmul_twice_mem le_rfl raises comm square hb (by omega) l k ha
    refine (dimModulo_le_sum (Finset.univ : Finset (Fin m × Fin d ⊕ Fin (e + 1)))
      (Sum.elim (fun c => θ c.1.castSucc c.2) fun a => θ (Fin.last m) a) (fun _ => G (e + 1 - d))
      (fun _ => images G A (fun _ => d) (e + 1 - d)) ?_ ?_).trans_eq ?_
    · rintro (⟨l, a⟩ | a) - v - hv
      exacts [factors _ (by have := a.2; dsimp only; omega) hv, factors _ a.2 hv]
    · refine fun E hE reached => polys_le fun g hg v hv =>
        map_mem_of_mem_images (tensorWith g) hv fun l c (he : c + d = _) b hb => ?_
      have hb' : b ∈ G (e + 1 - d) := by rwa [← he, Nat.add_sub_cancel]
      exact tmul_mem_of_powers hg (tmul_mem_of_positions hE hb he
        (fun a ha => reached (.inr ⟨a, ha⟩) (Finset.mem_univ _) b hb')
        (fun l a ha => reached (.inl (l, ⟨a, ha⟩)) (Finset.mem_univ _) b hb') l)
    · rw [Finset.sum_const, Finset.card_univ]
      simp [cokerDim, mul_comm m d]
  · refine (dimModulo_le_of_le_sup (U := ⊥) (polys_le fun g _ v hv => ?_)).trans_eq (finrank_bot F _)
    exact map_mem_of_mem_images (tensorWith g) hv fun _ c (he : c + d = _) => by omega

end Froberg
