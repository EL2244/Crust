import Mathlib

/-!
# Free products of cyclic groups

A basis of a free product of cyclic groups is built up one letter at a time. A *letter* is an element together with its
order, which is `0` if it is infinite. It is *independent* of a subgroup if any homomorphism can be left as it is on the
subgroup and given any value of a suitable order on the letter. With this definition it is immediate that Nielsen
transformations take bases to bases: we may invert a letter, conjugate it by the others, and multiply it by them if it
has infinite order.
-/

noncomputable section

namespace MappingClasses

open Subgroup

namespace Moves

variable {G H : Type} [Group G] [Group H] {K : Subgroup G} {s t u v : G} {k n : ℕ}

/-- The subgroup that `K` and `t` generate. -/
def adjoin (K : Subgroup G) (t : G) : Subgroup G := K ⊔ zpowers t

@[simp] theorem adjoin_le {N : Subgroup G} : adjoin K t ≤ N ↔ K ≤ N ∧ t ∈ N := by rw [adjoin, sup_le_iff, zpowers_le]

theorem le_adjoin : K ≤ adjoin K t := (adjoin_le.1 le_rfl).1

theorem mem_adjoin : t ∈ adjoin K t := (adjoin_le.1 le_rfl).2

theorem adjoin_mul_mul (hu : u ∈ K) (hv : v ∈ K) : adjoin K (u * t * v) = adjoin K t :=
  eq_of_forall_ge_iff fun N => by
    simpa using fun le : K ≤ N => (N.mul_mem_cancel_right (le hv)).trans (N.mul_mem_cancel_left (le hu))

/-- The letter `t`, of order `n`, is independent of `K`. -/
structure Independent (K : Subgroup G) (t : G) (n : ℕ) : Prop where
  pow_eq_one : t ^ n = 1
  change : ∀ (H : Type) [Group H] (f : G →* H) (h : H), h ^ n = 1 → ∃ f' : G →* H, f' t = h ∧ ∀ g ∈ K, f' g = f g

theorem independent_one : Independent K 1 1 := ⟨by simp, fun _ _ f h eq => ⟨f, by simpa using eq.symm, fun _ _ => rfl⟩⟩

theorem eqOn_adjoin {f f' : G →* H} (hK : ∀ g ∈ K, f' g = f g) (ht : f' t = f t) : ∀ g ∈ adjoin K t, f' g = f g :=
  fun _ hg => (adjoin_le (N := f'.eqLocus f)).2 ⟨hK, ht⟩ hg

namespace Independent

theorem mul_mul (ht : Independent K t 0) (hu : u ∈ K) (hv : v ∈ K) : Independent K (u * t * v) 0 :=
  ⟨pow_zero _, fun H _ f h _ =>
    let ⟨f', eq, same⟩ := ht.change H f ((f u)⁻¹ * h * (f v)⁻¹) (pow_zero _)
    ⟨f', by simp [eq, same u hu, same v hv, mul_assoc], same⟩⟩

theorem conj (ht : Independent K t n) (hu : u ∈ K) : Independent K (u * t * u⁻¹) n :=
  ⟨by simp [conj_pow, ht.pow_eq_one], fun H _ f h pow =>
    let ⟨f', eq, same⟩ := ht.change H f ((f u)⁻¹ * h * (f u)⁻¹⁻¹) (by rw [conj_pow]; simp [pow])
    ⟨f', by simp [eq, same u hu, mul_assoc], same⟩⟩

theorem inv (ht : Independent K t n) : Independent K t⁻¹ n :=
  ⟨by simp [ht.pow_eq_one], fun H _ f h pow =>
    let ⟨f', eq, same⟩ := ht.change H f h⁻¹ (by simp [pow])
    ⟨f', by simp [eq], same⟩⟩

/-- Two letters can be adjoined in either order: change the first, and then restore the second. -/
theorem swap (hs : Independent K s k) (ht : Independent (adjoin K s) t n) :
    Independent K t n ∧ Independent (adjoin K t) s k := by
  refine ⟨⟨ht.pow_eq_one, fun H _ f h pow => ?_⟩, hs.pow_eq_one, fun H _ f h pow => ?_⟩
  · obtain ⟨f', eq, same⟩ := ht.change H f h pow
    exact ⟨f', eq, fun g hg => same g (le_adjoin hg)⟩
  · obtain ⟨f₁, eq₁, same₁⟩ := hs.change H f h pow
    obtain ⟨f₂, eq₂, same₂⟩ := ht.change H f₁ (f t) (by rw [← map_pow, ht.pow_eq_one, map_one])
    exact ⟨f₂, (same₂ s mem_adjoin).trans eq₁,
      eqOn_adjoin (fun g hg => (same₂ g (le_adjoin hg)).trans (same₁ g hg)) eq₂⟩

end Independent

/-- The subgroup that a list of letters generates. -/
def span : List (G × ℕ) → Subgroup G
  | [] => ⊥
  | p :: B => adjoin (span B) p.1

variable {B B' : List (G × ℕ)}

theorem span_le {N : Subgroup G} : span B ≤ N ↔ ∀ p ∈ B, p.1 ∈ N := by
  induction B with
  | nil => simp [span]
  | cons p B ih => rw [span, adjoin_le, ih, List.forall_mem_cons, and_comm]

theorem mem_span {p : G × ℕ} (h : p ∈ B) : p.1 ∈ span B := span_le.1 le_rfl p h

/-- `K` is the free product of the cyclic groups of the letters, and a retract of `G`. -/
def IsBasis (K : Subgroup G) : List (G × ℕ) → Prop
  | [] => K = ⊥
  | p :: B => ∃ K₀, IsBasis K₀ B ∧ Independent K₀ p.1 p.2 ∧ K = adjoin K₀ p.1

namespace IsBasis

theorem eq_span (h : IsBasis K B) : K = span B := by
  induction B generalizing K with
  | nil => exact h
  | cons p B ih =>
    obtain ⟨K₀, h, -, rfl⟩ := h
    rw [span, ih h]

theorem cons (h : IsBasis K B) (ht : Independent K t n) : IsBasis (adjoin K t) ((t, n) :: B) := ⟨K, h, ht, rfl⟩

theorem perm (h : IsBasis K B) (perm : B.Perm B') : IsBasis K B' := by
  induction perm generalizing K with
  | nil => exact h
  | cons p _ ih => exact h.imp fun _ => And.imp_left ih
  | swap p q B =>
    obtain ⟨_, ⟨K₀, h, hp, rfl⟩, hq, rfl⟩ := h
    exact ⟨_, h.cons (hp.swap hq).1, (hp.swap hq).2, sup_right_comm ..⟩
  | trans _ _ ih ih' => exact ih' (ih h)

/-- A free letter may be multiplied on both sides by words in the others. -/
theorem mul_mul (h : IsBasis K ((t, 0) :: B)) (hu : u ∈ span B) (hv : v ∈ span B) :
    IsBasis K ((u * t * v, 0) :: B) := by
  obtain ⟨K₀, h, ht, rfl⟩ := h
  rw [← h.eq_span] at hu hv
  exact ⟨K₀, h, ht.mul_mul hu hv, (adjoin_mul_mul hu hv).symm⟩

/-- Any letter may be conjugated by a word in the others. -/
theorem conj (h : IsBasis K ((t, n) :: B)) (hu : u ∈ span B) : IsBasis K ((u * t * u⁻¹, n) :: B) := by
  obtain ⟨K₀, h, ht, rfl⟩ := h
  rw [← h.eq_span] at hu
  exact ⟨K₀, h, ht.conj hu, (adjoin_mul_mul hu (inv_mem hu)).symm⟩

theorem inv (h : IsBasis K ((t, n) :: B)) : IsBasis K ((t⁻¹, n) :: B) := by
  obtain ⟨K₀, h, ht, rfl⟩ := h
  exact ⟨K₀, h, ht.inv, by simp only [adjoin, zpowers_inv]⟩

theorem one_cons_iff : IsBasis K ((1, 1) :: B) ↔ IsBasis K B := by
  simp [IsBasis, independent_one, adjoin, zpowers_one_eq_bot]

theorem exists_apply_eq (h : IsBasis K B) (mem : (t, 0) ∈ B) (y : H) : ∃ f : G →* H, f t = y := by
  classical
  obtain ⟨_, -, ht, -⟩ := h.perm (List.perm_cons_erase mem)
  exact (ht.change H 1 y (pow_zero y)).imp fun _ => And.left

theorem induction (h : IsBasis ⊤ B) (N : Subgroup G) (letters : ∀ p ∈ B, p.1 ∈ N) (g : G) : g ∈ N :=
  span_le.2 letters (h.eq_span ▸ mem_top g)

/-- The letters can be sent to any elements of the right orders. -/
theorem exists_hom {ι : Type} {l : List ι} {letter : ι → G × ℕ} (h : IsBasis K (l.map letter)) (image : ι → H)
    (pow : ∀ i ∈ l, image i ^ (letter i).2 = 1) : ∃ f : G →* H, ∀ i ∈ l, f (letter i).1 = image i := by
  induction l generalizing K with
  | nil => exact ⟨1, by simp⟩
  | cons i l ih =>
    obtain ⟨K₀, h, hi, -⟩ := h
    rw [List.forall_mem_cons] at pow
    obtain ⟨f, hf⟩ := ih h pow.2
    obtain ⟨f', eq, same⟩ := hi.change H f _ pow.1
    exact ⟨f', List.forall_mem_cons.2
      ⟨eq, fun j hj => (same _ (h.eq_span ▸ mem_span (List.mem_map_of_mem hj))).trans (hf j hj)⟩⟩

end IsBasis

end Moves

end MappingClasses
