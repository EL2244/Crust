import LpnToLwe.Matching.Moves

/-!
# A bilinear map increases the dimension

The derivations of Lemma 16.4. Let `f` be a bilinear map from `U × U` to `Lᵀ` in which each single coordinate can be
moved along the quadric. Derivations in `U` let us change its two arguments, and one more move then sets that coordinate
to any value. So any vector of `Lᵀ` can be derived, one coordinate at a time.
-/

noncomputable section
namespace LpnToLwe.Matching
open Finset

variable {K L U : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup U] [Module K U] {T N : ℕ}

variable (K L U T) in
/-- `T` bilinear maps, each of which has its own arguments at which it is `u₁ v₁ - u₂ v₂` and the others vanish. -/
structure Quadrics where
  f : Fin T → U →ₗ[K] U →ₗ[K] L
  (left right : Fin T → L × L →ₗ[K] U)
  own : ∀ i i' u v, f i' (left i u) (right i v) = if i' = i then u.1 * v.1 - u.2 * v.2 else 0

namespace Quadrics
variable (B : Quadrics K L U T)

/-- The paper's `Fₖ`: the first `k` of the maps, followed by zeros. -/
def upTo (k : ℕ) : U →ₗ[K] U →ₗ[K] Fin T → L := by
  refine .mk₂ K (fun g h i => if i.val < k then B.f i g h else 0) ?_ ?_ ?_ ?_ <;>
    exact fun _ _ _ => funext fun i => by by_cases h : i.val < k <;> simp [h]

theorem upTo_apply (k : ℕ) (g h : U) (i : Fin T) : B.upTo k g h i = if i.val < k then B.f i g h else 0 := rfl

/-- The linear part of the move that sets coordinate `i`. -/
def move (i : Fin T) (g h : U) : Ambient L →ₗ[K] Fin T → L :=
  ((B.upTo (i + 1)).flip h ∘ₗ B.left i).coprod ((B.upTo (i + 1) g ∘ₗ B.right i).coprod (.single K (fun _ => L) i))

theorem move_apply (i : Fin T) (g h : U) (w : Ambient L) : B.move i g h w =
    B.upTo (i + 1) (B.left i w.1) h + (B.upTo (i + 1) g (B.right i w.2.1) + Pi.single i w.2.2) := rfl

/-- Equation (16.1). -/
theorem move_quadric (i : Fin T) (g h : U) (u v : L × L) :
    B.upTo (i + 1) g h + B.move i g h (quadric u v) = B.upTo (i + 1) (g + B.left i u) (h + B.right i v) := by
  have : B.upTo (i + 1) (B.left i u) (B.right i v) = Pi.single i (u.1 * v.1 - u.2 * v.2) :=
    funext fun i' => by by_cases same : i' = i <;> simp [upTo_apply, B.own, same]
  simp only [move_apply, quadric, map_add, LinearMap.add_apply, this]
  abel

/-- The vector `a` with its first `k` entries replaced by zeros. -/
def tail (k : ℕ) (a : Fin T → L) (i : Fin T) : L := if i.val < k then 0 else a i

/-- The vectors that agree with `a` from coordinate `k` on, and before it with a value of the map on `A × A`. -/
def partly (A : Finset U) (a : Fin T → L) (k : ℕ) : Set (Fin T → L) :=
  {b | ∃ g ∈ A, ∃ h ∈ A, tail k a + B.upTo k g h = b}

/-- One more coordinate, in three parts: change the second argument, change the first, and leave the quadric. -/
theorem derives_partly [Fintype L] {A : Finset U} {A' : Set (Fin T → L)} (pos : 0 < N)
    (derives : ∀ g : U, Derives K L A A N {g}) (i : Fin T) (a : Fin T → L)
    (values : ∀ g ∈ A, ∀ h ∈ A, ∀ v, B.upTo (i + 1) g (h + B.right i v) ∈ A')
    (moves : ∀ g ∈ A, ∀ h ∈ A, ∀ w, B.move i g h w ∈ A') :
    Derives K L A' (B.partly A a (i + 1)) (3 * (#(A ×ˢ A ×ˢ (univ : Finset (Ambient L))) * N)) (B.partly A a i) := by
  set s := A ×ˢ A ×ˢ (univ : Finset (Ambient L))
  have mem {g h w} : (g, h, w) ∈ s ↔ g ∈ A ∧ h ∈ A := by simp [s]
  let b := tail (i + 1) a
  let F := B.upTo (i + 1)
  let second (p : U × U × Ambient L) := b + F p.1 (p.2.1 + B.right i p.2.2.2.1)
  let both (p : U × U × Ambient L) := b + F (p.1 + B.left i p.2.2.1) (p.2.1 + B.right i p.2.2.2.1)
  let goal (p : U × U × Ambient L) := tail i a + B.upTo i p.1 p.2.1
  have one : Derives K L A' (B.partly A a (i + 1)) (#s * N) (second '' s) := .all s _ fun (g, h, w) hp => by
    refine (derives (h + B.right i w.2.1)).carry b (F g) (fun h' hh' => ?_) (fun h' hh' => ?_) rfl
    exacts [by simpa using values g (mem.1 hp).1 h' hh' 0, ⟨g, (mem.1 hp).1, h', hh', rfl⟩]
  have two : Derives K L A' (second '' s) (#s * N) (both '' s) := .all s _ fun (g, h, w) hp => by
    refine (derives (g + B.left i w.1)).carry b (F.flip (h + B.right i w.2.1)) (fun g' hg' => ?_) (fun g' hg' => ?_) rfl
    exacts [values g' hg' h (mem.1 hp).2 _, ⟨(g', h, w), mem.2 ⟨hg', (mem.1 hp).2⟩, rfl⟩]
  have three : Derives K L A' (both '' s) (#s * N) (goal '' s) := .all s _ fun (g, h, w) hp => by
    rw [← Nat.sub_add_cancel pos]
    refine .move (b + F g h) (B.move i g h) (moves g (mem.1 hp).1 h (mem.1 hp).2)
      (fun u v => ⟨(g, h, u, v, 0), mem.2 (mem.1 hp), by rw [add_assoc, move_quadric]⟩)
      (.done (Set.singleton_subset_iff.2 (.inr ⟨(0, 0, a i - B.f i g h), funext fun i' => ?_⟩)))
    by_cases same : i' = i
    · simp [goal, b, F, tail, upTo_apply, move_apply, same]
    · have : i'.val < i + 1 ↔ i'.val < i := by omega
      simp only [goal, b, F, tail, upTo_apply, move_apply, Pi.add_apply, this]
      simp [same]
  exact ((one.trans two).trans three).mono subset_rfl (by omega)
    fun _ ⟨g, hg, h, hh, eq⟩ => .inr ⟨(g, h, 0), mem.2 ⟨hg, hh⟩, eq⟩

include B in
/-- The new set consists of the values and the moves that these derivations use. -/
theorem derivable [Fintype L] (hT : 0 < T) (small : Derivable K L U N) :
    Derivable K L (Fin T → L) (3 * T * Fintype.card L ^ 5 * N ^ 3) := by
  classical
  obtain ⟨A, ⟨g₀, hg₀⟩, card, derives⟩ := small
  have pos : 0 < N := (card_pos.2 ⟨g₀, hg₀⟩).trans_le card
  set s := A ×ˢ A ×ˢ (univ : Finset (Ambient L))
  let A' := (univ ×ˢ s).image (fun (i, g, h, w) => B.upTo (Fin.val i + 1) g (h + B.right i w.1)) ∪
    (univ ×ˢ s).image fun (i, g, h, w) => B.move i g h w
  have values (i : Fin T) (g) (hg : g ∈ A) (h) (hh : h ∈ A) (v) : B.upTo (i + 1) g (h + B.right i v) ∈ A' :=
    mem_union_left _ (mem_image.2 ⟨(i, g, h, v, 0), by simp [s, hg, hh], rfl⟩)
  have moves (i g) (hg : g ∈ A) (h) (hh : h ∈ A) (w) : B.move i g h w ∈ A' :=
    mem_union_right _ (mem_image.2 ⟨(i, g, h, w), by simp [s, hg, hh], rfl⟩)
  have chain (a k) (hk : k ≤ T) : Derives K L A' (B.partly A a k) (k * (3 * (#s * N))) {a} := by
    induction k with
    | zero => exact .done (Set.singleton_subset_iff.2 ⟨g₀, hg₀, g₀, hg₀, by ext; simp [tail, upTo_apply]⟩)
    | succ k ih =>
      rw [Nat.succ_mul k]
      exact (B.derives_partly pos derives ⟨k, hk⟩ a (values _) (moves _)).trans (ih (by omega))
  refine Derivable.le (N := T * (3 * (#s * N))) ⟨A', ⟨_, moves ⟨0, hT⟩ g₀ hg₀ g₀ hg₀ 0⟩, ?_,
    fun a => (chain a T le_rfl).mono ?_ le_rfl Set.subset_union_right⟩ ?_
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_product univ, card_univ, Fintype.card_fin, ← mul_add]
    exact Nat.mul_le_mul_left _ (by have := Nat.le_mul_of_pos_right #s pos; omega)
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    simpa [show tail T a = 0 from funext fun i => ite_eq_left i.2, Nat.sub_add_cancel hT]
      using values ⟨T - 1, by omega⟩ g hg h hh 0
  · rw [card_product, card_product, card_univ, card_ambient]
    calc _ ≤ T * (3 * (N * (N * Fintype.card L ^ 5) * N)) := by gcongr
      _ = _ := by ring

end Quadrics
end LpnToLwe.Matching
