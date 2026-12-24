import LogDepthKeys.Circuits.Depth

/-!
# Affine functions of what has been heard

Every bit that a party sends is an affine function of earlier bits of the transcript. The coefficients depend only on
the party's coins, so they can be prepared before the conversation starts. What remains to be done in turn is one sum.
-/

noncomputable section

namespace LogDepthKeys

open Complexity Finset

variable {X X' ι : Type} {coins S : Set (X → F2)} {D D' k k' : ℕ} {f g : X → F2}

/-- `f` is an affine function of at most `2 ^ k` quantities in `S`, with coefficients of depth `D` in the coins. -/
def AffineIn (coins : Set (X → F2)) (D : ℕ) (S : Set (X → F2)) (k : ℕ) (f : X → F2) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (α s : ι → X → F2) (β : X → F2), Fintype.card ι ≤ 2 ^ k ∧
    (∀ i, HasDepth coins D (α i)) ∧ HasDepth coins D β ∧ (∀ i, s i ∈ S) ∧ ∀ x, f x = ∑ i, α i x * s i x + β x

namespace AffineIn

theorem congr (h : AffineIn coins D S k f) (e : ∀ x, g x = f x) : AffineIn coins D S k g := (funext e : g = f) ▸ h

theorem mono (h : AffineIn coins D S k f) (hD : D ≤ D') (hk : k ≤ k') : AffineIn coins D' S k' f :=
  let ⟨ι, _, α, s, β, few, hα, hβ, rest⟩ := h
  ⟨ι, _, α, s, β, few.trans (Nat.pow_le_pow_right two_pos hk), fun i => (hα i).mono hD, hβ.mono hD, rest⟩

/-- A change of the state. -/
theorem comap {coins' S' : Set (X' → F2)} (h : AffineIn coins D S k f) (π : X' → X)
    (hcoins : ∀ w ∈ coins, (fun x => w (π x)) ∈ coins') (hS : ∀ w ∈ S, (fun x => w (π x)) ∈ S') :
    AffineIn coins' D S' k fun x => f (π x) :=
  let ⟨ι, _, _, _, _, few, hα, hβ, hs, e⟩ := h
  ⟨ι, _, _, _, _, few, fun i => (hα i).comap π hcoins, hβ.comap π hcoins, fun i => hS _ (hs i), fun x => e (π x)⟩

theorem of_hasDepth (h : HasDepth coins D f) : AffineIn coins D S k f :=
  ⟨Empty, inferInstance, nofun, nofun, f, by simp, nofun, h, nofun, by simp⟩

/-- A sum of labels, some of which may be labels of the party's own values. -/
theorem sum_labels [Fintype ι] {α s β : ι → X → F2} (few : Fintype.card ι ≤ 2 ^ k) (hα : ∀ i, HasDepth coins D (α i))
    (hβ : ∀ i, HasDepth coins D (β i)) (hs : ∀ i, HasDepth coins D (s i) ∨ s i ∈ S) :
    AffineIn coins (D + 2 + k) S k fun x => ∑ i, (α i x * s i x + β i x) := by
  classical
  refine ⟨{i // s i ∈ S}, inferInstance, (α ·), (s ·), fun x => ∑ i, ((if s i ∈ S then 0 else α i x * s i x) + β i x),
    (Fintype.card_subtype_le _).trans few, fun i => (hα i).mono (by omega),
    .sum_univ few fun i => .add ?_ ((hβ i).mono D.le_succ), Subtype.prop, fun x => ?_⟩
  · split_ifs with h
    exacts [.const 0, (hα i).mul ((hs i).resolve_right h)]
  · rw [← sum_subtype {i | s i ∈ S} (by simp) fun i => α i x * s i x, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring

/-- Once the coefficients are prepared, the depth is that of the sum. -/
theorem hasDepth (h : AffineIn coins D S k f) : HasDepth ({g | HasDepth coins D g} ∪ S) (k + 2) f := by
  obtain ⟨ι, _, α, s, β, few, hα, hβ, hs, e⟩ := h
  have term (i) : HasDepth ({g | HasDepth coins D g} ∪ S) 1 fun x => α i x * s i x :=
    .mul (.input (.inl (hα i))) (.input (.inr (hs i)))
  exact (((HasDepth.sum_univ few term).add (.input (.inl hβ))).mono (by omega)).congr e

/-- Collecting the terms gives one coefficient for each bit of the transcript. -/
theorem exists_row [Fintype ι] {t : X → ι → F2} {I : ι → Prop} [DecidablePred I]
    (h : AffineIn coins D ((fun i x => t x i) '' {i | I i}) k f) :
    ∃ (row : X → ι → F2) (β : X → F2), (∀ i, HasDepth coins (D + k) (row · i)) ∧ HasDepth coins D β ∧
      ∀ x, f x = row x ⬝ᵥ (fun i => if I i then t x i else 0) + β x := by
  classical
  obtain ⟨κ, _, α, s, β, few, hα, hβ, hs, e⟩ := h
  choose source heard same using hs
  refine ⟨fun x i => ∑ j, (if source j = i then 1 else 0) * α j x, β,
    fun i => .sum_univ few fun j => (hα j).const_mul _, hβ, fun x => ?_⟩
  simp only [e, dotProduct, sum_mul]
  rw [sum_comm]
  refine congrArg (· + β x) (sum_congr rfl fun j _ => ?_)
  rw [sum_eq_single (source j) (fun i _ hi => by simp [hi.symm]) (by simp), ite_eq_left rfl,
    ite_eq_left (show I (source j) from heard j), ← same, one_mul]

end AffineIn

end LogDepthKeys
