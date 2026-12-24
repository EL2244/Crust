import ThreeXors.Background.Library
import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.CopyAndOpen.WindowsOfCopies
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # Composing digests

Digests (Definition 17.13) for arbitrary index sets (`FMT`). One list is its own digest, and digests survive padding and
renaming. Two digests compose by treating the first digests of many groups as the lists of the second (`FMT.comp`,
Lemma 17.15). -/

open scoped Classical

noncomputable section
namespace Pke.LookupMatrices
open Finset Function

/-- There is a digest (Definition 17.13), as in `FMerge` but with arbitrary index sets. The lists are indexed by `A` and
their bits by `I`, the blocks by `T` and their bits by `J`, and the bits of the digest by `M`. The referee's
coefficients are indexed by `C`, and those of each player by `D`. -/
def FMT (A I T J M C D : Type) [Fintype T] [Fintype C] [Fintype D] : Prop :=
  ∃ (ζ : (A → I → F2) → (T → J → F2) → M → F2) (c : C → (A → I → F2) → (T → J → F2) → F2)
      (d : T → D → (J → F2) → F2),
    ∀ (a : A) (Φ : (I → F2) → (T → J → F2) → F2),
      ∃ (Φ₀ : C → (M → F2) → (T → J → F2) → F2) (Φ₁ : T → D → (A → I → F2) → (T → J → F2) → F2),
        (∀ i r p y y', (∀ j, j ≠ i → y j = y' j) → Φ₁ i r p y = Φ₁ i r p y') ∧
        ∀ p y, Φ (p a) y = (∑ r, c r p y * Φ₀ r (ζ p y) y) + ∑ i, ∑ r, d i r (y i) * Φ₁ i r p y

variable {A A' I I' T T' J J' M M' C C' D D' : Type}
  [Fintype T] [Fintype T'] [Fintype C] [Fintype C'] [Fintype D] [Fintype D']

/-- A digest serves fewer and shorter lists and shorter blocks, and it may itself be made longer. -/
theorem FMT.pad (h : FMT A I T J M C D) {eA : A' → A} {eI : I' → I} {eJ : J' → J} {eM : M → M'} (hA : Injective eA)
    (hI : Injective eI) (hJ : Injective eJ) (hM : Injective eM) : FMT A' I' T J' M' C D := by
  obtain ⟨ζ, c, d, h⟩ := h
  -- Fill up the lists, the blocks and the digest with zeros.
  let P (p : A' → I' → F2) : A → I → F2 := extend eA (fun a => extend eI (p a) 0) 0
  let Y (y : T → J' → F2) : T → J → F2 := fun t => extend eJ (y t) 0
  refine ⟨fun p y => extend eM (ζ (P p) (Y y)) 0, fun r p y => c r (P p) (Y y), fun i r v => d i r (extend eJ v 0),
    fun a Φ => ?_⟩
  -- Apply the given digest to the function that ignores the added bits.
  obtain ⟨Φ₀, Φ₁, blind, eq⟩ := h (eA a) fun x y => Φ (fun i => x (eI i)) fun t j => y t (eJ j)
  refine ⟨fun r v y => Φ₀ r (fun m => v (eM m)) (Y y), fun i r p y => Φ₁ i r (P p) (Y y),
    fun i r p y y' e => blind _ _ _ _ _ fun j hj => ?_, fun p y => ?_⟩
  · simp only [Y, e j hj]
  · have e := eq (P p) (Y y)
    have e₁ : (fun i => P p (eA a) (eI i)) = p a := funext fun i => by
      simp only [P]; rw [hA.extend_apply, hI.extend_apply]
    have e₂ : (fun t j => Y y t (eJ j)) = y := funext fun t => funext fun j => by
      simp only [Y]; rw [hJ.extend_apply]
    have e₃ : (fun m => extend eM (ζ (P p) (Y y)) 0 (eM m)) = ζ (P p) (Y y) := funext fun m => hM.extend_apply ..
    beta_reduce at e ⊢
    rw [e₁, e₂] at e
    rw [e₃]
    exact e

/-- A sum of products can be filled up with zero terms. -/
theorem sum_ext {α β : Type} [Fintype α] [Fintype β] {e : α → β} (he : Injective e) (f g : α → F2) :
    ∑ r, f r * g r = ∑ r, extend e f 0 r * extend e g 0 r :=
  Fintype.sum_of_injective e he _ _ (fun i hi => by rw [extend_apply' f _ _ hi]; exact zero_mul _)
    fun i => by rw [he.extend_apply, he.extend_apply]

/-- The dimension bounds may be raised. -/
theorem FMT.more_coefficients (h : FMT A I T J M C D) {eC : C → C'} {eD : D → D'} (hC : Injective eC)
    (hD : Injective eD) : FMT A I T J M C' D' := by
  obtain ⟨ζ, c, d, h⟩ := h
  refine ⟨ζ, fun r p y => extend eC (fun r => c r p y) 0 r, fun i r v => extend eD (fun r => d i r v) 0 r,
    fun a Φ => ?_⟩
  obtain ⟨Φ₀, Φ₁, blind, eq⟩ := h a Φ
  refine ⟨fun r v y => extend eC (fun r => Φ₀ r v y) 0 r, fun i r p y => extend eD (fun r => Φ₁ i r p y) 0 r,
    fun i r p y y' e => ?_, fun p y => ?_⟩
  · have : (fun r => Φ₁ i r p y) = fun r => Φ₁ i r p y' := funext fun r => blind _ _ _ _ _ e
    exact congrArg (fun f => extend eD f 0 r) this
  · rw [eq]
    exact congrArg₂ (· + ·) (sum_ext hC _ _) (sum_congr rfl fun i _ => sum_ext hD _ _)

theorem FMT.rename_blocks (h : FMT A I T J M C D) (e : T ≃ T') : FMT A I T' J M C D := by
  obtain ⟨ζ, c, d, h⟩ := h
  refine ⟨fun p y => ζ p fun t => y (e t), fun r p y => c r p fun t => y (e t), fun i r v => d (e.symm i) r v,
    fun a Φ => ?_⟩
  obtain ⟨Φ₀, Φ₁, blind, eq⟩ := h a fun x y => Φ x fun t => y (e.symm t)
  refine ⟨fun r v y => Φ₀ r v fun t => y (e t), fun i r p y => Φ₁ (e.symm i) r p fun t => y (e t),
    fun i r p y y' h => blind _ _ _ _ _ fun j hj => h _ fun h' => hj (by rw [← h', e.symm_apply_apply]), fun p y => ?_⟩
  have := eq p fun t => y (e t)
  simp only [Equiv.apply_symm_apply] at this
  rw [this]
  refine congrArg _ ((Equiv.sum_comp e.symm fun i => ∑ r, d i r (y (e i)) * Φ₁ i r p fun t => y (e t)).symm.trans ?_)
  simp only [Equiv.apply_symm_apply]

/-- A single list is its own digest, and needs no blocks. -/
theorem FMT.single_list : FMT Unit I Empty J I Unit D :=
  ⟨fun p _ => p (), fun _ _ _ => 1, nofun, fun _ Φ => ⟨fun _ => Φ, nofun, nofun, fun p y => by simp⟩⟩

/-- Lemma 17.15. The lists come in groups indexed by `A'`, which all use the same blocks for the first digest. The
second digest takes the digests of the groups as its lists. The numbers of lists multiply, and the numbers of blocks
only add. -/
theorem FMT.comp [Fintype A'] (h : FMT A I T J M C D) (h' : FMT A' M T' J M' C' D) :
    FMT (A' × A) I (T ⊕ T') J M' (A' × C × C') D := by
  classical
  obtain ⟨ζ, c, d, h⟩ := h
  obtain ⟨ζ', c', d', h'⟩ := h'
  -- l and r are the blocks for the two digests, q is a group of lists, and z lists the first digests of all groups.
  let l (y : T ⊕ T' → J → F2) : T → J → F2 := fun t => y (.inl t)
  let r (y : T ⊕ T' → J → F2) : T' → J → F2 := fun t => y (.inr t)
  let q (p : A' × A → I → F2) (a' : A') : A → I → F2 := fun a => p (a', a)
  let z (p : A' × A → I → F2) (y : T ⊕ T' → J → F2) : A' → M → F2 := fun a' => ζ (q p a') (l y)
  refine ⟨fun p y => ζ' (z p y) (r y), fun i p y => c i.2.1 (q p i.1) (l y) * c' i.2.2 (z p y) (r y), Sum.elim d d',
    fun ⟨a', a⟩ Φ => ?_⟩
  -- Split Φ with the first digest, and then split the referee's functions with the second.
  choose Φ₀ Φ₁ blind eq using fun s : T' → J → F2 => h a fun x y => Φ x (Sum.elim y s)
  choose Ψ₀ Ψ₁ blind' eq' using fun (s : T → J → F2) (i : C) => h' a' fun v y => Φ₀ y i v s
  refine ⟨fun i v y => if i.1 = a' then Ψ₀ (l y) i.2.1 i.2.2 v (r y) else 0,
    Sum.elim (fun i o p y => Φ₁ (r y) i o (q p a') (l y))
      (fun i o p y => ∑ b, c b (q p a') (l y) * Ψ₁ (l y) b i o (z p y) (r y)), ?_, fun p y => ?_⟩
  -- Each player's function still ignores that player's block.
  · rintro (i | i) o p y y' e
    · have : r y = r y' := funext fun t => e _ nofun
      simp only [Sum.elim_inl]
      rw [this]
      exact blind _ _ _ _ _ _ fun j hj => e _ fun h => hj (Sum.inl.inj h)
    · have : l y = l y' := funext fun t => e _ nofun
      have hz : z p y = z p y' := by simp only [z, this]
      simp only [Sum.elim_inr]
      rw [this, hz]
      exact sum_congr rfl fun b _ => congrArg _ (blind' _ _ _ _ _ _ _ fun j hj => e _ fun h => hj (Sum.inr.inj h))
  -- Substitute the second splitting into the first.
  · have e₁ := eq (r y) (q p a') (l y)
    have e₂ (b) : Φ₀ (r y) b (ζ (q p a') (l y)) (l y) = _ := eq' (l y) b (z p y) (r y)
    have e₃ : Sum.elim (l y) (r y) = y := funext fun t => by cases t <;> rfl
    beta_reduce at e₁ ⊢
    rw [e₃] at e₁
    refine (show Φ (p (a', a)) y = _ from e₁).trans ?_
    have one : (∑ i : A' × C × C', c i.2.1 (q p i.1) (l y) * c' i.2.2 (z p y) (r y) *
        (if i.1 = a' then Ψ₀ (l y) i.2.1 i.2.2 (ζ' (z p y) (r y)) (r y) else 0)) =
        ∑ b, c b (q p a') (l y) * ∑ o, c' o (z p y) (r y) * Ψ₀ (l y) b o (ζ' (z p y) (r y)) (r y) := by
      rw [Fintype.sum_prod_type]
      refine (sum_eq_single a' (fun g _ hg => sum_eq_zero fun _ _ => by simp only [ite_eq_right hg, mul_zero])
        (fun h => absurd (mem_univ a') h)).trans ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun o _ => by rw [ite_eq_left rfl, mul_assoc]
    have two : (∑ i, ∑ o, d' i o (r y i) * ∑ b, c b (q p a') (l y) * Ψ₁ (l y) b i o (z p y) (r y)) =
        ∑ b, c b (q p a') (l y) * ∑ i, ∑ o, d' i o (r y i) * Ψ₁ (l y) b i o (z p y) (r y) := by
      simp only [mul_sum]
      refine (sum_congr rfl fun i _ => sum_comm).trans (sum_comm.trans ?_)
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => sum_congr rfl fun o _ => mul_left_comm ..
    rw [one, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine Eq.trans ?_ (congrArg (fun t => _ + (_ + t)) two.symm)
    simp only [e₂, mul_add, sum_add_distrib]
    rw [add_assoc]
    exact congrArg _ (add_comm _ _)

/-- A sum over monomials whose terms vanish above the degree `ρ` can be taken over any list that has all the monomials
up to that degree. -/
theorem sum_small {I : Type} [Fintype I] {ρ : ℕ} {sm : Finset (Finset I)} (hs : ∀ E, #E ≤ ρ → E ∈ sm)
    (F : Finset I → F2) (h : ∀ E, ρ < #E → F E = 0) : ∑ r : sm, F r.1 = ∑ E, F E :=
  Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _
    (fun E hE => h E (not_le.1 fun le => hE ⟨⟨E, hs E le⟩, rfl⟩)) fun _ => rfl

end Pke.LookupMatrices
