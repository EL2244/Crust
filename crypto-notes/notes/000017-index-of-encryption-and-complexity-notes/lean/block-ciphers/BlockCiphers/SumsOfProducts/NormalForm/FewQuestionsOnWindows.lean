import BlockCiphers.SumsOfProducts.NormalForm.InductionOverLayers
import BlockCiphers.SumsOfProducts.NormalForm.WiresInLevels

/-! A function of class W is determined by the answers to few questions on windows from few families
(`exists_questions`). The windows do not depend on the function, and both windows and questions are computable in
polynomial time. The proof applies the layer invariant to the wires of the circuit. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

/-- Windows are spaces of forms on `X`, and cells `ρ c : X → X'` cover the letters `X'` of the function. -/
theorem exists_questions {r A H k b : ℕ} (hH : H = 4 * (A + 1)) (hk : k = (5 * H + 2) * r) (hb : 1 ≤ b) :
    ∃ a₀ g C Λ c w : ℕ, 2 ≤ w ∧ 8 * (g + 1) ≤ a₀ ∧ ∀ μ : ℕ, ∃ D A' : ℕ, ∀ u₀ : ℕ, ∃ t₀ : ℕ,
    ∀ ⦃α : Type u⦄ (e : α → Unif.Tree) (t : α → ℕ) (X : α → Type) [∀ a, Coded (X a)] [∀ a, Fintype (X a)],
    PTime e t → Listed e X → (PBound e fun a => 2 ^ t a ^ 10) → (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (X a)) →
    ∃ (u l S : α → ℕ) (Wn : α → Type) (_ : ∀ a, Coded (Wn a)) (_ : ∀ a, Fintype (Wn a)) (_ : ∀ a, Nonempty (Wn a))
      (Win : ∀ a, Wn a → Submodule F2 (X a → F2)), PTime e u ∧
      UWindowsOf (W := w ^ a₀) e C (fun a l' 𝓖 => l a ≤ l' ∧ (w ^ a₀) ^ l' ≤ u a ∧
        𝓖.Bounded (S a) ((w ^ a₀) ^ Λ) (w ^ g) (2 * Fintype.card (X a)) ∧ b * 𝓖.z ≤ l') Win ∧
      (∀ a, IsScale r A H k D A' (t a) (u a) ∧ u₀ ≤ u a ∧ u a ^ (2 * (k + 1)) ≤ t a ∧ u a ≤ (w ^ a₀) ^ (l a * c) ∧
        S a ^ μ ≤ u a ∧ Fintype.card (Wn a) ≤ r * ((2 * H + 1) * u a ^ (k + 1)) + u a) ∧
      ∀ ⦃α' : Type u⦄ (e' : α' → Unif.Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
      ∀ (X' Y Cell : α' → Type) [∀ a, Coded (X' a)] [∀ a, Fintype (X' a)] [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)]
        [∀ a, Coded (Cell a)] [∀ a, Fintype (Cell a)] (ρ : ∀ a, Cell a → X (φ a) → X' a) (pr : ∀ a, X' a → X (φ a)),
      Listed e' X' → PTime e' ρ → PTime e' pr →
      (∀ a, (∀ x, ∃ c, ρ a c (pr a x) = x) ∧ Fintype.card (X' a) ≤ t (φ a) ^ A ∧ Fintype.card (Y a) ≤ t (φ a) ^ A) →
      ∀ f : ∀ a, (X' a → F2) × (Y a → F2) → F2, UW e' f r (fun a => t (φ a) ^ A) (fun a => t (φ a)) →
      Listed e' Y ∧
      ∃ (New : α' → Type) (_ : ∀ a, Coded (New a)) (_ : ∀ a, Fintype (New a)) (q : ∀ a, New a → (X' a ⊕ Y a → F2) → F2),
        UAsks D (r + 1) e' (fun a => t (φ a) * u (φ a) ^ k) (fun a => u (φ a) ^ ((k + 1) * H + A'))
          (fun a => t (φ a) * u (φ a) ^ (k + 1 + k) + u (φ a)) (fun a w => cellLift (ρ a) (Y a) (Win (φ a) w))
          noAnswers q ∧ UDet e' q fun a z => f a (halves z) := by
  obtain ⟨Λ, h⟩ := uLayerInv.{u} (H := H) (Nat.le_add_left 1 k) r le_rfl b hb
  obtain ⟨c, w₀, h⟩ := h (Λ + 1)
  refine ⟨_, r * H, r * (2 * H + 1) + 1, Λ, c, w₀ + 2, by omega, le_rfl, fun μ => ?_⟩
  obtain ⟨D, A', u₁, h⟩ := h (w₀ + 2) (Nat.le_add_right _ _) μ
  refine ⟨D, A', fun u₀ => ?_⟩
  obtain ⟨u₂, hu₂, t₀, hscale⟩ := exists_isScale r A k D A' (u₀ + u₁) hH
  obtain ⟨t₁, hatoms⟩ : ∃ t₁, ∀ t ≥ t₁, 2 * t ^ A ≤ 2 ^ t := Filter.eventually_atTop.1 (by growth)
  refine ⟨t₀ + t₁, fun α e t X _ _ ht hX bd size => ?_⟩
  classical
  replace hscale (a) := hscale (t a) (le_of_add_le_left (size a).1)
  obtain ⟨u, hu, root⟩ := PDec.exists_ptime_nat ht.pbound (by ptime) fun a => (hscale a).1
  have sc (a) := (hscale a).2 _ (root a).2
  have large (a) : u₀ + u₁ ≤ u a := hu₂.trans (root a).2.1
  have pos (a) : 0 < t a := (sc a).pos.trans_le (sc a).le
  have bd : Budget e fun a => t a ^ 2 := bd.of_le fun a => by rw [← pow_mul]
  have sq (a) : t a ≤ t a ^ 2 := Nat.le_self_pow two_ne_zero _
  obtain ⟨l, S, 𝓕, Wn, _, _, Win, h𝓕, hWin, shape, h⟩ := h e X u hX hu (bd.mono fun a => (sc a).le.trans (sq a))
    fun a => ⟨le_of_add_le_right (large a), (sc a).le.trans (size a).2⟩
  rw [← hk] at h
  have low (a i) (hi : i ≤ Λ + 1) : ((w₀ + 2) ^ (8 * (r * H + 1))) ^ (l a * i) ≤ u a :=
    (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left _ hi)).trans (shape a).1
  have hwords (a) : Fintype.card (Fin (l a) → 𝓕.Sy) ≤ u a :=
    (shape a).2.2.2.2.1.card_words.trans (low a Λ Λ.le_succ)
  refine ⟨u, l, S, fun a => Wn a ⊕ (Fin (l a) → 𝓕.Sy), inferInstance, inferInstance,
    fun _ => ⟨.inr (Classical.arbitrary _)⟩, _, hu, hWin.sum (.all h𝓕 fun a =>
      ⟨le_rfl, by simpa using low a 1 (by omega), (shape a).2.2.2.2.1, (shape a).2.2.2.2.2.1⟩),
    fun a => ⟨sc a, le_of_add_le_left (large a), (root a).2.2.1, (shape a).2.1, (shape a).2.2.2.1,
      Fintype.card_sum.trans_le (Nat.add_le_add (shape a).2.2.2.2.2.2 (hwords a))⟩,
    fun α' e' φ hφ X' Y Cell _ _ _ _ _ _ ρ pr hX' hρ hpr few f hf => ?_⟩
  -- the invariant, for the circuit computing `f`
  have hY : Listed e' Y := (Listed.of_sum_right hf.listed).of_surjective (f := fun _ i => i.1) (by ptime)
    fun _ y => ⟨⟨y, ()⟩, rfl⟩
  have ht' := ht.pull φ hφ
  obtain ⟨Wi, _, _, val, lev, T, wires, hT, out⟩ :=
    exists_wires (hf.comp_affine (uAffine_halves hX' hY) (by ptime)) ht' hpr fun a => (few a).1
  have hwires (a) : Fintype.card (Wi a) ≤ u (φ a) ^ ((k + 1) * H) := by
    have := (sc (φ a)).wires
    have := (out a).1
    have := (few a).2
    omega
  obtain ⟨New, _, _, q, hask, hadd⟩ := h e' φ hφ _ Wi _ _ val lev (uForms_cells (hX.pull φ hφ) hX' hY hρ) ht'
    ((bd.pull φ hφ).mono fun a => (sc _).inputs) (fun a => ⟨pos _, (sc _).fanIn, hwires a, Fintype.card_sum.trans_le
      (((Nat.add_le_add (few a).2.1 (few a).2.2).trans_eq (two_mul _).symm).trans
        (hatoms _ (le_of_add_le_right (size _).1)))⟩) wires
  have hsum : UAdditive D (r + 1) e' (fun a => t (φ a) * u (φ a) ^ k) (fun a => (T a).card * u (φ a) ^ A')
      (fun a c => cellLift (ρ a) (Y a) (𝓕.window (φ a) c)) q fun a z => f a (halves z) :=
    .congr (.sum (f := val) (s := fun a => u (φ a) ^ A') hT
      (hadd.pull (fun p : {p : Σ a, Wi a // p.2 ∈ T p.1} => ⟨p.1, (out _).2.1 _⟩) .self)) fun a => (out a).2.2
  obtain ⟨q', hask', hdet⟩ := hask.exists_det_of_additive hsum (h𝓕.words.pull φ hφ) (fun a => le_rfl)
    (s'' := fun a => u (φ a) ^ ((k + 1) * H + A')) (fun a => Nat.pow_le_pow_right (sc _).pos le_add_self)
    (fun a => (Nat.mul_le_mul_right _ ((T a).card_le_univ.trans (hwires a))).trans_eq (pow_add ..).symm)
    fun a => Nat.add_le_add_left (hwords _) _
  exact ⟨hY, _, inferInstance, inferInstance, q',
    hask'.mono_windows (ρ := fun _ => id) .var fun _ w => by cases w <;> rfl, hdet⟩

end Pke.UNormalForm
