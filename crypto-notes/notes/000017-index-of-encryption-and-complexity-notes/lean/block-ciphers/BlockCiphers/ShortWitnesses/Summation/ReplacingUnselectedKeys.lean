import Mathlib
import BlockCiphers.ShortWitnesses.Summation.CiphertextsSharesAndSummation

/-! On arrays with two entries per index, maps that are a shift in each entry separately (`EntryShift`) are closed
under pairing, restriction and composition with shifts. In the argument of such a map, the pseudorandom strings
generated from the unselected keys can be replaced by uniform strings, losing advantage ε per entry
(`EntryShift.replace`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm

/-! ## Shifts in each entry -/

variable {β γ I P P' : Type} [Bits β] [Bits γ] [Bits P] [Bits P'] {Φ : (I → F2 → P) → β} {s : ℕ} {ε : ℝ}

theorem EntryShift.const (c : β) : EntryShift fun _ : I → F2 → P => c := fun _ _ _ => .const c
theorem EntryShift.comp {g : β → γ} (hg : IsShift g) (h : EntryShift Φ) : EntryShift fun T => g (Φ T) :=
  fun T a b => hg.comp (h T a b)
theorem EntryShift.prodMk {Ψ : (I → F2 → P) → γ} (h : EntryShift Φ) (h' : EntryShift Ψ) :
    EntryShift fun T => (Φ T, Ψ T) := fun T a b => (h T a b).prodMk (h' T a b)
theorem EntryShift.pi {ι : Type} [Finite ι] {δ : ι → Type} [∀ i, Bits (δ i)] {Φ : (I → F2 → P) → ∀ i, δ i}
    (h : ∀ i, EntryShift fun T => Φ T i) : EntryShift fun T i => Φ T i := fun T a b => .pi fun i => h i T a b
theorem EntryShift.entry (a : I) (b : F2) : EntryShift fun T : I → F2 → P => T a b :=
  fun _ _ _ => @IsShift.ite _ _ _ _ _ (_) _ _ .id (.const _)
/-- A shift is applied to each entry. -/
theorem EntryShift.map (h : EntryShift Φ) {f : P' → P} (hf : IsShift f) :
    EntryShift fun T : I → F2 → P' => Φ fun a b => f (T a b) := fun T a b => by
  simpa only [apply_ite f] using (h (fun a b => f (T a b)) a b).comp hf
/-- Reading the table at pairwise distinct indices. -/
theorem EntryShift.restrict {J : Type} {Φ : (J → F2 → P) → β} (h : EntryShift Φ) {e : J → I}
    (he : Function.Injective e) : EntryShift fun T : I → F2 → P => Φ fun j => T (e j) := fun T a b => by
  by_cases ha : ∃ j, e j = a
  · obtain ⟨j, rfl⟩ := ha
    convert h (fun j => T (e j)) j b using 6
    rw [he.eq_iff]
  · simpa [not_exists.1 ha] using IsShift.const _
/-- Fixing the entries indexed by the second summand. -/
theorem EntryShift.sumElim_left {J : Type} {Φ : (I ⊕ J → F2 → P) → β} (h : EntryShift Φ) (U : J → F2 → P) :
    EntryShift fun T : I → F2 → P => Φ (Sum.elim T U) := fun T a b => by
  convert h (Sum.elim T U) (.inl a) b using 3 with τ
  funext o b'
  cases o with
  | inl o => by_cases e : o = a <;> simp [e]
  | inr o => simp
/-- Fixing the entries indexed by the first summand. -/
theorem EntryShift.sumElim_right {J : Type} {Φ : (I ⊕ J → F2 → P) → β} (h : EntryShift Φ) (U : I → F2 → P) :
    EntryShift fun T : J → F2 → P => Φ (Sum.elim U T) := fun T a b => by
  convert h (Sum.elim U T) (.inr a) b using 3 with τ
  funext o b'
  cases o with
  | inl o => simp
  | inr o => by_cases e : o = a <;> simp [e]

variable {K : Type} [Fintype I] [Finite K] [Nonempty K] [Finite P] [Nonempty P] {pad : K → P}

/-- Replacement of the keys at the entries that are not planted. -/
theorem EntryShift.replace (hΦ : EntryShift Φ) (h : Pseudorandom s ε pad) (live : I → F2 → Prop)
    [∀ a b, Decidable (live a b)] (G : I → K) :
    (law fun Z : I → F2 → K => Φ fun a b => pad (if live a b then G a else Z a b))
      ≈[s, Fintype.card {p : I × F2 // ¬live p.1 p.2} * ε]
      law fun U : I → F2 → P => Φ fun a b => if live a b then pad (G a) else U a b := by
  classical
  let J := {p : I × F2 // ¬live p.1 p.2}
  let fill (V : J → P) (a : I) (b : F2) : P := if h : live a b then pad (G a) else V ⟨(a, b), h⟩
  have coins (A : Type) [Finite A] [Nonempty A] : (law fun (Z : I → F2 → A) (j : J) => Z j.1.1 j.1.2) = unif _ :=
    (law_equiv (Equiv.curry ..).symm fun V (j : J) => V j.1).trans (law_restrict Subtype.val_injective)
  have := replace_each h (Φ := fun V => Φ (fill V)) fun V ⟨(a, b), hab⟩ => by
    convert hΦ (fill V) a b using 3 with τ
    funext a' b'
    by_cases e : a' = a ∧ b' = b
    · simp [fill, e.1, e.2, hab]
    · simp [fill, J, e, Function.update_apply]
  rw [← law_comp (coins K), ← law_comp (coins P)] at this
  simpa only [fill, apply_ite pad, dite_eq_ite] using this

/-- Replacement of the keys outside x. -/
theorem EntryShift.idle (hΦ : EntryShift Φ) (h : Pseudorandom s ε pad) (G : I → K) (x : I → F2) :
    (law fun Z => Φ fun a b => pad (plant₂ G x Z a b)) ≈[s, Fintype.card I * ε]
      law fun U => Φ (plant₂ (fun a => pad (G a)) x U) := by
  have card : Fintype.card {p : I × F2 // ¬p.2 = x p.1} = Fintype.card I := Fintype.card_congr
    ⟨fun p => p.1.1, fun a => ⟨(a, x a + 1), by simp⟩,
      fun p => Subtype.ext (Prod.ext rfl (F2.add_one_eq_of_ne p.2)), fun _ => rfl⟩
  exact card ▸ hΦ.replace h (fun a b => b = x a) G

end Pke.Kdm
