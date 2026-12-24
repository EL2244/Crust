import PlantedXor.Lookup.Computed
import PlantedXor.Masking.Pad
import PlantedXor.Shortening.Cutoff
import PlantedXor.Shortening.NewKey
import PlantedXor.Shortening.Spare

/-!
# Approximate shortening (Lemma 13.1)

Encrypt the coefficient vector with the planted XOR, and replace it by the monomials of low degree in the secret addresses.
This takes the square root of its length. It uses up some spare digits and adds an error of low rank.
-/

noncomputable section
namespace PlantedXor
open Complexity Cryptography Filter Finset Lookup
open scoped Kronecker

set_option synthInstance.maxSize 2048

/-- There are `Q` lookups and at most `Q²` scalars, so three of the digits that are saved in the rank are lost again. -/
theorem total_error_le {Q Z ε : ℝ} {n e g : ℕ} (one : 1 ≤ Q) (scalars : Z ≤ Q ^ 2) (nonneg : 0 ≤ ε)
    (small : ε * Q ^ (g + 3) ≤ 1) (le : n ≤ e + g) : Q * (4 * Z * ε * Q ^ n) ≤ 4 * Q ^ e := by
  have pos : 0 < Q := zero_lt_one.trans_le one
  calc Q * (4 * Z * ε * Q ^ n) ≤ Q * (4 * Q ^ 2 * ε * Q ^ (e + g)) := by gcongr
    _ = 4 * Q ^ e * (ε * Q ^ (g + 3)) := by ring
    _ ≤ 4 * Q ^ e := mul_le_of_le_one_right (by positivity) small

section
variable {α : Type} {e : α → Tree} {ι T K Z A B : α → Type} [∀ a, Coded (ι a)] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Coded (T a)] [∀ a, Fintype (T a)] [∀ a, Coded (K a)] [∀ a, Fintype (K a)] [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)]
  [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, DecidableEq (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)] {k : α → ℕ} {o : ∀ a, Option {J // J ∈ monomials (ι a) (2 * k a)}}

@[ptime] theorem ptime_newKey {π : ∀ a, T a → ι a → F2} (hπ : PTime e π) (ho : PTime e o) :
    PTime e fun a => newKey (k a) (π a) (o a) := by
  have hT := hπ.listed
  unfold newKey
  polytime

@[ptime] theorem ptime_newList {scale : ∀ a, Z a → (ι a → F2) × (ι a → F2) → (ι a → F2) × (ι a → F2)}
    {extension : ∀ a, (ι a → F2) → (ι a → F2) × (ι a → F2) → F2} {Γ : ∀ a, K a → Matrix (A a) (B a) F2}
    {H : ∀ a, (ι a → F2) → K a → F2} {masked : ∀ a, K a → F2} (hA : Listed e A) (hB : Listed e B) (hι : Listed e ι)
    (hscale : PTime e scale) (hext : PTime e extension) (hk : PTime e k) (hΓ : PTime e Γ) (hH : PTime e H)
    (hmasked : PTime e masked) (ho : PTime e o) :
    PTime e fun a => newList (scale a) (extension a) (k a) (Γ a) (H a) (masked a) (o a) := by
  have hK := hΓ.listed
  have all := hH.listed
  unfold newList
  polytime

end

variable {D : ℕ} {α : Type} [Setting D α] {K J A B I : α → Type} [∀ a, Coded (K a)] [∀ a, Fintype (K a)]
  [∀ a, Coded (J a)] [∀ a, Fintype (J a)] [∀ a, Coded (A a)] [∀ a, Fintype (A a)] [∀ a, Coded (B a)] [∀ a, Fintype (B a)]
  [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] {m w g e : ℕ}

/-- **Lemma 13.1.** A coefficient vector of `2 (w + 1)` digits becomes one of `w` digits. This takes `4 D (w + 1)` spare
digits, and the error has relative rank `O(q ^ (-g))`, with `g` proportional to `w`. -/
theorem halving (hK : Sized K (2 * (w + 1))) (hJ : Listed code J) (hA : Sized A m) (hB : Sized B m)
    (hI : Sized I (4 * D * (w + 1))) (long : shorteningCost D * (g + 1) ≤ w) (error : m + 4 * D * (w + 1) ≤ e + g)
    (admissible : 2 * (w + 1) ≤ longest α) : Shortens J A B I K w e := by
  have _ (a : α) : DecidableEq (A a) := Classical.decEq _
  have _ (a : α) : DecidableEq (B a) := Classical.decEq _
  obtain ⟨k, cutoff⟩ := exists_cutoff (Setting.two_le α) long
  -- An address has `h` digits, and the shifts act on twice as many.
  obtain ⟨h, digits⟩ : ∃ h, D * (2 * (w + 1)) = h := ⟨_, rfl⟩
  rw [show 4 * D * (w + 1) = h + h by rw [← digits]; ring] at hI error
  have positions (a : α) : Fintype.card (Position h a) = h * u a := by simp
  have addresses (a : α) : Nat.card (Position h a → F2) = q a ^ h := by simp [q, pow_mul']
  replace cutoff (a : α) := cutoff (u a) (Position h a) (u_pos a) (digits ▸ positions a)
  obtain ⟨scale, extension, hscale, hext, corrects⟩ := exists_selfCorrects_bits α h
  have all := (sized_bits (α := α) h).listed
  have sets : Listed code fun a : α => Finset (Position h a) := .finset (by ptime) (all.pbound_card.of_le (by simp))
  have keys := hK.listed
  have rows := hA.listed
  have columns := hB.listed
  have mask := Masking.pad (N := fun a : α => Position h a → F2) hK ⟨by omega, admissible⟩ (fun _ _ => 0)
    (.of_forall fun a => by rw [addresses, digits])
  have spanned : Decomposable (fun a
      (p : (K a → J a → Matrix (A a) (B a) F2) × ((Position h a → F2) → K a → F2) × (K a → F2))
      (s : (K a → F2) × (Fin (q a) → Position h a → F2)) j => ∑ o, newKey (k * u a) s.2 o •
        newList (scale a) (extension a) (k * u a) (fun v => p.1 v j) p.2.1 p.2.2 o) w e := by
    refine .linear (fun a p o j => newList (scale a) (extension a) (k * u a) (fun v => p.1 v j) p.2.1 p.2.2 o)
      (fun a _ s o => newKey (k * u a) s.2 o) 2 (.of_forall fun a => ?_) (.of_forall fun _ _ _ _ => rfl)
    have few : _ ≤ q a ^ w := (cutoff a).1
    have := Nat.pow_pos (n := w) (q_pos a)
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe]
    omega
  refine Decomposable.fewer_spare (I' := fun a => (Position h a → F2) × (Position h a → F2))
    (.after mask (fun _ _ => ()) (fun _ _ key => key) spanned 4 ?_) hJ rows columns hI (all.prod all)
    fun a => by rw [Nat.card_prod, addresses, pow_add]
  filter_upwards [corrects, hA.card_le, hB.card_le, Sized.scalar.card_le] with a corrects hA hB scalars Γ key c π decrypts j
  rw [Nat.card_eq_fintype_card] at hA hB scalars
  have side : (4 : ℝ) ^ Fintype.card (Position h a) = (q a : ℝ) ^ (h + h) := by
    rw [positions, q, Nat.cast_pow, Nat.cast_ofNat, pow_add, ← pow_mul', ← mul_pow]
    norm_num
  refine (Nat.cast_le (α := ℝ)).1 ((rank_sub_newList corrects hA hB (k * u a) (fun v => Γ v j) decrypts).trans ?_)
  rw [side, Fintype.card_fin, Nat.cast_pow, ← pow_add, Nat.cast_mul 4, Nat.cast_pow, Nat.cast_ofNat]
  refine total_error_le (Nat.one_le_cast.2 (q_pos a)) (by exact_mod_cast scalars) (Real.exp_pos _).le ?_ error
  simpa only [q, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using (cutoff a).2

end PlantedXor
