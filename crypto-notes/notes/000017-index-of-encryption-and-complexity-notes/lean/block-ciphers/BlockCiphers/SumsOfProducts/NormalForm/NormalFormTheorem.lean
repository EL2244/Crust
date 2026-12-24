import BlockCiphers.SumsOfProducts.NormalForm.FewQuestionsOnWindows
import Foundations.PolyTime.Program.Fold

/-! Every function of class W at scale `t` is a sum of `2^(t^2)` products of `t` programs of size `2^(t^3)`, each
reading one short linear window of the input and the further bits (`uNfStatement`). The windows do not depend on the
function. Windows and programs are computed in time polynomial in `2^(t^10)`. -/

open scoped Classical

section
noncomputable section

namespace Pke.Unif

universe u

variable {α : Type u}

/-- Each uniform family of class W admits a uniform normal form on the windows `d a`. -/
def UNormalForm (e : α → Tree) {X : α → Type} [∀ a, Fintype (X a)] [∀ a, Coded (X a)] {l s : α → ℕ}
    (d : ∀ a, NfData (X a) (l a) (s a)) (r : ℕ) (n m ny h S : α → ℕ) : Prop :=
  ∀ ⦃α' : Type u⦄ (e' : α' → Tree) (φ : α' → α), (PTree e' fun a => e (φ a)) →
    ∀ (Y : α' → Type) [∀ a, Fintype (Y a)] [∀ a, Coded (Y a)], (∀ a, Fintype.card (Y a) ≤ ny (φ a)) →
    ∀ f : ∀ a, (X (φ a) → F2) × (Y a → F2) → F2, UW e' f r (fun a => n (φ a)) (fun a => m (φ a)) →
    ∃ χ : ∀ a, (Fin (h (φ a)) → F2) → Fin (l (φ a)) → (Fin (s (φ a)) → F2) × (Y a → F2) → F2,
      UProg (ext e' fun a => (Fin (h (φ a)) → F2) × Fin (l (φ a))) (fun p => χ p.1 p.2.1 p.2.2) (fun p => S (φ p.1)) ∧
      ∀ a x y, f a (x, y) = ∑ ν, ∏ j, χ a ν j ((d (φ a)).window j x, y)

/-- Statement of the uniform normal form theorem, with an absolute exponent `k` in the time budget. -/
def UNfStatement (k : ℕ) : Prop :=
  ∀ r A : ℕ, ∃ c t₀ : ℕ, 0 < c ∧ ∀ ⦃α : Type u⦄ (e : α → Tree) (t : α → ℕ) (X : α → Type) [∀ a, Fintype (X a)]
    [∀ a, Coded (X a)], PTime e t → Listed e X → (PBound e fun a => 2 ^ t a ^ k) →
    (∀ a, t₀ ≤ t a ∧ t a ≤ Fintype.card (X a) ∧ Fintype.card (X a) ≤ t a ^ A) →
    ∃ s : α → ℕ, PTime e s ∧ (∀ a, s a ^ c * t a ≤ Fintype.card (X a) ^ c) ∧
      ∃ d : ∀ a, NfData (X a) (t a) (s a), UAffine (ext e fun a => Fin (t a)) (fun p x => (d p.1).window p.2 x) ∧
        UNormalForm e d r (fun a => t a ^ A) t (fun a => t a ^ A) (fun a => t a ^ 2) fun a => 2 ^ t a ^ 3

end Pke.Unif
end
end

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

open Module

/-- The normal form theorem, with windows and programs computed in time polynomial in `2 ^ t ^ 10`. -/
theorem uNfStatement : UNfStatement.{u} 10 := by
  intro r A
  obtain ⟨H, hH⟩ : ∃ H, H = 4 * (A + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = (5 * H + 2) * r := ⟨_, rfl⟩
  obtain ⟨a₀, g, C, Λ, c, w, hw, hg, h⟩ := exists_questions.{u} hH hk (b := 4) (by norm_num)
  obtain ⟨D, A', h⟩ := h (8 * c)
  obtain ⟨t₀, h⟩ := h (2 ^ (8 * c))
  refine ⟨(8 * c + 1) * (2 * (2 * (k + 1))), t₀, by positivity, fun α e t X _ _ ht hX bd size => ?_⟩
  classical
  obtain ⟨u, l, S, Wn, _, _, _, Win, -, hWin, shape, h⟩ := h e t X ht hX bd fun a => ⟨(size a).1, (size a).2.1⟩
  have sc (a) := (shape a).1
  -- there are at most `t` windows in all, and they are short
  have hrank (a) (V : Submodule F2 (X a → F2)) : finrank F2 V ≤ Fintype.card (X a) :=
    V.finrank_le.trans_eq (finrank_fintype_fun_eq_card F2)
  have hall (a) (x) : finrank F2 (Win a x) ^ (8 * c + 1) * u a ≤ Fintype.card (X a) ^ (8 * c + 1) := by
    obtain ⟨-, large, -, hc, hS, -⟩ := shape a
    obtain ⟨l', 𝓖, j, ⟨hl, -, hB, hz⟩, eq⟩ := hWin.exists_family a x
    have : 1 ≤ w ^ a₀ := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hw)
    exact pow_mul_le_mono (pow_mul_le_of_window hw hg hz hS (hc.trans (by gcongr)) large
      (eq ▸ hB.finrank_window (Nat.pow_pos (by omega)) (Nat.pow_pos (Nat.zero_lt_of_lt hw)) j)) (hrank a _) (by omega)
  obtain ⟨s, hs, max, d, hd, vw, hvw, reads⟩ := exists_nfData hX hWin.listed hWin.span ht fun a =>
    (shape a).2.2.2.2.2.trans (sc a).windows
  refine ⟨s, hs, fun a => ?_, d, hd, fun α' e' φ hφ Y _ _ few f hf => ?_⟩
  · obtain ⟨w, eq⟩ := max a
    exact eq ▸ pow_mul_le_of_le_pow (hall a w) (sc a).upper
  have hX' := hX.pull φ hφ
  have ht' := ht.pull φ hφ
  obtain ⟨hY, New, _, _, q, hask, hdet⟩ := h e' φ hφ _ Y (fun _ => Unit) (fun _ _ x => x) (fun _ x => x) hX' (by ptime)
    (by ptime) (fun a => ⟨fun _ => ⟨(), rfl⟩, (size _).2.2, few a⟩) f hf
  obtain ⟨χ, hχ, eq⟩ := exists_normalForm_of_asks (d := fun a => d (φ a)) hX' hY ht' (hs.pull φ hφ) (ht'.powConst 2)
    ((bd.pull φ hφ).two_pow_of_le fun a => Nat.pow_le_pow_right ((sc _).pos.trans_le (sc _).le) (by decide))
    (fun a => (sc _).pos.trans_le (sc _).le) (hd.pull _ (hφ.ext_map _)) (hvw.pull φ hφ) (fun a => reads (φ a))
    (hask.mono le_rfl (fun a => (sc _).inputs) (fun a => (sc _).gates _ le_rfl) fun a => (sc _).answers) hdet
  refine ⟨χ, hχ.mono fun p => (sc _).programs _ ?_, eq⟩
  obtain ⟨w, eq⟩ := max (φ p.1)
  exact (Nat.add_le_add ((eq.trans_le (hrank _ _)).trans (size _).2.2) (few _)).trans_eq (two_mul _).symm

end Pke.UNormalForm
