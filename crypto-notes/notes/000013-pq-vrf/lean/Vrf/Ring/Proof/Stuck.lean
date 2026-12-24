import Vrf.Ring.Statement.Stuck
import Vrf.Ring.Proof.StuckTree
import Vrf.Vole.Proof.CompleteFigures
/-! # The share of challenges with a short opening -/
noncomputable section
namespace Vrf.Ring.Code
open Classical Vrf.Vole Finset
/-- The challenge that hides leaf `n i` of group i. -/
def hides (n : Fin 11 → ℕ) : G.Chal := fun p => idx (n p.1.1) p.1.2
theorem part_hides (n) (i : Fin 11) : Gadget.part (hides n) i = idx (n i) := funext fun _ => dif_pos trivial
theorem card_challenges : Nat.card G.Chal = 2 ^ 121 := by
  have : Nat.card (Σ _ : Fin 11, Fin (10 + 1)) = 121 := by simp
  rw [Nat.card_fun, Nat.card_zmod, ← this]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial))
theorem fits_of (G : Gadget) {P : Type} {t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))} {cap c} {f : (i : Fin G.τ) → Idx (G.n i)} (e : ∀ i, Gadget.part c i = f i)
    (h : t.1.count (fun x => x.2 = f x.1) + t.2.count (fun x => x.2 = f x.1) ≤ cap) : Fits G t cap c := by
  rwa [← funext e] at h
theorem part_zero (i : Fin 11) : Gadget.part (0 : G.Chal) i = (0 : Idx 10) := funext fun _ => dif_pos trivial
theorem card_le {α β : Type} [Finite β] {p : β → Prop} (f : α → β) (h : ∀ a, p (f a)) (i : Function.Injective f) :
    Nat.card α ≤ Nat.card {b // p b} := Nat.card_le_card_of_injective (fun a => ⟨f a, h a⟩) fun _ _ e => i (Subtype.mk.inj e)
theorem card_pick : Nat.card (Bool × (Fin 11 → Fin 743)) = 2 * 743 ^ 11 := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool]
theorem shortShare : ShortShare := ⟨card_pick.ge.trans (card_le (fun x => hides (pick x))
  (fun x => ⟨fun e => pick_ne x (by rw [← part_hides, e, part_zero]), fits_of G (part_hides _) (pick_short x)⟩)
  fun x y (e : hides _ = hides _) => pick_inj (funext fun i => by simp only [← part_hides, e])), card_challenges⟩
end Vrf.Ring.Code
