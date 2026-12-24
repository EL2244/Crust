import RecursiveGate.Interface
import WideChildText.SubCubeFolds
/-! Lengths of the points of a run, for every kind of shape. -/
open Finset
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.ProductDecider
theorem len_Rn {α} (n) (f : ℕ → α) : (Rn n f).length = n := by simp [Rn]
theorem Rn_add {α} (m n) (f : ℕ → α) : Rn (m + n) f = Rn m f ++ Rn n fun i => f (m + i) := by simp [Rn, List.range_add]
theorem rp_len (G s) : ∀ l n a, chain s l n → (rp G s l a).length = n.m
  | [], _, _, h => by simp only [rp, cns, List.length_append, len_Rn, h.2.2]; omega
  | _ :: l, _, _, h => by simp only [rp, cns, List.length_append, len_Rn, h.2.2.1, rp_len G s l _ _ h.2.2.2.2]
theorem ru_len (G o) : ∀ l n a, chainU l n → (ru G o l n a).length = n.m
  | [], _, _, _ => len_Rn ..
  | _ :: l, _, _, h => by simp only [ru, cnf, List.length_append, len_Rn, h.2.2.1, ru_len G o l _ _ h.2.2.2.2]
theorem pt_len (G) {S} (k : Sx.Ok S) : let p := pt G S; let n := (Sx.s S).nb; p.xz.length = n + 8 ∧ p.rl.length = 8 ∧ p.rw.length = n + 8 ∧ (S.isRight → p.gp.length = n - 11 + 15 ∧ n - 10 = n - 11 + 1) := by
  obtain ⟨e, ⟨s, rfl, h⟩ | ⟨w, rfl, h⟩⟩ | ⟨w, e, h, r, y⟩ | ⟨w, e, h, r, y⟩ := k.cases <;> rw [pt, e]
  · have := h.2.2.2.1; simp [ptP, Sx.s, rp, cns, len_Rn]; omega
  · have := h.2.2.1; have := h.2.2.2.1; simp [ptP, Sx.s, cns, len_Rn, rp_len _ _ _ _ _ h.2.1]; omega
  · have a := h.2.1; have b := h.2.2; rw [← (Sx.un_s e).1, r, Option.elim_some, if_neg y]; split at b <;> simp [ptU, cns, cnf, len_Rn, ru_len _ _ _ _ _ h.1, *] <;> omega
  · have a := h.2.1; rw [← (Sx.un_s e).1, r, Option.elim_some, if_pos y]; simp [ptR, cns, len_Rn, rp_len _ _ _ _ _ h.chain]; omega
end RecursiveGate
