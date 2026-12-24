import Vrf.Transparency.Proof.WeakPrf
import Vrf.Transparency.Proof.Binding
import Vrf.Transparency.Proof.Even
import Vrf.Transparency.Proof.Alternating
/-! # One generation over an ideal permutation, and the sizes of Ascon's maps -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
variable {B Q Q' α σ : Type} {A : Q → Type} {A' : Q' → Type}

/-- A host that passes calls to the permutation on. -/
def passing (h : (x : Q) → σ → Prog Q' A' (A x × σ)) : (x : (Bool × B) ⊕ Q) → σ →
    Prog ((Bool × B) ⊕ Q') (Two (fun _ => B) A') (Two (fun _ => B) A x × σ)
  | .inl z, s => (·, s) <$> call (Sum.inl z)
  | .inr c, s => right (h c s)
theorem fixing_right (P : Equiv.Perm B) (p : Prog Q A α) : fixing P (right p) = p := by
  rw [fixing, right, via_via]; simp [via_self]
theorem serve_fixing (h : (x : Q) → σ → Prog Q' A' (A x × σ)) (P : Equiv.Perm B)
    (D : Prog ((Bool × B) ⊕ Q) (Two (fun _ => B) A) α) (s : σ) : (fixing P D).serve h s = fixing P (D.serve (passing h) s) := by
  rw [fixing, fixing, serve_via, via_serve]; congr 1; funext c s
  cases c
  · simp [passing]
  · simp only [serve_call, passing]; exact (fixing_right P _).symm
theorem spends_right {o : (Bool × B) ⊕ Q → Bool} {p : Prog Q A α} {T : α → ℕ → Prop} : ∀ {n},
    Law.Spends (fun c => o (.inr c)) p n T → Law.Spends o (right (R := fun _ => B) p) n T := by
  induction p with
  | ret a => exact id
  | draw l k ih => exact fun h b hb => ih b (h b hb)
  | ask x k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
theorem spends_none {p : Prog Q A α} {n : ℕ} : Law.Spends (fun _ => false) p n fun _ m => n ≤ m := by
  induction p with
  | ret a => exact le_rfl
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨by simp, ih⟩
theorem asconSized : AsconSized := by
  refine ⟨fun B _ _ e => ?_, fun _ _ => rfl⟩
  have hB : card B = 2 ^ 320 := by rw [← card_congr e.toEquiv]; simp [Ascon.State, Ascon.Lane]
  have hK : card (Ascon.Key (ZMod 2)) = 2 ^ 128 := by simp [Ascon.Key, Ascon.Lane]
  have o : Function.Injective (e.toAddMonoidHom.comp outShort) := fun a b h => by
    have := congrArg Ascon.unlin (e.injective h)
    simp only [outShort, AddMonoidHom.mk'_apply, Ascon.unlin_lin] at this
    exact Prod.ext (congrFun this 3) (congrFun this 4)
  have r : Nat.card (e.toAddMonoidHom.comp outShort).range = 2 ^ 128 := by
    rw [← hK, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr (AddMonoidHom.ofInjective o).toEquiv).symm
  refine ⟨⟨hB, hK, fun a b h => Prod.ext (congrFun (e.injective h) 1) (congrFun (e.injective h) 2), r⟩,
    ⟨hB, by simp [hK], fun a b h => ?_, ?_⟩⟩
  · have := e.injective h
    refine Prod.ext (Prod.ext (congrFun this 0) (congrFun this 4)) (funext fun i => ?_)
    have := congrFun (congrFun this 2) (i.val : ZMod 64)
    fin_cases i <;> exact this
  · rw [← r, ← AddMonoidHom.comp_assoc, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.2 Prod.fst_surjective,
      ← AddMonoidHom.range_eq_map]
end Vrf.Transparency.Ideal
