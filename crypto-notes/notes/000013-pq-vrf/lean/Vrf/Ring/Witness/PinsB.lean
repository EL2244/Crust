import Vrf.Ring.Proof.FiguresCode
import Vrf.Ring.Proof.Called
import Vrf.Ring.Proof.SharedAscon
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Vrf.Ideal Vrf.Nizk
variable {W : Ideal.World} {K X M V Y T : Type} (S : Scheme W K X M V)
/-- Pin: the verifier on the code's calls accepts what the model's accepts, with the true tag and with no other. -/
theorem recut_pin (β : Blocks S.RZ) (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T) (s π t t') (h : S.Γ.verify s π = pure true)
    (e : tag s π = pure t) : (S.recut β tag).Γ.verify s (π, t') = pure (decide (t = t')) := by
  simp only [h, e]; rfl
variable [Fintype K] [Nonempty K] (L : S.Listed) (U : ℕ)
/-- One call, and then the result. -/
def oneCall {Q α : Type} {R : Q → Type} (z : Q) (a : α) : Prog Q R α := .ask z fun _ => .ret a
/-- Pins: one call of each kind fits the budget that counts it, and no smaller one. -/
theorem plays_pin (w : W.Z) (z : S.Z) (y : X × V) (r : ((L.vrf Y).system U false).Ask) (pk : Fin U → V) :
    let one (c : ((W.Z ⊕ S.Z) ⊕ X × V) ⊕ ((L.vrf Y).system U false).Ask) : ((L.vrf Y).system U false).Player Unit := fun _ => oneCall c ()
    (L.Plays (one (.inl (.inl (.inl w)))) (fun _ => true) 1 0 0 0 ∧ ∀ h q n, ¬ L.Plays (one (.inl (.inl (.inl w)))) (fun _ => true) 0 h q n) ∧
    (L.Plays (one (.inl (.inl (.inr z)))) (fun _ => true) 0 1 0 0 ∧ ∀ a q n, ¬ L.Plays (one (.inl (.inl (.inr z)))) (fun _ => true) a 0 q n) ∧
    (L.Plays (one (.inl (.inr y))) (fun _ => true) 0 0 1 0 ∧ ∀ a h n, ¬ L.Plays (one (.inl (.inr y))) (fun _ => true) a h 0 n) ∧
    (L.Plays (one (.inr r)) (fun _ => true) 0 0 0 1 ∧ ∀ a h q, ¬ L.Plays (one (.inr r)) (fun _ => true) a h q 0) := by
  intro one
  refine ⟨⟨?_, fun _ _ _ f => absurd (f.world pk).1 (Nat.not_succ_le_zero 0)⟩, ⟨?_, fun _ _ _ f => absurd (f.hash pk).1 (Nat.not_succ_le_zero 0)⟩,
    ⟨?_, fun _ _ _ f => absurd (f.out pk).1 (Nat.not_succ_le_zero 0)⟩, ?_, fun _ _ _ f => absurd (f.asks pk).1 (Nat.not_succ_le_zero 0)⟩ <;>
  exact ⟨fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ => ⟨le_rfl, fun _ => trivial⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
theorem owns_pin (w : W.Z) (z : S.Z) (y : X × V) (c : (L.vrf Y).Claim) :
    let one (x : (W.Z ⊕ S.Z) ⊕ X × V) : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim) := fun _ => oneCall x [c]
    (L.Owns (one (.inl (.inl w))) (fun _ => true) 1 0 0 1 ∧ ∀ h q m, ¬ L.Owns (one (.inl (.inl w))) (fun _ => true) 0 h q m) ∧
    (L.Owns (one (.inl (.inr z))) (fun _ => true) 0 1 0 1 ∧ ∀ a q m, ¬ L.Owns (one (.inl (.inr z))) (fun _ => true) a 0 q m) ∧
    (L.Owns (one (.inr y)) (fun _ => true) 0 0 1 1 ∧ ∀ a h m, ¬ L.Owns (one (.inr y)) (fun _ => true) a h 0 m) ∧
    ∀ a h q, ¬ L.Owns (fun _ => .ret [c]) (fun _ => true) a h q 0 := by
  intro one
  refine ⟨⟨?_, fun _ _ _ f => absurd f.world.1 (Nat.not_succ_le_zero 0)⟩, ⟨?_, fun _ _ _ f => absurd f.hash.1 (Nat.not_succ_le_zero 0)⟩,
    ⟨?_, fun _ _ _ f => absurd f.out.1 (Nat.not_succ_le_zero 0)⟩, fun _ _ _ f => absurd f.short (Nat.not_succ_le_zero 0)⟩ <;>
  exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩, fun _ => le_rfl⟩
end Vrf.Ring.Witness
