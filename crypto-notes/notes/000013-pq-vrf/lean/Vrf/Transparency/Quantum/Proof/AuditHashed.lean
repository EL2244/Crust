import Vrf.Transparency.Quantum.Statement.AuditHashed
import Vrf.Transparency.Quantum.Proof.TreeHash
import Vrf.Transparency.Quantum.Proof.Audit
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Merkle Agreement
theorem over_le {X N : Type} [Fintype X] [Fintype N] [Nonempty N] {f a b : (X → N) → ℝ} {ε : ℝ} (h : ∀ g, f g ≤ ε + (a g + b g)) :
    overHashes f ≤ ε + overHashes a + overHashes b := by
  have e : ε = ∑ _g : X → N, ε / Fintype.card (X → N) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  rw [e, overHashes, overHashes, overHashes, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => by rw [← add_div, ← add_div, add_assoc]; gcongr; exact h g
theorem given_counted {X N Q α : Type} {R : Q → Type} {o : Q → Bool} {q d h} {B : Prog (X ⊕ Q) (Two (fun _ => N) R) α} (g : X → N)
    (c : Counted all (Sum.elim (fun _ => false) o) 1 q d h B) : Counted all o 1 q d h (Select.given g B) :=
  (((Qrom.counting.2.1 _ _ _ B _ _).2 1 q d h c).2.2.2 _ R (fun x => Select.given g (call x)) all o 1 fun
    | .inl _ => trivial
    | .inr x => ⟨rfl, by cases e : o x <;> simp [e], fun _ => trivial⟩).mono le_rfl le_rfl le_rfl (one_mul h).le |> fun x => by simpa only [Select.given, via_call] using x
theorem auditHashed : AuditHashed := by
  intro G₀ G U Y Key Pub Pk D N Z P K R₀ R V _ _ _ L pub zero bits Γ E E₀ ε q d h q' d' h' m ⟨d₀⟩ ⟨x₀⟩ nd hE h₀ s W t T hits
  have all' : (all : Point Pk Y D N ⊕ G ⊕ Z → Bool) = Sum.elim all all := funext fun x => by cases x <;> rfl
  obtain ⟨x, y⟩ := treeHash G U Y Pub Pk D N Z P R V zero bits x₀ W all q' d' h' m (Core.Proof.whole_tabled (Core.Proof.whole_beside hE h₀) _)
  have a g := (audit _ G _ _ _ _ Pk D N _ _ _ _ R _ L pub (T g) Γ d₀ nd).2 E E₀ ε q d h hE h₀ s
  exact ⟨fun B c c' => (over_le fun g => (a g).1 _ (given_counted g c)).trans (add_le_add_right (x B (all' ▸ c')).2.2 _),
    fun B i ap c c' l => (over_le fun g => (a g).2 i (ap g) _ (given_counted g c)).trans (add_le_add_right (y B (all' ▸ c') l).2.2 _)⟩
end Vrf.Transparency.Post
