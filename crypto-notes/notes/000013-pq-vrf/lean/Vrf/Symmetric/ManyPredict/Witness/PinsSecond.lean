import Vrf.Symmetric.ManyPredict.Main
/-! # Pins: what a peek shows and what the marks count -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Ascon Qrom Fintype Symmetric.Ideal
open Vrf.Core hiding Played
open Keys (Key)

/-- A test shows what see shows at both secrets, a check compares with the value, and the further secret is uniform. -/
theorem probed_pins {Q K A Pk : Type} {R : Q → Type} [Fintype A] [Nonempty A] {Seen : Pk → Type} (C : Keyed Q R K)
    (see : Option (C.Key × A) → (p : Pk) → Seen p) (pk k) : let S := probedBy C see
    (∀ p, S.peek pk (.inl p) k = pure (see (some k) p)) ∧ (∀ g, S.peek pk (.inr g) k = (fun v => decide (v = g.2)) <$> C.value pk k.1 g.1) ∧
    (∀ x, S.output pk x k = some <$> C.value pk k.1 x) ∧ S.start = C.keygen >>= fun y => sample (unif A) >>= fun a => pure (y.1, y.2, a) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
/-- The second budget counts hashes of the seed and of inputs, requests and checks, and not tests, other hashes or the permutation. -/
theorem check_marks {Z In En A Pk Ck : Type} (z : Z) (x : In) (e : En) (p : Pk) (k : Ck) (y : Block) (s i a) :
    let row {E C : Type} (f : Calls In Z ⊕ Asks E A (Pk ⊕ C) → Bool) (e : E) (k : C) := [f (.inl (.inl (.inl (.inl (.point s))))),
      f (.inl (.inl (.inl (.inr i)))), f (.inr (.output e)), f (.inr (.peek (.inr k))), f (.inr (.peek (.inl p))),
        f (.inl (.inl (.inr z))), f (.inl (.inr a))]
    row onChecks x (x, y) = [true, true, true, true, false, false, false] ∧ row onChecksAny e k = [true, true, true, true, false,
      false, false] :=
  ⟨rfl, rfl⟩
end Vrf.Symmetric.AsconVrf
