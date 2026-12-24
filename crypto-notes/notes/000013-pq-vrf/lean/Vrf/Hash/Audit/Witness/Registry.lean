import Vrf.Hash.Audit.Many
import Vrf.Hash.Audit.Witness.Many
/-! # Pins: the game on any number of registrations, its bound for both kinds of tree, and the accounts of the deadline -/
noncomputable section
namespace Vrf.Hash.Audit.Witness
open Classical Common Vrf.Core
/-- After any number of registrations a hash is answered by the oracle, and each place of the list counts. -/
def Served : Prop := ∀ (X Msg : Type) k (H : Pt k Half Msg → Prog X (Nodes X) Node) ν win,
  let G := registry H ν win
  G.first () = pure ((), []) ∧ (∀ x (l : List (k.Key Half)), G.host (.inl x) l = (·, l) <$> call x) ∧
  (∀ (l : List (k.Key Half)) i (h : i < l.length) f, G.last (i, f) l = win l[i] f) ∧ ∀ E A, among H E win A ν = E.Pr (G.run A ())
/-- The bound at 2^20 slots for any number of registrations: a table, and 2^10 chains of 2^10 slots. -/
def Kinds : Prop := ∀ z ∈ [(Kind.table 20 (by decide), 44), (.chains ⟨10, 1024, by decide, by decide⟩ (by decide), 2070)],
  ∀ (X Msg : Type) (e : Pt z.1 Half Msg ↪ X) A (q n : ℕ), Law.Calls Sum.isLeft (A ()) q → Law.Calls Sum.isRight (A ()) n →
    let b : ℝ := (q + z.2) / 2 ^ 128 + n ^ 2 / 2 ^ 129 + 3 * n * q / 2 ^ 192
    among (oracle e) (rom X) (twoWays (oracle e)) A ≤ b ∧ among (oracle e) (rom X) (forked (oracle e)) A ≤ b + birthday (q + z.2)
/-- At the deadline each account keeps the root that it was sent, and the last step judges the account that it names. -/
def Accounts : Prop := ∀ (X Y Acc B S In N : Type) Th (lift : S ↪ In) (join : N × N ↪ In) (χ : PMF B) h q₀ b (r : Acc → N) n,
  let G := deadline (X := X) (Y := Y) Th lift join χ h q₀
  G.host (.inr (.register r)) (some b, none, n) = pure ((), some b, some r, n) ∧ ∀ a c π π',
    G.last (a, c, π, π') (some b, some r, n) = do
      let u ← accepts (Th (a, b)) join h (r a) c (lift π.1, π.2); let u' ← accepts (Th (a, b)) join h (r a) c (lift π'.1, π'.2)
      pure (n ≤ q₀ ∧ u ∧ u' ∧ π ≠ π')
theorem served : Served := fun _ _ _ _ _ _ =>
  ⟨rfl, fun _ _ => rfl, fun l i h f => by simp only [registry, List.getElem?_eq_getElem h, Option.elim_some], fun _ _ => rfl⟩
theorem kinds : Kinds := fun z hz X Msg e A q n a b => by
  have := registrations X Msg z.1 e A q n a b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl <;> simp only [Kind.L, Kind.h] at this <;> norm_num at this ⊢ <;> exact this
theorem registryPins : Served ∧ Kinds ∧ Accounts :=
  ⟨served, kinds, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩⟩
end Vrf.Hash.Audit.Witness
