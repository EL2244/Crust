import Vrf.Hash.Signed.Proof.Games
import Vrf.Hash.Signed.Statement.Raid
/-! Secrecy with corruption, from the lemma and Theorem 3. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Quantum Clock Lottery
theorem raids : Raided := fun X T f c b n S _ account A q d h r hc u => by
  have : ∀ x, Nonempty (T.Reply n x) := fun x => by cases x <;> infer_instance
  have := two (R := T.Reply n) (R' := fun _ : Fin n => Node)
  have := two (R := fun _ : X => Node) (R' := T.Raid n)
  have := two (R := Two (fun _ : X => Node) (T.Raid n)) (R' := S.Reply)
  rw [raided, joint S (fun x => .ask (Sum.inl x) .ret) A _ fun _ _ => rfl]
  have k := ((Lottery.corruption.1 X T n f account).2 _ _ _ _ (((absorbs _ _ _ _ _ S (fun x => .ask (Sum.inl x) .ret) A).2 _ c b q d h r hc
    fun _ => by exact ⟨le_rfl, fun _ => trivial⟩).2 u)).2
  push_cast at k
  exact k
theorem raidsPage : RaidedPage := fun X Msg Pk f E pk n ρ account q d h r A hn u =>
  have := replies (n := n) (Msg := Msg) (eights 13)
  (raids X oneBeacon f _ _ n _ account A q d h r (costs E pk ρ) u).trans (figure q d h r hn)
end Vrf.Hash.Signed
