import Vrf.Hash.Signed.Statement
import Vrf.Hash.Lottery.Statement.Late
/-! # Secrecy with corruption, beside signing keys

The attacker may take an owner's lottery seed, its signing state, or both, each at any time. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Quantum Clock Lottery
variable {X : Type} {n : ℕ} (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (S : Side (Fin n → Node) X) (account : Fin n → Node)
abbrev Raider := S.Player (Two (fun _ : X => Node) (T.Raid n)) Prop
/-- In the real game S hashes with the lottery's oracle. In the ideal game it hashes with the simulator's. -/
def raided (A : Raider T S) : ℝ := (rom X).Pr ((S.beside (T.raid f account)).run A ())
def robbed (A : Raider T S) : ℝ := (T.robber f account).ideal T ((S.inside fun x => .ask (Sum.inl x) .ret).run A)
/-- The bound on secrecy, beside any honest program with c hashes at the start and b for each request. -/
def Raided : Prop := ∀ (X : Type) (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (c b n : ℕ) (S : Side (Fin n → Node) X)
  [∀ x, Nonempty (S.Reply x)] account A (q d h r : ℕ), S.Costs c b → Side.Plays Sum.isLeft q d h r A →
  let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
  |raided T f S account A - robbed T f S account A| ≤ 2 * √(q * d * δ) + (h + c + b * r) * δ +
    (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip
/-- The signed lottery of 514 B, with up to 2^36 owners under any salts. -/
def RaidedPage : Prop := ∀ (X Msg Pk : Type) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point (eights 13) (Pk × Msg) ↪ X)
  pk n (ρ : Fin n → Half) account (q d h r : ℕ), let S := signers (fun u => E (ρ u)) (fun y u => pure (y u)) pk
  ∀ A : Raider oneBeacon S, n ≤ 2 ^ 36 → Side.Plays Sum.isLeft q d h r A →
    |raided oneBeacon f S account A - robbed oneBeacon f S account A| ≤
      2 * √(q * d) / 2 ^ 64 + (h + r / 2 ^ 64) / 2 ^ 128 + 2 ^ (-140 : ℤ)
end Vrf.Hash.Signed
