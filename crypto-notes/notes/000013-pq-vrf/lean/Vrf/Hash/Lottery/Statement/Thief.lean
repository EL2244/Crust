import Vrf.Hash.Lottery.Statement.Fixed
import Vrf.Hash.Lottery.Statement.Broken
/-! # What a late thief of an honest key can show, and what it can know before

These steps lead from secrecy with corruption to the wins that a thief can show. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum.Textbook
/-- **A stolen key.** Under an honestly made key each accepted ticket is the owner's own claim, or two points collide among
those of the verifier and those that check the owner's opening of a position in that window. -/
def Stolen : Prop := ∀ (T : Terms) (g : Fn) seed account β t r π y, let pk := ChainTree.key (M := Id) g T.shape seed
  T.verify (M := Id) g pk account β t r π = some y → T.claim (M := Id) g seed pk account β t r = some (y, π) ∨
    ∃ n < T.m, let p := T.position (t / T.window) n
      Clash g (T.checked g pk account β t r π ++ (ChainTree.root (noted g) T.shape p (ChainTree.prove (M := Id) g T.shape seed p)).2)
/-- **Exposed slots.** A ticket hashes to each ticket that the owner can claim for an earlier slot on its chain. -/
def Exposed : Prop := ∀ (T : Terms) (g : Fn) seed pk account β (t t' : Fin T.slots) r r' y y' π π',
  T.claim (M := Id) g seed pk account β t r = some (y, π) → T.claim (M := Id) g seed pk account β t' r' = some (y', π') →
  t' ≤ t → T.chain t' = T.chain t → ∃ k < T.shape.L, π' = (ChainTree.down (M := Id) g k π.1, π.2)
/-- **Unexposed slots.** In the ideal lottery, whatever the earlier trials l of its window, a slot wins at the rate r with
chance at most r + 2^-256. The chance is at least r if l has fewer than m successes. -/
def Unexposed : Prop := ∀ (T : Terms) (r : Rate) (t : ℕ) (l l' : List (Option Node)), T.allows r →
  let w := pr T.trial fun v => ∃ c ∈ T.pick t 0 (l ++ v :: l'), c.slot = t + l.length ∧ T.admits r c.output
  w ≤ r.real + 2 ^ (-256 : ℤ) ∧ (l.reduceOption.length < T.m → r.real ≤ w)
/-- Two slots, one position and the cap 1/2. -/
def single : Terms := ⟨2, 2, 2, 1, 0, half, by decide, by decide, by decide, by decide⟩
/-- Later slots do tell about earlier ones. If slot 1 is not a candidate, slot 0 is one with chance 2/3, above the cap. -/
def Tied : Prop := pr single.lottery (fun L => ∀ c ∈ L, c.slot ≠ 1) = 3 / 4 ∧
  pr single.lottery (fun L => (∀ c ∈ L, c.slot ≠ 1) ∧ ∃ c ∈ L, c.slot = 0) = 1 / 2
end Vrf.Hash.Lottery
