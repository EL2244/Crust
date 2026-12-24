import Vrf.Ring.Statement.SharedAscon
import Vrf.Ring.Statement.Blocks
/-! # The Ascon ring VRF on the code's hash calls

Beside the two long hashes of Statement/Hashed.lean, one call gives the bits of work with the challenge, eight calls give the
matrix R and eight the weights χ, every call may give more bits than are read, and a proof repeats the answer at `grind`. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole Vrf.Ideal Vrf.Nizk
namespace Setup
variable (S : Setup) (ℓ : S.Lanes) (X M : Type)
abbrev Hash := (S.digests ℓ X M).Pt
variable {S ℓ X M}
def Hash.grind (h : S.z.D) (i : Fin S.z.counters) : S.Hash ℓ X M := .rest ⟨.grind h i, by rintro ⟨_ | _, _⟩ <;> nofun⟩
def Hash.delta (h : S.z.D) (i : Fin S.z.counters) : S.Hash ℓ X M := .rest ⟨.delta h i, by rintro ⟨_ | _, _⟩ <;> nofun⟩
/-- The challenge of a counter comes with its bits of work. Every other point is a block of its own. -/
def Hash.home : S.Hash ℓ X M → S.Hash ℓ X M | .rest ⟨.delta h i, _⟩ => .grind h i | y => y
def Hash.calls : S.Hash ℓ X M → ℕ | .rest ⟨.one _, _⟩ | .rest ⟨.chi _, _⟩ => 8 | .rest ⟨.delta .., _⟩ => 0 | _ => 1
def Hash.Read : S.Hash ℓ X M → Type
  | .rest ⟨.grind .., _⟩ => Fin S.z.den × S.G.Chal | .rest ⟨.delta .., _⟩ => Unit | y => (S.digests ℓ X M).Ans y
def Hash.ask (y : S.Hash ℓ X M) : Prog (S.Hash ℓ X M) (S.digests ℓ X M).Ans ((S.digests ℓ X M).Ans y) := Common.call y
def Hash.model : (b : S.Hash ℓ X M) → Prog (S.Hash ℓ X M) (S.digests ℓ X M).Ans b.Read
  | .rest ⟨.grind h i, _⟩ => do let a ← (Hash.grind h i).ask; let c ← (Hash.delta h i).ask; pure (a, c)
  | .rest ⟨.delta .., _⟩ => pure ()
  | .inner a => Hash.ask (.inner a) | .outer b d => Hash.ask (.outer b d)
  | .rest ⟨.salt .., p⟩ | .rest ⟨.coins .., p⟩ | .rest ⟨.keyed .., p⟩ | .rest ⟨.node .., p⟩ | .rest ⟨.leaf .., p⟩
  | .rest ⟨.label .., p⟩ | .rest ⟨.first .., p⟩ | .rest ⟨.second .., p⟩ | .rest ⟨.next .., p⟩ | .rest ⟨.third .., p⟩
  | .rest ⟨.one _, p⟩ | .rest ⟨.ask .., p⟩ | .rest ⟨.chi _, p⟩ => Hash.ask (.rest ⟨_, p⟩)
def Hash.read : (z : S.Hash ℓ X M) → z.home.Read → (S.digests ℓ X M).Ans z
  | .rest ⟨.grind .., _⟩ => Prod.fst
  | .rest ⟨.delta .., _⟩ => Prod.snd
  | .inner _ | .outer .. | .rest ⟨.salt .., _⟩ | .rest ⟨.coins .., _⟩ | .rest ⟨.keyed .., _⟩ | .rest ⟨.node .., _⟩
  | .rest ⟨.leaf .., _⟩ | .rest ⟨.label .., _⟩ | .rest ⟨.first .., _⟩ | .rest ⟨.second .., _⟩ | .rest ⟨.next .., _⟩
  | .rest ⟨.third .., _⟩ | .rest ⟨.one _, _⟩ | .rest ⟨.ask .., _⟩ | .rest ⟨.chi _, _⟩ => id
instance (y : S.Hash ℓ X M) : Fintype ((S.digests ℓ X M).Ans y) := by cases y <;> infer_instance
instance (y : S.Hash ℓ X M) : Nonempty ((S.digests ℓ X M).Ans y) := by cases y <;> infer_instance
instance (y : S.Hash ℓ X M) : Fintype y.Read := by unfold Hash.Read; split <;> infer_instance
instance (y : S.Hash ℓ X M) : Nonempty y.Read := by unfold Hash.Read; split <;> infer_instance
variable (S ℓ X M)
/-- The outputs of the calls, and how the answers are cut out of them. What is left over is `E`. -/
structure Outputs where
  (U E : S.Hash ℓ X M → Type)
  [finU : ∀ b, Fintype (U b)] [finE : ∀ b, Fintype (E b)] [neU : ∀ b, Nonempty (U b)] [neE : ∀ b, Nonempty (E b)]
  split : ∀ b, (Fin b.calls → U b) ≃ b.Read × E b
def blocks (u : S.Outputs ℓ X M) : Blocks (S.digests ℓ X M).Ans :=
  { u with B := _, n := Hash.calls, M := Hash.Read, home := Hash.home, model := Hash.model, read := Hash.read }
/-- The answer at `grind` for the counter of a proof. -/
def ground (s : S.St X M) (π : Proof (S.whole X M).ops) : Prog (S.Point X M) Pt.Ans ℕ := do
  let σ ← (S.whole X M).ops.salt s π.sent
  let some (f, q) ← (S.whole X M).ops.recover σ π | pure 0
  let h ← (S.whole X M).ops.C.replay s σ f q π.later
  Fin.val <$> at' (.grind h π.later.ctr)
variable [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M)
def tag (s : (S.coded ℓ X M W₀).St × (S.coded ℓ X M W₀).C) (π : (S.coded ℓ X M W₀).Pf) :
    Prog (S.coded ℓ X M W₀).Z (S.coded ℓ X M W₀).RZ ℕ := (S.ground X M s π).via (S.digests ℓ X M).run
/-- **The Ascon ring VRF on the code's calls.** -/
abbrev called := (S.coded ℓ X M W₀).recut (S.blocks ℓ X M u) (S.tag ℓ X M W₀)
end Setup

/-- The goals of part 2 are not spoilt by more outputs. -/
def GoalsGrow : Prop := ∀ X V Y B : Type, (∀ j (x : Fin j → X) (A : Fin j → Finset Y), Goal.Grows (V := V) (B := B) (hitsAll x A)) ∧
  ∀ m c (input : B → X) (A : List (Event X V Y B) → B → Finset Y), Goal.Grows (steers m c input A)
/-- **Theorem 1, parts 1 and 2, on the code's calls.** Each of the owner's `h` calls counts twice. -/
def CalledAnyKey : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M Y B : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World)
    (u : S.Outputs ℓ X M), S.Small → ∀ (β : PMF B) (A : (S.called ℓ X M W₀ u).Owner Y B) (o) (a h q s n c : ℕ), A.Fits o a h q s n c →
  let C := S.called ℓ X M W₀ u; let R := S.coded ℓ X M W₀; let A' := R.recutOwner _ _ A
  let N : ℝ := 2 * h + n * S.nv X M; let ε := extErr N + N ^ 2 / 2 ^ 256
  C.surplus β A ≤ ε + coll R.F (R.collR β A') ∧ ∀ L : Labeller R.F, C.wrong β L A ≤ ε + com L (R.comR β A') ∧
    ∀ Φ, Φ.Grows → C.reaches β Φ A ≤ trial β Φ (R.player L A') + ε + com L (R.comR β A')
/-- **Parts 3 and 4, on the code's calls.** The reduction also computes the repeated bits of each proof, with nv + 16 calls. -/
def CalledHonest : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M), S.Small →
  ∀ (U : ℕ) (o) (a h v n : ℕ), n ≤ 2 ^ 94 →
  let C := S.called ℓ X M W₀ u; let R := S.coded ℓ X M W₀; let nv := S.nv X M; let stuck := n * (S.whole X M).faker.stuck
  let h' : ℝ := 2 * h + (nv + 16) * n
  (∀ A : C.Attacker U Prop, A.Fits o a h v n → let A' := R.recutAttacker _ _ A; let N : ℝ := h' + 2 * n * nv
    |C.real A - R.ideal A'| ≤ zkErr h' n N + 2 * N ^ 2 / 2 ^ 256 + stuck
      + max (prf R.F (R.prfR A')) (prf R.F (R.prfR (R.flip A'))) + U / 2 ^ 160) ∧
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (A : C.Forger U Y) (q : ℕ), Fintype.card Y = 2 ^ 256 → A.Fits o a h v n q →
    let A' := R.recutForger _ _ A; let N : ℝ := h' + nv + 16 + 2 * n * nv; let N' : ℝ := h' + (n + 1) * nv
    C.real (C.judged A) ≤ zkErr (h' + nv + 16) n N + 2 * N ^ 2 / 2 ^ 256 + stuck + extErr N' + N' ^ 2 / 2 ^ 256
      + coll R.F (R.forgeColl A') + prf R.F (R.forgePrf A') + (q + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
/-- **Completeness on the code's calls.** An honest proof fails only if no counter is valid. -/
def CalledComplete : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M : Type) [Fintype X] (W₀ : Ideal.World) (u : S.Outputs ℓ X M),
  S.G.Exact → LinearIndependent (ZMod 2) S.β → let C := S.called ℓ X M W₀ u; C.Γ.Complete C.ν fun h => S.stall (2 * h)

end Vrf.Ring
