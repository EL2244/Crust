import Vrf.Ring.Statement.Listed
import Vrf.Ring.Statement.Hashed
import Vrf.Vole.Statement.Complete
import Vrf.Nizk.Statement.Reductions
import Common.Laws
/-! # The Ascon ring VRF in the shared games, with all errors put in -/
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ideal Vrf.Vole

/-! ## Two lists with one root -/
/-- `Scheme.Listed.twins` for a form of ring alone. -/
def Members.twins {W : Ideal.World} {V : Type} (T : Members W V) (ring : List V → Option T.Ring)
    (B : Prog W.Z W.R (List V × List (List V))) : ℝ := W.Pr fun ω => do
  let r ← B
  pure (∃ l ∈ r.2, l ≠ r.1 ∧ ∃ g ∈ ring r.1, ∃ g' ∈ ring l, (T.root g).val ω = (T.root g').val ω)
/-- No ring has two names. -/
def OneName {V G : Type} (ring : List V → Option G) : Prop := ∀ l l' g, g ∈ ring l → g ∈ ring l' → l = l'
/-- A table is its own root. The reductions name one list a request. -/
def Twins : Prop :=
  (∀ (W : Ideal.World) (V : Type) (N : ℕ) (B), (table W V N).twins (table W V N).spelled B = 0) ∧
  ∀ (W : Ideal.World) (K X M V Y α : Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed),
    (∀ B, L.twins B = S.T.twins L.ring B) ∧ ∀ (U n : ℕ) (A : ((L.vrf Y).system U false).Player α) list,
      (∀ pk, (A pk).Calls second n) → Leaves (·.2.length ≤ n) (L.twinR A list)

/-! ## Completeness, and the simulator under superposed calls -/
/-- All counters fail at one of q + 1 digests, or at one of all digests. -/
def Setup.stall (S : Setup) : ℕ → ℝ := Vole.stall S.z (valid S.G S.z (Fits S.G S.tree S.cap))
/-- An honest proof fails only if no counter is valid, in both layouts of the hashes. -/
def AsconComplete : Prop := ∀ (S : Setup) (X M : Type), S.G.Exact → LinearIndependent (ZMod 2) S.β →
  (S.system X M).Complete Pt.law S.stall ∧ ∀ ℓ : S.Lanes, (S.codedSystem ℓ X M).Complete ((S.digests ℓ X M).law Pt.law) S.stall
/-- The simulator answers a call of any oracle from at most one value, with no draw and no trace. -/
def BlindStill : Prop := ∀ (W : Ideal.World) (K X M V Y : Type) [Fintype K] [Nonempty K] [Fintype V] [Nonempty V] [Fintype Y]
  [Nonempty Y] (S : Scheme W K X M V) (L : S.Listed) (U : ℕ), (L.blind Y U).Still (unif Y) 1

/-! ## Budgets -/
namespace Scheme.Listed
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype K] [Nonempty K]
/-- An attacker with no honest party makes at most `a` marked calls to the public oracles, `h` to the proof system's hashes and
`q` to `H′`, and hands in at most `m` proofs. -/
structure Owns (A : Unit → Prog _ (S.Hashes Y) (List (L.vrf Y).Claim)) (o : W.Z → Bool) (a h q m : ℕ) : Prop where
  world : (A ()).Calls (fun | .inl (.inl z) => o z | _ => false) a
  hash : (A ()).Calls (· matches .inl (.inr _)) h
  out : (A ()).Calls second q
  short : Core.Short m A
/-- An attacker beside honest members makes such calls and at most `n` requests. -/
structure Plays {U : ℕ} (A : ((L.vrf Y).system U false).Player α) (o : W.Z → Bool) (a h q n : ℕ) : Prop where
  world : ∀ pk, (A pk).Calls (fun | .inl (.inl (.inl z)) => o z | _ => false) a
  hash : ∀ pk, (A pk).Calls (· matches .inl (.inl (.inr _))) h
  out : ∀ pk, (A pk).Calls onOut q
  asks : ∀ pk, (A pk).Calls second n
end Scheme.Listed

/-! ## The Ascon ring VRF with the code's hashes -/
/-- **The headline.** Rings are the lists of `N` keys and outputs have 256 bits. What is left are the assumptions on Ascon's
mode, at named programs. -/
def CodedShared : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World)
    (L : (S.coded ℓ X M W₀).Listed) (o) (a h q n : ℕ), S.Small → Fintype.card Y = 2 ^ 256 → L.ring = (table _ Block S.N).spelled →
  let R := S.coded ℓ X M W₀; let P := L.vrf Y; let E := R.hashes Y; let nv := S.nv X M
  let ext (N : ℝ) := extErr N + N ^ 2 / 2 ^ 256
  let zk (h : ℝ) := zkErr h n (h + 2 * n * nv) + 2 * (h + 2 * n * nv) ^ 2 / 2 ^ 256 + n * (S.whole X M).faker.stuck
  (∀ A, L.Owns A o a h q n → let B := L.toOwner A
    (∀ plain, P.wrong E (R.truth Y plain) A ≤ ext (h + n * nv) + com (anyLabeller R.F) (R.comR (.pure ()) B)) ∧
    P.exceeds E A ≤ ext (h + n * nv) + coll R.F (R.collR (.pure ()) B)) ∧
  ∀ U : ℕ, (∀ A, L.Plays A o a h q n → (∀ pk, Leaves (·.2.1.length = S.N) (A pk)) →
      (P.system U false).chance E P.gaps A ≤ S.stall (h + (S.np X M + 16) * n)) ∧
    (n ≤ 2 ^ 94 →
      let forge (B : R.Forger U Y) := zk (h + nv + 16) + ext (h + (n + 1) * nv) + coll R.F (R.forgeColl B)
        + prf R.F (R.forgePrf B) + (q + n + 2) ^ 2 / 2 ^ 257 + U / 2 ^ 160
      (∀ d A, L.Plays A o a h q n → (P.system U false).chance E P.forges A ≤ forge (L.toForger d A)) ∧
      (∀ d A, L.Plays A o a h q n → (P.system U false).chance E P.frames A ≤
        forge (L.toFramer d A) + coll R.F (L.pairR A) + (q + n + 2) ^ 2 / 2 ^ 257 + U ^ 2 / 2 ^ 160) ∧
      ∀ A, L.Plays A o a h q n → let B := L.toValues A
        Core.Ring.Blind.delta E (L.blind Y U) (unif Y) A ≤ zk h + max (prf R.F (R.prfR B)) (prf R.F (R.prfR (R.flip B)))
          + U / 2 ^ 160 + (q + n) * U / 2 ^ 320 + n * U / 2 ^ 256)
/-- The marked calls of these named programs, with the pairs presented or the values asked for, if finding a place takes no call. -/
def CodedCalls : Prop := ∀ (S : Setup) (ℓ : S.Lanes) (X M Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World)
    (L : (S.coded ℓ X M W₀).Listed) (o) (a h q n : ℕ), (∀ l v, (L.path l v).prog.Calls o 0) →
  let R := S.coded ℓ X M W₀; let o' {E : Type} : _ ⊕ E → Bool := Sum.elim o fun _ => true
  (∀ A, L.Owns (Y := Y) A o a h q n → (R.comR (.pure ()) (L.toOwner A)).Calls o' (a + q + n * (S.N + 4)) ∧
    (R.collR (.pure ()) (L.toOwner A)).Calls o (a + 3 * n)) ∧
  ∀ U : ℕ, let Forge (B : R.Forger U Y) := (R.forgeColl B).Calls o (a + U + 4 * n + 4) ∧
      (R.forgePrf B).Calls o' (a + U + 4 * n + 4 + 4 * (h + S.nv X M + 16))
    (∀ d A, L.Plays A o a h q n → Forge (L.toForger d A)) ∧
    (∀ d A, L.Plays A o a h q n → Forge (L.toFramer d A) ∧ (L.pairR A).Calls o (a + 2 * U + 4 * n)) ∧
    ∀ A, L.Plays (Y := Y) (U := U) A o a h q n → ∀ B ∈ [L.toValues A, R.flip (L.toValues A)], (R.prfR B).Calls o' (a + U + 4 * n + 4 * h)

end Vrf.Ring
