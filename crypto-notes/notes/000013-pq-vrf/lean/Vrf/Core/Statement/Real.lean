import Vrf.Core.Statement.RealGroups
import Vrf.Ring.Quantum.Statement.Headline
import Vrf.Ring.Cipher.Statement.Suite
/-! # A ring VRF, a tag and a committee that meet all games of their kind, in numbers

No other folder reads this file, and `Statement/PinsReal.lean` has the pins. -/
noncomputable section
namespace Vrf.Core.Designs
open Classical Common Quantum Vrf.Ideal Vrf.Ring Vrf.Ring.Scheme
open Vrf.Qrom (all Counted)

/-! ## The Ascon ring VRF -/
section
variable {X G : Type} [Fintype X] {RG : G → Type} (E : Env G RG)
/-- `x` is at most `ε` plus the chance that `B` lists a twin of Ascon's mode. With an ideal permutation in
Ascon's place the same program has a chance of at most 2^-92. -/
def UpToTwins (x ε : ℝ) (B : Prog _ (Two (hashed asconWorld (Option X) Block).R RG) (List (Option X × Block))) : Prop :=
  x ≤ ε + twin modeAt E (B.via toMode) ∧ twin (mode (W₀ := .none) (A := Option X) inMap outMap) E (B.via toMode) ≤ 1 / 2 ^ 92
/-- The same for the advantage of `D` in telling the mode's values from uniform ones, at most 2^-27 with an ideal permutation. -/
def UpToTelling {U : ℕ} (x ε : ℝ) (D : Teller (hashed asconWorld (Option X) Block) RG U KeyBits (Option X) Block Prop) : Prop :=
  x ≤ ε + tell modeAt E D.toMode ∧ tell (mode (W₀ := .none) (A := Option X) inMap outMap) E D.toMode ≤ 1 / 2 ^ 27
end
/-- The scheme of d-ring at the code's parameters. Its hashes are random oracles, and anyone may call Ascon's permutation. -/
abbrev ascon (X M : Type) [Fintype X] (u : (Code.salted 128).Outputs (Code.saltedLanes 128) X M) :=
  (Code.salted 128).called (Code.saltedLanes 128) X M asconWorld u
/-- Rings are the lists of 1,024 keys, and finding a place takes no call. -/
def Rings {X M : Type} [Fintype X] {u} (L : (ascon X M u).Listed) : Prop :=
  L.ring = (Ring.table _ Block 1024).spelled ∧ ∀ l v, (L.path l v).prog.Calls all 0
/-- **All games on rings,** with no ledger and no ideal prover, for 2^32 queries in 2^32 layers, 2^64 classical calls, 2^32 requests or
claims and up to 2^29 members, none corrupted. The proof is about Ascon's circuit, so the two terms on Ascon's mode stay. Budgets count
calls and not time, and a search of the 2^160 keys takes no call of a public circuit, so these terms are small only for attackers
too slow for it. `Lists` and `Lands` count the calls of the reductions. -/
def AsconGames {X M : Type} [Fintype X] {u} (L : (ascon X M u).Listed) (U : ℕ) : Prop :=
  let C := ascon X M u; let Y := Fin (2 ^ 256); let P := L.vrf Y; let E₀ : Env _ _ := .random C.ν; let E := C.upon E₀ Y
  let T := Setup.told u asconWorld; let S := P.system U false; let q := 2 ^ 32; let h := 2 ^ 64; let F := side (Y := Y) E₀
  (∀ A : L.Player Y U _, (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) → S.chance E P.gaps A ≤ 1 / 2 ^ 744) ∧
  (∀ A, Short q A → Counted all all 1 q q h (A ()) → let B := L.keysOf (A ()); Lists B all 1 q q h (q * 1024) ∧
    (∀ plain, UpToTwins F (P.wrong E (C.truth Y plain) A) (1 / 2 ^ 26) B) ∧ UpToTwins F (P.exceeds E A) (1 / 2 ^ 26) B) ∧
  (∀ D p A, 0 ≤ p → (∀ x, mass (unif Y) (D x) ≤ p) → Counted all second 1 q q h (A ()) → P.hits E D A ≤ 2 ^ 68 * p) ∧
  (∀ A, L.Within A q q h q → L.Lands T (L.forging A) q q (h + (2 + 2 ^ 18)) q ∧
    UpToTelling F (S.chance E P.forges A) (1 / 2 ^ 12) (L.teller T (L.forging A))) ∧
  (∀ A, L.Within A q q h q → L.Lands T (L.framing A) q q (h + (2 + 2 ^ 18)) (q + 1) ∧
    UpToTelling F (S.chance E P.frames A) (1 / 2 ^ 12) (L.teller T (L.framing A))) ∧
  (L.told T Y U).Still (unif Y) 1 ∧
  ∀ A, L.Within A q q h q → L.Lands T A q q h q ∧
    UpToTelling F (Ring.Blind.delta E (L.told T Y U) (unif Y) A) (1 / 2 ^ 12) (L.teller T A)
/-- The scheme, its rings and its true output exist, and the games hold for each. -/
def AsconRing : Prop := ∀ (X M : Type) [Fintype X] [Nonempty X] [Nonempty M],
  Nonempty ((Code.salted 128).Outputs (Code.saltedLanes 128) X M) ∧
  ∀ u, (∃ L : (ascon X M u).Listed, Rings L) ∧ (∀ k a, NoDraw ((ascon X M u).F k a).prog) ∧
    ∀ L : (ascon X M u).Listed, Rings L → ∀ U ≤ 2 ^ 29, AsconGames L U

/-! ## The tag and the committee, on the table of hashed seeds -/
open Table
abbrev Pad := Fin (2 ^ 256)
abbrev Digest := Fin (2 ^ 768)
abbrev Value := ZMod (2 ^ 256)
/-- **All games on tags,** for one owner with 2^20 inputs, seeds and outputs of 256 bits and hashes of 768 bits. Secrecy is for 2^64
queries in 2^64 layers and 2^64 classical calls, and bias for 2^64 classical calls and moves. -/
def TableTag : Prop := let N := 2 ^ 20; let T := tag N Pad Digest Value; let E := rom N Pad Digest Value
  let M := tagSim N Pad Digest Value
  (∀ xs, T.gapAt E xs = 0) ∧ (∀ A, T.wrong E (truth N Pad Digest Value) A ≤ 1 / 2 ^ 236) ∧ (∀ A, T.forks E A ≤ 1 / 2 ^ 236) ∧
  (∀ W ε A, 0 ≤ ε → (∀ c x, mass (unif Value) (W c x) ≤ ε) → Law.Calls (fun _ => true) (A ()) (2 ^ 64) → T.hits E W A ≤ 2 ^ 65 * ε) ∧
  M.Still (fun _ => unif Value) 2 ∧ Secrecy M E (2 ^ 64) (2 ^ 64) (2 ^ 64) (1 / 2 ^ 62) ∧ TagHidden N Pad Digest Value
/-- **The games on committees,** for each layout with a threshold above 0, and for replicated sharing with 3 of 5 at the tag's sizes. -/
def SharedCommittee : Prop :=
  (∀ (n t N : ℕ) (X K C Y : Type) [Fintype X] [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] [AddCommGroup Y]
    [NeZero n] [Nonempty (Fin N)] (Λ : Layout n t N X), 0 < t →
    SharedSound K C Y Λ ∧ SharedRare K C Y Λ ∧ SharedHidden K C Y Λ ∧ SharedNeeds C Y Λ) ∧
  let N := Fintype.card (Fin (2 ^ 20) × Few 5 3); let Λ := replicated 5 3 (Fin (2 ^ 20)) (by omega)
  N = 10 * 2 ^ 20 ∧ SharedSound Pad Digest Value Λ ∧ clash N Pad Digest ≤ 1 / 2 ^ 232 ∧
    SharedRare Pad Digest Value Λ ∧ work (2 ^ 64) (2 ^ 64) (2 ^ 64 + (N + 1)) ≤ 2 ^ 132 ∧ ∃ _ : Nonempty (Fin N),
    (sharedSim Pad Digest Value Λ).Still (fun _ => unif Value) 1 ∧
    Secrecy (sharedSim Pad Digest Value Λ) (rom N Pad Digest Value) (2 ^ 64) (2 ^ 64) (2 ^ 64) (1 / 2 ^ 62)
end Vrf.Core.Designs
