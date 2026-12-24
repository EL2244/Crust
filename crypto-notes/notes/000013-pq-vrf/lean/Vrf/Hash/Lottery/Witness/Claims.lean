import Vrf.Hash.Lottery.Statement.Broken
import Vrf.Hash.Lottery.Statement.Fixed
/-! # Witnesses and pins for correctness, uniqueness and bias -/
noncomputable section
namespace Vrf.Hash.Lottery.Witness
open Classical Common Quantum Quantum.Textbook
/-- Under any terms an honest owner wins slot 0 at the cap, and is accepted, with nearly the chance of the cap. The account
may depend on the seed. -/
def Accepts : Prop := ∀ (X : Type) (T : Terms) (e : Point Node Node Draw ↪ X) (a : Node → Node) β,
  let N : ℝ := T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1)); let t : Fin T.slots := ⟨0, T.size.1⟩
  T.cap.real - 1 / 2 ^ 256 - N ^ 2 / 2 ^ 256 ≤ pr (random do
    let seed ← sample (unif Node); let pk ← ChainTree.key (oracle e) T.shape seed
    match ← T.claim (oracle e) seed pk (a seed) β t T.cap with
    | some (y, π) => (· = some y) <$> T.verify (oracle e) pk (a seed) β t T.cap π
    | none => pure False) id
/-- Three verifiers lose the game on honest tickets nearly as often as the slot wins. One refuses all tickets, one changes the
output, and one refuses only if the account is the key's seed. The lottery's own verifier also fails sometimes. -/
def Refuses : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), (∀ (T : Terms) β,
    let N : ℝ := T.makes + 2 ^ T.h * (T.makes + T.m * (T.shape.L + T.h + 1)); let V := T.verify (oracle e)
    ∀ V' ∈ [fun _ _ _ _ _ _ => pure none, fun pk a β t r π => Option.map (· + 1) <$> V pk a β t r π,
      fun pk a β t r π => do if (← ChainTree.key (oracle e) T.shape a) = pk then pure none else V pk a β t r π],
    T.cap.real - 1 / 2 ^ 256 - N ^ 2 / 2 ^ 256 ≤ T.errsWith e V' fun seed => pure (seed, β, ⟨0, T.size.1⟩, T.cap)) ∧
  let z : Node := fun _ => 255; 0 < (small 1 half).errs e fun _ => pure (z, fun _ => z, (1 : Fin 2), half)
/-- Under a constant hash a slot has two tickets, and an honest ticket is refused. So the claims need their collisions. -/
def Constant : Prop := let g : Fn := fun _ _ => 255; let T := small 1 half; let z : Node := fun _ => 255
  (∀ x, T.verify (M := Id) g z z (fun _ => z) (0 : Fin 2) half (x, []) = some z) ∧
  ∃ π, T.claim (M := Id) g z z z (fun _ => z) (1 : Fin 2) half = some (z, π) ∧
      T.verify (M := Id) g z z (fun _ => z) (1 : Fin 2) half π = none
/-- Two outputs fork a slot, and 17 slots overfill a window of the third row, while 16 do not. -/
def Forks : Prop := let l (n : ℕ) : List ((Unit × ℕ) × Node) := (List.range n).map fun t => (((), t), 0)
  eightChains.Forked [(((), 5), 0), (((), 5), 1)] ∧ eightChains.Forked (l 17) ∧ ¬ eightChains.Forked (l 16)
/-- In the game on bias an honest owner shows its win half of the time with one ticket, and never with none. -/
def Shows : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 2 half
  let A := chooser e plain
  1 / 2 - 2 ^ (-200 : ℤ) ≤ T.steers e twoBeacons slotOne 1 ((fun σ _ => (0, (1 : Fin 2), half, σ.2)) <$> A) ∧
  T.steers e twoBeacons slotOne 0 ((fun _ => Fin.elim0) <$> A) = 0
/-- An honest key that is the second of two shows its win half of the time, as its own ideal lottery allows. -/
def Second : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let T := small 2 half
  let χ (_ : Terms.Entry 2 Unit) := twoBeacons default; let W : Terms.Pattern 2 Unit := fun _ l => ∃ y, l = [((1, 1), y)]
  let A := (fun π (_ : Fin 1) => ((1 : Fin 2), (1 : Fin 2), half, π)) <$> paired e fun pk => ![(0, 1), (pk, 0)]
  1 / 2 - 2 ^ (-200 : ℤ) ≤ T.steers e χ W 1 A ∧ T.allowed χ W A = 1 / 2
/-- The premises on grinding hold together in the second row, and the last position reaches the last slot of a window. -/
def Reaches : Prop := let out (x : oneChain.shape.Pos × Draw) := x.2.beacon; let β : Beacons := fun _ _ => 255
  oneChain.epoch = 1 ∧ 23 < oneChain.m ∧ 23 ≤ 8191 % oneChain.window ∧
  (∀ p k, (∃ b, oneChain.gap (out (p, ⟨0, false, k, b⟩)) = 0) ∧ ∃ b, oneChain.gap (out (p, ⟨0, false, k, b⟩)) ≠ 0) ∧
  oneChain.gap (out (oneChain.input 0 β false ⟨8191, 23⟩)) = 0 ∧
  ∃ β' : Beacons, β' 8191 = β 8191 ∧ ∃ y, oneChain.candidate (M := Id) out 0 β' 8191 = some ⟨8191, 23, y⟩
/-- Uniform beacons meet the premise with μ = 2^-256. -/
def Uniform : Prop := ∀ T : Terms, ∀ j < T.slots / T.epoch, ∀ b, pr ((unif (Fin (T.slots / T.epoch) → Node)).map
  fun v k => if h : k < T.slots / T.epoch then v ⟨k, h⟩ else 0) (fun β : Beacons => β j = b) ≤ 1 / 2 ^ 256
/-- The variants break both halves of the bounds, since their attackers are also quantum ones. -/
def BothHalves : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X),
  (∀ v ∈ [(forged, small 1 half), (moved, small 2 half), (uncapped, small 2 half)],
    ∃ A : Attacker Unit _ _ _, A.Caps Sum.isLeft 1 0 0 64 ∧ A.shadow () = chooser e v.1 ∧ ∀ b,
      ¬ Bias.Within (64 + v.2.checks + 1) (3 / 2 ^ 256) (1 / 2 ^ 256) b
          (Terms.steersWith twoBeacons slotOne (checkWith e v.1) (A.shadow ()))
        (v.2.allowed twoBeacons slotOne (A.shadow ()) + v.2.slots * v.2.slip)) ∧
  (let T := small 2 half; let χ (_ : Terms.Entry 2 Unit) := twoBeacons default
    ∃ A : Attacker Unit _ _ _, A.Caps Sum.isLeft 1 0 0 64 ∧ A.shadow () = twins e 1 ∧ ∀ b,
      ¬ Bias.Within (64 + 2 * T.checks + 2) (3 / 2 ^ 256) (1 / 2 ^ 256) b
          (Terms.steersWith χ bothWin (checkBoth e fun _ => 0) (A.shadow ()))
        (T.allowed χ bothWin (A.shadow ()) + 2 * T.slots * T.slip)) ∧
  ∃ A : Attacker Unit _ _ _, A.Caps (fun _ => true) 1 0 0 16 ∧ A.shadow () = forker e ∧
    30 * (16 + 2 * (small 2 half).checks) ^ 3 / 2 ^ 256 < pr (random (A.shadow () >>= fun σ => unreplayed e σ.1 σ.2)) (small 2 half).Forked
/-- The bounds have content: a fork at 2^100 hashes, or at 2^64 quantum ones, with 2^20 tickets of 2^21 hashes each. -/
def Sizes : Prop := (3 * (2 ^ 100 + 2 ^ 41) ^ 2 / 2 ^ 256 : ℝ) < 1 / 2 ^ 54 ∧ (30 * (2 ^ 64 + 2 ^ 41) ^ 3 / 2 ^ 256 : ℝ) < 1 / 2 ^ 59
def Lives : Prop := Nonempty Rate ∧ Nonempty Terms ∧ Nonempty State ∧ Nonempty Candidate ∧ Nonempty Draw ∧
  Nonempty (Point Node Node Draw ↪ Bytes) ∧ ∀ T : Terms, Nonempty T.Claim ∧ Nonempty T.shape.Pos
end Vrf.Hash.Lottery.Witness
