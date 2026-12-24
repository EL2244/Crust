import Vrf.Hash.Lottery.Statement.Games
import Vrf.Hash.Lottery.Statement.Secret
/-! # Variants that lose

The examples have two slots in one window, two positions and the cap 1/2. The owner wants a win in slot 1, which the ideal
lottery gives with chance 1/2. Each of the first three variants lets the owner choose one bit after the beacons. -/
noncomputable section
namespace Vrf.Hash.Lottery
open Classical Common Quantum Quantum.Textbook
def half : Rate := ⟨1, 2, by decide⟩
def quarter : Rate := ⟨1, 4, by decide⟩
def small (epoch : ℕ) (cap : Rate) (h : epoch ∣ 2 := by decide) (inside : 0 < cap.num ∧ cap.num < cap.den := by decide) : Terms :=
  ⟨2, 2, epoch, 2, 0, cap, by decide, ⟨by decide, h, by decide⟩, by decide, inside⟩
/-- What the verifier runs: terms, beacons, a slot and a rate. -/
abbrev Reading := (T : Terms) × Beacons × Fin T.slots × Rate
/-- The owner supplies the beacon of the earlier epoch. -/
def forged (β : Beacons) (b : Bool) : Reading :=
  ⟨small 1 half, Function.update β 0 fun _ => if b then 1 else 0, (1 : Fin 2), half⟩
/-- The owner starts its window at slot 1 or at slot 0. The verifier counts slots from there, so slot 1 is its first or second. -/
def moved (β : Beacons) (b : Bool) : Reading := ⟨small 2 half, β, if b then (0 : Fin 2) else (1 : Fin 2), half⟩
/-- There is no cap: the gaps follow the present rate, which the owner may lower. -/
def uncapped (β : Beacons) : Bool → Reading
  | true => ⟨small 2 quarter, β, (1 : Fin 2), quarter⟩
  | false => ⟨small 2 half, β, (1 : Fin 2), half⟩
variable {X : Type} (e : Point Node Node Draw ↪ X) (var : Beacons → Bool → Reading)
def checkWith (f : Terms.Entry 1 Unit × Beacons) (σ : Bool × Terms.Ticket) : Program X Node (List ((Fin 1 × ℕ) × Node)) :=
  let o := var f.2 σ.1
  (fun y => (y.map ((0, 1), ·)).toList) <$> o.1.verify (oracle e) (f.1.1 0).1 (f.1.1 0).2 o.2.1 o.2.2.1 o.2.2.2 σ.2
/-- The owner makes an honest key, and shows a ticket for the first choice that wins. If none wins, it shows a path that is too long. -/
def chooser : Bias.Owner X Node (Terms.Entry 1 Unit) Beacons (Bool × Terms.Ticket) := do
  let H (p : Point Node Node Draw) : Bias.Owner X Node (Terms.Entry 1 Unit) Beacons Node := .ask (.inl (e p)) .ret
  let seed ← sample (unif Node); let pk ← ChainTree.key H (small 1 half).shape seed
  let β : Beacons ← .ask (.inr (fun _ => (pk, fun _ => 0), ())) .ret
  let go (b : Bool) := let o := var β b; o.1.claim H seed pk (fun _ => 0) o.2.1 o.2.2.1 o.2.2.2
  match ← go true, ← go false with
  | some c, _ => pure (true, c.2)
  | none, some c => pure (false, c.2)
  | none, none => pure (false, seed, [seed])
def twoBeacons (_ : Terms.Entry 1 Unit) : PMF Beacons := (unif (Fin 2 → Node)).map fun b j => b (Fin.ofNat 2 j)
def slotOne : Terms.Pattern 1 Unit := fun _ l => ∃ y, l = [((0, 1), y)]
/-- With 64 hashes the owner gains at least 1/16 on the ideal lottery. -/
def Steered (epoch : ℕ) (h : epoch ∣ 2 := by decide) : Prop := Law.Calls Sum.isLeft (chooser e var) 64 ∧
  (small epoch half h).allowed twoBeacons slotOne (chooser e var) + 1 / 16 ≤
    Terms.steersWith twoBeacons slotOne (checkWith e var) (chooser e var)
def LoseBias : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X),
  Steered e forged 1 ∧ Steered e moved 2 ∧ Steered e uncapped 2
/-- The lottery itself, which leaves no choice. -/
def plain (β : Beacons) (_ : Bool) : Reading := ⟨small 2 half, β, (1 : Fin 2), half⟩
/-- With no choice the same owner gains nothing, and wins as often as the ideal lottery allows, up to 2^-200. -/
def Fair : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X),
  (small 2 half).allowed twoBeacons slotOne (chooser e plain) = 1 / 2 ∧
  |Terms.steersWith twoBeacons slotOne (checkWith e plain) (chooser e plain) - 1 / 2| ≤ 2 ^ (-200 : ℤ)

/-- That owner, whose account is 0, registers the two pairs of key and account that φ makes from its key. -/
def paired (φ : Node → Fin 2 → Node × Node) : Bias.Owner X Node (Terms.Entry 2 Unit) Beacons Terms.Ticket :=
  (Prod.snd <$> chooser e plain).via fun
    | .inl x => .ask (.inl x) .ret
    | .inr f => .ask (.inr (φ (f.1 0).1, ())) .ret
/-- One key under the accounts 0 and b. -/
def twins (b : Node) := paired e fun pk => ![(pk, 0), (pk, b)]
def bothWin : Terms.Pattern 2 Unit := fun _ l => ∃ y z, l = [((0, 1), y), ((1, 1), z)]
/-- Checks one ticket for slot 1 under both pairs. The draws hold drawn of the account. -/
def checkBoth (drawn : Node → Node) (f : Terms.Entry 2 Unit × Beacons) (π : Terms.Ticket) :=
  (small 2 half).accepted e (fun i => ((f.1.1 i).1, drawn (f.1.1 i).2, f.2)) fun i : Fin 2 => (i, (1 : Fin 2), half, π)
/-- Two ideal lotteries both win slot 1 a quarter of the time. If draws leave out the account, one key under two accounts
does so half of the time. So do two equal pairs in the lottery itself, and therefore neither game counts them. -/
def LoseShared : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), let χ (_ : Terms.Entry 2 Unit) := twoBeacons default
  (∀ b, Law.Calls Sum.isLeft (twins e b) 64) ∧ (small 2 half).allowed χ bothWin (twins e 1) = 1 / 4 ∧
  1 / 2 - 2 ^ (-200 : ℤ) ≤ Terms.steersWith χ bothWin (checkBoth e fun _ => 0) (twins e 1) ∧
  1 / 2 - 2 ^ (-200 : ℤ) ≤ Bias.steers χ (checkBoth e id) bothWin (twins e 0) ∧
  Terms.steersWith χ bothWin (checkBoth e id) (twins e 0) = 0 ∧ (small 2 half).allowed χ bothWin (twins e 0) = 0

/-- With a beacon in each slot, an owner who finds both kinds of gap among earlier beacons can bring any position n of its
window to the slot t. So each of the m positions gives it a trial there. -/
def Grinds : Prop := ∀ (T : Terms) (out : T.shape.Pos × Draw → Node) a β t n, T.epoch = 1 → n < T.m → n ≤ t % T.window →
  (∀ p k, (∃ b, T.gap (out (p, ⟨a, false, k, b⟩)) = 0) ∧ ∃ b, T.gap (out (p, ⟨a, false, k, b⟩)) ≠ 0) →
  T.gap (out (T.input a β false ⟨t, n⟩)) = 0 → ∃ β', β' t = β t ∧ ∃ y, T.candidate (M := Id) out a β' t = some ⟨t, n, y⟩

/-- A verifier that replays nothing accepts either position for slot 0. -/
def unreplayed (pk : Node) (π : Fin 2 → Terms.Ticket) : Program X Node (List ((Unit × ℕ) × Node)) :=
  let T := small 2 half
  (fun v => (List.ofFn v).reduceOption) <$> each 2 fun n => let x := T.input (fun _ => 0) (fun _ _ => 0) true ⟨0, n⟩
    Option.map (((), 0), ·) <$> ChainTree.verify (oracle e) T.shape pk x.1 x.2 (π n)
def forker : Program X Node (Node × (Fin 2 → Terms.Ticket)) := do
  let T := small 2 half; let seed ← sample (unif Node)
  pure (← ChainTree.key (oracle e) T.shape seed, ← each 2 fun n => ChainTree.prove (oracle e) T.shape seed (T.position 0 n))
def LoseUnique : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X), Calls (forker e) 16 ∧
  1 / 2 ≤ pr (random (forker e >>= fun σ => unreplayed e σ.1 σ.2)) (small 2 half).Forked

/-- The game of one owner with two slots under one beacon. -/
abbrev alone := (small 2 half).game e fun (_ : Fin 1) (_ : Fin 32) => 0
abbrev Variant (X : Type) := Code (Fin 1 → Node) (Two (fun _ : X => Node) ((small 2 half).Reply 1)) Prop Unit (fun _ : X => Node) Prop
/-- The owner publishes its seed in place of its key. -/
def careless : Variant X :=
  { alone e with first := fun _ => (fun y : _ × (Fin 1 → Node × Node) × List Node => (fun i => (y.2.1 i).2, y.2)) <$> (alone e).first () }
/-- A ticket holds the seed. -/
def leaky : Variant X := { alone e with host := fun
  | .inr (.claim i t r), s => (fun y => (y.1.map fun z => (z.1, (s.1 i).2, []), y.2)) <$> (alone e).host (.inr (.claim i t r)) s
  | x, s => (alone e).host x s }
/-- The attacker computes from a seed whether the slot t is a candidate, and asks. -/
def sees (seed : Node) (t : Fin 2) : Prog (X ⊕ (small 2 half).Ask 1) (Two (fun _ => Node) ((small 2 half).Reply 1)) Prop := do
  let T := small 2 half
  let c ← Core.left do
    T.candidate (T.outputs (oracle e) seed (← ChainTree.key (oracle e) T.shape seed)) (fun _ => 0) (Terms.known [fun _ => 0]) t
  .ask (.inr (.value 0 t)) fun y => .ret (c.isSome = y.isSome)
def seer : (small 2 half).Player 1 X := fun k => .ask (.inr (.beacon fun _ => 0)) fun _ => sees e (k 0) 0
/-- It claims slot 0, and with a ticket it foretells slot 1. -/
def reader : (small 2 half).Player 1 X := fun _ => .ask (.inr (.beacon fun _ => 0)) fun _ =>
  .ask (.inr (.claim 0 (0 : Fin 2) half)) fun y => y.elim (.ret True) fun z => sees e z.2.1 1
/-- With 32 hashes each attacker is always right. Against any simulator the first is right half of the time, and the second
three times in four. -/
def LoseSecret : Prop := ∀ (X : Type) (e : Point Node Node Draw ↪ X),
  (∀ k, Law.Calls Sum.isLeft (seer e k) 32 ∧ Law.Calls Sum.isLeft (reader e k) 32) ∧
  (rom X).Pr ((careless e).run (seer e) ()) = 1 ∧ (rom X).Pr ((leaky e).run (reader e) ()) = 1 ∧
  ∀ M : Terms.Sim X 1, M.ideal (small 2 half) (seer e) = 1 / 2 ∧ M.ideal (small 2 half) (reader e) = 3 / 4
end Vrf.Hash.Lottery
