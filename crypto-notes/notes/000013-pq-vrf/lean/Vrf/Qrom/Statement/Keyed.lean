import Vrf.Qrom.Statement.Counted
/-! # Keyed calls on an ideal permutation or cipher (designs/d-symmetric/proofs.md, section 3)

For each key `k` in `K` there is one uniform permutation of the blocks `M k`. So several permutations and ciphers form one
family. A secret `s` of any distribution is drawn apart from it. The adversary queries the family both ways in
superposition, and sends batches of keyed calls as classical messages. It may also query tests, whose real answers read
`s`, and call a side world that reads neither `s` nor the family, such as random oracles and honest parties with a state. -/
noncomputable section
namespace Vrf.Qrom.Keyed
open Classical Common Quantum Vrf.Core

/-- A keyed call names a cipher key and two functions of the secret. It may also name a permutation of the blocks for each
secret, which turns the output before `lam` is added. -/
structure Req {K : Type} (M : K → Type) (Sec : Type) where
  (key : K) (z lam : Sec → M key)
  turn : Sec → Equiv.Perm (M key) := fun _ => .refl _
/-- The family forwards and backwards, a test, a batch of `n` keyed calls, and a call of the side world. -/
inductive Call {K : Type} (M : K → Type) (Sec T G : Type)
  | fwd (k : K) (a : M k) | inv (k : K) (b : M k) | test (x : T) | keyed (n : ℕ) (c : Fin n → Req M Sec) | side (x : G)
variable {K Sec T G α : Type} {M : K → Type} {U : T → Type} {RG : G → Type}
abbrev Call.Reply (U : T → Type) (RG : G → Type) : Call M Sec T G → Type
  | .fwd k _ | .inv k _ => M k | .test x => U x | .keyed _ c => ∀ i, M (c i).key | .side x => RG x
/-- The calls that the count of classical queries covers. -/
def Call.counted : Call M Sec T G → Bool | .fwd .. | .inv .. | .test _ => true | _ => false
/-- The calls that may be made in superposition: those, and the oracles of the side world, which `a` marks. -/
def Call.oracle (a : G → Bool) : Call M Sec T G → Bool | .keyed .. => false | .side x => a x | _ => true
def Call.batch : Call M Sec T G → Bool | .keyed .. => true | _ => false
/-- The keyed calls so far, each with its answer. -/
abbrev Log (M : K → Type) (Sec : Type) := List ((c : Req M Sec) × M c.key)

variable [Fintype K] [∀ k, Fintype (M k)] [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x)
/-- The real host answers a keyed call by `turn s (P(z s)) + lam s` and a test by `test (some s)`. The ideal host answers by a
uniform block and by `test none`. -/
def host (real : Bool) (P : ∀ k, Equiv.Perm (M k)) (s : Sec) :
    (x : Call M Sec T G) → Log M Sec → Prog G RG (x.Reply U RG × Log M Sec)
  | .fwd k a, l => .ret (P k a, l)
  | .inv k b, l => .ret ((P k).symm b, l)
  | .test x, l => .ret (test (if real then some s else none) x, l)
  | .keyed _ c, l => (fun y => (y, l ++ List.ofFn fun i => ⟨c i, y i⟩)) <$>
      if real then .ret fun i => (c i).turn s (P _ ((c i).z s)) + (c i).lam s else sample (unif (∀ i, M (c i).key))
  | .side x, l => (·, l) <$> call x
/-- The game gives the player's output, the secret and the log. -/
def game (real : Bool) (p : Prog (Call M Sec T G) (Call.Reply U RG) α) : Prog G RG (α × Sec × Log M Sec) := do
  let s ← sample ν
  let P ← sample (unif (∀ k, Equiv.Perm (M k)))
  let r ← p.serve (host test real P s) []
  pure (r.1, s, r.2)
/-- The chance of the event `V` in the game, in the side world `E`. -/
def chance (E : Env G RG) (real : Bool) (p : Prog (Call M Sec T G) (Call.Reply U RG) α)
    (V : α × Sec × Log M Sec → Prop) : ℝ := Core.mass (E.law (game ν test real p)) {r | V r}

/-- The total load of the logged calls on the input `a`, a cipher key with a block. -/
def loadIn (l : Log M Sec) (a : Sigma M) : ℝ := (l.map fun r => (ν.map (fun s => ⟨r.1.key, r.1.z s⟩) a).toReal).sum
/-- The total load on the output `b`. -/
def loadOut (l : Log M Sec) (b : Sigma M) : ℝ :=
  (l.map fun r => (ν.map (fun s => ⟨r.1.key, (r.1.turn s).symm (r.2 - r.1.lam s)⟩) b).toReal).sum
/-- More than `Q` calls, a total load above `ε`, or two calls with the same cipher key and input. -/
def Bad (Q : ℕ) (ε : ℝ) (s : Sec) (l : Log M Sec) : Prop :=
  Q < l.length ∨ (∃ a, ε < loadIn ν l a) ∨ (∃ b, ε < loadOut ν l b) ∨
    ¬ (l.map fun r => (⟨r.1.key, r.1.z s⟩ : Sigma M)).Nodup

/-- Take an adversary with `q` queries in `d` layers, `h` classical queries of the family and the tests and `b` batches,
a side world that can answer superposition queries, and tests whose two answers differ at each point with chance at most
`η`. The chances of an event in the two games differ by at most `bound` plus the chance `β` of `Bad` in the ideal game.
The event may read the secret and the log. -/
def Within (bound : (q d h b Q : ℕ) → (ε η : ℝ) → ℝ) : Prop :=
  ∀ (K Sec T G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
    [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x) (E : Env G RG) (a : G → Bool)
    (A : Attacker Unit (Call M Sec T G) (Call.Reply U RG) α) (q d h b Q : ℕ) (ε η : ℝ) (V : α × Sec × Log M Sec → Prop),
    Tabled E a → 0 ≤ ε → (∀ x, Core.mass ν {s | test (some s) x ≠ test none x} ≤ η) →
    A.Meets Call.counted (Law.Plain (Call.oracle a) · 1) q d h → Law.Calls Call.batch (A.tree ()).skel b →
    |chance ν test E true (A.shadow ()) V - chance ν test E false (A.shadow ()) V| ≤
      bound q d h b Q ε η + chance ν test E false (A.shadow ()) fun r => Bad ν Q ε r.2.1 r.2.2
/-- Layers and batches counted apart. At `q = 0` this is the classical bound. -/
def Split : Prop := Within fun q d h b Q ε η =>
  2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h + 2 * Q * ε
/-- **Keyed calls.** With `D` rounds, each of which may hold a layer and a batch, the bound is `√(8 W ε) + 2 Q ε + β`. Tests
add `√(W (η - 2 ε))`, which is 0 for `η ≤ 2 ε` and never above `√(W η)`. -/
def Rounds : Prop := Within fun q d h b Q ε η =>
  let W := work q (max d b) h; √(8 * W * ε) + √(W * (η - 2 * ε)) + 2 * Q * ε

/-- The same for a program that a quantum adversary plays, such as a game's code around it. Routines may call the side
world's oracles any number of times, and by `Budgets` a layer on those oracles alone is free. -/
def Played (bound : (q d h b Q : ℕ) → (ε η : ℝ) → ℝ) : Prop :=
  ∀ (K Sec T G α : Type) (M : K → Type) (U : T → Type) (RG : G → Type) [Fintype K] [∀ k, Fintype (M k)]
    [∀ k, AddCommGroup (M k)] (ν : PMF Sec) (test : Option Sec → (x : T) → U x) (E : Env G RG) (a : G → Bool)
    (p : Prog (Call M Sec T G) (Call.Reply U RG) α) (q d h b Q : ℕ) (ε η : ℝ) (V : α × Sec × Log M Sec → Prop),
    Tabled E a → 0 ≤ ε → (∀ x, Core.mass ν {s | test (some s) x ≠ test none x} ≤ η) →
    Counted (Call.oracle a) Call.counted 1 q d h p → Law.Calls Call.batch p b →
    |chance ν test E true p V - chance ν test E false p V| ≤
      bound q d h b Q ε η + chance ν test E false p fun r => Bad ν Q ε r.2.1 r.2.2
def InGames : Prop :=
  (Played fun q d h b Q ε η => 2 * √(max (2 * ε) η * q * d) + √(8 * ε * q * b) + max (2 * ε) η * h + 2 * Q * ε) ∧
  Played fun q d h b Q ε η => let W := work q (max d b) h; √(8 * W * ε) + √(W * (η - 2 * ε)) + 2 * Q * ε
end Vrf.Qrom.Keyed
