import Vrf.Hash.SelfSalt.Statement.Games
import Vrf.Hash.Secrecy.Statement
/-! # Secrecy of the self-salting chain under honest keys -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum Vrf.Core
variable {X Msg : Type} {w : ℕ} [Fact (w ≤ 32)] (e : Point w Msg ↪ X)

/-- n owners with N slots. The entry (i, t, m) is the output of owner i at slot t + 1 on m. The act (i, t) gives the two
values x(t) and x(t + 1), which cover both kinds of proof, and opens the slots up to t + 1. Slot N + 1 has no output. -/
@[reducible] def system (n N : ℕ) : System X fun _ => Node where
  Pub := Fin n → Key w
  σ := Fin n → Key w × List (Str w)
  Entry := Fin n × Fin N × Msg
  Out := Node
  Act := Fin n × Fin (N + 1)
  Ans _ := Str w × Str w
  start := (fun k => (fun i => (k i).1, k)) <$> each n fun _ => keygen e N
  output _ c k := some <$> output (oracle e) (k c.1).1 (c.2.1 + 1) ((k c.1).2.getD (c.2.1 + 2) 0) c.2.2
  act _ a k := pure (((k a.1).2.getD (a.2 + 1) 0, (k a.1).2.getD (a.2 + 2) 0), k)
  done _ _ := true
  opens l c := ∃ t, ((c.1, t), true) ∈ l ∧ (c.2.1 : ℕ) ≤ t
/-- The honest values: a node for each salt (none), and one for each x(s − 1), for s below N + 3. Salts and values are these
nodes cut short. -/
abbrev Name (n N : ℕ) := Fin n × Option (Fin (N + 3))
section Family
variable {n N : ℕ}
def Name.at (N : ℕ) (i : Fin n) (s : ℕ) : Name n N := (i, some (Fin.ofNat _ s))
def Name.place (c : Name n N) : ℕ := c.2.elim 0 (·)
def val (w : ℕ) [hw : Fact (w ≤ 32)] (v : Name n N → Node) (i : Fin n) (s : ℕ) : Str w := cut w (v (.at N i s)) hw.out
def keyOf (v : Name n N → Node) (i : Fin n) : Key w := ⟨cut 16 (v (i, none)), val w v i 0, val w v i 1⟩
end Family
/-- x(s − 1) is the hash of x(s) and x(s + 1) for s up to N. The keys are public, and the salts should differ. -/
def family (n N : ℕ) : Delay.Family X (Name n N) (Fin n × Fin N × Msg) Node where
  hashed c := c.2 ≠ none ∧ c.place ≤ N
  rank c := c.2.elim 0 (N + 3 - ·)
  ins | .inl c => {(c.1, none), .at N c.1 (c.place + 1), .at N c.1 (c.place + 2)}
      | .inr c => {(c.1, none), .at N c.1 0, .at N c.1 1, .at N c.1 (c.2.1 + 2)}
  point | .inl c, v => e (.link (cut 16 (v (c.1, none))) (ix (c.place + 1)) (val w v c.1 (c.place + 1)) (val w v c.1 (c.place + 2)))
        | .inr c, v => e (.output (keyOf v c.1) (ix (c.2.1 + 1)) (val w v c.1 (c.2.1 + 2)) c.2.2)
  pub := {c | c.place ≤ 1}
  good v := Function.Injective fun i => cut 16 (v (i, none))
/-- Its simulator draws all nodes at the start, and programs a point once the values inside it are known. -/
def layout (n N : ℕ) : Delay.Layout (system e n N) (Name n N) where
  F := family e n N
  out := .refl _
  pub := keyOf
  state v _ i := (keyOf v i, (List.range (N + 3)).map (val w v i))
  shown l := {c | ∃ a, (a, true) ∈ l ∧ (c = .at N a.1 (a.2 + 1) ∨ c = .at N a.1 (a.2 + 2))}
  defined _ _ := true
  agrees _ _ := true
  ans _ a v := (val w v a.1 (a.2 + 1), val w v a.1 (a.2 + 2))
  keeps _ _ _ := rfl
  blind := inferInstanceAs (IsEmpty Empty)
/-- **Secrecy,** with δ = 1/M, which is 2^-136 at w = 17. The last term pays for two equal salts. With d ≤ q the quantum term is at
most the page's 2 q √δ. The first clause is the claim of section 1, with pseudorandomness under any number of challenges. -/
def Secret : Prop := ∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) (n N : ℕ), N + 1 < 2 ^ 32 →
  let M := (layout e n N).sim; let δ : ℝ := 1 / 256 ^ w; let salts : ℝ := n * (n - 1) / 2 ^ 129
  Secrecy.Secret M δ salts ∧ (∀ A (q : ℕ), (∀ k, Law.Calls Sum.isLeft (A k) q) → Delay.Ideal M A 0 (q * δ + salts)) ∧
  ∀ (A : Attacker _ _ _ Prop) (q d h : ℕ), A.Caps Sum.isLeft 1 q d h → Delay.Ideal M A.shadow (2 * √(d * q * δ)) (h * δ + salts)
end Vrf.Hash.SelfSalt
