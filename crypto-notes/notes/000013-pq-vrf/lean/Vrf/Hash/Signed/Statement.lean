import Vrf.Hash.Signed.Statement.Side
import Vrf.Hash.Clock.Statement.Many
import Vrf.Hash.Lottery.Statement
/-! # The lottery beside clocked signing keys (d-hash, the signed lottery of 514 B)

The bounds of Theorem 3 on forks, bias and secrecy when n honest owners also hold clocked keys. The attacker gets the roots,
asks for signatures on any message, lets slots pass and steals signing states. A verifier asks for a ticket and a signature
on a message of the claimant's choice, as in ref.py. -/
noncomputable section
namespace Vrf.Hash.Signed
open Classical Common Quantum Quantum.Textbook Clock Lottery
variable {I X Msg Pk Aux ι N α : Type} {s : Shape} {n k a : ℕ}

abbrev Reply (s : Shape) : Fin n × Ask Msg → Type | (_, .sign _) => Option (Sig s) | (_, .tick) => Unit | (_, .steal) => State s
/-- The owners of Theorem 7. `other` gives the rest of each public key, and all that it returns is shown. -/
@[reducible] def signers (e : Fin n → Clock.Point s (Pk × Msg) ↪ X) (other : I → Fin n → Calls X Aux) (pk : Aux × s.Roots → Pk) :
    Side I X :=
  let G i := Crowd.game fun u => clocked (Msg := Msg) (oracle (e u)) (.listed (other i u) pk)
  { Pub := Fin n → (Aux × s.Roots) × s.Roots, σ := (i : I) × (G i).σ, Ask := Fin n × Ask Msg, Reply := Reply s
    first i := (fun y => (y.1, ⟨i, y.2⟩)) <$> (G i).first ()
    answer
      | (j, .sign m), u => (fun r => (r.1, ⟨u.1, r.2⟩)) <$> (G u.1).host (.inr (j, .sign m)) u.2
      | (j, .tick), u => (fun r => (r.1, ⟨u.1, r.2⟩)) <$> (G u.1).host (.inr (j, .tick)) u.2
      | (j, .steal), u => (fun r => (r.1, ⟨u.1, r.2⟩)) <$> (G u.1).host (.inr (j, .steal)) u.2 }
/-- The hashes that make one signing key, and that serve one request. -/
def makes (s : Shape) : ℕ := 2 ^ s.h * (2 ^ (s.h - s.a) + s.w + s.c.v * s.c.L + 3) + 2 * s.m + 1
def serves (s : Shape) : ℕ := s.tries * s.m + s.c.v * s.c.L + 2 ^ s.g + 2 * s.m + 1
/-- n owners cost their keys and the c hashes of `other` at the start. -/
def Priced : Prop := ∀ (I X Msg Pk Aux : Type) (s : Shape) (n c : ℕ) (e : Fin n → Clock.Point s (Pk × Msg) ↪ X)
  (other : I → Fin n → Calls X Aux) pk, (∀ i u, Law.Calls (fun _ => true) (other i u) c) →
  (signers e other pk).Costs (n * (makes s + c)) (serves s)

/-! ## The verifier -/
/-- The lottery's key, the salt and the roots. -/
abbrev Key (s : Shape) := Node × Half × s.Roots
variable (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point s (Pk × Msg) ↪ X) (pk : Node × s.Roots → Pk)
/-- The signature check of Theorem 7, at the points E of the key's salt. -/
def signs (key : Key s) (t : ℕ) (m : Msg) (σ : Sig s) : Calls X Bool :=
  (clocked (oracle (E key.2.1)) (.listed (pure key.1) pk)).verify ((key.1, key.2.2), key.2.2) t m (σ, ())
abbrev Claim (s : Shape) (Msg : Type) := T.Claim × Msg × Sig s
/-- The slots and outputs of the claims whose ticket and signature both pass. Draws hash the lottery's key alone. -/
def accepted (on : ι → Key s × Node × Beacons) (l : Fin k → ι × Claim T s Msg) : Calls X (List ((ι × ℕ) × Node)) := do
  let y ← each k fun j => let c := (l j).2.1; let u := on (l j).1
    Option.map (((l j).1, c.1.val), ·) <$> T.verify (oracle f) u.1.1 u.2.1 u.2.2 c.1 c.2.1 c.2.2
  let b ← each k fun j => signs E pk (on (l j).1).1 (l j).2.1.1 (l j).2.2.1 (l j).2.2.2
  pure (List.ofFn fun j => if b j then y j else none).reduceOption

/-! ## The games, beside any honest program S -/
section
variable (S : Side Unit X)
/-- **A fork.** The attacker names any key, account and beacons, and k signed tickets. -/
def forks (k : ℕ) (A : S.Player (fun _ : X => Node) ((Key s × Node × Beacons) × (Fin k → Unit × Claim T s Msg))) : ℝ :=
  (rom X).Pr ((S.beside ⟨Unit, fun _ => pure ((), ()), fun x u => (·, u) <$> call x,
    fun σ _ => T.Forked <$> accepted T f E pk (fun _ => σ.1) σ.2⟩).run A ())
/-- The game of late inputs as code. -/
def late {K B : Type} (χ : K → PMF B) (last : K × B → α → Calls X Prop) :
    Code Unit (Two (fun _ : X => Node) fun _ : K => B) α Unit (fun _ : X => Node) Prop :=
  ⟨_, fun _ => pure ((), none), Bias.register χ, fun σ u => u.elim (pure False) (last · σ)⟩
/-- What is registered: a keys of lotteries with their accounts, and a note that holds their salts and roots. -/
abbrev Entry (s : Shape) (a : ℕ) (N : Type) := Terms.Entry a ((Fin a → Half × s.Roots) × N)
variable (χ : Entry s a N → PMF Beacons) (W : Entry s a N × Beacons → List ((Fin a × ℕ) × Node) → Prop)
abbrev Owner (s : Shape) (a : ℕ) (N α : Type) := S.Player (Two (fun _ : X => Node) fun _ : Entry s a N => Beacons) α
/-- **Bias.** The pairs of lottery key and account must differ, whatever the salts and roots. -/
def steers (k : ℕ) (A : Owner S s a N (Fin k → Fin a × Claim T s Msg)) : ℝ :=
  (rom X).Pr ((S.beside (late χ fun z l => Bias.Holds (fun w => Function.Injective z.1.1 ∧ W z w) <$>
    accepted T f E pk (fun i => (((z.1.1 i).1, z.1.2.1 i), (z.1.1 i).2, z.2)) l)).run A ())
/-- The same run, where each key holds an ideal lottery. -/
def allowed (A : Owner S s a N α) : ℝ := (rom X).Pr ((S.beside (late χ fun z _ => (fun L => Function.Injective z.1.1 ∧
  ∃ w, W z w ∧ ∀ y ∈ w, ∃ j, ⟨y.1.2, j, y.2⟩ ∈ L y.1.1) <$> sample (each a fun _ => T.lottery))).run A ())
end
variable (S : Side (Fin n → Node) X) (account : Fin n → Node)
abbrev Player := S.Player (Two (fun _ : X => Node) (T.Reply n)) Prop
/-- **Secrecy.** In the real game S hashes with the lottery's oracle. In the ideal game it hashes with the simulator's. -/
def real (A : Player T S) : ℝ := (rom X).Pr ((S.beside (T.game f account)).run A ())
def ideal (A : Player T S) : ℝ := (T.named f account).ideal T ((S.inside fun x => .ask (Sum.inl x) .ret).run A)
def Near (b : (q d h r : ℕ) → ℝ) : Prop :=
  ∀ A q d h r, Side.Plays Sum.isLeft q d h r A → |real T f S account A - ideal T f S account A| ≤ b q d h r

/-! ## Claims -/
/-- P for classical and for quantum attackers, with their hashes and those of S counted together. -/
def Both {Q : Type} {R : Q → Type} (S : Side I X) (o : Q → Bool) (c b : ℕ) (P : Bool → S.Player R α → ℝ → Prop) : Prop :=
  (∀ A h r, Side.Counts o h r A → P false A (h + c + b * r)) ∧ ∀ A q d h r, Side.Plays o q d h r A → P true A (q + h + c + b * r)
def NoFork (S : Side Unit X) (c b : ℕ) : Prop := ∀ k : ℕ, Both S (fun _ => true) c b fun quantum A q =>
  let N : ℝ := q + k * T.checks; forks T f E pk S k A ≤ if quantum then 30 * N ^ 3 / 2 ^ 256 else 3 * N ^ 2 / 2 ^ 256
def Unbiased (S : Side Unit X) (c b : ℕ) : Prop := ∀ (N : Type) (a k : ℕ) (χ : Entry s a N → PMF Beacons) W (μ : ℝ),
  0 ≤ μ → (∀ z, ∀ j < T.slots / T.epoch, ∀ y, pr (χ z) (· j = y) ≤ μ) → Both S Sum.isLeft c b fun quantum A q =>
    Bias.Within (q + k * T.checks + a) (3 / 2 ^ 256) μ quantum (steers T f E pk S χ W k A) (allowed T S χ W A + a * T.slots * T.slip)
/-- **Theorem 3 beside any honest program** with c hashes at the start and b for each request. -/
def Beside : Prop := ∀ (X Msg Pk : Type) (s : Shape) (T : Terms) (f : Hash.Point Node Node Draw ↪ X) (c b : ℕ),
  (∀ (S : Side Unit X) [∀ x, Nonempty (S.Reply x)] (E : Half → Clock.Point s (Pk × Msg) ↪ X) pk, S.Costs c b →
    NoFork T f E pk S c b ∧ Unbiased T f E pk S c b) ∧
  ∀ n (S : Side (Fin n → Node) X) [∀ x, Nonempty (S.Reply x)] account, S.Costs c b →
    let δ : ℝ := n * 2 ^ T.h * T.shape.L / 2 ^ 256
    Near T f S account fun q d h r => 2 * √(q * d * δ) + (h + c + b * r) * δ +
      (n * (2 ^ T.h * (T.shape.L + 2) + 1)) ^ 2 / 2 ^ 257 + n * T.slots * T.slip
/-- **The signed lottery of 514 B,** with n honest owners under any salts. On forks and bias they show their lotteries' seeds,
and each costs 2^26 hashes and each request 2^17. On secrecy they sign under the keys of the game. -/
def Page : Prop := let T := oneBeacon; let s := eights 13
  ∀ (X Msg Pk : Type) (f : Hash.Point Node Node Draw ↪ X) (E : Half → Clock.Point s (Pk × Msg) ↪ X)
    (pk : Node × s.Roots → Pk) (n : ℕ) (ρ : Fin n → Half),
  (let S := signers (fun u => E (ρ u)) (fun (_ : Unit) _ => (ChainTree.scheme f T.shape).keygen) fun y => pk (y.1.1, y.2);
    NoFork T f E pk S (n * 2 ^ 26) (2 ^ 17) ∧ Unbiased T f E pk S (n * 2 ^ 26) (2 ^ 17)) ∧
  ∀ account, n ≤ 2 ^ 36 → Near T f (signers (fun u => E (ρ u)) (fun y u => pure (y u)) pk) account fun q d h r =>
    2 * √(q * d) / 2 ^ 64 + (h + r / 2 ^ 64) / 2 ^ 128 + 2 ^ (-140 : ℤ)
end Vrf.Hash.Signed
