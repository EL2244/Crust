import Vrf.Core.Statement
/-! # A scheme that meets all games at once, and inhabitants of the quantified types

The witness is a table on `N` inputs in the random oracle model. The secret key holds a seed for each input, the public key their
hashes, and a proof is the seed. Bounds with no count of calls hold for all programs. -/
noncomputable section
namespace Vrf.Core
namespace Table
open Classical Common Quantum
variable (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y]

/-- Values are seeds, and `H(x, seed)` commits to them. -/
@[reducible] def seeds : Scheme (Fin N × K) fun _ => C :=
  { PK := Fin N → C, In := Fin N, Out := K, Proof := K, SK := Fin N → K, Aux := Unit, Leak := Unit,
    keygen := do let s ← sample (unif (Fin N → K)); pure (← each N fun x => call (x, s x), s),
    verify := fun c x k => (fun u => if u = c x then some k else none) <$> call (x, k),
    eval := fun _ s x => pure (some (s x)), prove := fun _ s x _ => pure ((some (s x), ()), s) }
/-- The scheme, and its two random oracles. -/
abbrev vrf := (seeds N K C).hashed Y
abbrev Point := (Fin N × K) ⊕ ((Fin N → C) × Fin N) × K
abbrev Answer : Point N K C → Type := Two (fun _ => C) fun _ => Y
def coins : (z : Point N K C) → PMF (Answer N K C Y z) | .inl _ => unif C | .inr _ => unif Y
abbrev rom := Env.random (coins N K C Y)
/-- The true value is the first seed with the right hash. -/
def first (c : Fin N → C) (x : Fin N) : List K → Prog (Fin N × K) (fun _ => C) (Option K)
  | [] => pure none
  | k :: l => do if (← call (x, k)) = c x then pure (some k) else first c x l
omit [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] in
theorem first_plain (c : Fin N → C) (x : Fin N) : ∀ l, NoDraw (first N K C c x l)
  | [] => trivial
  | _ :: l => fun u => by
    show NoDraw (if u = c x then _ else _); split
    exacts [trivial, first_plain c x l]
def truth : (vrf N K C Y).Truth := Truth.hashed ⟨fun c x => first N K C c x Finset.univ.toList, fun c x => first_plain N K C c x _⟩ Y
def menu : (vrf N K C Y).Menu Y :=
  ⟨fun c x => Option.toFinset <$> (truth N K C Y).at' c x, fun c x => Hop.noDraw_map _ ((truth N K C Y).plain c x)⟩
/-- One user, who may be corrupted. -/
abbrev user := (vrf N K C Y).system ((vrf N K C Y).lasting 1 true)
/-- The points at the seeds `t.2` under the key `t.1`, each with its input and its answer as a function of the output. -/
def tied (t : (Fin N → C) × (Fin N → K)) : (z : Point N K C) → Option (Fin N × (Y → Answer N K C Y z))
  | .inl (x, k) => if k = t.2 x then some (x, fun _ => t.1 x) else none
  | .inr ((c, x), k) => if c = t.1 ∧ k = t.2 x then some (x, id) else none
/-- The simulator draws seeds and hashes apart. It ties them, and the output, at the inputs that are open. -/
@[reducible] def sim : (user N K C Y).Sim where
  τ := (Fin N → C) × (Fin N → K)
  Z := Empty
  V := Nothing
  ν _ := .pure ()
  start := (fun t => (fun _ => t.1, t)) <$> sample (unif _)
  oracle z t := (·, t) <$> (tied N K C Y t z).elim (left (left (call z))) fun u => do
    (← right (call (0, u.1))).elim (left (left (call z))) fun y => pure (u.2 y)
  defined _ _ := pure true
  agrees _ t := pure (true, t)
  act | .prove _ x _, _, t => pure ((some (t.2 x), ()), t) | .corrupt _, _, t => pure (some t.2, t)
  keeps | .prove .., _ | .corrupt _, _ => rfl

/-- The chance that two seeds of one input have one hash is at most this. -/
def clash : ℝ := N * Fintype.card K ^ 2 / Fintype.card C
/-- **Honest runs verify, and uniqueness holds under any key,** against all programs. -/
def Unique : Prop := let S := vrf N K C Y; let E := rom N K C Y; let ε := clash N K C
  (∀ x a, S.gapAt E x a = 0) ∧ (∀ U due A, (S.system U).chance E (Scheme.gaps U due) A = 0) ∧
  (∀ U A, (S.system U).chance E (Scheme.errs U) A = 0 ∧ ∀ A, (S.system U).chance E (Scheme.lies U) A ≤ ε) ∧
  (∀ A, S.wrong E (truth N K C Y) A ≤ ε) ∧ (∀ A, S.forks E A ≤ ε) ∧
  (∀ A, S.escapes E ({·}) (menu N K C Y) A ≤ ε) ∧ ∀ A, S.splits E ({·} : Y → Finset Y) A ≤ ε
/-- The limits of all grades hold at the menu of the true output. -/
def Graded : Prop := let S := vrf N K C Y; let M := menu N K C Y
  S.Gapped (rom N K C Y) M 0 ∧ S.Listed (rom N K C Y) ({·}) M 0 0 1 ∧
  ∀ k, S.Counted (coins N K C Y) M (fun c x => .inr ((c, x), k)) [()] 1 0
/-- **Outputs under any key neither collide nor hit rare sets,** for classical attackers. -/
def Fair : Prop := ∀ q : ℕ, let S := vrf N K C Y; let E := rom N K C Y
  (∀ A, Law.Calls (fun _ => true) (A ()) q → S.collides E A ≤ (q + 4) ^ 2 / Fintype.card Y) ∧
  ∀ T ε A, 0 ≤ ε → (∀ c x, mass (unif Y) (T c x) ≤ ε) → Law.Calls (fun _ => true) (A ()) q → S.hits E T A ≤ (q + 2) * ε
/-- **Secrecy and malleability,** for classical attackers, with corruption and any number of
requests. The simulator may be called in superposition. -/
def Secret : Prop := (sim N K C Y).Still (fun _ => unif Y) 2 ∧ ∀ q : ℕ, let E := rom N K C Y
  (∀ A, (∀ c, Law.Calls Sum.isLeft (A c) q) → (sim N K C Y).delta E (fun _ => unif Y) A ≤ q / Fintype.card K) ∧
  ∀ A, (∀ c, Law.Calls Sum.isLeft (A c) q) →
    (user N K C Y).chance E (Scheme.mauls _) A ≤ (q + 1) / Fintype.card K + clash N K C
/-- **The bound on δ against quantum attackers,** with pseudorandomness, prediction and bias on late inputs. -/
def Superposed : Prop := ∀ q d h : ℕ, let S := vrf N K C Y; let U := user N K C Y; let E := rom N K C Y
  let e := √(work q d h / Fintype.card K)
  (∀ A : Attacker _ _ _ Prop, A.Caps Sum.isLeft 1 q d h → (sim N K C Y).delta E (fun _ => unif Y) A.shadow ≤ e) ∧
  (∀ A : Attacker _ _ U.Tests Prop, A.Caps Sum.isLeft 1 q d h → |U.pseudorandom E (fun _ => unif Y) A.shadow| ≤ 2 * e) ∧
  (∀ n (A : Attacker _ _ _ _), A.Caps Sum.isLeft 1 q d h → U.chance E (U.predicts n) A.shadow ≤ 2 * e + n / Fintype.card Y) ∧
  ∀ m M χ want ε (A : Attacker Unit _ (S.Fixes m M) _), 0 ≤ ε → (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ ε) → A.Caps Sum.isLeft 1 q d h →
    S.steers E χ want A.shadow ≤ S.allowed E χ want A.shadow (unif Y) + clash N K C + √(work q d h * ε)
/-- At 2^20 inputs, seeds of 128 bits, hashes of 512 bits and outputs of 256 bits, the bounds on
classical attackers are small at 2^64 calls. -/
def Sizes : Prop := clash (2 ^ 20) (Fin (2 ^ 128)) (Fin (2 ^ 512)) = 1 / 2 ^ 236 ∧
  ((2 ^ 64 : ℕ) : ℝ) / Fintype.card (Fin (2 ^ 128)) = 1 / 2 ^ 64 ∧ ((2 ^ 64 : ℕ) + 4 : ℝ) ^ 2 / Fintype.card (Fin (2 ^ 256)) ≤ 1 / 2 ^ 127
/-- Controls: with one seed, one call predicts an output, and with one hash value two seeds fork as often as their outputs differ. -/
def Needs : Prop := (∀ (N : ℕ) (C Y : Type) [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] (x : Fin N), let U := user N Unit C Y
    U.chance (rom N Unit C Y) (U.predicts 1) (fun c => (fun y => [((0, x), y)]) <$> left (right (call ((c 0, x), ())))) = 1) ∧
  (vrf 1 Bool Unit Bool).forks (rom 1 Bool Unit Bool) (fun _ => pure ((fun _ => (), 0, false), true)) = 1 / 2
def Claim : Prop := (∀ (N : ℕ) (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y],
  Unique N K C Y ∧ Graded N K C Y ∧ Fair N K C Y ∧ Secret N K C Y ∧ Superposed N K C Y) ∧ Sizes ∧ Needs
end Table
open Common Quantum

/-- Players, owners, true outputs, menus, users, rules, schemes and quantum attackers exist at each interface. Simulators exist once
the types of their results have members and some answer to each act can be given. -/
def Inhabitants : Prop := ∀ (Q : Type) (R : Q → Type) (n : ℕ),
  (Nonempty (System Q R) ∧ Nonempty (Verifier Q R) ∧ Nonempty (Scheme Q R) ∧ Nonempty (Tag Q R) ∧ Nonempty (Ring Q R) ∧
    Nonempty (Threshold Q R n) ∧ ∀ K X Y, Nonempty (Truth Q R K X Y)) ∧
  (∀ S : System Q R, Nonempty S.Tester ∧ (∀ α, Nonempty α → Nonempty (S.Player α) ∧ Nonempty (S.Goal α) ∧
      ∀ q d h, ∃ A : Attacker S.Pub (Q ⊕ S.Ask) (Two R S.Reply) α, A.Caps S.mark 1 q d h) ∧
    (Nonempty S.Pub → (∀ a, Nonempty (S.Ans a)) → (∀ p, Nonempty (S.Seen p)) → Nonempty S.Sim)) ∧
  (∀ S : Verifier Q R, (∀ Y, Nonempty (S.Menu Y)) ∧ ∀ N, Nonempty (S.Owner n N)) ∧ (∀ S : Scheme Q R, Nonempty S.Users) ∧
  (∀ T : Tag Q R, Nonempty T.Owner) ∧ (∀ T : Threshold Q R n, Nonempty T.Rules) ∧
  ∀ S : Ring Q R, Nonempty S.PK → Nonempty S.Proof → Nonempty S.Leak → Nonempty (S.Blind n)
end Vrf.Core
