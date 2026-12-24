import Vrf.Hash.Audit.Statement.Scheme
import Vrf.Core.Statement.Reductions
/-! # The audit and the deadline (d-hash, Theorem 5) -/
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Quantum Vrf.Core
variable {X Msg : Type} {k : Kind}

/-- Honest proofs verify under every hash, with a drawn salt and with the hash of the heads. -/
def Correct : Prop := ∀ (X Msg : Type) k E, Tabled E All →
  let ok (S : Scheme X (Nodes X)) := (∀ x a, S.gapAt E x a = 0) ∧
    ∀ U due A, (S.system U).chance E (Scheme.gaps U due) A = 0 ∧ (S.system U).chance E (Scheme.errs U) A = 0
  (∀ e : Pt k Half Msg ↪ X, ok (scheme e fun _ => sample (unif Half))) ∧
  ∀ e : Pt k Node Msg ↪ X, ok (scheme e fun v => oracle e (.heads v))
/-- **Theorem 5.** A fork gives a collision or wins SM-TCR, with one target for each node of the tree. -/
def Reduces : Prop := ∀ (X Salt Msg : Type) [Fintype Salt] [Nonempty Salt] k (e : Pt k Salt Msg ↪ X),
  (∀ E A, Tabled E All → forks (oracle e) E A ≤
    collision E (oracle e) ((toCollision e).run A ()) + smtcr E (th (oracle e)) ((toTarget e).run A)) ∧
  (∀ A, Targets ((toTarget e).run A) (2 ^ (k.h + 1) - 1)) ∧
  Adds (toCollision e) Sum.isLeft All (2 * k.L) ∧ Adds (toTarget e) Sum.isLeft Sum.isLeft (2 * (k.L + k.h + 1))
/-- For a random oracle and one key. n counts the checks of the two proofs. -/
def Registrar : Prop := ∀ (X Msg : Type) k (e : Pt k Half Msg ↪ X), let n : ℝ := 2 * (k.L + k.h + 1) + 1
  (∀ A (q : ℕ), Law.Calls Sum.isLeft (A ()) q → forks (oracle e) (rom X) A ≤ (q + n) / 2 ^ 128 + birthday (q + n)) ∧
  ∀ (A : Attacker ..) (q d c : ℕ), A.Caps Sum.isLeft 1 q d c → d ≤ q → let N := q + c + n
    forks (oracle e) (rom X) A.shadow ≤ work q d (c + n) / 2 ^ 128 + cubic q d (c + n) ∧
    forks (oracle e) (rom X) A.shadow ≤ 4 * N ^ 2 / 2 ^ 128 + 8 * N ^ 3 / 2 ^ 256

/-- **A fork of a key whose salt is the hash of its heads.** The owner shows the heads, and anyone repeats the audit. -/
def forksHashed (e : Pt k Node Msg ↪ X) (E : Env X (Nodes X)) (A : Prog X (Nodes X) (Str k.own × k.Heads × Fork k)) : ℝ :=
  E.Pr do let (ρ, v, f) ← A; let salt ← oracle e (.heads v); forked (oracle e) (← audit (oracle e) ρ v salt) f
/-- Classical queries, and any number of keys. The hashes that build the tree are not counted. -/
def Hashed : Prop := ∀ (X Msg : Type) k (e : Pt k Node Msg ↪ X) A (q : ℕ), Law.Calls All A q →
  let N : ℝ := q + 2 * (k.L + k.h + 1) + 1; forksHashed e (rom X) A ≤ N / 2 ^ 128 + 2 * N ^ 2 / 2 ^ 256
/-- The scheme's verifier accepts what opens. So two outputs for one input under an audited key are a fork in both games. -/
def Tied : Prop := ∀ (X Msg : Type) k,
  (∀ (Salt : Type) (e : Pt k Salt Msg ↪ X) draw g pk x π, let H p := g (e p); fixed g ((scheme e draw).verify pk x π) =
    .pure (if opens (M := Id) H pk x.1 π = true then some (output (M := Id) H pk x.1 π.1 x.2) else none)) ∧
  ∀ E, Tabled E All →
    (∀ (Salt : Type) [Fintype Salt] [Nonempty Salt] (e : Pt k Salt Msg ↪ X) draw (A : Owner X k Salt (Fork k × Msg)),
      E.Pr ((desk (oracle e) (splits (scheme e draw).verify)).run A ()) ≤ forks (oracle e) E fun _ => Prod.fst <$> A ()) ∧
    ∀ (e : Pt k Node Msg ↪ X) draw (A : Prog X (Nodes X) (Str k.own × k.Heads × Fork k × Msg)), E.Pr (do
        let (ρ, v, f) ← A; let salt ← oracle e (.heads v); splits (scheme e draw).verify (← audit (oracle e) ρ v salt) f) ≤
      forksHashed e E ((fun a => (a.1, a.2.1, a.2.2.1)) <$> A)
/-- The games of SM-TCR and of the registrar are games of the quantum random oracle model. -/
def Born : Prop := (∀ (Q Par T In N : Type) (R : Q → Type) [Fintype Par] [Nonempty Par] (Th : Par → T → In → Prog Q R N),
    Played (challenge Th) Sum.isLeft 1) ∧
  ∀ (X Salt Msg α : Type) [Fintype Salt] [Nonempty Salt] k (H : Pt k Salt Msg → _) (win : _ → α → Prog X _ Prop) ν,
    Played (desk H win ν) Sum.isLeft 1

/-! ## Heads that are cut and not hashed again -/
def truncated {Salt : Type} (H : Pt k Salt Msg → Prog X (Nodes X) Node) : Pt k Salt Msg → Prog X (Nodes X) Node
  | .narrow salt a x => if 2 ^ k.h ≤ a.1 then pure x else H (.narrow salt a x)
  | p => H p
/-- The owner hashes q secrets for slot 0, and sends the head of one of two that agree on 16 bytes. -/
def twins {h hh} (e : Pt (.table h hh) Half Msg ↪ X) {q : ℕ} (x : Fin q ↪ Half) : Owner X (.table h hh) Half := fun _ => do
  let y ← left (each q fun i => head (oracle e) 0 (0, 0) (x i))
  if t : ∃ i j, i ≠ j ∧ cut 16 (y i) = cut 16 (y j) then
    let v := fun _ => y t.choose
    let salt ← right (call (R := fun _ => Half) (0, v))
    let p ← left (path (th (truncated (oracle e)) salt) join h v 0)
    pure ((0, 0), (x t.choose, p), (x t.choose_spec.choose, p))
  else pure ((0, 0), (0, []), (0, []))
def Truncated : Prop := ∀ (X Msg : Type) h hh (e : Pt (.table h hh) Half Msg ↪ X) (q : ℕ) (x : Fin q ↪ Half),
  let p := forks (truncated (oracle e)) (rom X) (twins e x)
  Law.Calls Sum.isLeft (twins e x ()) (q + 2 ^ (h + 1)) ∧ 1 - Real.exp (-(q * (q - 1) / 2 ^ 129)) ≤ p ∧ (q = 2 ^ 64 → 1 / 3 ≤ p)
/-- An owner who knows the salt s hashes q secrets for slot c down to narrow leaves, and sends the head of one of two that agree. -/
def early {h hh} (e : Pt (.table h hh) Half Msg ↪ X) (s : Half) (c : Fin (2 ^ h)) {q : ℕ} (x : Fin q ↪ Half) :
    Owner X (.table h hh) Half := fun _ => do
  let y ← left (each q fun i => head (oracle e) 0 (c, 0) (x i))
  let z ← left (each q fun i => th (oracle e) s (addr h 0 c) (y i))
  if t : ∃ i j, i ≠ j ∧ z i = z j then
    let v := fun _ => y t.choose
    let p ← right (call (R := fun _ => Half) (0, v)) >>= fun salt => left (path (th (oracle e) salt) join h v c)
    pure ((c, 0), (x t.choose, p), (x t.choose_spec.choose, p))
  else pure ((c, 0), (0, []), (0, []))
/-- A registrar that gives its salt away first. -/
def Corrupt : Prop := ∀ (X Msg : Type) h hh (e : Pt (.table h hh) Half Msg ↪ X) s c (q : ℕ) (x : Fin q ↪ Half),
  let p := forks (oracle e) (rom X) (early e s c x) (.pure s)
  Law.Calls Sum.isLeft (early e s c x ()) (2 * q + 2 ^ (h + 1)) ∧ 1 - Real.exp (-(q * (q - 1) / 2 ^ 129)) ≤ p ∧
    (q = 2 ^ 64 → 1 / 3 ≤ p)

/-! ## The deadline -/
section Deadline
variable {Acc B S In N Y : Type}
inductive Step (Acc N : Type) | beacon | register (roots : Acc → N)
abbrev Step.Reply (B : Type) : Step Acc N → Type | .beacon => B | .register _ => Unit
/-- An account, a slot and two proofs. A proof is a secret and a path. Two outputs on one message need two secrets, so any
two proofs count. -/
abbrev Claim (Acc S N : Type) (h : ℕ) := Acc × Fin (2 ^ h) × (S × List N) × (S × List N)
/-- The salt is an account with the beacon. One message after the beacon fixes a root for each account. The state counts the
calls between the two, and the owner loses if they pass q₀. -/
def deadline (Th : Acc × B → Addr → In → Prog X (fun _ => Y) N) (lift : S ↪ In) (join : N × N ↪ In) (χ : PMF B)
    (h q₀ : ℕ) :
    Code Unit (Two (fun _ : X => Y) (Step.Reply (Acc := Acc) (N := N) B)) (Claim Acc S N h) Unit (fun _ : X => Y) Prop where
  σ := Option B × Option (Acc → N) × ℕ
  first _ := pure ((), none, none, 0)
  host
    | .inl x, s => (·, if s.1.isSome ∧ s.2.1.isNone then (s.1, s.2.1, s.2.2 + 1) else s) <$> call x
    | .inr .beacon, s => s.1.elim ((fun b => (b, some b, s.2)) <$> sample χ) fun b => pure (b, s)
    | .inr (.register r), s => pure ((), if s.1.isSome ∧ s.2.1.isNone then (s.1, some r, s.2.2) else s)
  last | (a, c, π, π'), (some b, some r, n) => do
          let opens (π : S × List N) := accepts (Th (a, b)) join h (r a) c (lift π.1, π.2)
          pure (n ≤ q₀ ∧ (← opens π) ∧ (← opens π') ∧ π ≠ π')
       | _, _ => pure False
/-- Classical queries. A value of the hash or of the beacon is guessed with chance μ. -/
def Deadline : Prop := ∀ (X Y Acc B S In N : Type) [Fintype Y] [Nonempty Y] (e : (Acc × B) × Addr × In ↪ X) (π : Y → N)
  (lift : S ↪ In) join χ (h q₀ q : ℕ) (μ : ℝ) A, h ≤ 31 → Spread χ μ → Spread ((unif Y).map π) μ → Law.Calls Sum.isLeft (A ()) q →
  (Env.random fun _ => unif Y).Pr ((deadline (fun s a x => π <$> call (e (s, a, x))) lift join χ h q₀).run A ()) ≤
    q₀ ^ 2 / 2 * μ + (q + 2 * (h + 1)) * μ
/-- Nodes of 192 bits, a beacon of 256 bits and 2^80 hashes before the deadline. -/
def Deadline192 : Prop := ∀ (X Acc : Type) (e : (Acc × Node) × Addr × (Half ⊕ Str 24 × Str 24) ↪ X) (q : ℕ) A,
  Law.Calls Sum.isLeft (A ()) q → (rom X).Pr ((deadline (fun s a x => (cut 24 ·) <$> oracle e (s, a, x))
    .inl .inr (unif Node) 20 (2 ^ 80)).run A ()) ≤ 1 / 2 ^ 33 + (q + 42) / 2 ^ 192
/-- After the beacon the owner hashes q secrets for slot c of account a, and registers the root above two that agree. -/
def race (Th : Acc × B → Addr → In → Prog X (fun _ => Y) N) (lift : S ↪ In) (join : N × N ↪ In) {h q : ℕ} (a : Acc)
    (c : Fin (2 ^ h)) (p : List N) (x : Fin (q + 1) ↪ S) :
    Unit → Prog _ (Two (fun _ : X => Y) (Step.Reply (Acc := Acc) (N := N) B)) (Claim Acc S N h) := fun _ => do
  let b ← right (call (R := Step.Reply B) .beacon)
  let z ← left (each _ fun i => Th (a, b) (addr h 0 c) (lift (x i)))
  let (i, j) := if t : ∃ u : _ × _, u.1 ≠ u.2 ∧ z u.1 = z u.2 then t.choose else (0, 0)
  let r ← left (climb (par (Th (a, b)) join h) 0 c (z i) p)
  right (call (R := Step.Reply B) (.register fun _ => r)); pure (a, c, (x i, p), (x j, p))
/-- The first term of the bound is met up to a factor of 2, at each slot. -/
def Raced : Prop := ∀ (X Acc : Type) (e : (Acc × Node) × Addr × (Half ⊕ Str 24 × Str 24) ↪ X) a c p (q : ℕ) (x : Fin (q + 1) ↪ Half),
  p.length = 20 → let Th s a x := (cut 24 ·) <$> oracle e (s, a, x); let A := race (h := 20) Th .inl .inr a c p x
  let w := (rom X).Pr ((deadline Th .inl .inr (unif Node) 20 (q + 21)).run A ())
  Law.Calls Sum.isLeft (A ()) (q + 21) ∧ 1 - Real.exp (-((q + 1) * q / 2 ^ 193)) ≤ w ∧ (q + 21 = 2 ^ 80 → 1 / 2 ^ 34 ≤ w)
/-- The tree of an honest owner opens under every hash, and at these sizes an accepted proof has 496 bytes. -/
def DeadlineOpens : Prop := (∀ (In N : Type) (Th : Addr → In → N) join h (v : Fin (2 ^ h) → In) (c : Fin (2 ^ h)),
    accepts (M := Id) Th join h (root (M := Id) Th join h v) c (v c, path (M := Id) Th join h v c) = true) ∧
  ∀ (Th : Addr → Half ⊕ Str 24 × Str 24 → Str 24) r c (π : Half × List (Str 24)),
    accepts (M := Id) Th .inr 20 r c (.inl π.1, π.2) = true → (wire π).length = 496
end Deadline

/-- The bytes of proofs, keys and heads: 336 and 48 after 32 MiB, 192 and 32 after 32 KiB. -/
def Sizes : Prop := ∀ r ∈ [(Kind.table 20 (by decide), 336, 48, 2 ^ 25),
      (.chains ⟨10, 1024, by decide, by decide⟩ (by decide), 192, 32, 2 ^ 15)],
    Fintype.card r.1.Pos = 2 ^ 20 ∧ r.1.own + 16 + 16 = r.2.2.1 ∧ 32 * 2 ^ r.1.h = r.2.2.2 ∧
    ∀ (Msg : Type) (g : Pt r.1 Half Msg → Node) pk p π, opens (M := Id) g pk p π = true → (wire π).length = r.2.1
end Vrf.Hash.Audit
