import Vrf.Hash.Clock.Statement.Pins
/-! # Theorem 7 for n owners under distinct salts

Each owner makes its own key, keeps its own time and may be robbed at its own moment. The thief wins by a forgery against any
one of them. The terms in 2^-128 do not grow with n. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Quantum

/-- `each`, for results whose type depends on the index. -/
def every {M : Type → Type _} [Monad M] : (n : ℕ) → {α : Fin n → Type} → ((i : Fin n) → M (α i)) → M ((i : Fin n) → α i)
  | 0, _, _ => pure fun i => i.elim0
  | n + 1, _, f => do let a ← f 0; let v ← every n fun i => f i.succ; pure (Fin.cons a v)
namespace Crowd
variable {Q Msg : Type} {R : Q → Type} {n : ℕ} (S : Fin n → Evolving Q R Msg)
abbrev Reply (c : Fin n × Ask Msg) : Type := (S c.1).Reply c.2
abbrev Forgery := (u : Fin n) × (S u).Forgery
abbrev Thief := ((u : Fin n) → (S u).Pub) → Prog (Q ⊕ Fin n × Ask Msg) (Two R (Reply S)) (Forgery S)
/-- A request names its owner and is answered as in the game of one owner. -/
def game : Code ((u : Fin n) → (S u).Pub) (Two R (Reply S)) (Forgery S) Unit R Prop where
  σ := (u : Fin n) → (S u).Time
  first _ := (fun k => (fun u => (k u).1, fun u => (k u).2)) <$> every n fun u => ((S u).game (S u).Wins).first ()
  host | .inl x, τ => (·, τ) <$> call x
       | .inr c, τ => (fun r => (r.1, Function.update τ c.1 r.2)) <$> (S c.1).answer c.2 (τ c.1)
  last f τ := (S f.1).Wins f.2 (τ f.1)
def forges (E : Env Q R) (A : Thief S) : ℝ := E.Pr ((game S).run A ())
end Crowd

/-- The points whose input holds no salt. A digest holds the salt as a part of the public key. -/
def Point.Bare {s : Shape} {Msg : Type} : Point s Msg → Prop
  | .next _ | .seed .. | .clock .. | .start .. => True
  | _ => False
/-- Two owners share a hash input only at a point with no salt. -/
def Salted {s : Shape} {X Msg : Type} {n : ℕ} (e : Fin n → Point s Msg ↪ X) : Prop :=
  ∀ u u' p p', e u p = e u' p' → p = p' ∧ (u = u' ∨ p.Bare)
/-- A claim on each thief against n owners, with the roots in the public keys. -/
def Many (P : ∀ {I Q α : Type} {R : Q → Type}, Shape → ℕ → (Q → Bool) → ((I → Prog Q R α) → ℝ) → Prop) : Prop :=
  ∀ (s : Shape) (n : ℕ) (X Msg Pk Aux : Type) [Finite Msg] [Finite Pk] (e : Fin n → Point s (Pk × Msg) ↪ X)
    (other : Calls X Aux) pk, 0 < n → n ≤ 2 ^ 64 → Salted e → (∀ u, Off (e u) other) →
    P s n Sum.isLeft (Crowd.forges (fun u => clocked (oracle (e u)) (.listed other pk)) (rom X))
/-- **The theorem for n owners.** The bound of one owner, with n² times the chance that seeds coincide. -/
def ManyFromRule : Prop := Many fun s n o forges => FromGains o fun A v => forges A ≤ s.bound v + (n ^ 2 - 1) * s.clash
def ManyCounted : Prop := Many fun s n o forges => ∀ A (q : ℕ), (∀ i, Law.Calls o (A i) q) →
  forges A ≤ (3 * q + s.checks + 2) / 2 ^ 128 + n ^ 2 * s.clash ∧ (n ≤ 2 ^ 36 → forges A ≤ 4 * (q + s.checks) / 2 ^ 128)
def ManySuperposed : Prop := Many fun {I Q α R} s n o forges => ∀ (A : Attacker I Q R α) (q d c : ℕ), A.Caps o 1 q d c →
  forges A.shadow ≤ ((√(s.checks + c) + 2 * √(d * q)) ^ 2 + (2 * √(1 + c) + 4 * √(d * q)) ^ 2) / 2 ^ 128 + n ^ 2 * s.clash ∧
  (d ≤ q → n ≤ 2 ^ 36 → forges A.shadow ≤ 24 * (q + c + s.checks) ^ 2 / 2 ^ 128)
def ManyPointwise : Prop := ∀ (Q Msg : Type) (R : Q → Type) (n : ℕ) (S : Fin n → Evolving Q R Msg),
  Law.Pointwise Sum.isLeft (fun _ => true) 1 (Crowd.game S).host
/-- For 2^20 owners the chance that seeds coincide stays below 2^-189, or is 2^-175 with a key for each slot. -/
def ManyNumbers : Prop := (∀ g, (2 ^ 20) ^ 2 * (eights g).clash < 1 / 2 ^ 189) ∧ ∀ g, (2 ^ 20) ^ 2 * (singles g).clash = 1 / 2 ^ 175

/-! ## Pins and witnesses -/
/-- Two owners of `toy`. The thief makes the requests l and presents slot t with the message true to owner u. -/
def duel (b : Fin 2 → Bool) (l : List (Fin 2 × Ask Bool)) (u : Fin 2) (t : ℕ) : ℝ := Crowd.forges (fun u => toy (b u)) Env.closed
  fun _ => l.foldr (fun c k => .ask (.inr c) fun _ => k) (.ret ⟨u, t, true, ()⟩)
/-- Public data, state and signature are the bit b. -/
@[reducible] def flag (b : Bool) : Evolving Empty (fun _ => Unit) Bool :=
  ⟨Bool, Bool, Bool, Unit, 2, pure (b, b), pure, fun _ x _ => pure (some x, x), fun _ _ _ _ => pure true⟩
def ManyPins : Prop := let y : Fin 2 → Bool := fun _ => true
  -- The owner that the forgery names gives the verdict.
  (duel ![true, false] [] 0 0 = 1 ∧ duel ![true, false] [] 1 0 = 0 ∧ duel ![false, true] [] 1 0 = 1) ∧
  -- Each owner has its own list of signed pairs, its own time and its own theft.
  (duel y [(1, .sign true)] 0 0 = 1 ∧ duel y [(1, .sign true)] 1 0 = 0 ∧ duel y [(0, .tick), (0, .steal)] 0 0 = 1 ∧
    duel y [(1, .tick), (0, .steal)] 0 0 = 0 ∧ duel y [(1, .steal)] 0 0 = 1 ∧ duel y [(1, .steal)] 1 0 = 0 ∧
    duel y [(1, .steal), (0, .sign true)] 0 0 = 0 ∧ duel y [(0, .sign true), (1, .tick)] 0 0 = 0) ∧
  -- Public data, state and signature come from the owner that was asked.
  Crowd.forges (fun u : Fin 2 => flag (u = 1)) Env.closed (fun p => .ask (.inr (1, .steal)) fun x : Bool =>
    .ask (.inr (0, .sign true)) fun σ : Option Bool => .ret ⟨0, if p 0 = false ∧ p 1 = true ∧ x = true ∧ σ = some false then 1 else 2,
      true, ()⟩) = 1 ∧
  -- Each owner draws its own key.
  Crowd.forges (fun _ : Fin 2 => badge) Env.closed (fun p => .ret ⟨1, 0, true, p 1⟩) = 1 ∧
  Crowd.forges (fun _ : Fin 2 => badge) Env.closed (fun p => .ret ⟨1, 0, true, p 0⟩) = 1 / 2
/-- The public key is a bytes, the salt and b bytes. -/
def Point.keyed {s : Shape} {a b L : ℕ} (ρ : Half) : Point s ((Str a × Str b) × Short L) → Point s (Str (a + 16 + b) × Bytes)
  | .next x => .next x | .seed x o => .seed x o | .clock x o => .clock x o | .start x i => .start x i
  | .step k i j x => .step k i j x | .tick k j x => .tick k j x | .leaf k v r => .leaf k v r | .node a l r => .node a l r
  | .digest k r t m c => .digest k r t (Fin.append (Fin.append m.1.1 ρ) m.1.2, m.2) c
/-- The inputs of ref.py meet the premises, and `Salted` holds exactly if the salts differ. -/
def ManyMeets : Prop := ∀ (s : Shape) (n a b L : ℕ) (ρ : Fin n → Half), L + 4 < 2 ^ 64 →
  ∃ e : Fin n → Point s ((Str a × Str b) × Short L) ↪ Bytes, (∀ u p, e u p = (p.keyed (ρ u)).bytes (ρ u)) ∧
    (Salted e ↔ Function.Injective ρ) ∧ ∀ u, Off (e u) (call [])
/-- Some classical thief makes one query, and some quantum thief makes one in superposition. -/
def ManyLives : Prop := ∀ (n : ℕ) (X Msg : Type) [Nonempty X] (S : Fin n → Evolving X (fun _ => Node) Msg) [Nonempty (Crowd.Forgery S)],
  (∃ A : Crowd.Thief S, (∀ i, Law.Calls Sum.isLeft (A i) 1) ∧ ∀ i, ¬ Law.Calls Sum.isLeft (A i) 0) ∧
  ∃ A : Attacker ((u : Fin n) → (S u).Pub) (X ⊕ Fin n × Ask Msg) (Two (fun _ => Node) (Crowd.Reply S)) (Crowd.Forgery S),
    A.Caps Sum.isLeft 1 1 1 0 ∧ ∀ i, ¬ (A.tree i).Caps Sum.isLeft (Law.Plain Sum.isLeft · 1) 0 1 0
end Vrf.Hash.Clock
