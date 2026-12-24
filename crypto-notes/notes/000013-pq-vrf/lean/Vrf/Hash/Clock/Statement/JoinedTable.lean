import Vrf.Hash.Clock.Statement.Joined
/-! # The Merkle table above the signing keys

As in `Joined`, with the table's leaf in place of the head of a chain. -/
noncomputable section
namespace Vrf.Hash.Clock.JoinedTable
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay Vrf.Hash.Secrecy
variable {M : Type → Type _} [Monad M] {X Msg : Type}
abbrev Spot (Msg : Type) := Hash.Point Hash.Table.Key Half Msg ⊕ Top
/-- The secret, the root under its leaf and the path. -/
abbrev Proof := Half × Half × List Node
section
variable (H : Spot Msg → M Node) (h : ℕ) (sub : ℕ → Half)
def wide (_ _ : ℕ) (x y : Node) : M Node := H (.inr (.wide x y))
def leaf (seed : Node) (salt : Half) (c : ℕ) : M Node := do H (.inr (.join (← Hash.Table.leaf (H ∘ .inl) seed salt c) (sub c)))
def key (seed : Node) : M Hash.Table.Key := do
  let salt := cut 16 (← H (.inl (.salt seed)))
  pure (Fin.append salt (← node (wide H) (leaf H sub seed salt) h 0))
def prove (seed : Node) (pk : Hash.Table.Key) (c : Fin (2 ^ h)) : M Proof := do
  pure (← Hash.Table.secret (H ∘ .inl) seed c, sub c, ← siblings (wide H) (leaf H sub seed pk.salt) h c)
def root (pk : Hash.Table.Key) (c : Fin (2 ^ h)) (π : Proof) : M Node := do
  climb (wide H) 0 c (← H (.inr (.join (← H (.inl (.leaf pk.salt (ix c) π.1))) π.2.1))) π.2.2
def verify (pk : Hash.Table.Key) (c : Fin (2 ^ h)) (m : Msg) (π : Proof) : M (Option Node) := do
  if π.2.2.length = h ∧ (← root H h pk c π) = pk.root then some <$> Hash.Table.output (H ∘ .inl) h pk c π.1 m else pure none
end
variable (e : Spot Msg ↪ X) (h : ℕ)
@[reducible] def scheme (sub : ℕ → Half) : Scheme X fun _ => Node where
  PK := Hash.Table.Key
  SK := Node × (ℕ → Half)
  In := Fin (2 ^ h) × Msg
  Out := Node
  Proof := Proof
  Aux := Unit
  Leak := Unit
  keygen := do let seed ← sample (unif Node); let pk ← key (oracle e) h sub seed; pure (pk, seed, sub)
  eval pk k x := some <$> Hash.Table.eval (oracle e ∘ .inl) h k.1 pk x.1 x.2
  prove pk k x _ := (fun π => ((some π, ()), k)) <$> prove (oracle e) h k.2 k.1 pk x.1
  verify pk x π := verify (oracle e) h pk x.1 x.2 π
variable {n : ℕ} (sub : Fin n → ℕ → Half)
/-- A proof shows its slot, on all messages. -/
@[reducible] def system (corrupt : Bool) : System X fun _ => Node :=
  { (scheme e h 0).system { n, shows := fun x y => y.1 = x.1, corrupt } with
    start := (fun k : Fin n → Hash.Table.Key × Node × (ℕ → Half) => (fun u => (k u).1, fun u => ((k u).2, (k u).2))) <$>
      each n fun u => (scheme e h (sub u)).keygen }

/-! ## The simulator -/
inductive Name | seed | salt | secret (c : Fin (2 ^ h)) | head (c : Fin (2 ^ h)) | leaf (c : Fin (2 ^ h)) | inner (k : Fin (2 ^ h))
def Name.of : Bool ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) ⊕ Fin (2 ^ h) → Name h :=
  Sum.elim (cond · .seed .salt) (Sum.elim .secret (Sum.elim .head (Sum.elim .leaf .inner)))
theorem Name.onto : Function.Surjective (Name.of h)
  | .seed => ⟨.inl true, rfl⟩ | .salt => ⟨.inl false, rfl⟩ | .secret c => ⟨.inr (.inl c), rfl⟩ | .head c => ⟨.inr (.inr (.inl c)), rfl⟩
  | .leaf c => ⟨.inr (.inr (.inr (.inl c))), rfl⟩ | .inner k => ⟨.inr (.inr (.inr (.inr k))), rfl⟩
instance : Fintype (Name h) := .ofSurjective _ (Name.onto h)
def tree (k : ℕ) : Name h := if a : k < 2 ^ h then .inner ⟨k, a⟩ else .leaf (Fin.ofNat _ (k - 2 ^ h))
def pk {h n : ℕ} (v : Fin n × Name h → Node) (u : Fin n) : Hash.Table.Key := Fin.append (cut 16 (v (u, .salt))) (v (u, tree h 1))
def family : Family X (Fin n × Name h) (Fin n × Fin (2 ^ h) × Msg) Node where
  hashed | (_, .seed) => False | (_, .inner k) => k.1 ≠ 0 | _ => True
  rank | (_, .seed) => 0 | (_, .salt) | (_, .secret _) => 1 | (_, .head _) => 2 | (_, .leaf _) => 3 | (_, .inner k) => 4 + (2 ^ h - k)
  ins | .inl (_, .seed) => ∅
      | .inl (u, .salt) | .inl (u, .secret _) => {(u, .seed)}
      | .inl (u, .head c) => {(u, .salt), (u, .secret c)}
      | .inl (u, .leaf c) => {(u, .head c)}
      | .inl (u, .inner k) => {(u, tree h (2 * k)), (u, tree h (2 * k + 1))}
      | .inr (u, c, _) => {(u, .salt), (u, tree h 1), (u, .secret c)}
  point | .inl (_, .seed), _ => e (.inl (.salt 0))
        | .inl (u, .salt), v => e (.inl (.salt (v (u, .seed))))
        | .inl (u, .secret c), v => e (.inl (.secret (v (u, .seed)) (ix c)))
        | .inl (u, .head c), v => e (.inl (.leaf (cut 16 (v (u, .salt))) (ix c) (cut 16 (v (u, .secret c)))))
        | .inl (u, .leaf c), v => e (.inr (.join (v (u, .head c)) (sub u c)))
        | .inl (u, .inner k), v => e (.inr (.wide (v (u, tree h (2 * k))) (v (u, tree h (2 * k + 1)))))
        | .inr (u, c, m), v => e (.inl (.output (pk v u) (ix c) (ix 1) (cut 16 (v (u, .secret c))) m))
  pub := {i | i.2 = .salt ∨ (∃ c, i.2 = .leaf c) ∨ (∃ k, i.2 = .inner k) ∨ ∃ c, i.2 = .head c}
  good v := Function.Injective v ∧ Function.Injective fun u => cut 16 (v (u, .salt))
def layout (corrupt : Bool) : Layout (system e h sub corrupt) (Fin n × Name h) where
  F := family e h sub
  out := Equiv.refl _
  pub := pk
  state v _ u := ((v (u, .seed), sub u), v (u, .seed), sub u)
  shown l := {i | (∃ x : Fin (2 ^ h) × Msg, (.prove i.1 x (), true) ∈ l ∧ i.2 = .secret x.1) ∨
    ((.corrupt i.1, true) ∈ l ∧ i.2 = .seed)}
  defined _ _ := true
  agrees _ | .prove .. => true | .corrupt _ => corrupt
  ans _ | .prove u x _, v => (some (cut 16 (v (u, .secret x.1)), sub u x.1,
            (List.range h).map fun l => v (u, tree h (2 ^ (h - l) + ((x.1 / 2 ^ l) ^^^ 1)))), ())
        | .corrupt u, v => if corrupt then some (v (u, .seed), sub u) else none
  keeps _ | .prove .., _ => rfl | .corrupt _, _ => by cases corrupt <;> rfl
  blind := inferInstanceAs (IsEmpty Empty)

def Hides : Prop := ∀ (X Msg : Type) (e : Spot Msg ↪ X) (h n : ℕ) (sub : Fin n → ℕ → Half) corrupt, h ≤ 32 → n ≤ 2 ^ 128 →
  Secret (layout e h sub corrupt).sim (1 / 2 ^ 128) ((n * (4 * 2 ^ h + 2)) ^ 2 / 2 ^ 257 + n ^ 2 / 2 ^ 129)
def Binds : Prop := ∀ (Msg : Type) (g : Spot Msg → Node) (h : ℕ) pk c m π π' y y',
  verify (M := Id) g h pk c m π = some y → verify (M := Id) g h pk c m π' = some y' → y ≠ y' →
    ∃ w, lastDiff (root (noted g) h pk c π).2 (root (noted g) h pk c π').2 = some w ∧ Collides g w
def finder := finally' fun ((c, π) : (scheme e h 0).Claim × Proof) =>
  let check (π : Proof) := root (logged e) h c.1 c.2.1.1 (π.1, π.2.1, π.2.2.take h)
  compare (check c.2.2) (check π) (.inl (.salt c.1.root))
def Unique : Prop := ∀ (X Msg : Type) (e : Spot Msg ↪ X) h,
  (∀ E A, Tabled E All → (scheme e h 0).forks E A ≤ collision E (oracle e) ((finder e h).run A ())) ∧
  Adds (finder e h) All All (2 * (2 + h)) ∧ Rare ((scheme e h 0).forks (rom X)) All (2 * (2 + h) + 2)
def Fair : Prop := ∀ (X Msg : Type) [Fintype Msg] (e : Spot Msg ↪ X) (h : ℕ), h ≤ 32 →
  Bias.Bounds (scheme e h 0).toVerifier (h + 3) (3 / 2 ^ 256)
def Opens : Prop := ∀ (Msg : Type) (g : Spot Msg → Node) (h : ℕ) sub seed c m, let pk := key (M := Id) g h sub seed
  verify (M := Id) g h pk c m (prove (M := Id) g h sub seed pk c) = some (Hash.Table.eval (M := Id) (g ∘ .inl) h seed pk c m)
end Vrf.Hash.Clock.JoinedTable
