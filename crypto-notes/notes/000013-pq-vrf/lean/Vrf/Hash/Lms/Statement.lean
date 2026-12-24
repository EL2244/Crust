import Vrf.Hash.Lms.Statement.Scheme
import Vrf.Hash.Secrecy.Statement
import Vrf.Hash.Bias.Statement.Schemes
/-! # The VRF inside LMS: the simulator and the claims -/
noncomputable section
namespace Vrf.Hash.Lms
open Classical Common Quantum Vrf.Core Vrf.Hash.Delay
variable {Sg Msg X : Type} (s : Shape) (e : Point s.p Sg Msg ↪ X) (n : ℕ)

inductive Name (Sg : Type) | seed | id | link (q : Fin (2 ^ s.h)) (i : Fin s.p) (j : Fin (s.top + 1)) | once (q : Fin (2 ^ s.h))
  | leaf (q : Fin (2 ^ s.h)) | inner (k : Fin (2 ^ s.h)) | digest (q : Fin (2 ^ s.h)) (C : Node) (msg : Sg)
instance [Fintype Sg] : Fintype (Name s Sg) := .ofEquiv _ (proxy_equiv% (Name s Sg))
/-- The root is node 1, and node k has the children 2k and 2k + 1. -/
def tree (k : ℕ) : Name s Sg := if a : k < 2 ^ s.h then .inner ⟨k, a⟩ else .leaf (Fin.ofNat _ (k - 2 ^ s.h))
variable {s n}
/-- The value that is hashed to value j of a chain. Step j - 1 hashes it, which is step 255 for j = 0. -/
def before (q : Fin (2 ^ s.h)) (i : Fin s.p) (j : Fin (s.top + 1)) : Name s Sg := j.cases .seed fun j => .link q i j.castSucc
def secretOf (v : Fin n × Name s Sg → Node) (u : Fin n) : Private s := keep s (v (u, .seed)) fun x => v (u, .link x.1 x.2 0)
def ident (v : Fin n × Name s Sg → Node) (u : Fin n) : Half := cut 16 (v (u, .id))
def keyOf (v : Fin n × Name s Sg → Node) (u : Fin n) : Key := Fin.append (ident v u) (v (u, tree s 1))
variable (s n)
/-- Identifiers, leaves and nodes count as known from the start, and so are digests, whose points hold no secret. -/
def family : Family X (Fin n × Name s Sg) (Fin n × Fin (2 ^ s.h) × Msg) Node where
  hashed | (_, .seed) | (_, .id) => False | (_, .link _ _ j) => s.seeded ∨ j ≠ 0 | (_, .inner k) => k.1 ≠ 0 | _ => True
  rank | (_, .seed) | (_, .id) => 0 | (_, .link _ _ j) => 1 + j | (_, .once _) => 300 | (_, .leaf _) => 301
       | (_, .inner k) => 302 + (2 ^ s.h - k) | (_, .digest ..) => 1
  ins | .inl (_, .seed) | .inl (_, .id) => ∅
      | .inl (u, .link q i j) => {(u, .id), (u, before q i j)}
      | .inl (u, .once q) => insert (u, .id) (Set.range fun i => (u, .link q i (.last _)))
      | .inl (u, .leaf q) => {(u, .id), (u, .once q)}
      | .inl (u, .inner k) => {(u, .id), (u, tree s (2 * k)), (u, tree s (2 * k + 1))}
      | .inl (u, .digest ..) => {(u, .id)}
      | .inr (u, q, _) => {(u, .id), (u, tree s 1), (u, .once q)}
  point | .inl (_, .seed), _ | .inl (_, .id), _ => e (.leaf 0 0 0)
        | .inl (u, .link q i j), v => e (.step (ident v u) (ix q) (.ofNat _ i) (.ofNat _ (j + 255)) (v (u, before q i j)))
        | .inl (u, .once q), v => e (.pub (ident v u) (ix q) fun i => v (u, .link q i (.last _)))
        | .inl (u, .leaf q), v => e (.leaf (ident v u) (ix (2 ^ s.h + q)) (v (u, .once q)))
        | .inl (u, .inner k), v => e (.inner (ident v u) (ix k) (v (u, tree s (2 * k))) (v (u, tree s (2 * k + 1))))
        | .inl (u, .digest q C msg), v => e (.digest (ident v u) (ix q) C msg)
        | .inr (u, q, m), v => e (.output (keyOf v u) (ix q) (v (u, .once q)) m)
  pub := {i | i.2 = .id ∨ (∃ q, i.2 = .leaf q) ∨ ∃ k, i.2 = .inner k}
  good v := Function.Injective (ident v)
/-- A signature shows the whole one-time key of its leaf, and a corruption the seed and all starts. -/
def layout (corrupt : Bool) : Layout (system s e n corrupt) (Fin n × Name s Sg) where
  F := family s e n
  out := Equiv.refl _
  pub := keyOf
  state v _ u := (secretOf v u, secretOf v u)
  shown l := {i | (∃ x a c, (.prove i.1 x a, true) ∈ l ∧ i.2 = .link x.1 c 0) ∨
    ((.corrupt i.1, true) ∈ l ∧ (i.2 = .seed ∨ ∃ q c, i.2 = .link q c 0))}
  defined _ _ := true
  agrees _ | .prove .. => true | .corrupt _ => corrupt
  ans _ | .prove u x a, v => (some (a.1, a.2, fun i => v (u, .link x.1 i (s.digits (v (u, .digest x.1 a.2 a.1)) i)),
            (List.range s.h).map fun l => v (u, tree s (2 ^ (s.h - l) + ((x.1 / 2 ^ l) ^^^ 1)))), ())
        | .corrupt u, v => if corrupt then some (secretOf v u) else none
  keeps _ | .prove .., _ => rfl | .corrupt _, _ => by cases corrupt <;> rfl
  blind := inferInstanceAs (IsEmpty Empty)

/-- Under each hash, each signature gives the output, whatever was signed. It takes 1,772 bytes at 2^20 slots. -/
def Correct : Prop := (∀ (Sg Msg : Type) (s : Shape) (g : Point s.p Sg Msg → Node) k id (q : Fin (2 ^ s.h)) m msg C,
    let pk := key s (M := Id) g k id
    verify s (M := Id) g pk q m (sign s (M := Id) g k pk q msg C) = some (eval s (M := Id) g k pk q m)) ∧
  ∀ (Sg : Type) (π : Proof (stock 20 (by decide)) Sg), π.2.2.2.length = 20 → size _ π = 1772
/-- The strings are prefix-free, on messages below 2^64 bytes. The exception is the digest of a signed message, which RFC 8554
fixes and which holds no secret: it is a prefix of the digest of a longer message. -/
def Encoded : Prop := ∀ p (a b : Point p Bytes Bytes), let ok : Point p Bytes Bytes → Prop := fun
    | .output _ _ _ m => m.length < 2 ^ 64
    | _ => True
  ok a → ok b → a.bytes <+: b.bytes → a = b ∨ ∃ id q C m x, x ≠ [] ∧ a = .digest id q C m ∧ b = .digest id q C (m ++ x)
/-- A verifier makes at most this many calls. -/
def calls : ℕ := s.p * s.top + s.h + 4
/-- The last pair of points that differ on the two paths from K to the root. -/
def clash (g : Point s.p Sg Msg → Node) (pk : Key) (q : ℕ) (π π' : Proof s Sg) :=
  let path (π : Proof s Sg) := (root s (noted g) pk.salt q (extract s (M := Id) g pk.salt q π) π.2.2.2).2
  lastDiff (path π) (path π')
/-- Two accepted signatures of one leaf with different values of K name a collision. -/
def Extract : Prop := ∀ (Sg Msg : Type) (s : Shape) (g : Point s.p Sg Msg → Node) pk q m m' π π',
  verify s (M := Id) g pk q m π ≠ none → verify s (M := Id) g pk q m' π' ≠ none →
  extract s (M := Id) g pk.salt q π ≠ extract s (M := Id) g pk.salt q π' → ∃ u ∈ clash s g pk q π π', Collides g u
/-- The reduction cuts paths to h nodes, since longer ones are refused. -/
def finder := finally' fun ((c, π) : (scheme s e).Claim × Proof s Sg) => do
  let K ← extract s (oracle e) c.1.salt c.2.1.1 c.2.2; let K' ← extract s (oracle e) c.1.salt c.2.1.1 π
  compare (root s (logged e) c.1.salt c.2.1.1 K (c.2.2.2.2.2.take s.h))
    (root s (logged e) c.1.salt c.2.1.1 K' (π.2.2.2.take s.h)) (.leaf 0 0 0)
def Unique : Prop := ∀ (Sg Msg X : Type) (s : Shape) (e : Point s.p Sg Msg ↪ X),
  (∀ E A, Tabled E All → (scheme s e).forks E A ≤ collision E (oracle e) ((finder s e).run A ())) ∧
  Adds (finder s e) All All (2 * calls s) ∧ Rare ((scheme s e).forks (rom X)) All (2 * calls s + 2)
def Unbiased : Prop := ∀ (Sg Msg X : Type) [Fintype Msg] (s : Shape) (e : Point s.p Sg Msg ↪ X),
  Bias.Bounds (scheme s e).toVerifier (calls s) (3 / 2 ^ 256)
/-- The signed messages are of a finite type. The error pays for two equal identifiers. -/
def Secret : Prop := ∀ (Sg Msg X : Type) [Fintype Sg] (s : Shape) (e : Point s.p Sg Msg ↪ X) (n : ℕ) corrupt,
  Secrecy.Secret (layout s e n corrupt).sim (1 / 2 ^ 256) (n ^ 2 / 2 ^ 129)
end Vrf.Hash.Lms
