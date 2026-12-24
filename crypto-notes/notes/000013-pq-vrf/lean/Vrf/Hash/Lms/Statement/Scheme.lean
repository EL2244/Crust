import Vrf.Hash.Statement.Finder
import Vrf.Hash.Lms.Statement.Fast
import Standards.Rfc8554
/-! # The indexed VRF inside a signature of LMS

One tree, 256-bit hashes, and the leaf's number is the slot. The points are those of RFC 8554, and the output has points of its
own. A proof is any signature by the slot's leaf, with the signed message. The caller picks that message and the randomiser. -/
noncomputable section
namespace Vrf.Hash.Lms
open Classical Common Vrf.Core Standards.Rfc8554
abbrev Ix := Fin (2 ^ 32)
/-- The identifier and then the root. The codes of type, 8 bytes of a key, are constants that no hash reads, and are left out. -/
abbrev Key := Table.Key
inductive Point (p : ℕ) (Sg Msg : Type)
  | step (id : Half) (q : Ix) (i : Fin 32768) (j : Fin 256) (x : Node)
  | pub (id : Half) (q : Ix) (ends : Fin p → Node) | leaf (id : Half) (a : Ix) (K : Node) | inner (id : Half) (a : Ix) (l r : Node)
  | digest (id : Half) (q : Ix) (C : Node) (msg : Sg) | output (pk : Key) (q : Ix) (K : Node) (m : Msg)
/-- The bytes that RFC 8554 hashes. The output takes the next free tag, and puts the length before the message. -/
def Point.bytes {p : ℕ} : Point p Bytes Bytes → Bytes
  | .step id q i j x => .ofFn id ++ (be 4 q ++ (be 2 i ++ (j :: .ofFn x)))
  | .pub id q y => .ofFn id ++ (be 4 q ++ (be 2 D_PBLC ++ (List.ofFn fun i => .ofFn (y i)).flatten))
  | .digest id q C m => .ofFn id ++ (be 4 q ++ (be 2 D_MESG ++ (.ofFn C ++ m)))
  | .leaf id a K => .ofFn id ++ (be 4 a ++ (be 2 D_LEAF ++ .ofFn K))
  | .inner id a l r => .ofFn id ++ (be 4 a ++ (be 2 D_INTR ++ (.ofFn l ++ .ofFn r)))
  | .output pk q K m => .ofFn pk.salt ++ (be 4 q ++ (132 :: 132 :: (.ofFn pk.root ++ (.ofFn K ++ (be 8 m.length ++ m)))))
/-- 2^h leaves, each with p chains of top + 1 values. Nothing is asked of the digits. The chains start from a seed, or from
independent draws. -/
structure Shape where
  (h p top : ℕ) (digits : Node → Fin p → Fin (top + 1)) (hh : h ≤ 31) (hp : 0 < p ∧ p ≤ 32768) (ht : top ≤ 255)
  seeded : Bool
/-- A string in the form of note 000014. -/
def vec {n k : ℕ} (x : Str n) (h : k = n := by rfl) : Vector Standards.Byte k := .ofFn fun i => .ofFin (x (i.cast h))
/-- The digits of a one-time signature (RFC 8554, Algorithm 3): those of the digest and of its checksum. -/
def digits (O : LMOTS.ParameterSet) (hn : O.n = 32) (y : Node) (i : Fin O.p) : Fin (2 ^ O.w) :=
  coef (vec y hn ++ u16str (LMOTS.Cksm (vec y hn)).toFin).toList i O.w LMOTS.digit_defined
/-- 32 digits and a checksum of two, as in `stock.py`. -/
@[reducible] def stock (h : ℕ) (hh : h ≤ 31) (seeded := true) : Shape :=
  ⟨h, 34, 255, digits LMOTS.LMOTS_SHA256_N32_W8 rfl, hh, by decide, by decide, seeded⟩
variable {Sg Msg X : Type} (s : Shape)
/-- The signed message, the randomiser, a value of each chain, and the path. -/
abbrev Proof (Sg : Type) := Sg × Node × (Fin s.p → Node) × List Node
abbrev Starts := Fin (2 ^ s.h) × Fin s.p → Node
/-- The owner's secret: a seed (RFC 8554, Appendix A), or the start of each chain (Algorithm 0). -/
abbrev Private := Node ⊕ Starts s
/-- The bytes of a signature, with its number and its two codes of type. -/
def size (π : Proof s Sg) : ℕ := 4 + 4 + 32 + 32 * s.p + 4 + 32 * π.2.2.2.length
section Code
variable {M : Type → Type _} [Monad M] (H : Point s.p Sg Msg → M Node)
def run (id : Half) (q i a b : ℕ) : Node → M Node :=
  walk (fun k x => H (.step id (ix q) (.ofNat _ i) (.ofNat _ (b - 1 - k)) x)) (b - a)
/-- A seed gives the start of a chain by step 255, which no chain takes. -/
def start (k : Private s) (id : Half) (q : ℕ) (i : Fin s.p) : M Node :=
  k.elim (fun seed => H (.step id (ix q) (.ofNat _ i) 255 seed)) fun x => pure (x (.ofNat _ q, i))
def values (k : Private s) (id : Half) (q : ℕ) (d : Fin s.p → Fin (s.top + 1)) : M (Fin s.p → Node) :=
  each s.p fun i => start s H k id q i >>= run s H id q i 0 (d i)
/-- The one-time public key K. -/
def once (k : Private s) (id : Half) (q : ℕ) : M Node := do H (.pub id (ix q) (← values s H k id q fun _ => .last _))
def leaf (k : Private s) (id : Half) (q : ℕ) : M Node := do H (.leaf id (ix (2 ^ s.h + q)) (← once s H k id q))
def par (id : Half) (l i : ℕ) (a b : Node) : M Node := H (.inner id (ix (2 ^ (s.h - l - 1) + i)) a b)
def key (k : Private s) (id : Half) : M Key := Fin.append id <$> node (par s H id) (leaf s H k id) s.h 0
def eval (k : Private s) (pk : Key) (q : ℕ) (m : Msg) : M Node := do H (.output pk (ix q) (← once s H k pk.salt q) m)
def sign (k : Private s) (pk : Key) (q : ℕ) (msg : Sg) (C : Node) : M (Proof s Sg) := do
  let d ← H (.digest pk.salt (ix q) C msg)
  pure (msg, C, ← values s H k pk.salt q (s.digits d), ← siblings (par s H pk.salt) (leaf s H k pk.salt) s.h q)
/-- K, as the verifier of signatures computes it. -/
def extract (id : Half) (q : ℕ) (π : Proof s Sg) : M Node := do
  let d ← H (.digest id (ix q) π.2.1 π.1)
  H (.pub id (ix q) (← each s.p fun i => run s H id q i (s.digits d i) s.top (π.2.2.1 i)))
def root (id : Half) (q : ℕ) (K : Node) (path : List Node) : M Node := do
  climb (par s H id) 0 q (← H (.leaf id (ix (2 ^ s.h + q)) K)) path
def verify (pk : Key) (q : ℕ) (m : Msg) (π : Proof s Sg) : M (Option Node) :=
  if π.2.2.2.length = s.h then do
    let K ← extract s H pk.salt q π
    if (← root s H pk.salt q K π.2.2.2) = pk.root then some <$> H (.output pk (ix q) K m) else pure none
  else pure none
end Code
variable (e : Point s.p Sg Msg ↪ X)
/-- The secret that the shape keeps, out of a seed and a list of starts. -/
def keep (seed : Node) (x : Starts s) : Private s := if s.seeded then .inl seed else .inr x
/-- The identifier is the first half of a uniform value. -/
@[reducible] def scheme : Scheme X (Nodes X) where
  PK := Key
  SK := Private s
  In := Fin (2 ^ s.h) × Msg
  Out := Node
  Proof := Proof s Sg
  Aux := Sg × Node
  Leak := Unit
  keygen := do let z ← sample (unif (Node × Node × Starts s)); let k := keep s z.2.1 z.2.2; pure (← key s (oracle e) k (cut 16 z.1), k)
  eval pk k x := some <$> eval s (oracle e) k pk x.1 x.2
  prove pk k x a := (fun π => ((some π, ()), k)) <$> sign s (oracle e) k pk x.1 a.1 a.2
  verify pk x π := verify s (oracle e) pk x.1 x.2 π
/-- n owners. A signature shows its slot, on all messages. A leaf may sign any number of times. -/
abbrev system (n : ℕ) (corrupt : Bool) := (scheme s e).system { n, shows := fun x y => y.1 = x.1, corrupt }
end Vrf.Hash.Lms
