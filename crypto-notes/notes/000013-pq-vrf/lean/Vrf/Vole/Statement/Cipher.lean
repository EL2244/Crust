import Vrf.Vole.Statement.System
import Vrf.Core.Statement.Work
/-! # The slim proof with AES trees

The form of lean.c above degree 2 and of the Rust crate (proofs.md, section 6, "AES trees"). At degree 2 lean.c makes no third
hash, as in Statement/CipherTwo.lean. Hashes are random oracles, one for each use, and AES-128 and AES-256 are ideal ciphers.
Bit b of a block is the coefficient of 2^b. -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Gadget Shape

abbrev Blk := Bits (Fin 128)
abbrev Dg := Bits (Fin 256)
def num (x : ℕ) : Blk := fun b => if x.testBit b then 1 else 0
def idx {k : ℕ} (j : Bits (Fin k)) : Blk := fun b => if h : b.val < k then j ⟨b, h⟩ else 0
/-- σ(low, high) = (low + high, low). -/
def orth (x : Blk) : Blk := fun b => if h : b.val < 64 then x b + x ⟨b + 64, by omega⟩ else x ⟨b - 64, by omega⟩
def low (x : Blk) : ℕ := ∑ b : Fin 64, (x (b.castLE (by omega))).val * 2 ^ b.val

/-- A parameter set: the tail has tl bits and a commitment c bits, there are nq quadratic constraints and nh others, and
a counter passes if the low half of its block is below thr. The commitments are hashed in eight lanes. -/
structure Params where
  (G : Gadget) (tl c dm nq nh thr : ℕ) (St Y Lane : Type)
  (quad : St → Fin nq → (Fin 128 ⊕ Fin tl → G.K) → G.K) (high : St → Fin nh → (Fin 128 ⊕ Fin tl → G.K) → G.K)
  /-- The part of the statement that the first message repeats. -/
  shown : St → Y
  (toK : Blk ≃ₗ[F2] G.K) (eno : G.E → ℕ) (sno : G.Spare → Fin 128) (lane : G.Leaves (Bits (Fin c)) → Fin 8 → Lane)
variable (P : Params)
@[reducible] def Params.S : Shape := P.G.lean (Fin 128) (Fin P.tl) Empty (Bits (Fin P.c)) P.dm 4
@[reducible] def Params.R : Rel P.S.K P.S.Wit P.S.Pad := plain P.quad P.high
/-- The addresses of keys and counters are distinct, and the lanes determine the commitments. -/
structure Params.Ok : Prop where
  (trees : P.G.τ ≤ 20) (depth : ∀ i, P.G.n i < 22) (lead : ∀ i, P.G.lead i) (masks : P.dm + 4 ≤ 128) (short : P.c ≤ 256)
  (eno : Function.Injective P.eno) (few : ∀ e, P.eno e < 2 ^ 20) (sno : Function.Injective P.sno)
  (lane : Function.Injective P.lane) (weights : 4 * (128 + P.tl + P.dm + 4 + P.nq) + P.nh ≤ 2 ^ 20)
/-- The masks of the degree check come first, in reverse order. -/
def mno : P.S.Mask → ℕ | .inl (.inl k) => P.dm - 1 - k | .inl (.inr r) => P.dm + r | .inr a => a.elim

inductive Pt
  | salt (s : P.St)
  | coins (σ : Dg) (δ : Blk)
  | lane (x : P.Lane)
  | first (σ : Dg) (d : Fin 8 → Dg) (y : P.Y) (fix : P.S.Fix) (garbled : P.G.E → Bits P.S.Mask)
  | second (h : Dg) (α β : Fin 4 → P.G.K)
  | third (h : Dg) (a : Fin P.dm → P.G.K) (a0 : P.G.K)
  | delta (h : Dg) (i : Fin (2 ^ 32))
variable {P}
abbrev Pt.Ans : Pt P → Type | .delta .. => P.G.Chal | _ => Dg
instance (z : Pt P) : Fintype z.Ans := by cases z <;> infer_instance
instance (z : Pt P) : Nonempty z.Ans := by cases z <;> infer_instance
/-- Both ciphers, in both directions. -/
abbrev Aes := (Blk × Bool × Blk) ⊕ Dg × Bool × Blk
abbrev AesAns : Aes → Type := Two (fun _ => Blk) fun _ => Blk
variable (P)
abbrev Z := Pt P ⊕ Aes
abbrev V : Z P → Type := Two Pt.Ans AesAns
instance (z : Z P) : Nonempty (V P z) := by rcases z with z | z | z <;> infer_instance
/-- Random oracles and ideal ciphers. -/
def ideal : Env (Z P) (V P) :=
  Core.beside (.random fun z => unif z.Ans) (Core.beside (Core.idealCipher Blk Blk) (Core.idealCipher Dg Blk))
variable {P}
def hash (z : Pt P) : Prog (Z P) (V P) z.Ans := call (R := V P) (.inl z)
def aes128 (k x : Blk) : Prog (Z P) (V P) Blk := call (R := V P) (.inr (.inl (k, true, x)))
def aes256 (k : Dg) (x : ℕ) : Prog (Z P) (V P) Blk := call (R := V P) (.inr (.inr (k, true, num x)))
/-- AES-128 under the key that the salt gives at an address. -/
def under (σ : Dg) (a : ℕ) (x : Blk) : Prog (Z P) (V P) Blk := do aes128 (← aes256 σ a) x
def nodeAt (i level : ℕ) : ℕ := i * 2 ^ 32 + level
def leafAt (i n : ℕ) : ℕ := 2 ^ 64 + i * 2 ^ 32 + n
def labelAt (e b : ℕ) : ℕ := 2 ^ 63 + 2 * e + b
variable (P)
/-- T(s) = E(s + j) + σ(s). -/
def node (σ : Dg) (i : Fin P.G.τ) (n : ℕ) (j : Idx n) (s : Blk) : Prog (Z P) (V P) Blk :=
  (· + orth s) <$> under σ (nodeAt i (n + 1)) (s + idx j)
def blocks (i : Fin P.G.τ) : ℕ := (P.c + P.tl + (P.dm + 4) * (P.G.n i + 1) + 127) / 128
/-- The blocks E_0(s + j) + E_n(s + j), cut into the commitment, the tail and the residues. -/
def leaf (σ : Dg) (i : Fin P.G.τ) (j : Idx (P.G.n i)) (s : Blk) : Prog (Z P) (V P) (P.S.Tape i) := do
  let x := s + idx j
  let pad ← under σ (leafAt i 0) x
  let y ← all fun n : Fin (blocks P i) => under σ (leafAt i (n + 1)) x
  let bit (k : ℕ) : F2 := if h : k / 128 < blocks P i then (y ⟨_, h⟩ + pad) ⟨k % 128, Nat.mod_lt _ (by omega)⟩ else 0
  pure (fun k => bit k, fun k => bit (P.c + k), fun m t => bit (P.c + P.tl + mno P m * (P.G.n i + 1) + t))
def col : P.R.Col → ℕ
  | .inl (.inl (.inl k)) => k | .inl (.inl (.inr k)) => 128 + k | .inl (.inr a) => a.elim
  | .inr (.inl k) => 128 + P.tl + (P.dm - 1 - k) | .inr (.inr k) => 128 + P.tl + P.dm + 4 + Fin.val (n := P.nq) k
def chain : Chain P.R (V P) Dg P.S.First where
  D := Dg
  counters := 2 ^ 32
  first s σ f _ := do hash (.first σ (← all fun r => hash (.lane (P.lane f.1 r))) (P.shown s) f.2.1 f.2.2)
  one h := (fun y => (fun r k => P.toK (y (r, k)), ())) <$>
    all fun x : Fin 4 × P.R.Col => aes256 h (x.1 * (128 + P.tl + P.dm + 4 + P.nq) + col P x.2)
  second h α β _ := hash (.second h α β)
  ask _ _ := pure ()
  next _ h _ := pure h
  chi h := all fun k : Fin P.nh => P.toK <$> aes256 h k
  third h a a0 := hash (.third h a a0)
  last h i := do if low (← aes256 h i) < P.thr then some <$> hash (.delta h i) else pure none
def ops : Ops P.R (Z P) (V P) where
  Salt := Dg
  Sent := Unit
  T := leanTrees P.G (node P)
  C := chain P
  nonce := pure ()
  salt s _ := hash (.salt s)
  coins _ σ w := do
    let k ← hash (.coins σ (P.S.cut w))
    let a ← all fun i : Fin P.G.τ => aes256 k i
    let u ← all fun m : P.S.Mask => aes256 k (20 + mno P m)
    pure (a, fun m x => u m (P.sno x))
  leaf := leaf P
  hash σ _ e l := do
    let y := (← under σ (labelAt (P.eno e) 0) l) + (← under σ (labelAt (P.eno e) 1) l)
    pure fun m => if h : mno P m < 128 then y ⟨_, h⟩ else 0

/-- The simulator draws the permutation under the last digest, and notes the labels and the proof's AES-128 keys. A query
under such a key is a guess by its input, and at an inner node also by its output. -/
def faker : Faker (ops P) where
  Plan := Equiv.Perm Blk × (Fin (2 ^ 32) → P.G.Chal)
  Note := (P.G.E → Blk) × ((i : Fin P.G.τ) → Fin (P.G.n i) → Blk) × ((i : Fin P.G.τ) → Fin (blocks P i + 1) → Blk) ×
    (P.G.E × Fin 2 → Blk)
  plan := unif _
  found p := ((List.finRange (2 ^ 32)).find? fun i => decide (low (p.1 (num i.val)) < P.thr ∧ p.2 i ≠ 0)).map fun i => (i, p.2 i)
  install p h
    | .inl (.delta h' i) => if h' = h then some (p.2 i) else none
    | .inr (.inr (h', x)) => if h' = h then some (Core.both p.1 x) else none
    | _ => none
  opening _ := unif (P.G.Pos → Blk)
  blank _ := Classical.arbitrary _
  note σ π := do
    pure (← (ops P).labels σ π, ← allD fun i => all fun n => aes256 σ (nodeAt i.val (n.val + 1)),
      ← allD fun i => all fun n => aes256 σ (leafAt i.val n.val), ← all fun e => aes256 σ (labelAt (P.eno e.1) e.2.val))
  guess σ π a := fun
    | ⟨.inl (.coins σ' δ), _⟩ => if σ' = σ then [δ] else []
    | ⟨.inr (.inl (k, fwd, x)), y⟩ =>
      let (x, y) : Blk × Blk := if fwd then (x, y) else (y, x)
      let o : P.G.Pos → Blk := π.opening
      let hid := fun i => part π.later.c i
      (Finset.univ.toList.flatMap fun p : Σ i, Fin (P.G.n i) => if a.2.1 p.1 p.2 = k then
        let up := above P.G o p.1 (p.2 + 1)
        [x + idx (fun t : Fin (p.2 + 1) => hid p.1 (t.castLE (Nat.succ_le_succ p.2.2.le))) + up,
          Function.invFun (fun s => orth s + (hid p.1 p.2.succ + 1) • s) (y + o ⟨p.1, p.2.succ⟩) + up] else []) ++
      (Finset.univ.toList.flatMap fun p : Σ i, Fin (blocks P i + 1) =>
        if a.2.2.1 p.1 p.2 = k then [x + idx (hid p.1) + above P.G o p.1 (P.G.n p.1 + 1)] else []) ++
      Finset.univ.toList.flatMap fun e => if a.2.2.2 e = k then [x + a.1 e.1] else []
    | _ => []
  seed _ _ _ _ _ := none
end Vrf.Vole.Cipher
