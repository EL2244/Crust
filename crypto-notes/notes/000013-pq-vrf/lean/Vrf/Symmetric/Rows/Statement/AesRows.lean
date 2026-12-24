import Vrf.Symmetric.Rows.Statement.Aes
import Vrf.Symmetric.Keys.Statement.Stages
/-! # The two AES rows (lean.py, classes AesSum and AesMode)

Wires come in the order in which lean.py takes them. -/
noncomputable section
namespace Vrf.Symmetric.Rows.Aes
open Classical Common Vrf.Core Vole
variable {K In : Type} [Field K] [Algebra F2 K]

/-- A public block, as constants. -/
def known {A : Type} [CommRing A] [Algebra F2 A] (b : Blk) : State A := grid (wire (algebraMap F2 A ∘ b)) 0 16 8
def string (ℓ : ℕ) (l : List F2) : Bits (Fin ℓ) := fun i => l.getD i 0
theorem string_head {n t : ℕ} (k : Bits (Fin n)) (l : List F2) (i : Fin n) : string (n + t) (List.ofFn k ++ l) (.castAdd t i) = k i :=
  (List.getD_append _ _ _ _ (by simp)).trans (by simp)
section Calls
variable {A : Type} [CommRing A] [Algebra F2 A] (w : ℕ → A)
/-- The checks and the wires of AES-128 from the block a to the block y, under round keys k. -/
def block (k : ℕ → State A) (a y : Blk) (n : ℕ) : List A := (encrypt k 10 w (some (known y)) deep (k 0 + known a) 0 n).2
def blockTrace (k : ℕ → State F2) (a : Blk) : List F2 := trace 10 k true deep (k 0 + known a) 0
/-- The same for E(a) + E(b) = y. -/
def sum (k : ℕ → State A) (l : List Step) (a b y : Blk) (n : ℕ) : List A :=
  let z := encrypt k 10 w none l (k 0 + known a) 0 n
  z.2 ++ (encrypt k 10 w (some (z.1 + known y)) l (k 0 + known b) 0 (n + cost false l)).2
def sumTrace (k : ℕ → State F2) (l : List Step) (a b : Blk) : List F2 :=
  trace 10 k false l (k 0 + known a) 0 ++ trace 10 k true l (k 0 + known b) 0
/-- The same for E_a(k + b) + k = y, where a has m words and k is the first 128 wires. -/
def mode (m : ℕ) (l : List Step) (a : Bits (Fin (32 * m))) (b y : Blk) (n : ℕ) : List A :=
  let k := fun r i j => algebraMap F2 A (plainKeys m (wire a) r i j)
  (encrypt k (m + 6) w (some (grid w 0 16 8 + known y)) l (k 0 + (grid w 0 16 8 + known b)) 0 n).2
def modeTrace (m : ℕ) (l : List Step) (a : Bits (Fin (32 * m))) (b k : Blk) : List F2 :=
  trace (m + 6) (plainKeys m (wire a)) true l (plainKeys m (wire a) 0 + (known k + known b)) 0
end Calls
def modeFn (m : ℕ) (k : Blk) (h : Bits (Fin (32 * m)) × Blk) : Blk := aes _ h.1 (k + h.2) + k

/-! ## The AES-sum VRF: the key, the schedule, the value's two encryptions and the public key's -/
abbrev PK := Blk × Blk × Blk
/-- The hash c of a seed, and the hash (a, b) of an input. -/
abbrev SumHash (In : Type) : Blk ⊕ PK × In → Type := Two (fun _ => Blk) fun _ => Blk × Blk
abbrev one : Blk := Pi.single 0 1
@[reducible] def aesSum (In : Type) : Direct (SumHash In) 1728 where
  PK := PK
  Key := Blk
  In := In
  Val := Blk
  D := Blk
  H := Blk × Blk
  keygen := do
    let k ← sample (unif Blk); let s ← sample (unif Blk); let c ← call (R := SumHash In) (.inl s)
    pure ((s, aes 128 k c, aes 128 k (c + one)), k)
  read pk := call (R := SumHash In) (.inl pk.1)
  point pk x := call (R := SumHash In) (.inr (pk, x))
  plain := ⟨fun _ _ => trivial, fun _ _ _ => trivial⟩
  opens pk c k := aes 128 k c = pk.2.1 ∧ aes 128 k (c + one) = pk.2.2
  fn k h := aes 128 k h.1 + aes 128 k h.2
  witness s k := let r := plainKeys 4 (wire k)
    string _ (List.ofFn k ++ (keyTrace (wire k) ++ sumTrace r deep s.h.1 s.h.2 ++ blockTrace r s.d ++ blockTrace r (s.d + one)))
  offset := id
  head _ _ := string_head _ _
def aesSumCircuit (K : Type) [Field K] [Algebra F2 K] : Circuit K (aesSum In).St (128 + 1728) where
  NQ := Fin 640
  NH := Fin (4 * checks deep)
  quad _ n x := (keyChecks (wire x) (wire x) 128).getD n 0
  high s n x := let w := wire x; let k := wiredKeys w w 128
    (sum w k deep s.h.1 s.h.2 s.y 448 ++ block w k s.d s.pk.2.1 1216 ++ block w k (s.d + one) s.pk.2.2 1536).getD n 0

/-! ## The AES-mode VRF: the key, one call of AES-192 for the value and two of AES-128 for the public key -/
abbrev ModeHash (In : Type) : Blk × Fin 2 ⊕ PK × In → Type := Two (fun _ => Blk × Blk) fun _ => Bits (Fin 192) × Blk
def modeRead (In : Type) (s : Blk) : Prog _ (ModeHash In) ((Blk × Blk) × Blk × Blk) := do
  pure (← call (R := ModeHash In) (.inl (s, 0)), ← call (R := ModeHash In) (.inl (s, 1)))
@[reducible] def aesMode (In : Type) : Direct (ModeHash In) 1024 where
  PK := PK
  Key := Blk
  In := In
  Val := Blk
  D := (Blk × Blk) × Blk × Blk
  H := Bits (Fin 192) × Blk
  keygen := do
    let k ← sample (unif Blk); let s ← sample (unif Blk); let d ← modeRead In s
    pure ((s, modeFn 4 k d.1, modeFn 4 k d.2), k)
  read pk := modeRead In pk.1
  point pk x := call (R := ModeHash In) (.inr (pk, x))
  plain := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  opens pk d k := modeFn 4 k d.1 = pk.2.1 ∧ modeFn 4 k d.2 = pk.2.2
  fn := modeFn 6
  witness s k := string _ (List.ofFn k ++
    (modeTrace 6 triples s.h.1 s.h.2 k ++ modeTrace 4 deep s.d.1.1 s.d.1.2 k ++ modeTrace 4 deep s.d.2.1 s.d.2.2 k))
  offset := id
  head _ _ := string_head _ _
def aesModeCircuit (K : Type) [Field K] [Algebra F2 K] : Circuit K (aesMode In).St (128 + 1024) where
  NQ := Empty
  NH := Fin (checks triples + 2 * checks deep)
  quad _ n := n.elim
  high s n x := let w := wire x; (mode w 6 triples s.h.1 s.h.2 s.y 128 ++ mode w 4 deep s.d.1.1 s.d.1.2 s.pk.2.1 512 ++
    mode w 4 deep s.d.2.1 s.d.2.2 s.pk.2.2 832).getD n 0

/-! ## Claims -/
/-- **Each circuit has the page's degree, holds for the honest witness, and forces the key and the value, for every key.** -/
def Exacts : Prop := ∀ (K In : Type) [Field K] [Algebra F2 K],
  (aesSum In).Exact (aesSumCircuit K) 15 ∧ (aesMode In).Exact (aesModeCircuit K) 15
open Standards Fips197 in
/-- On bits, the schedule and the rounds are those of FIPS 197, for keys of 128 and 192 bits. -/
def Standard : Prop := ∀ (m R : ℕ) [Combination m R], m ≤ 6 → ∀ (a : Bits (Fin (8 * (4 * m)))) (x : Blk) (i : Fin 16),
  let k := plainKeys m (wire a); let w := KEYEXPANSION m (bytesLE (toVec a))
  (∀ r : Fin (R + 1), k r i = ofVec w.flatten[16 * r.val + i.val]) ∧
  run R k R 0 (k 0 + known x) i = ofVec (CIPHER (bytesLE (toVec x)) R w)[i]
def Openings : Prop := ∀ In, (aesSum In).Opens ∧ (aesMode In).Opens
/-- The witness lengths, from the plans. A trace has as many bits as its plan costs. -/
def Lengths : Prop :=
  (128 + 320 + cost false deep + 3 * cost true deep = 1856 ∧ 128 + cost true triples + 2 * cost true deep = 1152) ∧ (∀ k, (keyTrace k).length = 320) ∧
  ∀ R k g l x, l ≠ [] → (l.map Step.len).sum = R → (trace R k g l x 0).length = cost g l
end Vrf.Symmetric.Rows.Aes
