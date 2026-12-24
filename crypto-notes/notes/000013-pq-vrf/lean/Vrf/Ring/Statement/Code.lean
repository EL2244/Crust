import Vrf.Ring.Statement.Heap
import Vrf.Ring.Statement.Hashed
import Vrf.Vole.Gadget.Words
/-! # The Ascon ring VRF on bytes, at the parameters of the C and Rust code

A string of bytes is read as one number, the first byte lowest. The code differs from `Setup` in how it reaches three
oracles. The first digest covers the hash of the ring, where the model's covers the ring and the two points. The second
covers eight digests of the commitments, where the model's covers the commitments. One hash gives the challenge, seven more
bits that the proof repeats, and the nine bits of work. Statement/Hashed.lean and Statement/Called.lean carry the theorems
across these differences. -/
noncomputable section
namespace Vrf.Ring.Code
open Classical Common Vrf.Ascon Vrf.Vole Vrf.Math

instance (n : ℕ) : Fintype (BitVec n) := .ofEquiv _ (BitVec.equivFin (m := n)).symm.toEquiv
def moduli : Fin 11 → ℕ := ![0x805, 0x817, 0x82b, 0x82d, 0x847, 0x863, 0x865, 0x871, 0x87b, 0x88d, 0x895]
abbrev G : Gadget := Crt.tables 121 (fun _ : Fin 11 => 10) (fun _ => True) (fun i => poly (moduli i)) Crt.places
/-- The answer at `grind` is the seven spare bits plus 128 times the nine bits of work. -/
noncomputable abbrev sizes : Sizes :=
  { Salt := BitVec 256, Sent := BitVec 128, D := BitVec 256, Key := Unit, counters := 2 ^ 32, num := 2 ^ 7, den := 2 ^ 16,
    covers := false, binds := false }
theorem places : ∏ a, (c10 a + 1) = 1152 := by decide
/-- Places are numbered in mixed radix, the first digit lowest, and the spare ones repeat the last key. -/
noncomputable abbrev setup : Setup where
  G := G
  z := sizes
  Seed := BitVec 128
  Com := BitVec 256
  P := ℕ
  tree := (heap 2, heap 3)
  cap := 106
  formed := formed
  β n := .ofWord (2 ^ n.val)
  c := c10
  N := 1024
  place i := ⟨min (finPiFinEquiv i) 1023, by omega⟩
  digits n := finPiFinEquiv.symm ⟨n, by rw [places]; omega⟩
  onto n := by ext; simp; omega
/-- Inputs are strings of fewer than 2^64 bytes. -/
abbrev In := {x : Bytes // x.length < 2 ^ 64}
instance : Fintype In := (List.finite_length_lt (Fin 256) (2 ^ 64)).fintype
abbrev W := setup.whole In Bytes
abbrev Point := setup.Point In Bytes
/-- The commitments, listed by group and then by index. -/
def listed (c : Fin 11 → Idx 10 → BitVec 256) (q : ℕ) : BitVec 256 := c (Fin.ofNat 11 (q / 2048)) (idx q)
theorem listed_at (c) (i : Fin 11) (j) : listed c (2048 * i + num j) = c i j := by
  have := i.2; have := num_lt j
  rw [listed, ← idx_mod, show (2048 * i + num j) % 2 ^ 11 = num j by omega, idx_num]
  congr 1; ext; simp only [Fin.val_ofNat]; omega
/-- Their words are dealt in turn to eight lanes. -/
noncomputable def lanes : setup.Lanes where
  L := Fin 11264 → BitVec 64
  lane j c k := let w := 8 * k.val + j; (listed c (w / 4)).extractLsb' (64 * (w % 4)) 64
  inj c c' h := funext₂ fun (i : Fin 11) j => BitVec.eq_of_getLsbD_eq fun b hb => by
    have := i.2; have := num_lt j
    obtain ⟨w, hw⟩ : ∃ w, w = 4 * (2048 * i.val + num j) + b / 64 := ⟨_, rfl⟩
    have e := congrArg (·.getLsbD (b % 64)) (congrFun (h ⟨w % 8, by omega⟩) ⟨w / 8, by omega⟩)
    simpa only [Nat.div_add_mod, show w / 4 = 2048 * i + num j by omega, listed_at, BitVec.getLsbD_extractLsb',
      show 64 * (w % 4) + b % 64 = b by omega, show b % 64 < 64 by omega, decide_true, Bool.true_and] using e

/-! ## The order of wires, constraints, masks and columns -/
def wire : Wire c10 → ℕ
  | .k1 j => j.val | .k2 j => 64 + j.val | .k3 j => 128 + j | .z j => 160 + j.val
  | .state g i j => 224 + 320 * g + 64 * i + j.val | .s p => 1184 + ![0, 2, 4, 5, 6, 7, 8, 9, 10] p.1 + p.2
def check : Check c10 ⊕ Wire c10 → ℕ
  | .inl (.product j) => j.val | .inl (.gap g i j) => 64 + 320 * g + 64 * i + j.val | .inl (.oneHot p) => 1344 + p.1
  | .inl (.key r) => 1346 + r | .inr w => 1349 + wire w
noncomputable def mask : W.S.Mask → ℕ | .inl (.inl k) => k | .inl (.inr r) => 8 + r
noncomputable def column : Rel.Col (S := W.S) W.R → ℕ | .inl (.inl (.inr w)) => wire w | .inr (.inl k) => 1195 + k

/-! ## Reading a number from bit a on -/
variable (n a : ℕ)
def word (len : ℕ) : BitVec len := .ofNat len (n >>> a)
def element : Gf 128 := ⟨word n a 128⟩
def block : Block := fun i j => bit n (a + 64 * i + j.val)
noncomputable def chal : G.Chal := fun p => bit n (a + 11 * p.1.1 + p.1.2)
noncomputable def fix : W.S.Fix := (fun i w => bit n (a + 1195 * i.1 + wire w), fun _ p => (p.2 trivial).elim)
noncomputable def garbled : G.E → Vole.Bits W.S.Mask := fun e m => bit n (a + 12 * Crt.index e + mask m)
def keyAt : KeyBits := (fun j => bit n (a + j.val), fun j => bit n (a + 64 + j.val), fun j => bit n (a + 128 + j))
variable {n a}
def number (b : Bytes) : ℕ := Nat.ofDigits 256 (b.map Fin.val)
/-- The places of the seeds that open the tree at c. -/
def opened (c : G.Chal) : List ℕ := let hid := fun x : Leaf => x.2 = Gadget.part c x.1; spots hid (heap 2) ++ spots hid (heap 3)
/-- The value, the proof and the seven spare bits. Seeds stand in the order of their places. All padding is zero, the challenge
is not, and it needs at most 106 seeds. -/
def decode (b : Bytes) : Option (Block × Proof W.ops × BitVec 7) :=
  let n := number b; let c := chal n (8 * 4408); let l := opened c
  if b.length = 4428 ∧ word n (8 * 56 + 11 * 1195) 7 = 0 ∧ c ≠ 0 ∧ l.length ≤ 106 ∧
      ∀ k, l.length ≤ k → k < 106 → word n (8 * 2360 + 128 * k) 128 = 0 then
    some (block n 0,
      { sent := word n (8 * 40) 128, fix := fix n (8 * 56), garbled := garbled n (8 * 1700),
        opening := l.map fun p => word n (8 * 2360 + 128 * l.countP (· < p)) 128,
        hidden := fun i => word n (8 * 4056 + 256 * i) 256,
        later := { m0 := (), α := fun r => element n (8 * 2168 + 128 * r), m1 := (), msgs := fun _ => (),
                   a := fun k => element n (8 * 2232 + 128 * (7 - k)), c, ctr := (word n (8 * 4424) 32).toFin } },
      word n (8 * 4408 + 121) 7)
  else none

/-! ## The scheme, at fixed oracles -/
/-- The hash to points, the hashes of the proof system and the outer hash. -/
structure Tables where
  (H : Option In → Block) (g : (z : Point) → z.Ans) (out : In → Block → Fin 32 → Fin 256)
/-- The answer at `grind` for the counter of a proof. -/
def ground (s : W.R.St) (π : Proof W.ops) : Prog Point Pt.Ans ℕ := do
  let σ ← W.ops.salt s π.sent
  let some (f, q) ← W.ops.recover σ π | pure 0
  let h ← W.ops.C.replay s σ f q π.later
  Fin.val <$> at' (.grind h π.later.ctr)
/-- The prover's hashes, with its coins read from a number: the salt, two seeds and a byte for each mask. -/
noncomputable abbrev seeded (n : ℕ) : Ops (S := W.S) W.R Point Pt.Ans := { W.ops with
  nonce := pure (word n 0 128)
  coins := fun _ _ _ => pure ((word n 128 128, word n 256 128), fun m s => bit n (384 + 8 * mask m + s)) }
noncomputable def unseeded {n : ℕ} (π : Proof (seeded n)) : Proof W.ops := { π with }
namespace Tables
variable (T : Tables) (k : KeyBits) (ring : Fin 1024 → Block) (x : In) (m : Bytes)
def st (v : Block) : W.R.St := (⟨ring, x, m, v⟩, T.H none, T.H (some x))
def pk : Block := asconF k.key (T.H none)
def value : Block := asconF k.key (T.H (some x))
def eval : Fin 32 → Fin 256 := T.out x (T.value k x)
def verify (b : Bytes) : Option (Fin 32 → Fin 256) := (decode b).bind fun d =>
  let s := T.st ring x m d.1
  if val T.g (W.ops.verify s d.2.1) = true ∧ val T.g (ground s d.2.1) = d.2.2.toNat then some (T.out x d.1) else none
/-- The proof for the place i, from the coins n. -/
def prove (i : Fin 1024) (n : ℕ) : Option (Proof W.ops) :=
  (val T.g ((seeded n).prove (T.st ring x m (T.value k x), (), fun _ _ => ())
    (Sum.elim 0 (Wires.honest (T.H none) (T.H (some x)) k.key (setup.digits i)).write))).map unseeded
end Tables
end Vrf.Ring.Code
