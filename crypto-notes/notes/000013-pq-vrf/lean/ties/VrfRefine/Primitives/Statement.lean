import VrfRust.Primitives.Funs
import Refine.Mldsa.Abs
import Faest.Spec.AES
import Vrf.Math.Ascon.Chi
import Vrf.Math.GF
/-! # The crate vrf-primitives computes SHAKE, AES, products in binary fields and Ascon's rounds

The specifications are FIPS 202 and FIPS 197 of note 000014, read through Fips204.Keccak and Faest.aes, Vrf.Math.Gf for the binary
field, and Vrf.Ascon for Ascon. Each claim says that a call returns, with no panic, and what it returns, but Refuses, which says where calls panic. The calls that are
generic over a trait are proved for every implementation that obeys stated laws, and the portable one obeys them. -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Result Rust Fips204 Fips204.Keccak vrf_primitives
open Refine.Mldsa (st Rate read)

/-! ## SHAKE -/
/-- x is SHAKE at the rate r after the input M. -/
def Took (x : keccak.Xof) (r : ℕ) (M : Bytes) : Prop :=
  Rate r ∧ x.rate.val = r ∧ x.pos.val = M.length % r ∧ st x.state = xorBlock (absorb r M) (M.drop (r * (M.length / r)))
/-- s has given the first i bytes of the stream f. -/
def Gives (s : keccak.Stream) (f : ℕ → Fin 256) (i : ℕ) : Prop :=
  Rate s.rate.val ∧ s.pos.val ≤ s.rate.val ∧ ∃ Z k, (∀ j, f j = readByte (keccakF^[j / s.rate.val] Z) (j % s.rate.val)) ∧
    st s.state = keccakF^[k] Z ∧ i = s.rate.val * k + s.pos.val
/-- The function at the rate r: SHAKE128 at 168 bytes and SHAKE256 at 136. -/
def xof (r : ℕ) : Bytes → ℕ → Fin 256 := if r = 168 then shake128 else if r = 136 then shake256 else sponge r 0x1F
structure Shake : Prop where
  permute : ∀ a, keccak.keccak_f a ⦃ b => st b = keccakF (st a) ⦄
  new128 : keccak.Xof.shake128 ⦃ x => Took x 168 [] ⦄
  new256 : keccak.Xof.shake256 ⦃ x => Took x 136 [] ⦄
  absorb : ∀ x r M data, Took x r M → keccak.Xof.absorb x data ⦃ y => Took y r (M ++ bytes data.val) ⦄
  chain : ∀ x r M data, Took x r M → keccak.Xof.with x data ⦃ y => Took y r (M ++ bytes data.val) ⦄
  clone : ∀ x, keccak.Xof.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄
  finish : ∀ x r M, Took x r M → keccak.Xof.finish x ⦃ s => Gives s (xof r M) 0 ⦄
  byte : ∀ s f i, Gives s f i → keccak.Stream.byte s ⦃ b t => byte b = f i ∧ Gives t f (i + 1) ⦄
  squeeze : ∀ s f i out, Gives s f i → keccak.Stream.squeeze s out ⦃ t y =>
    y.val.length = out.val.length ∧ bytes y.val = read f i out.val.length ∧ Gives t f (i + out.val.length) ⦄
  read : ∀ s f i (N : Usize), Gives s f i → keccak.Stream.read N s ⦃ y t => bytes y.val = read f i N.val ∧ Gives t f (i + N.val) ⦄

/-! ## Eight streams -/
/-- Word i of eight. -/
def word (w : Array U64 8#usize) (i : Fin 8) : U64 := w.val[i.val]!
/-- State i of eight. -/
def state (s : keccak8.States) (i : Fin 8) : State := Vector.ofFn fun l => (word s.val[l.val]! i).bv
/-- The law of the trait Permute. -/
def Permutes {T : Type} (P : keccak8.Permute T) : Prop := ∀ s, P.permute s ⦃ t => ∀ i, state t i = keccakF (state s i) ⦄
/-- Stream i has taken M i, and all have taken equally many whole words. -/
def Took8 (x : keccak8.Xof8) (M : Fin 8 → Bytes) : Prop := ∃ n, x.pos.val = n % 21 ∧ ∀ i, (M i).length = 8 * n ∧
  state x.states i = xorBlock (absorb 168 (M i)) ((M i).drop (168 * ((M i).length / 168)))
/-- Stream i has given the first n words of f i. -/
def Gives8 (s : keccak8.Stream8) (f : Fin 8 → ℕ → Fin 256) (n : ℕ) : Prop := s.pos.val ≤ 21 ∧ ∃ (Z : Fin 8 → State) (k : ℕ),
  n + 21 = 21 * k + s.pos.val ∧ ∀ i, state s.states i = keccakF^[k] (Z i) ∧
    ∀ j, f i j = readByte (keccakF^[j / 168 + 1] (Z i)) (j % 168)
structure Shake8 : Prop where
  permute : ∀ s, keccak8.permute s ⦃ t => ∀ i, state t i = keccakF (state s i) ⦄
  portable : Permutes keccak8.Portable.Insts.Vrf_primitivesKeccak8Permute
  new : keccak8.Xof8.shake128 ⦃ x => Took8 x fun _ => [] ⦄
  clone : ∀ x, keccak8.Xof8.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄
  absorb : ∀ T (P : keccak8.Permute T) x M w, Permutes P → Took8 x M →
    keccak8.Xof8.absorb P x w ⦃ y => Took8 y fun i => M i ++ le 8 (word w i).val ⦄
  absorbStripe : ∀ T (P : keccak8.Permute T) x M b, Permutes P → Took8 x M →
    keccak8.Xof8.absorb_stripe P x b ⦃ y => Took8 y fun i => M i ++ part (bytes b.val) (8 * i) 8 ⦄
  finishWith : ∀ x M w (n : Usize), n.val < 8 → Took8 x M →
    keccak8.Xof8.finish_with x w n ⦃ s => Gives8 s (fun i => shake128 (M i ++ le n.val (word w i).val)) 0 ⦄
  finish : ∀ x M, Took8 x M → keccak8.Xof8.finish x ⦃ s => Gives8 s (fun i => shake128 (M i)) 0 ⦄
  squeeze : ∀ T (P : keccak8.Permute T) s f n, Permutes P → Gives8 s f n →
    keccak8.Stream8.squeeze P s ⦃ w t => (∀ i, le 8 (word w i).val = read (f i) (8 * n) 8) ∧ Gives8 t f (n + 1) ⦄
  squeezeStripe : ∀ T (P : keccak8.Permute T) s f n, Permutes P → Gives8 s f n →
    keccak8.Stream8.squeeze_stripe P s ⦃ b t =>
      (∀ i : Fin 8, part (bytes b.val) (8 * i) 8 = read (f i) (8 * n) 8) ∧ Gives8 t f (n + 1) ⦄

/-! ## AES -/
section
open Faest (aes)
open Standards (bytesLE)
open Standards.Fips197 (toState toBlock columns SUBBYTES SHIFTROWS MIXCOLUMNS ADDROUNDKEY CIPHER Schedule)
/-- The state of a block, and the block of 16 bytes. Byte i of a block is its bits 8i to 8i + 7. -/
def aesState (x : BitVec 128) : Standards.Fips197.State := toState (bytesLE x)
def aesBlock (y : Standards.Fips197.Block) : BitVec 128 := Faest.ofBytes 128 (y.toList.map Faest.GF.mk)
/-- A round of the cipher, and the last round. -/
def aesRound (x k : BitVec 128) : BitVec 128 :=
  aesBlock (toBlock (ADDROUNDKEY (MIXCOLUMNS (SHIFTROWS (SUBBYTES (aesState x)))) (columns (aesState k))))
def aesLast (x k : BitVec 128) : BitVec 128 := aesBlock (toBlock (ADDROUNDKEY (SHIFTROWS (SUBBYTES (aesState x))) (columns (aesState k))))
/-- The laws of the trait Block, where bits reads a block. -/
structure Rounds {B : Type} (I : aes.Block B) (bits : B → BitVec 128) : Prop where
  ofBits : ∀ x, I.from_bits x ⦃ b => bits b = x.bv ⦄
  toBits : ∀ b, I.to_bits b ⦃ x => x.bv = bits b ⦄
  xor : ∀ a b, I.xor a b ⦃ c => bits c = bits a ^^^ bits b ⦄
  round : ∀ s k, s.val.length ≤ 8 → I.round s k ⦃ t => t.val.map bits = s.val.map fun b => aesRound (bits b) (bits k) ⦄
  last : ∀ s k, s.val.length ≤ 8 → I.last_round s k ⦃ t => t.val.map bits = s.val.map fun b => aesLast (bits b) (bits k) ⦄
/-- The round keys c give the permutation E. -/
def Keyed {B : Type} {n : Usize} (bits : B → BitVec 128) (c : aes.Aes B n) (E : BitVec 128 → BitVec 128) : Prop :=
  2 ≤ n.val ∧ ∃ w : Schedule (n.val - 1), w.flatten.toList = (c.val.flatMap fun b => (bytesLE (n := 16) (bits b)).toList) ∧
    E = fun x => aesBlock (CIPHER (bytesLE x) _ w)
structure Aes : Prop where
  portable : Rounds U128.Insts.Vrf_primitivesAesBlock U128.bv
  key128 : ∀ B (I : aes.Block B) bits k, Rounds I bits → aes.aes128 I k ⦃ c => Keyed bits c (aes 128 (bits k)) ⦄
  key256 : ∀ B (I : aes.Block B) bits low high, Rounds I bits →
    aes.aes256 I low high ⦃ c => Keyed bits c (aes 256 (bits high ++ bits low)) ⦄
  parallel : ∀ B (I : aes.Block B) bits n (c : aes.Aes B n) E (N : Usize) (x : Array B N), Rounds I bits → Keyed bits c E →
    N.val ≤ 8 → aes.Aes.encrypt_parallel I c x ⦃ y => y.val.map bits = x.val.map fun b => E (bits b) ⦄
  encrypt : ∀ B (I : aes.Block B) bits n (c : aes.Aes B n) E x, Rounds I bits → Keyed bits c E →
    aes.Aes.encrypt I c x ⦃ y => bits y = E (bits x) ⦄
  counters : ∀ B (I : aes.Block B) bits n (c : aes.Aes B n) E x, Rounds I bits → Keyed bits c E →
    aes.Aes.encrypt_counters I c x ⦃ y => y.val.map bits = (List.range 8).map fun i => E (bits x ^^^ .ofNat 128 i) ⦄
  fill : ∀ B (I : aes.Block B) bits n (c : aes.Aes B n) E x out, Rounds I bits → Keyed bits c E →
    aes.Aes.fill I c x out ⦃ y => y.val.map bits = (List.range out.val.length).map fun i => E (x.bv ^^^ .ofNat 128 i) ⦄
/-- The examples of FIPS 197, Appendix C.1 and C.3, with the first byte lowest. -/
def AesVectors : Prop :=
  aes 128 0x0f0e0d0c0b0a09080706050403020100 0xffeeddccbbaa99887766554433221100 = 0x5ac5b47080b7cdd830047b6ad8e0c469 ∧
  aes 256 0x1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 0xffeeddccbbaa99887766554433221100 =
    0x8960494b9049fceabf456751cab7a28e
end

/-! ## Binary fields -/
/-- A number of 128 bits as an element of F₂[X] / (X^128 + X^7 + X^2 + X + 1). -/
def el (x : U128) : Vrf.Math.Gf 128 := Faest.GF.mk x.bv
/-- u holds the sum s. -/
def Sums (u : field.Unreduced) (s : Vrf.Math.Gf 128) : Prop :=
  s = el u.low + .ofWord (2 ^ 64) * (el u.middle + .ofWord (2 ^ 64) * el u.high)
/-- Faest.clmul is the product of polynomials over F₂ (Vrf.Math.poly_clmul). -/
structure Field : Prop where
  clmul : ∀ a b, field.clmul a b ⦃ c => c.val = Faest.clmul a.val b.val ⦄
  mul : ∀ a b, field.mul a b ⦃ c => el c = el a * el b ⦄
  zero : field.Unreduced.zero ⦃ u => Sums u 0 ⦄
  add : ∀ u s a b, Sums u s → field.Unreduced.add_product u a b ⦃ v => Sums v (s + el a * el b) ⦄
  reduce : ∀ u s, Sums u s → field.Unreduced.reduce u ⦃ c => el c = s ⦄

/-! ## Ascon -/
section
open Vrf.Ascon
variable {L K : Type} [CommRing K]
/-- The laws of the trait Lane, where val reads a lane as 64 elements of K. -/
structure Lawful (I : ascon.Lane L) (val : L → Lane K) : Prop where
  ofBits : ∀ x, I.from_bits x ⦃ y => val y = fun j => if x.bv.getLsbD j.val then 1 else 0 ⦄
  xor : ∀ a b, I.xor a b ⦃ c => val c = val a + val b ⦄
  and : ∀ a b, I.and a b ⦃ c => val c = val a * val b ⦄
  not : ∀ a, I.not a ⦃ c => val c = val a + 1 ⦄
  turn : ∀ x (a b : U32), a.val < 64 → b.val < 64 →
    I.add_rotations x a b ⦃ y => val y = fun j => val x j + val x (j + a.val) + val x (j + b.val) ⦄
/-- The five lanes of s. -/
def lanes (val : L → Lane K) (s : ascon.State L) : State K := fun i => val (s.val[i.val]'(by simp))
/-- The rounds over a lawful lane. -/
structure Evaluates (I : ascon.Lane L) (val : L → Lane K) : Prop where
  xor : ∀ s t, ascon.State.xor I s t ⦃ u => lanes val u = lanes val s + lanes val t ⦄
  constant : ∀ s (r : Usize), r.val < 12 → ascon.State.add_constant I s r ⦃ t => lanes val t = lanes val s + const r.val ⦄
  sbox : ∀ s, ascon.State.sbox I s ⦃ t => lanes val t = layer chiBox (lanes val s) ⦄
  unbox : ∀ s, ascon.State.inverse_sbox I s ⦃ t => lanes val t = layer chiUnbox (lanes val s) ⦄
  lin : ∀ s, ascon.State.linear I s ⦃ t => lanes val t = lin (lanes val s) ⦄
  unlin : ∀ s, ascon.State.inverse_linear I s ⦃ t => lanes val t = unlin (lanes val s) ⦄
  fwd : ∀ s (a b : Usize), b.val ≤ 12 →
    ascon.State.forwards I s a b ⦃ t => lanes val t = chiFwd a.val (b.val - a.val) (lanes val s) ⦄
  back : ∀ s (a b : Usize), b.val ≤ 12 →
    ascon.State.backwards I s a b ⦃ t => lanes val t = chiBack a.val (b.val - a.val) (lanes val s) ⦄
/-- A word as a lane of bits. -/
def bitsOf (x : U64) : Lane (ZMod 2) := lane x.bv
abbrev Words := U64.Insts.Vrf_primitivesAsconLane
structure Ascon : Prop where
  generic : ∀ (L K : Type) [CommRing K] (I : ascon.Lane L) (val : L → Lane K), Lawful I val → Evaluates I val
  words : Lawful Words bitsOf
  constant : ∀ r : Usize, r.val < 12 → ascon.round_constant r ⦃ c => c.bv = Vrf.Ascon.rc r.val ⦄
  fwd : ∀ s (a b : Usize), b.val ≤ 12 →
    ascon.State.forwards Words s a b ⦃ t => lanes bitsOf t = fwd a.val (b.val - a.val) (lanes bitsOf s) ⦄
  back : ∀ s (a b : Usize), b.val ≤ 12 →
    ascon.State.backwards Words s a b ⦃ t => lanes bitsOf t = back a.val (b.val - a.val) (lanes bitsOf s) ⦄
  /-- On words, the rounds from a to 12 are Ascon-p[12 − a] of SP 800-232. -/
  standard : ∀ s (a : Usize) (h : a.val < 12), ascon.State.forwards Words s a 12#usize
    ⦃ t => string (lanes bitsOf t) = Standards.Sp800232.Ascon_p (12 - a.val) (string (lanes bitsOf s)) ⦄
  /-- On words, each direction undoes the other. -/
  inverse : ∀ s (a b : Usize), b.val ≤ 12 →
    (do let t ← ascon.State.forwards Words s a b; ascon.State.backwards Words t a b) = ok s ∧
    (do let t ← ascon.State.backwards Words s a b; ascon.State.forwards Words t a b) = ok s
/-- Twelve rounds of the code give the initial state of Ascon-Hash256 (NIST SP 800-232). -/
def AsconVector : Prop := ascon.State.forwards Words (.make 5#usize [0x0000080100cc0002#u64, 0#u64, 0#u64, 0#u64, 0#u64])
  0#usize 12#usize = ok (.make 5#usize [0x9b1e5494e934d681#u64, 0x4bc3a01e333751d2#u64, 0xae65396c6b34b81a#u64,
    0x3c7fd4a4d56a4db3#u64, 0x1a5c464906c5976d#u64])
end

/-! ## Constants, limits and clones -/
/-- The public constants, which other crates read. -/
structure Constants : Prop where
  streams : keccak8.STREAMS = 8#usize
  blocks : aes.PARALLEL_BLOCKS = 8#usize
  rounds : ascon.ROUNDS = 12#usize
  rotations : ascon.ROTATIONS.val.map (·.val.map (·.val)) =
    List.ofFn fun i => [(Vrf.Ascon.turns i).1.val, (Vrf.Ascon.turns i).2.val]
/-- Beyond the sizes that the claims above state, each call panics at its own check, whatever implements the trait. -/
structure Refuses : Prop where
  finishWith : ∀ x w (n : Usize), 8 ≤ n.val → keccak8.Xof8.finish_with x w n = fail .assertionFailure
  parallel : ∀ B (I : aes.Block B) n (c : aes.Aes B n) (N : Usize) (x : Array B N), 8 < N.val →
    aes.Aes.encrypt_parallel I c x = fail .assertionFailure
  round : ∀ s k, 8 < s.val.length → U128.Insts.Vrf_primitivesAesBlock.round s k = fail .assertionFailure
  last : ∀ s k, 8 < s.val.length → U128.Insts.Vrf_primitivesAesBlock.last_round s k = fail .assertionFailure
  constant : ∀ r : Usize, 12 ≤ r.val → ascon.round_constant r = fail .assertionFailure
  addConstant : ∀ L (I : ascon.Lane L) s (r : Usize), 12 ≤ r.val → ascon.State.add_constant I s r = fail .assertionFailure
  fwd : ∀ L (I : ascon.Lane L) s (a b : Usize), 12 < b.val → ascon.State.forwards I s a b = fail .assertionFailure
  back : ∀ L (I : ascon.Lane L) s (a b : Usize), 12 < b.val → ascon.State.backwards I s a b = fail .assertionFailure
/-- The other derived clones copy, where the clone of an entry does, as those of u128 and u64 do. -/
structure Clones : Prop where
  states : ∀ x, keccak8.States.Insts.CoreCloneClone.clone x = ok x
  sums : ∀ x, field.Unreduced.Insts.CoreCloneClone.clone x = ok x
  keys : ∀ B n (C : core.clone.Clone B) (x : aes.Aes B n), (∀ b, C.clone b = ok b) → aes.Aes.Insts.CoreCloneClone.clone C x = ok x
  lanes : ∀ L (C : core.clone.Clone L) (x : ascon.State L), (∀ b, C.clone b = ok b) →
    ascon.State.Insts.CoreCloneClone.clone C x = ok x
  portableKeys : ∀ n (x : aes.Aes U128 n), aes.Aes.Insts.CoreCloneClone.clone core.clone.CloneU128 x = ok x
  words : ∀ x, ascon.State.Insts.CoreCloneClone.clone core.clone.CloneU64 x = ok x
end VrfRefine.Primitives
