import FlatLedger.Sha256Rows
import FlatLedger.CallRowPacking
import Words.KeccakField
import Mathlib.Data.List.GetD
/-! The signature down to rows of permutations and compressions: SLH-DSA-SHAKE-128f and SLH-DSA-SHA2-128f of note 000014.
Strings are lists of bits, the top bit of byte 0 first. -/
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace FlatLedger.Gate

/-! ### Address fields are copies of digest bits and constants -/
theorem bits_succ (m : ℕ) (a : F) (k : ℕ) : bits (2 * m + a.val) (k + 1) = bits m k := by
  have := val_le_one a
  rw [bits, bits, Nat.testBit_succ, show (2 * m + a.val) / 2 = m by omega]
theorem bits_zero (m : ℕ) (a : F) : bits (2 * m + a.val) 0 = a := by
  rcases bit01 a with rfl | rfl <;> simp [bits, ZMod.val_one]
theorem bits_slice (D : Lane) (p o n : ℕ) : ∀ k,
    bits (p * 2 ^ n + be D o n) k = if k < n then D (o + (n - 1 - k)) else bits p (k - n) := by
  induction n with
  | zero => intro k; simp [be]
  | succ n ih =>
    intro k
    rw [show p * 2 ^ (n + 1) + be D o (n + 1) = 2 * (p * 2 ^ n + be D o n) + (D (o + n)).val by rw [be]; ring]
    rcases k with _ | k
    · rw [bits_zero]; simp
    · rw [bits_succ, ih]
      simp only [Nat.add_lt_add_iff_right, Nat.add_sub_add_right, show n + 1 - 1 - (k + 1) = n - 1 - k by omega]

/-! ### The rows of the signature with calls as relations -/
structure Gr (V M : Type) where
  rF : Adrs → V → V → Prop
  rH : Adrs → V → V → V → Prop
  rT : Adrs → List V → V → Prop
  rM : V → V → M → Lane → Prop
  rC : ℕ → ℕ → ℕ → ℕ → Lane → V → V → Prop
section Groups
variable {V M : Type} [AddCommGroup V] [Module F V] (G : Gr V M) (S : Slh V M) (seed : V)
open Slh
structure Gr.Ok : Prop where
  f : ∀ A x y, G.rF A x y ↔ y = S.Fh seed A x
  h : ∀ A x x' y, G.rH A x x' y ↔ y = S.Hh seed A x x'
  t : ∀ A l y, l.length ≤ 35 → (G.rT A l y ↔ y = S.Th seed A l)
  m : ∀ r root msg D, G.rM r root msg D ↔ D = S.Hmsg r seed root msg
  c : ∀ l t kp i g σ e, G.rC l t kp i g σ e ↔ ChainRows (fun j => S.Fh seed ⟨l, t, 0, kp, i, j⟩) 15 g σ e
def Gr.Climb (A : ℕ → Adrs) (n : ℕ) (side : Lane) (x : V) (au : ℕ → V) (y : V) : Prop :=
  ∃ c u u' : ℕ → V, c 0 = x ∧ c n = y ∧
    ∀ z < n, c z = mux (side z) (u z) (u' z) ∧ au z = u z + u' z + c z ∧ G.rH (A z) (u z) (u' z) (c (z + 1))
def Gr.Layer (D : Lane) (l : ℕ) (m : V) (σ : ℕ → V) (y : V) : Prop :=
  ∃ x, (∃ (g : ℕ → Lane) (e : ℕ → V), S.DigitRows m g ∧
      (∀ i < 35, G.rC l (tree D l) (be D (off l) 3) i (g i) (σ i) (e i)) ∧
      G.rT ⟨l, tree D l, 1, be D (off l) 3, 0, 0⟩ ((List.range 35).map e) x) ∧
    G.Climb (fun z => ⟨l, tree D l, 2, 0, z + 1, be D (off l) (2 - z)⟩) 3 (fun z => D (off l + (2 - z))) x
      (fun j => σ (35 + j)) y
def Gr.Fors (D : Lane) (σ : ℕ → V) (y : V) : Prop :=
  ∃ r : ℕ → V, (∀ i < 33, ∃ x, G.rF ⟨0, tree D 0, 3, be D 269 3, 0, i * 64 + be D (6 * i) 6⟩ (σ (7 * i)) x ∧
      G.Climb (fun z => ⟨0, tree D 0, 3, be D 269 3, z + 1, i * 2 ^ (5 - z) + be D (6 * i) (5 - z)⟩) 6
        (fun z => D (6 * i + (5 - z))) x (fun j => σ (7 * i + 1 + j)) (r i)) ∧
    G.rT ⟨0, tree D 0, 4, be D 269 3, 0, 0⟩ ((List.range 33).map r) y
def Gr.Rows (root : V) (msg : M) (σ : ℕ → V) : Prop :=
  ∃ (D : Lane) (node : ℕ → V), G.rM (σ 0) root msg D ∧ G.Fors D (fun j => σ (1 + j)) (node 0) ∧
    (∀ l < 22, G.Layer S D l (node l) (fun j => σ (232 + 38 * l + j)) (node (l + 1))) ∧ node 22 = root
theorem Gr.rows_iff (ok : G.Ok S seed) (root : V) (msg : M) (σ : ℕ → V) :
    G.Rows S root msg σ ↔ S.Verify seed root msg σ := by
  have t (n) (h : n ≤ 35) (A) (e : ℕ → V) (y) := ok.t A ((List.range n).map e) y (by simpa)
  rw [← sig_iff]
  simp only [Gr.Rows, Gr.Fors, Gr.Layer, Gr.Climb, ok.f, ok.h, t 35 le_rfl, t 33 (by omega), ok.m, ok.c, exists_eq_left, SigRows, ForsRows,
    LayerRows, WotsRows, ClimbRows]
/-- 15 calls with gates. -/
def chainG (rF : Adrs → V → V → Prop) (l t kp i : ℕ) (g : Lane) (σ e : V) : Prop :=
  ∃ w : ℕ → V, w 0 = σ ∧ (∀ j < 15, ∃ y, rF ⟨l, t, 0, kp, i, j⟩ (w j) y ∧ w (j + 1) = σ + g j • (y + σ)) ∧ w 15 = e
end Groups

def nb (n v : ℕ) : List F := (List.range n).map fun j => bits v (n - 1 - j)
@[simp] theorem nb_length (n v : ℕ) : (nb n v).length = n := by simp [nb]
def lane (l : List F) : Lane := fun i => l.getD i 0
section Bytes
open Standards Standards.Fips205
def bitsBE (X : Bytes) : List F := (bitsOfBytesMsb X).map fun b => if b then 1 else 0
/-- The first k bytes of a lane. -/
def pack (k : ℕ) (l : Lane) : 𝔹 k := bytesOfBitsMsb (.ofFn fun i => l i = 1)
@[simp] theorem bitsBE_length (X) : (bitsBE X).length = 8 * X.length := by simp [bitsBE]
theorem bitsBE_append (X Y) : bitsBE (X ++ Y) = bitsBE X ++ bitsBE Y := by simp [bitsBE]
theorem lane_bitsBE (X) : lane (bitsBE X) = ofBytes X := funext fun i => by
  rw [ofBytes_eq, lane, bitsBE, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (bitsOfBytesMsb X)[i]? <;> rfl
theorem ofBytes_pack {k l i} (h : i < 8 * k) : ofBytes (pack k l) i = l i := by
  rw [ofBytes_eq, pack, bitsOfBytesMsb_bytesOfBitsMsb, List.getD_eq_getElem _ _ (by simpa)]
  rcases bit01 (l i) with e | e <;> simp [e]
theorem pack_eq {k l} {X : 𝔹 k} (h : ∀ i < 8 * k, l i = ofBytes X i) : pack k l = X := by
  refine Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_)
  rw [pack, bitsOfBytesMsb_bytesOfBitsMsb]
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  simp only [Vector.getElem_toList, Vector.getElem_ofFn, h i (by simpa using hi), ofBytes_eq, List.getD_eq_getElem _ _ hi']
  cases (bitsOfBytesMsb X.toList)[i] <;> simp
theorem nb_eq (n v : ℕ) : nb n v = (bitsMsb (.ofNat n v)).toList.map fun b => if b then 1 else 0 :=
  List.ext_getElem (by simp [nb]) fun i hi _ => by
    have : i < n := by simpa [nb] using hi
    simp [nb, bits, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, show n - 1 - i < n by omega]
theorem nb_bytes (k v : ℕ) : nb (8 * k) v = bitsBE (toByte v k) := by
  rw [nb_eq, toByte_eq, bitsBE, bitsOfBytesMsb_bytesBE]
/-- Words and their bytes. -/
abbrev Wd (V : Type) := V ≃ 𝔹 16
def Wd.toL {V : Type} (ω : Wd V) (x : V) : List F := bitsBE (ω x)
def Wd.ofL {V : Type} (ω : Wd V) (l : Lane) : V := ω.symm (pack 16 l)
@[simp] theorem Wd.len {V : Type} (ω : Wd V) (x) : (ω.toL x).length = 128 := by simp [Wd.toL]
theorem Wd.flat {V : Type} (ω : Wd V) (l : List V) : l.flatMap ω.toL = bitsBE ((l.map ω).flatMap (·.toList)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih, List.map_cons, List.flatMap_cons, bitsBE_append]; rfl
/-- The standard choice. -/
def word128 : Wd (Fin 128 → F) where
  toFun x := pack 16 (lane (.ofFn x))
  invFun X i := ofBytes X i
  left_inv x := funext fun i => (ofBytes_pack i.2).trans (by simp [lane, -List.ofFn_succ])
  right_inv X := pack_eq fun i h => by simp [lane, show i < 128 from h, -List.ofFn_succ]
end Bytes

/-! ### Keccak: the tables of the rows, and the permutation of FIPS 202 -/
def offT : Array ℕ := #[0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
def rcT : Array ℕ := #[0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
abbrev KS := St KI F
/-- Bit 64 (5y + x) + z of the state. -/
def load (f : Lane) : KS := fun r x => f (64 * (5 * r.1.val + x.val) + r.2.val)
def store (s : KS) : Lane := fun n => s (((n / 320 : ℕ) : ZMod 5), ((n % 64 : ℕ) : ZMod 64)) ((n / 64 % 5 : ℕ) : ZMod 5)
def kOff (x y : ZMod 5) : ZMod 64 := (offT.getD (x.val + 5 * y.val) 0 : ℕ)
def kRC (t : ℕ) : KS := load (bits (rcT.getD t 0))
noncomputable def kL : KS ≃ KS := Equiv.ofBijective _ (lin_bij kOff)
/-- The constants of the last 3 (q + 1) rounds. -/
def rcs (q t : ℕ) : KS := kRC (24 - 3 * (q + 1) + t)
/-- KECCAK-p[1600, 3 (q + 1)]. -/
@[irreducible] def perm (q : ℕ) : KS → KS := Words.Field.keccakP (3 * (q + 1))
section
open Standards Standards.Fips202 Agree.Keccak Words.Field
theorem getElem_load (f : Lane) (i : ℕ) (h : i < 1600) : (string (cube (load f)))[i] = bit (f i) := by
  rw [getElem_string, cube, load, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega),
    ZMod.val_cast_of_lt (by omega)]
  congr 2; omega
theorem string_run {q : ℕ} (hq : q ≤ 7) (s : KS) :
    string (cube (run kL (rcs q) s (3 * (q + 1)))) = KECCAK_p 1600 (3 * (q + 1)) (string (cube s)) := by
  have e (n : ℕ) : run kL (rcs q) s n = (List.range n).foldl (fun s i => Gate.round kL kRC (24 - 3 * (q + 1) + i) s) s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, ← ih]; rfl
  have rc : ∀ i < 24, rcT.getD i 0 = constants.getD i 0 := by decide
  rw [e]
  exact (rounds_eq cube (fun _ => True) (fun s i => Gate.round kL kRC i s) (fun s _ i hi => ⟨trivial,
    round_eq (t := Gate.theta s) (b := kL s) (off := kOff) hi (by decide) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) fun y z x => by rw [← rc i hi]; rfl⟩) (by omega) s trivial).2
/-- The rounds of the rows are the permutation, up to 24 rounds. -/
theorem perm_eq_run {q : ℕ} (hq : q ≤ 7) (s : KS) : perm q s = run kL (rcs q) s (3 * (q + 1)) := by
  unfold perm
  exact (eq_keccakP (string_run hq s)).symm
theorem string_perm {q : ℕ} (hq : q ≤ 7) (s) : string (cube (perm q s)) = KECCAK_p 1600 (3 * (q + 1)) (string (cube s)) := by
  rw [perm_eq_run hq, string_run hq]
end
/-- m + 1 calls of q + 1 rows each; out j is Out of call j. -/
def SpongeRows (q : ℕ) (blk : ℕ → KS) (m : ℕ) (out : ℕ → KS) : Prop :=
  ∃ r : ℕ → ℕ → KS, In kL (r 0 0) = blk 0 ∧ (∀ j < m, In kL (r (j + 1) 0) = blk (j + 1) + out j) ∧
    ∀ j ≤ m, Junction kL (rcs q) q (r j) ∧ Fw kL (rcs q) q (r j q) = out j
theorem spongeRows_iff {q} (hq : q ≤ 7) (blk m out) : SpongeRows q blk m out ↔ ∀ j ≤ m, out j = sponge (perm q) blk j := by
  rw [← sponge_iff, funext (perm_eq_run hq)]
  constructor
  · rintro ⟨r, a, b, c⟩
    exact ⟨fun j => In kL (r j 0), a, b, fun j hj => (call_iff _ _ _ _ _).mp ⟨_, (c j hj).1, rfl, (c j hj).2⟩⟩
  · rintro ⟨inp, a, b, c⟩
    choose r h1 h2 h3 using fun j => (call_iff kL (rcs q) q (inp j) _).mpr rfl
    exact ⟨r, (h2 0).trans a, fun j hj => (h2 _).trans (b j hj), fun j hj => ⟨h1 j, (h3 j).trans (c j hj).symm⟩⟩
/-- Bytes enter lanes low bit first. -/
def swap (n : ℕ) : ℕ := 8 * (n / 8) + (7 - n % 8)
/-- Block j of the padded message (whole bytes), rate 136. -/
def kblk (m : List F) (j : ℕ) : KS := load fun n =>
  if n < 1088 then lane (m ++ nb 8 0x1F) (1088 * j + swap n) + (if j = m.length / 1088 ∧ n = 1087 then 1 else 0) else 0
def kout (s : KS) : Lane := fun i => store s (swap i)
/-- What the rows compute: SHAKE256 (shake_eq). -/
def shake (p : KS → KS) (m : List F) : Lane := kout (sponge p (kblk m) (m.length / 1088))
def ShakeRows (m : List F) (y : Lane) : Prop :=
  ∃ out, SpongeRows 7 (kblk m) (m.length / 1088) out ∧ y = kout (out (m.length / 1088))
theorem shakeRows_iff (m y) : ShakeRows m y ↔ y = shake (perm 7) m := by
  simp only [ShakeRows, spongeRows_iff le_rfl, shake]
  exact ⟨fun ⟨_, h, e⟩ => h _ le_rfl ▸ e, fun e => ⟨_, fun _ _ => rfl, e⟩⟩
section
open Standards Standards.Fips202 Agree.Keccak Words.Field
/-- Stated over any `p` that is the permutation, so that no kernel unfolds the rounds. -/
theorem shake_bit {p : KS → KS} (hp : ∀ s, string (cube (p s)) = KECCAK_p 1600 24 (string (cube s))) (M : Bytes)
    {n i j : ℕ} (hi : i < n) (hi' : i < 136) (hj : j < 8) :
    bit (shake p (bitsBE M) (8 * i + (7 - j))) = (SHAKE256 (bitsOfBytesLsb M) (8 * n))[8 * i + j] := by
  have len := bitsBE_length M
  have sw (X i) : bit (ofBytes X (swap i)) = (X.getD (i / 8) 0).getLsbD (i % 8) := by
    rw [ofBytes, bits, bit_ite, show swap i / 8 = i / 8 by unfold swap; omega,
      show 7 - swap i % 8 = i % 8 by unfold swap; omega]; rfl
  have plen : (pad 136 0x1F M).length = 136 * (M.length / 136 + 1) := by unfold pad; split <;> simp <;> omega
  have add (a b : KS) (i : ℕ) (h : i < 1600) : (string (cube (a + b)))[i] = ((string (cube a))[i] ^^ (string (cube b))[i]) := by
    simp only [getElem_string, cube, Pi.add_apply, bit_add]
  let blk (X : Bytes) : KS := load fun i => if (X.getD (i / 8) 0).getLsbD (i % 8) then 1 else 0
  have := (sponge_eq (F := KECCAK_p 1600 24) (r := 136) (by omega) id (fun s => string (cube s)) (fun _ => True)
    (f := p) (add := fun s X => blk X + s) (zero := 0) ⟨trivial, Vector.ext fun _ _ => by
      simp [getElem_string, cube, Words.Field.bit_zero]⟩ (fun s _ => ⟨trivial, hp s⟩)
    (fun s _ X _ => ⟨trivial, fun i h => by rw [add, getElem_load, bit_ite, List.map_id, Bool.xor_comm]⟩)
    (t := [true, true, true, true]) (d := 0x1F) (by decide) M _ (List.map_id _) i).2 n hi j hj
  refine .trans ?_ this
  have eb (k) (hk : k ≤ M.length / 136) : kblk (bitsBE M) k = blk (((pad 136 0x1F M).drop (136 * k)).take 136) := by
    refine congrArg load (funext fun i => ?_)
    have inj : ∀ a (b : Bool), bit a = b → a = if b then 1 else 0 := by decide
    refine inj _ _ ?_
    split
    next c =>
      have e : bitsBE M ++ nb 8 0x1F = bitsBE (M ++ [0x1F]) := by rw [bitsBE_append, show nb 8 0x1F = bitsBE [0x1F] by decide +kernel]
      rw [bit_add, e, show 1088 * k + swap i = swap (1088 * k + i) by unfold swap; omega, lane_bitsBE, sw, len,
        show (1088 * k + i) / 8 = 136 * k + i / 8 by omega, show (1088 * k + i) % 8 = i % 8 by omega,
        show 8 * M.length / 1088 = M.length / 136 by omega]
      have hq : ((List.drop (136 * k) (pad 136 0x1F M)).take 136).getD (i / 8) 0 =
          (M ++ [0x1F]).getD (136 * k + i / 8) 0 ^^^ if k = M.length / 136 ∧ i / 8 = 135 then 0x80 else 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show i / 8 < 136 by omega, if_true,
          List.getElem?_drop, pad, List.getElem?_append]
        by_cases c1 : 136 * k + i / 8 < M.length
        · rw [if_pos c1, if_pos c1, if_neg (by omega)]; simp
        · rw [if_neg c1, if_neg c1]
          obtain ⟨d, hd⟩ : ∃ d, 136 * k + i / 8 - M.length = d := ⟨_, rfl⟩
          rw [hd]
          split <;> split <;> rcases d with _ | d <;> first | omega | rfl | skip
          all_goals simp [List.getElem?_append, List.getElem?_replicate]
          all_goals first | (rw [if_neg (by omega), show d - _ = 0 by omega]; rfl) | (rw [if_pos (by omega), if_pos (by omega)]; rfl)
      have b7 : ∀ j < 8, (0x80 : Byte).getLsbD j = decide (j = 7) := by decide
      rw [hq, BitVec.getLsbD_xor]
      refine congrArg _ ?_
      by_cases c2 : k = M.length / 136 ∧ i / 8 = 135
      · rw [if_pos c2, b7 _ (by omega)]
        by_cases c3 : i % 8 = 7
        · rw [if_pos (by omega)]; simp [c3, Words.Field.bit_one]
        · rw [if_neg (by omega)]; simp [c3, Words.Field.bit_zero]
      · rw [if_neg c2, if_neg (by omega)]; simp [Words.Field.bit_zero]
    next c => simp [List.getElem?_take, show ¬ i / 8 < 136 by omega, Words.Field.bit_zero]
  have sp (k) (hk : k ≤ M.length / 136) : sponge p (kblk (bitsBE M)) k = (List.range (k + 1)).foldl
      (fun s k => p (blk (((pad 136 0x1F M).drop (136 * k)).take 136) + s)) 0 := by
    induction k with
    | zero => rw [sponge, eb _ hk]; simp
    | succ k ih => rw [List.range_succ, List.foldl_append, ← ih (by omega), sponge, eb _ hk]; rfl
  simp only [Nat.div_eq_of_lt hi', Nat.mod_eq_of_lt hi', Nat.repeat, plen, Nat.mul_div_cancel_left _ (show 0 < 136 by omega),
    ← sp _ le_rfl, shake, kout, len, show 8 * M.length / 1088 = M.length / 136 by omega,
    show swap (8 * i + (7 - j)) = 8 * i + j by unfold swap; omega, getElem_string]
  rfl
/-- On whole bytes, up to one block of output. -/
theorem shake_eq (X : Bytes) {k} (hk : k ≤ 136) : pack k (shake (perm 7) (bitsBE X)) = Fips205.SHAKE256 X (8 * k) :=
  pack_eq fun i hi => by
    have := shake_bit (string_perm (q := 7) le_rfl) X (n := k) (i := i / 8) (j := 7 - i % 8) (by omega) (by omega) (by omega)
    rw [show 8 * (i / 8) + (7 - (7 - i % 8)) = i by omega] at this
    rw [(by decide : ∀ a (b : Bool), bit a = b → a = if b then 1 else 0) _ _ this, ofBytes, List.getD_eq_getElem _ _ (by simp; omega)]
    rw [bits, Vector.getElem_toList, ← BitVec.getLsbD]
    simp [Fips205.SHAKE256, bytesOfBitsLsb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, testBit_natOfBitsLsb,
      show 7 - i % 8 < 8 by omega]
end
def adrs (A : Adrs) : List F := nb 32 A.layer ++ nb 96 A.tree ++ nb 32 A.ty ++ nb 32 A.a ++ nb 32 A.b ++ nb 32 A.c
section Shake
open Standards Standards.Fips205
variable {V M : Type} (ω : Wd V) (bytes : M → Bytes)
def kin (seed : V) (A : Adrs) (l : List V) : List F := ω.toL seed ++ adrs A ++ l.flatMap ω.toL
/-- The bytes of a message are M' = (0, |ctx|, ctx, M). -/
def slhShake : Slh V M := ⟨SLH_DSA_SHAKE_128f, rfl, ω, bytes, fun _ => rfl⟩
variable [AddCommGroup V] [Module F V]
def rShake (s : V) (A : Adrs) (l : List V) (y : V) : Prop := ∃ o, ShakeRows (kin ω s A l) o ∧ y = ω.ofL o
def grShake (s : V) : Gr V M where
  rF A x := rShake ω s A [x]
  rH A x y := rShake ω s A [x, y]
  rT := rShake ω s
  rM r root m D := ∃ o, ShakeRows (ω.toL r ++ ω.toL s ++ ω.toL root ++ bitsBE (bytes m)) o ∧ D = ofBytes (pack 34 o)
  rC := chainG fun A x => rShake ω s A [x]
/-- Rows of 24-round calls are met iff SLH-DSA-SHAKE-128f verifies. -/
theorem shake_sig_iff (s root : V) (m : M) (σ : ℕ → V) :
    (grShake ω bytes s).Rows (slhShake ω bytes) root m σ ↔ (slhShake ω bytes).Verify s root m σ := by
  have t (A l y) : rShake ω s A l y ↔
      y = ω.symm (SHAKE256 ((ω s).toList ++ A.bytes.toList ++ (l.map ω).flatMap (·.toList)) (8 * 16)) := by
    simp only [rShake, shakeRows_iff, exists_eq_left]
    rw [← shake_eq _ (by omega), kin, ω.flat, adrs, nb_bytes 4, nb_bytes 12, nb_bytes 4, nb_bytes 4, nb_bytes 4, nb_bytes 4,
      Adrs.bytes, toList_address]
    simp only [bitsBE_append, Wd.toL, Wd.ofL]
  have f (A x y) : rShake ω s A [x] y ↔ y = (slhShake ω bytes).Fh s A x :=
    (t ..).trans (by rw [List.map_singleton, List.flatMap_singleton]; rfl)
  refine Gr.rows_iff _ _ s ⟨f, fun A x x' y => (t ..).trans ?_, fun A l y h => (t ..).trans ?_, fun r root m D => ?_,
    fun _ _ _ _ _ _ _ => by simp only [grShake, chainG, f, ChainRows, exists_eq_left]⟩ _ _ _
  · rw [List.map_cons, List.map_singleton, List.flatMap_cons, List.flatMap_singleton, ← Vector.toList_append (xs := ω x)]; rfl
  · rw [Slh.Th, dif_pos (by simp; omega), ← Agree.Slh.toList_flatten]; rfl
  · simp only [grShake, shakeRows_iff, exists_eq_left, Wd.toL, ← bitsBE_append, shake_eq _ (show 34 ≤ 136 by omega)]; rfl
end Shake

/-! ### SHA-256 -/
namespace ShaRows
def IV : St := .of Standards.Fips180.SHA256.H0
def pad (n : ℕ) : List F := 1 :: (List.replicate ((959 - n % 512) % 512) 0 ++ nb 64 n)
def blk (l : List F) (j t : ℕ) : W := .ofNat 32 (be (lane l) (512 * j + 32 * t) 32)
/-- What the rows compute: SHA-256 (sha256_eq). -/
def sha256 (m : List F) : St := md IV (blk (m ++ pad m.length)) ((m.length + 64) / 512 + 1)
def out4 (y : W × W × W × W) : List F := nb 32 y.1.toNat ++ nb 32 y.2.1.toNat ++ nb 32 y.2.2.1.toNat ++ nb 32 y.2.2.2.toNat
def out8 (s : St) : List F := out4 (cut4 s) ++ out4 (s.e, s.f, s.g, s.h)
def adrsH (l t ty a b : ℕ) : List F := nb 8 l ++ nb 64 t ++ nb 8 ty ++ nb 32 a ++ nb 32 b
def adrsC (A : Adrs) : List F := adrsH A.layer A.tree A.ty A.a A.b ++ nb 32 A.c
theorem blk_congr {l l' : List F} {j j' t : ℕ} (h : ∀ i < 32, lane l (512 * j + 32 * t + i) = lane l' (512 * j' + 32 * t + i)) :
    blk l j t = blk l' j' t := by rw [blk, blk, be_congr h]
/-- The blocks after a first block of 512 bits. -/
def tail (r : List F) : ℕ → ℕ → W := blk (r ++ pad (512 + r.length))
def MdRows (iv : St) (b : ℕ → ℕ → W) (n : ℕ) (out : St) : Prop :=
  ∃ cv : ℕ → St, cv 0 = iv ∧ cv n = out ∧ ∀ j < n, CallRows (cv j) (b j) (cv (j + 1))
theorem sched_congr {m m' : ℕ → W} (h : ∀ t < 16, m t = m' t) (t : ℕ) : sched m t = sched m' t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [sched, sched.eq_1 m']; split_ifs with c
    · exact h t c
    · rw [ih _ (by omega), ih (t - 7) (by omega), ih (t - 15) (by omega), ih (t - 16) (by omega)]
theorem md_shift (iv : St) (b : ℕ → ℕ → W) (n : ℕ) : md iv b (n + 1) = md (compress iv (b 0)) (fun j => b (j + 1)) n := by
  induction n with
  | zero => rw [md, md, md]
  | succ n ih => rw [md, ih, md]
theorem sha_split (p r : List F) (hp : p.length = 512) :
    sha256 (p ++ r) = md (compress IV (blk p 0)) (tail r) ((r.length + 64) / 512 + 1) := by
  have e0 : compress IV (blk (p ++ r ++ pad (p ++ r).length) 0) = compress IV (blk p 0) := by
    have := sched_congr (m := blk (p ++ r ++ pad (p ++ r).length) 0) (m' := blk p 0) fun t ht =>
      blk_congr fun i hi => by
        simp only [lane, List.append_assoc]; exact List.getD_append _ _ _ _ (by omega)
    simp only [compress_eq, this]
  have e1 : (fun j => blk (p ++ r ++ pad (p ++ r).length) (j + 1)) = tail r := by
    funext j t
    refine blk_congr fun i hi => ?_
    simp only [lane, List.append_assoc, List.length_append]
    rw [List.getD_append_right _ _ _ _ (by omega), hp,
      show 512 * (j + 1) + 32 * t + i - 512 = 512 * j + 32 * t + i by omega]
  rw [sha256, md_shift, e0, e1, List.length_append, hp,
    show (512 + r.length + 64) / 512 = (r.length + 64) / 512 + 1 by omega]
section Inst
open Standards Standards.Fips180 Agree.Sha2 in
theorem sha256_eq (X : Bytes) (h : X.length < 2 ^ 61) : out8 (sha256 (bitsBE X)) = bitsBE (Fips205.SHA_256 X h) := by
  have h' : (bitsOfBytesMsb X).length < 2 ^ 64 := by rw [length_bitsOfBytesMsb]; omega
  rw [bitsBE, bitsBE, show bitsOfBytesMsb (Fips205.SHA_256 X h) = (SHA256 _ h').toList from bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _]
  generalize bitsOfBytesMsb X = m at h'
  let φ (X : Bits) : List F := X.map fun b => if b then 1 else 0
  have be_eq (X : Bits) (o n) (h : o + n ≤ X.length) : be (lane (φ X)) o n = natOfBitsMsb ((X.drop o).take n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [be, ih (by omega), ← List.take_append_getElem (by simp; omega), natOfBitsMsb, natOfBitsMsb, List.reverse_append,
        lane, List.getD_eq_getElem _ _ (by simp [φ]; omega)]
      simp only [φ, List.getElem_map, List.getElem_drop]
      cases X[o + n] <;> exact Nat.add_comm ..
  have p : φ m ++ ShaRows.pad m.length = φ (pad512 m h') := by rw [pad512_eq', ShaRows.pad, nb_eq]; simp [φ]
  have n : (pad512 m h').length / 512 = (m.length + 64) / 512 + 1 := by rw [pad512_eq']; simp; omega
  rw [SHA256_of_chain m h' (fun n => (md IV (blk (φ (pad512 m h'))) n).eight) rfl fun i hi => by
    have v (H : Vector W 8) : (St.of H).eight.vec = H := match H with | ⟨⟨[_, _, _, _, _, _, _, _]⟩, _⟩ => rfl
    refine (v _).trans (congrArg _ (Vector.ext fun t ht => ?_))
    rw [Vector.getElem_ofFn, getElem_parse512 _ _ _ hi ht, blk, be_eq _ _ _ (by omega),
      show 32 * (16 * i + t) = 512 * i + 32 * t by omega]]
  simp only [sha256, List.length_map, n, out8, out4, cut4, nb_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← p]
  simp [Eight.vec, St.eight, φ]
open Standards Standards.Fips205
variable {V M : Type} (ω : Wd V) (bytes : M → Bytes)
def first (seed : V) : List F := ω.toL seed ++ List.replicate 384 0
def rest (A : Adrs) (l : List V) : List F := adrsC A ++ l.flatMap ω.toL
def dec (y : W × W × W × W) : V := ω.ofL (lane (out4 y))
def th (seed : V) (A : Adrs) (l : List V) : V := dec ω (cut4 (sha256 (first ω seed ++ rest ω A l)))
/-- For messages that SHA-256 takes. -/
def slhSha (fits : ∀ m, 64 + 16 + (bytes m).length < 2 ^ 61) : Slh V M :=
  ⟨SLH_DSA_SHA2_128f, rfl, ω, bytes, fun m => decide_eq_true (fits m)⟩
theorem sha_eq (X : Bytes) (h : X.length < 2 ^ 61) : out8 (sha256 (bitsBE X)) = bitsBE (Agree.Slh.sha X) := by
  rw [sha256_eq X h, Agree.Slh.SHA_256_eq]
theorem th_eq (s A) (l : List V) (h : l.length ≤ 35) (y : 𝔹 16)
    (e : y.toList = Agree.Slh.th (ω s) A.layer A.tree A.ty A.a A.b A.c ((l.map ω).flatMap (·.toList))) :
    th ω s A l = ω.symm y := by
  have len : ((l.map ω).flatMap (·.toList)).length ≤ 560 := by simp [List.length_flatMap, Function.comp_def, List.map_const']; omega
  refine congrArg _ (pack_eq fun i hi => ?_)
  rw [e, Agree.Slh.th, ← lane_bitsBE, bitsBE, bitsOfBytesMsb_take, List.map_take, ← bitsBE,
    ← sha_eq _ (by simp only [List.length_append, Vector.length_toList, List.length_replicate]; omega), out8, List.take_left' (by simp [out4]), first, rest, ω.flat,
    adrsC, adrsH, nb_bytes 1, nb_bytes 8, nb_bytes 1, nb_bytes 4, nb_bytes 4, nb_bytes 4,
    show List.replicate 384 0 = bitsBE (.replicate 48 0) by rw [bitsBE, Agree.Sha2.bits_zeros, List.map_replicate]; rfl]
  simp only [bitsBE_append, Wd.toL]
variable [AddCommGroup V] [Module F V]
def rTh (mid : St) (A : Adrs) (l : List V) (y : V) : Prop :=
  ∃ o, MdRows mid (tail (rest ω A l)) (((rest ω A l).length + 64) / 512 + 1) o ∧ y = dec ω (cut4 o)
def grSha (s : V) (mid : St) : Gr V M where
  rF A x := rTh ω mid A [x]
  rH A x y := rTh ω mid A [x, y]
  rT := rTh ω mid
  rM r root m D := let x := ω.toL r ++ ω.toL s ++ ω.toL root ++ bitsBE (bytes m)
    ∃ a b c0 c1, MdRows IV (blk (x ++ pad x.length)) ((x.length + 64) / 512 + 1) a ∧
      CallRows IV (blk (ω.toL r ++ ω.toL s ++ out8 a) 0) b ∧ CallRows b (tail (nb 32 0) 0) c0 ∧
      CallRows b (tail (nb 32 1) 0) c1 ∧ D = lane ((out8 c0 ++ out8 c1).take 272)
  rC l t kp i := ChainS (dec ω) mid (fun j x => tail (rest ω ⟨l, t, 0, kp, i, j⟩ [x]) 0) 15
/-- The rows are met iff SLH-DSA-SHA2-128f verifies. -/
theorem sha_sig_iff (fits) (s root : V) (m : M) (σ : ℕ → V) :
    (∃ mid, CallRows IV (blk (first ω s) 0) mid ∧ (grSha ω bytes s mid).Rows (slhSha ω bytes fits) root m σ) ↔
      (slhSha ω bytes fits).Verify s root m σ := by
  have len := ω.len
  have f (A x) : th ω s A [x] = (slhSha ω bytes fits).Fh s A x :=
    th_eq ω s A _ (by simp) _ ((Agree.Slh.sha2_F ..).trans (by simp; rfl))
  have fl : (first ω s).length = 512 := by rw [first, List.length_append, len, List.length_replicate]
  have t : ∀ A l y, rTh ω (compress IV (blk (first ω s) 0)) A l y ↔ y = th ω s A l := fun A l y => by
    simp only [rTh, MdRows, md_iff, exists_eq_left, th, sha_split _ _ fl]
  have sh : ∀ x a, MdRows IV (blk (x ++ pad x.length)) ((x.length + 64) / 512 + 1) a ↔ a = sha256 x := fun x a => by
    rw [sha256]; exact md_iff _ _ _ _
  have same : ∀ l tr kp i j (x : V) j' (x' : V), ∀ t < 4,
      tail (rest ω ⟨l, tr, 0, kp, i, j⟩ [x]) 0 t = tail (rest ω ⟨l, tr, 0, kp, i, j'⟩ [x']) 0 t := by
    intro l tr kp i j x j' x' t ht
    have hl : (adrsH l tr 0 kp i).length = 144 := by simp only [adrsH, List.length_append, nb_length]
    unfold tail
    refine blk_congr fun k hk => ?_
    simp only [lane, rest, adrsC, List.append_assoc]
    rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  have st : ∀ l tr kp i, step (dec ω) (compress IV (blk (first ω s) 0)) (fun j x => tail (rest ω ⟨l, tr, 0, kp, i, j⟩ [x]) 0) =
      fun j x => th ω s ⟨l, tr, 0, kp, i, j⟩ [x] := by
    intro l tr kp i; funext j x
    have rl : (rest ω ⟨l, tr, 0, kp, i, j⟩ [x]).length = 304 := by
      simp only [rest, adrsC, adrsH, List.length_append, nb_length, List.flatMap_cons, List.flatMap_nil, len, List.length_nil]
    simp only [step, th, sha_split _ _ fl, rl, Nat.reduceAdd, Nat.reduceDiv, md]
  simp only [call_iff, exists_eq_left]
  refine Gr.rows_iff _ _ s ⟨fun _ _ _ => f _ _ ▸ t .., fun A x x' y => (t ..).trans ?_, fun A l y h => (t ..).trans ?_,
    fun r root msg D => ?_, fun l tr kp i g σ e => ?_⟩ _ _ _
  · exact Eq.congr_right (th_eq ω s A _ (by simp) _ ((Agree.Slh.sha2_H ..).trans (by simp; rfl)))
  · exact Eq.congr_right (th_eq ω s A _ h _ (Agree.Slh.sha2_T _ _ ((List.length_map _).trans_le h) ..))
  · have ul : ∀ a, (ω.toL r ++ ω.toL s ++ out8 a).length = 512 := fun a => by
      simp only [out8, out4, List.length_append, nb_length, len]
    have fit := fits msg
    have e : (slhSha ω bytes fits).Hmsg r s root msg =
        let u := ω.toL r ++ ω.toL s ++ out8 (sha256 (ω.toL r ++ ω.toL s ++ ω.toL root ++ bitsBE (bytes msg)))
        lane ((out8 (sha256 (u ++ nb 32 0)) ++ out8 (sha256 (u ++ nb 32 1))).take 272) := by
      refine (congrArg ofBytes (Agree.Slh.sha2_H_msg ..)).trans ?_
      rw [← lane_bitsBE, bitsBE, bitsOfBytesMsb_take, List.map_take, ← bitsBE, Agree.Slh.hmsg]
      simp (disch := simp [Agree.Slh.length_sha]; try omega) only [Wd.toL, nb_bytes 4, ← bitsBE_append, sha_eq]
      rfl
    simp only [grSha, e, sh, call_iff, sha_split _ _ (ul _), nb_length, Nat.reduceAdd, Nat.reduceDiv, md]
    exact ⟨fun ⟨_, _, _, _, a, b, c, d, e⟩ => by subst a b c d; exact e, fun e => ⟨_, _, _, _, rfl, rfl, rfl, rfl, e⟩⟩
  · simp only [grSha]
    rw [chainS_iff _ _ _ (same l tr kp i), st]
    simp only [f]
end Inst
end ShaRows
end FlatLedger.Gate
