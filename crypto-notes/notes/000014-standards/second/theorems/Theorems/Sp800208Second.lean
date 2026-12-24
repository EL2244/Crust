import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Logic.Function.Iterate
import Standards.Rfc8391.Lemmas
import Standards.Rfc9858
import Standards.Sp800208Second

/-! # SP 800-208, second text: what Section 3 asserts, and the formulas against the two RFCs -/
namespace Standards.Sp800208Second
open Rfc8391

/-! ## 3 General discussion -/

namespace Winternitz
variable {α : Type} (H : α → α) {b : Nat}

theorem repeat_eq (k : Nat) (x : α) : Nat.repeat H k x = H^[k] x := by
  induction k <;> simp_all [Nat.repeat, Function.iterate_succ_apply']

/-- 3.1: a signature is valid. -/
theorem valid_sign [NeZero b] [DecidableEq α] (x : α) (N : Fin b) : Valid H (pub H b x) N (sign H x N) := by
  simp only [Valid, pub, sign, repeat_eq, ← Function.iterate_add_apply, decide_eq_true_eq]
  congr 1; simp; omega

/-- 3.1: any increase in the digits makes the checksum smaller. -/
theorem checksum_lt {N N' : List (Fin b)} (h : List.Forall₂ (· ≤ ·) N N') (ne : N ≠ N') : checksum N' < checksum N := by
  induction h with
  | nil => simp at ne
  | @cons a a' l l' h hl ih =>
    have : checksum l' ≤ checksum l := if e : l = l' then e ▸ le_rfl else (ih e).le
    by_cases e : a = a'
    · simpa [checksum, e] using ih (by simpa [e] using ne)
    · have := a'.isLt; have : a.val < a'.val := lt_of_le_of_ne h (Fin.val_ne_of_ne e)
      simp [checksum] at *; omega

end Winternitz

/-- Figure 4: the verifier arrives at the node above the leaf, and so at the root. -/
theorem Merkle.climb_path {α : Type} (T : Merkle α) (h i x : Nat) (hx : x ≤ h) :
    climb T.join (T.path h i) i (T.leaf i) x hx = T.node x (i / 2 ^ x) := by
  induction x with
  | zero => simp [climb, node]
  | succ x ih =>
    have := xor_one (i / 2 ^ x)
    simp only [climb, node, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [ih, path, Vector.getElem_ofFn]
    dsimp only; split <;> congr 2 <;> omega

/-- Figure 6: a step of a chain in RFC 8391, for a function without a limit on its input. -/
theorem masked_eq (SEED X : 𝔹 32) (A : Address) (j : Nat) :
    let A := A.setHashAddress (.ofNat 32 j)
    masked (fun t M => Fn.SHAKE256_256.keyed t [] M trivial) SEED (A.setKeyAndMask 0).bytes
      (A.setKeyAndMask 1).bytes X = @step Fn.SHAKE256_256.rfc.toWOTS SEED A X j := by
  have : (A.setHashAddress (.ofNat 32 j)).setHashAddress (.ofNat 32 j) = A.setHashAddress (.ofNat 32 j) :=
    Address.ext (by address)
  simp [masked, step, this, Fn.keyed, WOTS.F, WOTS.PRF]

/-! ## 4, 5 Parameter sets -/

theorem Fn.hash_SHA256_192 (M : Bytes) (h) : Fn.SHA256_192.hash M h = first 24 (Fips180.SHA256.bytes M h) := by
  refine Vector.toList_inj.1 (bitsOfBytesMsb_inj ?_)
  simp only [Fn.hash, T192, bitsOfBytesMsb_bytesOfBitsMsb, toList_first, bitsOfBytesMsb_take]
  exact toList_first ..

theorem Fn.toHash_eq : Fn.all.map toHash =
    [Fips180.SHA256.bytes, Rfc9858.SHA256_192, Rfc9858.SHAKE256_256, Rfc9858.SHAKE256_192] := by
  simp only [all, List.map, toHash, hash_SHA256_192]; rfl

/-- 4: the approved sets are those of RFC 8554 and RFC 9858. -/
theorem OtsSet.all_eq : all.map rfc = Rfc9858.table1 := by
  have := Fn.toHash_eq
  simp only [Fn.all, List.map, List.cons.injEq, and_true] at this
  obtain ⟨h₁, h₂, h₃, h₄⟩ := this
  simp only [all, Fn.all, List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.map, List.cons_append, List.nil_append, rfc, h₂]
  rfl

theorem LmsSet.all_eq : all.map rfc = Rfc9858.table2 := by
  have := Fn.toHash_eq
  simp only [Fn.all, List.map, List.cons.injEq, and_true] at this
  obtain ⟨h₁, h₂, h₃, h₄⟩ := this
  simp only [all, Fn.all, List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.map, List.cons_append, List.nil_append, rfc, h₂]
  rfl

/-- 5.1: the functions and tables for SHA-256 are those of RFC 8391. -/
theorem Fn.rfc_SHA256 : Fn.SHA256.rfc = SHA2_256 := by
  rfl

theorem Fn.len_eq (f : Fn) : f.len = @Rfc8391.len f.rfc.toWOTS := by cases f <;> decide

theorem MtSet.shape_h (s : MtSet) : s.shape.h = s.h := by
  obtain ⟨f, r⟩ := s; simp only [shape, Shape.h, d, h, k]; revert r; decide

/-! ## 7 Distributed multi-tree signatures -/

variable {S : Shape}

instance : Height S.k := ⟨S.range.2.1⟩

/-- Algorithm 10': the address after `setLayerAddress` and `setTreeAddress`. -/
def Place.start (P : Place S) : Address :=
  (Address.zero.setLayerAddress (.ofNat 32 P.L)).setTreeAddress (.ofNat 64 P.t)

theorem Place.agree (P : Place S) (type a b c) : Address.Agree 3 (P.address type a b c) P.start := by
  intro i _ hi
  have (k : Nat) : (BitVec.ofNat 64 P.t).extractLsb' k 32 = .ofNat 32 (P.t % 2 ^ 64 / 2 ^ k) := by
    simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals simp [address, start, Address.setTreeAddress, Address.setLayerAddress, Address.set, this]
  all_goals apply BitVec.eq_of_toNat_eq; simp <;> omega

theorem Place.address_eq (P : Place S) (type a b c) : P.address type a b c =
    (((P.start.setType (.ofNat 32 type)).setOTSAddress (.ofNat 32 a)).setChainAddress (.ofNat 32 b)).setHashAddress
      (.ofNat 32 c) := by
  rw [← Address.setType_congr (P.agree type a b c)]
  simp [address, Address.setType, Address.setOTSAddress, Address.setChainAddress, Address.setHashAddress, Address.set]
  rfl

/-- Algorithm 10': a module as a private key of RFC 8391. -/
def Module.rfc (K : Module S) (idx : Nat) : @PrivateKey S.f.rfc S.k :=
  @PrivateKey.mk S.f.rfc _ idx (K.wots_sk ·) K.SK_PRF K.root K.SEED

theorem Module.node_eq (K : Module S) (idx x y hy) :
    K.merkle.node x y = @Node S.f.rfc _ (K.rfc idx) K.place.start x y hy := by
  let _ := S.f.rfc
  induction x generalizing y with
  | zero =>
    simp only [Merkle.node, Tree.merkle, Node, rfc, Place.address_eq]
    exact (ltree_congr (P := S.f.rfc) (e := by address) ..).trans
      (congrArg (ltree · _ _) (WOTS_congr (P := S.f.rfc.toWOTS) (M := K.root) (h := by address) ..).1)
  | succ x ih =>
    simp only [Merkle.node, Node, ← ih]
    exact RAND_HASH_congr (P := S.f.rfc) (by simp only [Place.address_eq, at']; address) ..

/-- Algorithm 10': the root is the result of `treeHash`, whatever the last five words of the address are. -/
theorem Module.root_eq (K : Module S) (idx) {A : Address} (hA : A.Agree 3 K.place.start) :
    @treeHash _ _ S.f.rfc (K.rfc idx) 0 S.k A (by simp) = some K.public.root := by
  rw [((tree_congr (P := S.f.rfc) (M' := K.root) (SEED := K.root) _ hA).1 ..), Tree.public, K.node_eq idx _ _ (by simp)]
  simpa using treeHash_eq (P := S.f.rfc) (K.rfc idx) S.k 0 (by simp)

/-- Algorithm 12': the one-time signature and the path are the result of `treeSig`. -/
theorem Module.treeSig_eq (K : Module S) (idx) (i : Fin (2 ^ S.k)) (M' : 𝔹 S.f.n) :
    @treeSig _ _ S.f.rfc M' (K.rfc idx) i K.place.start =
      (@WOTS_sign S.f.rfc.toWOTS (K.wots_sk i) M' K.SEED (K.place.address 0 i 0 0) ++ K.merkle.path S.k i).flatten := by
  let _ := S.f.rfc
  simp only [treeSig]
  congr 2
  · exact (WOTS_congr (by simp only [Place.address_eq, word, BitVec.ofNatLT_eq_ofNat]; address) _).2.1
  · ext1 j hj
    rw [getElem_buildAuth, ← K.node_eq]; simp [Merkle.path]

theorem Device.target_succ (skip : Nat → Nat) (j : Nat) : target skip (j + 1) = target skip j + skip j + 1 := by
  simp [target, List.range_succ]; omega

/-- 7.2.2: no request with a number from `2^k` on has its `t` in range, so the list misses none. -/
theorem Device.mem_answered (skip : Nat → Nat) (k j) : j ∈ answered skip k ↔ skip j = 0 := by
  have : j.val < 2 ^ k := Nat.lt_of_le_of_lt (Nat.le_add_right ..) j.2
  simp only [answered, List.mem_filterMap, List.mem_range]
  exact ⟨fun ⟨i, _, e⟩ => by split at e <;> cases e; tauto, fun h => ⟨j, this, dif_yes ⟨h, j.2⟩ ..⟩⟩

/-! ## 8 Conformance -/

/-- 8.1: a conforming module exports at most one signature for each one-time key, also across losses of power. -/
theorem Counter.exports_increasing {c : Counter} {history out} (h : c.exports history = some out)
    (hc : ∀ p ∈ c.pending, c.stored ≤ p + 1) :
    out.Pairwise (· < ·) ∧ ∀ q ∈ out, c.stored ≤ q ∨ q ∈ c.pending := by
  induction history generalizing c out with
  | nil => simp_all [exports]
  | cons e history ih =>
    obtain ⟨stored, pending⟩ := c
    simp only [exports, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨c, o⟩, hs, rest, hr, rfl⟩ := h
    cases e <;> cases pending <;> simp [step] at hs hc <;> have := ih hr (by grind) <;> grind

end Standards.Sp800208Second
