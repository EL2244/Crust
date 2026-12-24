import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Standards.Rfc8391.Lemmas

/-! RFC 8391, Tables 3 and 5: the numbers of calls to `F` and `H`. The definitions are run with functions that
count, and the columns KeyGen and Verify are compared with the counts. -/
namespace Standards.Rfc8391

/-- Tables 3 and 5: functions that count. Each output of `F` or `H` is the input of one later call, so on inputs that
are zero the result of an algorithm is the number of calls that led to it, modulo `2 ^ (8 * n)`. -/
@[reducible] def counting (P : Functions) : Functions := {P with
  PRF _ _ := 0
  F _ M := bytesBE (toInt M + 1)
  H _ M := bytesBE (toInt (part M 0 P.n) + toInt (part M P.n P.n) + 1)}

/-- What the proofs use of `counting`. -/
private structure Counts [Functions] : Prop where
  step (SEED A X j) : toInt (step SEED A X j) = toInt X + 1
  hash (L R SEED A) : toInt (RAND_HASH L R SEED A) = toInt L + toInt R + 1

private theorem xor_zero {ℓ : ℕ} (X : 𝔹 ℓ) : X ^^^ 0 = X := by
  ext1 i hi; exact (Vector.getElem_zipWith ..).trans (by simp)

private theorem toInt_zero {ℓ : ℕ} : toInt (0 : 𝔹 ℓ) = 0 := by
  have : (0 : 𝔹 ℓ) = bytesBE 0 := by ext1 i hi; simp [bytesBE, bytesLE]
  rw [this, toInt_bytesBE]

private theorem counts (P : Functions) : @Counts (counting P) := by
  refine @Counts.mk (counting P) (fun _ _ X _ => ?_) fun L R _ _ => ?_
  · exact (toInt_bytesBE _).trans (congrArg (toInt · + 1) (xor_zero X))
  · refine (toInt_bytesBE _).trans ?_
    have (L R : 𝔹 P.n) (e) : part ((L ++ R).cast e : 𝔹 (2 * P.n)) 0 P.n = L ∧
        part ((L ++ R).cast e : 𝔹 (2 * P.n)) P.n P.n = R := by constructor <;> ext1 i hi <;> simp [hi]
    simp only [this, PRF, xor_zero]

section
variable [P : Functions] (c : Counts) {SEED : 𝔹 n} {A : Address}
include c

private theorem chain_count (X i s h) : toInt ((chain X i s SEED A).get h) = toInt X + .ofNat _ s := by
  rw [get_chain]; clear h
  induction s with
  | zero => simp
  | succ s ih => simp [List.range'_concat, c.step, ih, BitVec.ofNat_add, BitVec.add_assoc]

/-- Hashing two nodes into one keeps the sum of the values, each plus 1. -/
private theorem ltree_count (pk : WOTS.Array) (f : Fin len → ℕ) (e : ∀ i, toInt pk[i] = .ofNat _ (f i)) :
    toInt (ltree pk SEED A) = .ofNat _ (∑ i, f i + (len - 1)) := by
  let weight (l : List (𝔹 n)) := (l.map toInt).sum + .ofNat _ l.length
  have one (x y l) : weight (level SEED A x y l) = weight l := by
    fun_induction level SEED A x y l <;> simp_all [weight, c.hash, BitVec.ofNat_add]
    grind
  have all (x l) : weight (levels SEED A x l) = weight l := by fun_induction levels SEED A x l <;> simp_all
  have := all 0 pk.toList
  rw [← ltree_eq SEED pk 0, ← ltree_congr SEED (A := A) (by address)] at this
  have sum (l : List (Fin len)) : (l.map fun i => toInt pk[i]).sum = .ofNat _ (l.map f).sum := by
    induction l <;> simp_all [BitVec.ofNat_add]
  have list : pk.toList.map toInt = (List.finRange len).map fun i => toInt pk[i] := List.ext_getElem (by simp) (by simp)
  obtain ⟨k, hk⟩ : ∃ k, len = k + 1 := ⟨len - 1, by have := len_range; omega⟩
  simp only [weight, list, sum, ← Fin.sum_univ_def, Vector.length_toList] at this
  simpa [hk, BitVec.ofNat_add, ← BitVec.add_assoc] using this

private theorem Node_count {h : ℕ} (SK : PrivateKey h) (zero : SK.wots_sk = 0) (x y hy) :
    toInt (Node SK A x y hy) = .ofNat _ (2 ^ x * w * len - 1) := by
  have := len_range; have := Nat.pos_of_neZero w
  induction x generalizing y with
  | zero =>
    rw [Node, ltree_count c _ (fun _ => w - 1) (by simp [WOTS_genPK, chain_count c, zero, toInt_zero])]
    have := Nat.le_mul_of_pos_left len ‹0 < w›
    congr 1; simp [Nat.sub_mul, Nat.mul_comm len]; omega
  | succ x ih =>
    rw [Node, c.hash, ih, ih, ← BitVec.ofNat_add]
    have : 0 < 2 ^ x * w * len := Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos x) ‹_›) (by omega)
    rw [Nat.pow_succ', Nat.mul_assoc 2, Nat.mul_assoc 2]
    exact (BitVec.ofNat_add _ 1).symm.trans (congrArg _ (by omega))

end

/-- Algorithm 9: a tree of height `t` takes `2 ^ t * w * len - 1` calls. -/
theorem treeHash_count (P : Functions) : let _ := counting P
    ∀ {h : ℕ} [Height h] (SK : PrivateKey h) (s t ADRS hs), SK.wots_sk = 0 → s % 2 ^ t = 0 →
      (treeHash SK s t ADRS hs).map toInt = some (.ofNat _ (2 ^ t * w * len - 1)) := by
  intro _ h _ SK s t ADRS hs zero ht
  obtain ⟨y, rfl⟩ : ∃ y, s = y * 2 ^ t := ⟨s / 2 ^ t, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero ht)).symm⟩
  rw [treeHash_eq SK t y (Nat.succ_mul .. ▸ hs), Option.map_some, Node_count (counts P) SK zero]

/-- Algorithm 13: the chains are completed, and `len - 1` and `h` calls to `H` follow. -/
theorem rootFromSig_count (P : Functions) : let _ := counting P
    ∀ {h : ℕ} [Height h] (idx_sig M' SEED ADRS),
      toInt (XMSS_rootFromSig (h := h) idx_sig 0 0 M' SEED ADRS) =
        .ofNat _ (∑ i : Fin len, (w - 1 - (baseWithChecksum M')[i]) + (len - 1) + h) := by
  intro _ h _ idx_sig M' SEED ADRS
  have c := counts P
  simp only [XMSS_rootFromSig, ite_pure_yield, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure]
  refine foldl_finRange (fun k (r : Address × 𝔹 n) => toInt r.2 = .ofNat _ (_ + k)) _ ?_ fun k r e => ?_
  · exact ltree_count c _ _ (by simp [WOTS_pkFromSig, chain_count c, toInt_zero])
  · split <;> simp [c.hash, e, toInt_zero, BitVec.ofNat_add, BitVec.add_assoc]

/-- Algorithm 13: the bound over all messages. -/
theorem rootFromSig_count_le [WOTS] (M' : 𝔹 n) (h : ℕ) :
    ∑ i : Fin len, (w - 1 - (baseWithChecksum M')[i]) + (len - 1) + h ≤ w * len - 1 + h := by
  have := Finset.sum_le_card_nsmul .univ (fun i : Fin len => w - 1 - (baseWithChecksum M')[i]) (w - 1) (by omega)
  have := Nat.le_mul_of_pos_left len (Nat.pos_of_neZero w)
  have := len_range.1
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm len, Nat.sub_mul] at *
  omega

/-- Tables 3 and 5: the column KeyGen, which is rounded to `10 ^ 6` for trees higher than 10. -/
def keyGenColumn [WOTS] (h d : ℕ) : ℕ :=
  let calls := d * 2 ^ (h / d) * ((w + 2) * len + 3)
  if h / d ≤ 10 then calls else (calls + 500000) / 10 ^ 6 * 10 ^ 6

/-- Tables 3 and 5: the column Verify. -/
def verifyColumn [WOTS] (h d : ℕ) : ℕ := d * ((w + 1) * len + h / d)

/-- Table 3: the columns KeyGen and Verify. -/
theorem table3_calls : XMSS.registry.map (fun P : XMSS => (keyGenColumn P.h 1, verifyColumn P.h 1)) =
    let n32 := [(1238016, 1149), (79 * 10 ^ 6, 1155), (1268 * 10 ^ 6, 1159)]
    let n64 := [(2417664, 2237), (155 * 10 ^ 6, 2243), (2476 * 10 ^ 6, 2247)]
    n32 ++ n64 ++ n32 ++ n64 := by decide

/-- Table 5: the columns KeyGen and Verify. -/
theorem table5_calls :
    XMSSMT.registry.map (fun P : XMSSMT => (keyGenColumn P.h P.d, verifyColumn P.h P.d)) =
    let n32 := [(2476032, 2298), (154752, 4576), (2535 * 10 ^ 6, 2318), (4952064, 4596), (309504, 9152),
      (3803 * 10 ^ 6, 3477), (7428096, 6894), (464256, 13728)]
    let n64 := [(4835328, 4474), (302208, 8928), (4951 * 10 ^ 6, 4494), (9670656, 8948), (604416, 17856),
      (7427 * 10 ^ 6, 6741), (14505984, 13422), (906624, 26784)]
    n32 ++ n64 ++ n32 ++ n64 := by decide

/-- Table 3: the columns exceed the counts, which fit into `n` bytes. -/
theorem table3_exceeds : ∀ P : XMSS, P ∈ XMSS.registry →
    2 ^ P.h * w * len - 1 < keyGenColumn P.h 1 ∧ w * len - 1 + P.h < verifyColumn P.h 1 ∧
      keyGenColumn P.h 1 < 2 ^ 64 ∧ verifyColumn P.h 1 < 2 ^ 64 := by decide

/-- Table 5: the columns exceed the counts for one tree on each layer. -/
theorem table5_exceeds : ∀ P : XMSSMT, P ∈ XMSSMT.registry →
    P.d * (2 ^ (P.h / P.d) * w * len - 1) < keyGenColumn P.h P.d ∧
      P.d * (w * len - 1 + P.h / P.d) < verifyColumn P.h P.d ∧
      keyGenColumn P.h P.d < 2 ^ 64 ∧ verifyColumn P.h P.d < 2 ^ 64 := by decide

/-- The lengths are those of `P`. -/
example (P : Functions) : @len (counting P).toWOTS = @len P.toWOTS := rfl

private instance : Height 10 := ⟨by decide⟩

/-- For XMSS-SHA2_10_256, a key of zeros has the root 1097727, where Table 3 has 1238016. -/
example : let _ := counting SHA2_256
    (treeHash (h := 10) ⟨0, 0, 0, 0, 0⟩ 0 10 .zero).map toInt = some 1097727 :=
  treeHash_count SHA2_256 _ 0 10 _ _ rfl rfl

/-- The digest of zeros has the digits 0, 64 times, and 3, 12, 0, and takes 1066 calls, where Table 3 has 1149. -/
example : let _ := counting SHA2_256
    toInt (XMSS_rootFromSig (h := 10) 0 0 0 0 0 .zero) = 1066 :=
  (rootFromSig_count SHA2_256 ..).trans (by decide +kernel)

end Standards.Rfc8391
