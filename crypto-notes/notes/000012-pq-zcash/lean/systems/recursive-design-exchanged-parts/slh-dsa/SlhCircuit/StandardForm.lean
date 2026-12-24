import Forms.Sha256Bits
import Forms.Slh128f
import SlhCircuit.Sha256SlhSpec
/-! The form that the proofs follow is SHA-256 of FIPS 180-4 and slh_verify of FIPS 205. -/
namespace SlhRows.Fast
section
open Standards Standards.Fips180 Agree.Sha2

def eight (s : St W) : Eight := (s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h)

theorem toN_eq (l : Bits) : toN l = natOfBitsMsb l := by
  rw [toN, natOfBitsMsb, natOfBitsLsb, List.foldr_reverse]; congr; funext a b; omega

theorem nb_eq (n v : Nat) : nb n v = (bitsMsb (.ofNat n v)).toList :=
  List.ext_getElem (by simp [nb]) fun i hi _ => by
    have : i < n := by simpa [nb] using hi
    simp [nb, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, show n - 1 - i < n by omega]

/-- The message schedule by its recurrence. -/
def sched (m : Nat → W) (t : Nat) : W :=
  if t < 16 then m t else s1 (sched m (t - 2)) + sched m (t - 7) + s0 (sched m (t - 15)) + sched m (t - 16)

theorem comp_eq (h : St W) (m : Nat → W) (M : Block 32) (hm : ∀ t (ht : t < 16), m t = M[t]) :
    (eight (comp h m)).vec = SHA256.processBlock (eight h).vec M := by
  have rd (s k w) : eight (rnd s k w) = SHA256.round k w (eight s) := by
    simp only [SHA256.round, SHA256.Sigma0, SHA256.Sigma1, ROTR_eq_rotateRight]; rfl
  have K (t) : Kc t = SHA256.K.toArray.getD t 0 := by rw [Kc]
  have late (n : Nat) (s : St W) : (List.range' 16 n).foldl stp (s, (List.range 16).map fun i => sched m (15 - i)) =
      ((List.range' 16 n).foldl (fun s t => rnd s (Kc t) (sched m t)) s,
        (List.range 16).map fun i => sched m (15 + n - i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : nxt ((List.range 16).map fun i => sched m (15 + n - i)) = sched m (16 + n) := by
        rw [sched, if_neg (by omega), show 16 + n - 2 = 15 + n - 1 by omega, show 16 + n - 7 = 15 + n - 6 by omega,
          show 16 + n - 15 = 15 + n - 14 by omega, show 16 + n - 16 = 15 + n - 15 by omega]; rfl
      rw [List.range'_concat, List.foldl_append, List.foldl_append, ih, Nat.one_mul]
      simp only [List.foldl, stp, e]
      congr 1
      rw [← List.map_take, List.take_range, List.range_succ_eq_map (n := 15), List.map_cons, List.map_map]
      refine List.cons_eq_cons.2 ⟨by congr 1; omega, List.map_congr_left fun i _ => ?_⟩
      simp only [Function.comp]; congr 1; omega
  have early : ∀ t ∈ List.range 16, m t = sched m t := fun t ht => by rw [sched, if_pos (List.mem_range.1 ht)]
  have start : ((List.range 16).map m).reverse = (List.range 16).map fun i => sched m (15 - i) := by
    rw [List.map_congr_left early]; rfl
  have first : (List.range 16).foldl (fun s t => rnd s (Kc t) (m t)) h =
      (List.range 16).foldl (fun s t => rnd s (Kc t) (sched m t)) h := by
    rw [← List.foldl_map (f := fun t => (t, m t)) (g := fun s p => rnd s (Kc p.1) p.2),
      List.map_congr_left (g := fun t => (t, sched m t)) fun t ht => by rw [early t ht], List.foldl_map]
  rw [processBlock_vec _ M (sched m) (fun t ht => by rw [sched, if_pos ht, hm]) fun t h _ => by
      rw [sched, if_neg (by omega)]; simp only [SHA256.σ0, SHA256.σ1, ROTR_eq_rotateRight]; rfl,
    comp, start, late, first, ← List.foldl_append, show List.range 16 ++ List.range' 16 48 = List.range 64 from rfl,
    List.foldl_hom eight (g₁ := fun s t => rnd s (Kc t) (sched m t)) fun s t => by rw [rd, K]]
  rfl

/-- On all strings that the standard takes, of fewer than `2 ^ 64` bits. -/
theorem sha256_eq (m : Bits) (h : m.length < 2 ^ 64) : sha256 m = (SHA256 m h).toList := by
  have p : m ++ pad m.length = pad512 m h := by rw [pad512_eq', pad, nb_eq]; rfl
  have bl (f n s o) : blocks f (n + 1) s o = comp (blocks f n s o) fun i => w32 f (o + 512 * n + 32 * i) := by
    induction n generalizing s o with
    | zero => rfl
    | succ n ih => rw [blocks, ih, show o + 512 + 512 * n = o + 512 * (n + 1) by omega]; rfl
  rw [SHA256_of_chain m h (fun n => eight (blocks (fun j => (pad512 m h).toArray.getD j false) n IV 0)) rfl
    fun i hi => by
      rw [bl]
      refine comp_eq _ _ _ fun t ht => ?_
      rw [getElem_parse512 _ _ _ hi ht, w32, toN_eq]
      congr 2
      refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
      have : j < 32 := by simpa using hj
      simp [show 512 * i + 32 * t + j < (pad512 m h).length by omega, show 32 * (16 * i + t) = 512 * i + 32 * t by omega]]
  simp only [sha256, p, outB, nb_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq, List.size_toArray]
  simp [Eight.vec, eight]

end
open Standards Standards.Fips205 Agree Agree.Slh
attribute [local instance] SLH_DSA_SHA2_128f

local notation "bits" => bitsOfBytesMsb

theorem nb_be (k v : Nat) : nb (8 * k) v = bits (be k v) := by rw [nb_eq, be, toByte_eq, bitsOfBytesMsb_bytesBE]

theorem sha256_bits (X : Bytes) (h : X.length < 2 ^ 61) : sha256 (bits X) = bits (sha X) := by
  rw [sha256_eq _ (by rw [length_bitsOfBytesMsb]; omega), ← SHA_256_eq X h]
  exact (bitsOfBytesMsb_bytesOfBitsMsb (n := 32) _).symm

theorem base2b_eq (b n : Nat) (x : Bits) :
    base2b b n x = (List.range n).map fun i => natOfBitsMsb ((x.drop (b * i)).take b) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [base2b, ih, toN_eq, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]

theorem digits_eq (X : Bytes) (hX : X.length = 16) : digits (bits X) = (List.range 35).map (digit (natOfBytesBE X)) := by
  have d : base2b 4 32 (bits X) = (List.range 32).map fun j => natOfBytesBE X >>> (124 - 4 * j) % 16 := by
    rw [base2b_eq]
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [natOfBitsMsb_part _ _ _ (by simp; omega), natOfBitsMsb_bitsOfBytesMsb, length_bitsOfBytesMsb, hX,
      show 8 * 16 - 4 * j - 4 = 124 - 4 * j by omega]
  have c (v j) (hj : j < 3) : natOfBitsMsb (((nb 16 (v <<< 4)).drop (4 * j)).take 4) = v / 16 ^ (2 - j) % 16 := by
    rw [nb_be 2, natOfBitsMsb_part _ _ _ (by simp; omega), natOfBitsMsb_bitsOfBytesMsb, ← toInt_eq, toInt_toByte]
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] <;> omega
  rw [digits, d, base2b_eq, List.range_add (n := 32) (m := 3), List.map_append, List.map_map, List.map_map]
  refine congr (congrArg _ ?_) ?_
  · exact List.map_congr_left fun j hj => (if_pos (List.mem_range.1 hj)).symm
  · refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [c _ _ this, Function.comp, digit, if_neg (by omega), show 34 - (32 + j) = 2 - j by omega]; rfl

/-- The note's functions under a seed, as a family. -/
abbrev rows (seed : Bits) : Family Bits :=
  .ofHash (fun l t Y x y z => Fast.th seed (adr l t Y x y z)) fun x i => (digits x).getD i 0

theorem inner_eq (seed : Bits) (g : List Bits) (hg : g.length = 1068) (T lf : Nat) (ix : Nat → Nat) :
    ht seed 22 0 T lf (Fast.th seed (adr 0 T 4 lf 0 0) (fors seed T lf 0 ((List.range 33).map ix) (g.drop 1)))
      (g.drop 232) = (rows seed).root ix T lf (g.getD · []) := by
  have ch (l t kp i n s x) : Fast.chain seed l t kp i n s x = (rows seed).chain l t kp i x s n := by
    induction n generalizing s x with
    | zero => rfl
    | succ n ih => rw [Fast.chain, ih, Family.chain, Family.chain, List.range'_succ]; rfl
  have cl (l t Y kp i x) (au : Nat → Bits) (h) : Fast.climb seed (adr l t Y kp) 0 i x ((List.range h).map au) =
      (rows seed).climb l t Y kp i x au h := by
    have loop (z n x) : Fast.climb seed (adr l t Y kp) z (i / 2 ^ z) x ((List.range' z n).map au) =
        (List.range' z n).foldl (fun y k => if i / 2 ^ k % 2 = 0 then (rows seed).H l t Y kp (k + 1) (i / 2 ^ (k + 1)) y (au k)
          else (rows seed).H l t Y kp (k + 1) (i / 2 ^ (k + 1)) (au k) y) x := by
      induction n generalizing z x with
      | zero => rfl
      | succ n ih =>
        rw [List.range'_succ, List.map_cons, Fast.climb, Nat.div_div_eq_div_mul, ← Nat.pow_succ, ih, List.foldl_cons,
          apply_ite (Fast.th _ _)]; rfl
    simpa only [Family.climb, List.range_eq_range', Nat.pow_zero, Nat.div_one] using loop 0 h x
  have part (g : List Bits) (a n) (h : a + n ≤ g.length) :
      (g.drop a).take n = (List.range n).map fun j => g.getD (a + j) [] :=
    List.ext_getElem (by simp; omega) fun i hi _ => by simp at hi; simp [show a + i < g.length by omega]
  have en (l t kp) (d : Nat → Nat) (g : Nat → Bits) (i n) : ends seed l t kp i ((List.range' i n).map d)
      ((List.range' i n).map g) = ((List.range' i n).map fun i => (rows seed).chain l t kp i (g i) (d i) (15 - d i)).flatten := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [List.range'_succ, List.map_cons, ends, ih, ch, List.flatten_cons]
  have dl (x) : digits x = (List.range 35).map ((digits x).getD · 0) :=
    List.ext_getElem (by simp [digits, base2b_eq]) fun i hi _ => by simp [hi]
  have xm (l t lf x) (a) (h : a + 38 ≤ 1068) :
      xmss seed l t lf x (g.drop a) = (rows seed).layer l t lf x fun j => g.getD (a + j) [] := by
    rw [xmss, List.drop_drop, part _ _ _ (by omega), part _ _ _ (by omega), cl, dl, List.range_eq_range', en,
      Family.layer, List.range_eq_range']
    simp only [Nat.add_assoc]; rfl
  have fo (i n) (h : i + n = 33) : fors seed T lf i ((List.range' i n).map ix) (g.drop (1 + 7 * i)) =
      ((List.range' i n).map fun i => (rows seed).climb 0 T 3 lf (64 * i + ix i) ((rows seed).F 0 T 3 lf 0 (64 * i + ix i)
        (g.getD (1 + 7 * i) [])) (fun j => g.getD (1 + (7 * i + 1 + j)) []) 6).flatten := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_succ, List.map_cons, fors, List.drop_drop, List.drop_drop, part _ _ _ (by omega), cl,
        show 1 + 7 * i + 7 = 1 + 7 * (i + 1) by omega, ih _ (by omega), Nat.mul_comm i, List.headD_eq_head?_getD,
        List.head?_drop, ← List.getD_eq_getElem?_getD]
      simp only [Nat.add_assoc]; rfl
  have up (n l t lf x) (h : l + n = 22) : ht seed n l t lf x (g.drop (232 + 38 * l)) = ((List.range' l n).foldl
      (fun s l => ((rows seed).layer l s.2.1 s.2.2 s.1 fun j => g.getD (232 + 38 * l + j) [], s.2.1 / 8, s.2.1 % 8))
        (x, t, lf)).1 := by
    induction n generalizing l t lf x with
    | zero => rfl
    | succ n ih =>
      rw [ht, xm _ _ _ _ _ (by omega), List.drop_drop, show 232 + 38 * l + 38 = 232 + 38 * (l + 1) by omega,
        ih _ _ _ _ (by omega), List.range'_succ, List.foldl_cons]
  rw [List.range_eq_range', fo 0 33 rfl, up 22 0 _ _ _ rfl, Family.root, Family.fors, List.range_eq_range',
    List.range_eq_range']
  rfl

/-- For messages, signatures and contexts of whole bytes, of any length for which SHA-256 takes the message. -/
theorem rawVerify_eq (M SIG ctx : Bytes) (PK : PublicKey) (pre) :
    rawVerify (bits M) (bits SIG) (bits ctx) (bits PK.bytes) = slh_verify M SIG ctx PK pre := by
  have fit : 64 + 16 + (2 + ctx.length + M.length) < 2 ^ 61 := of_decide_eq_true pre
  have pk : PK.bytes.toList = PK.seed.toList ++ PK.root.toList := by simp [PublicKey.bytes]
  have seed : (bits PK.bytes).take 128 = bits PK.seed := by rw [← bitsOfBytesMsb_take _ 16, pk, List.take_left' (by simp [n_eq])]
  have root : (bits PK.bytes).drop 128 = bits PK.root := by rw [← bitsOfBytesMsb_drop _ 16, pk, List.drop_left' (by simp [n_eq])]
  have ck (n) (x : Bits) : chunks n x = (List.range n).map fun j => (x.drop (128 * j)).take 128 := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => simp [chunks, ih, List.range_succ_eq_map, Nat.mul_succ, Nat.add_comm]
  rw [slh_verify, rawVerify, Bool.eq_iff_iff]
  simp only [length_bitsOfBytesMsb, Vector.length_toList, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  split
  · simp; omega
  rw [sha2_verify_iff (fun b => (bitsMsb b).toList) (fun _ _ => bitsOfBytesMsb_inj) _ _ _ _
    (th' := fun l t Y x y z => Fast.th (bits PK.seed) (adr l t Y x y z)) (digit' := fun x i => (digits x).getD i 0)
    (σ := ((chunks 1068 (bits SIG)).getD · [])) (fun l t Y x y z X hX => ?_)
    (fun X hX i hi => (congrArg (·.getD i 0) (digits_eq X hX)).trans (by simp [hi])) fun _ j hj => ?_]
  · refine ⟨fun ⟨⟨⟨a, _⟩, _⟩, e⟩ => ⟨by omega, ?_⟩, fun ⟨a, e⟩ => ⟨⟨⟨by omega, rfl⟩, by omega⟩, ?_⟩⟩ <;>
    · have m : nb 8 0 ++ nb 8 (8 * ctx.length / 8) ++ bits ctx ++ bits M = bits (be 1 0 ++ be 1 ctx.length ++ ctx ++ M) := by
        simp only [bitsOfBytesMsb_append, ← nb_be, Nat.mul_div_cancel_left _ (show 0 < 8 by omega)]
      generalize hD : Slh.hmsg (SIG.take 16) PK.seed PK.root (be 1 0 ++ be 1 ctx.length ++ ctx ++ M) = D at *
      have lD : D.length = 64 := by simp [← hD, Slh.hmsg, length_sha]
      have dg : Fast.hmsg ((chunks 1068 (bits SIG)).headD []) (bits PK.bytes)
          (bits (be 1 0 ++ be 1 ctx.length ++ ctx ++ M)) = bits (D.take 34) := by
        rw [Fast.hmsg, seed, show (chunks 1068 (bits SIG)).headD [] = bits (SIG.take 16) from
          (bitsOfBytesMsb_take _ 16).symm, nb_be 4, nb_be 4, bitsOfBytesMsb_take D, ← hD, Slh.hmsg, pk]
        simp (disch := simp [length_sha, n_eq]; omega) only [← bitsOfBytesMsb_append, sha256_bits, List.append_assoc]
      have ix : base2b 6 33 ((bits (D.take 34)).take 200) = (List.range 33).map (index D) := by
        rw [base2b_eq, ← bitsOfBytesMsb_take _ 25, List.take_take]
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.1 hj
        rw [natOfBitsMsb_part _ _ _ (by simp; omega), natOfBitsMsb_bitsOfBytesMsb, index, length_bitsOfBytesMsb]
        congr 2; simp; omega
      have tr : toN (((bits (D.take 34)).drop 200).take 64) % 2 ^ 63 = tree D := by
        rw [toN_eq, ← bitsOfBytesMsb_drop _ 25, ← bitsOfBytesMsb_take _ 8, natOfBitsMsb_bitsOfBytesMsb, tree,
          List.drop_take, List.take_take]; rfl
      have lf : toN (((bits (D.take 34)).drop 264).take 8) % 8 = Slh.leaf D := by
        rw [toN_eq, ← bitsOfBytesMsb_drop _ 33, ← bitsOfBytesMsb_take _ 1, natOfBitsMsb_bitsOfBytesMsb, Slh.leaf,
          List.drop_take, List.take_take, List.drop_eq_getElem_cons (l := D) (by omega)]
        simp [natOfBytesBE, natOfBytesLE, lD, -List.getElem_cons_drop]
      have := inner_eq (bits PK.seed) (chunks 1068 (bits SIG)) (by simp [ck]) (tree D) (Slh.leaf D) (index D)
      simp only [inner, m, dg, ix, tr, lf, seed, root, this, beq_iff_eq] at e ⊢
      exact e
  · show Fast.th _ _ (bits X) = bits _
    rw [Fast.th, Slh.th, bitsOfBytesMsb_take, ← sha256_bits _ (by simp [n_eq]; omega), adr, nb_be 1, nb_be 8, nb_be 1, nb_be 4,
      nb_be 4, nb_be 4]
    simp only [bitsOfBytesMsb_append, Sha2.bits_zeros]; rfl
  · show _ = bits _
    simp [ck, hj, bitsOfBytesMsb_take, bitsOfBytesMsb_drop, ← Nat.mul_assoc]

theorem bits_bytes {x : B} (h : x.length % 8 = 0) : bits (bytes x) = x := by
  rw [bytes, bitsOfBytesMsb_bytesOfBitsMsb, toList_first, List.take_of_length_le (by omega)]

theorem check_bytes {pk : B} (h : pk.length = 256) : ∃ PK, PublicKeyCheck (bytes pk) = some PK ∧ bits PK.bytes = pk := by
  have l : (bytes pk).length = 32 := by rw [bytes, Vector.length_toList, h]
  refine ⟨_, dif_pos l, .trans (congrArg _ ?_) (bits_bytes (x := pk) (by omega))⟩
  generalize bytes pk = X at l
  simp only [PublicKey.bytes, Vector.toList_cast, Vector.toList_append, toList_slice, toList_first, n_eq, List.take_take]
  rw [List.drop_zero, List.take_of_length_le (l := X) (i := min (2 * 16) _) (by omega)]
  exact List.take_append_drop ..

theorem _root_.SlhRows.verify_eq_fast : @SlhRows.verify = @Fast.verify := by
  funext M sig ctx pk
  by_cases h : (∀ x ∈ [M, sig, ctx, pk], x.length % 8 = 0) ∧ 82 + ctx.length / 8 + M.length / 8 < 2 ^ 61
  case neg =>
    rw [SlhRows.verify, dif_neg h]
    refine (Bool.eq_false_iff.2 fun e => h ?_).symm
    simp only [Fast.verify, rawVerify, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at e
    simp only [List.forall_mem_cons]
    exact ⟨⟨e.1.1.1, by omega, e.1.1.2, by omega, nofun⟩, e.1.2⟩
  rw [SlhRows.verify, dif_pos h, Fast.verify, decide_eq_true h.2]
  have := h.1
  simp only [List.forall_mem_cons] at this
  obtain ⟨h1, h2, h3, -⟩ := this
  rw [decide_eq_true h1, decide_eq_true h3, Bool.and_self, Bool.and_self, Bool.true_and]
  by_cases hk : pk.length = 256
  · obtain ⟨PK, a, b⟩ := check_bytes hk
    rw [a, Option.any_some, ← rawVerify_eq, b, bits_bytes h1, bits_bytes h2, bits_bytes h3]
  · rw [show PublicKeyCheck (bytes pk) = none from dif_neg fun e : _ = 32 => by
      have := h.1 pk (by simp); rw [bytes, Vector.length_toList] at e; omega, rawVerify, beq_false_of_ne hk,
      Bool.and_false, Bool.false_and, Bool.false_and, Option.any_none]
end SlhRows.Fast
