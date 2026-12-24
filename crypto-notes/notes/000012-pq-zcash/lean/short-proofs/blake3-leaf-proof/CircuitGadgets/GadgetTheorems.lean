import BlakeMatrices.Field
import CircuitGadgets.DerivedWords
import CircuitGadgets.DumpedGadgets
/-! Gadget theorems about the generated gadget matrices; each gadget is called on fresh words. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 10000
namespace Glue
open TowerField GadgetData
def blk (w : Nat → K) (b : Nat) : Nat → K := fun j => w (256 * b + j)
/-- the relation: word one is 1, every block from zb to 2047 satisfies the block relation, and the glue rows hold -/
def Valid (g : TowerField.Glue) (w : Nat → K) : Prop := w one = 1#64 ∧ (∀ b, zb ≤ b → b < 2048 → Block.Sat (blk w b)) ∧ g.Sat w
def fv (w : Nat → K) (l : List Lc) (n : Nat) : T := lcv w (l.getD n [])
def kv (w : Nat → K) (l : List Lc) (n : Nat) : K := (fv w l n).c0
def kvs (w : Nat → K) (l : List Lc) (a n : Nat) : List K := (List.range' a n).map (kv w l)
def flat (l : List K) : List (BitVec 32) := l.flatMap fun x => [x.extractLsb' 0 32, x.extractLsb' 32 32]
/-- o = BLAKE3 compression of (key k, message m, counter t, length, flags) -/
def IsC (t : K) (len fl : BitVec 32) (k m o : List K) : Prop := flat o = BlakeCompression.compress (flat k) (flat m) t len fl
/-- o = h_t(k, m) -/
def IsH (t : K) (k m o : List K) : Prop := IsC t 64#32 27#32 k m o
def Bit (a : K) : Prop := a = 0#64 ∨ a = 1#64
instance (t k m o) : Decidable (IsH t k m o) := by unfold IsH IsC; infer_instance
/-- IsH agrees with the BLAKE3 test vectors hvec (keyed mode, output block t) -/
theorem hvec_ok : ∀ n, n < 6 → (let v := hvec.drop (17*n); IsH (v.getD 12 0) (v.take 4) ((v.drop 4).take 8) ((v.drop 13).take 4)) := by decide +kernel

theorem blkC {w b} (h : Block.Sat (blk w b)) (h1 : (w (256*b+167)).getLsbD 56 = true) :
    IsC (w (256*b+166)) ((w (256*b+167)).extractLsb' 0 32 &&& 0xff#32) ((w (256*b+167)).extractLsb' 32 32 &&& 0xff#32)
      [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)]
      [w (256*b+168), w (256*b+169), w (256*b+170), w (256*b+171), w (256*b+172), w (256*b+173), w (256*b+174), w (256*b+175)]
      [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)] := Block.hash_sound _ h h1
def okc (c : K) : Bool := c.getLsbD 56 && c.extractLsb' 0 32 &&& 0xff#32 == 64#32 && c.extractLsb' 32 32 &&& 0xff#32 == 27#32
theorem blkH {w b} (c : K) (h : Block.Sat (blk w b)) (e : w (256*b+167) = c) (hc : okc c = true) :
    IsH (w (256*b+166)) [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)]
      [w (256*b+168), w (256*b+169), w (256*b+170), w (256*b+171), w (256*b+172), w (256*b+173), w (256*b+174), w (256*b+175)]
      [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)] ∧
    (c.getLsbD 57 = true → w (256*b+180) = w (256*b+176) ∧ w (256*b+181) = w (256*b+177)) ∧
    (c.getLsbD 58 = true → w (256*b+182) = w (256*b+178) ∧ w (256*b+183) = w (256*b+179)) ∧
    (c.getLsbD 59 = true → w (256*b+180) = w (256*b+168) ∧ w (256*b+181) = w (256*b+169)) ∧
    (c.getLsbD 60 = true → w (256*b+182) = w (256*b+170) ∧ w (256*b+183) = w (256*b+171)) ∧
    (c.getLsbD 61 = true → w (256*b+180) = w (256*b+172) ∧ w (256*b+181) = w (256*b+173)) ∧
    (c.getLsbD 62 = true → w (256*b+182) = w (256*b+174) ∧ w (256*b+183) = w (256*b+175)) := by
  simp only [okc, Bool.and_eq_true, beq_iff_eq] at hc
  have a := blkC h (e ▸ hc.1.1)
  rw [e, hc.1.2, hc.2] at a
  have s := Block.sel_sound _ h
  subst e
  exact ⟨a, fun x => ⟨s 0 (by omega) x, s 1 (by omega) x⟩, fun x => ⟨s 2 (by omega) x, s 3 (by omega) x⟩, fun x => ⟨s 4 (by omega) x, s 5 (by omega) x⟩,
    fun x => ⟨s 6 (by omega) x, s 7 (by omega) x⟩, fun x => ⟨s 8 (by omega) x, s 9 (by omega) x⟩, fun x => ⟨s 10 (by omega) x, s 11 (by omega) x⟩⟩
theorem xsol (n m : Nat) (a : K) : (BitVec.ofNat 64 n = a ^^^ BitVec.ofNat 64 m) ↔ a = BitVec.ofNat 64 n ^^^ BitVec.ofNat 64 m := by
  constructor <;> intro h <;> rw [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem xc (a b : K) : a ^^^ b ^^^ a = b := by rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
theorem axd (a b c : BitVec 32) : (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by ext i hi; simp; cases a[i] <;> cases b[i] <;> cases c[i] <;> simp
macro "rows" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" l:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [$ts,*, Glue.Sat, kvs, kv, fv, List.range', List.map, List.getD_cons_zero, List.getD_cons_succ, lcv, dotv, fadd, fmul, T.zero, T.mk.injEq, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
     kmul_zero, zero_kmul, kmul_one, one_kmul, BitVec.xor_zero, BitVec.zero_xor, BitVec.xor_self, BitVec.xor_eq_zero_iff, and_true, true_and, and_self, xsol, BitVec.reduceXOr, Nat.reduceAdd, Nat.reduceMul, kmul_idem] $l)
attribute [local irreducible] IsH IsC
variable {w : Nat → K}

theorem bit_ok (h : Valid bit_g w) : Bit (kv w bit_o 0) := by
  obtain ⟨h1, hb, hg⟩ := h
  rows [bit_g, bit_o] at hg ⊢; grind [Bit]
theorem selk_ok (h : Valid selk_g w) (hb : Bit (kv w selk_i 0)) :
    kv w selk_o 0 = if kv w selk_i 0 = 1#64 then kv w selk_i 2 else kv w selk_i 1 := by
  obtain ⟨h1, -, hg⟩ := h
  rows [selk_i, selk_o] at hb ⊢
  rcases hb with e | e <;> rows [selk_g, e] at hg <;> simp [e, ← hg.1, xc]
theorem eqd_ok (h : Valid eqd_g w) : kvs w eqd_i 0 4 = kvs w eqd_i 4 4 := by
  obtain ⟨h1, -, hg⟩ := h
  rows [eqd_g, eqd_i] at hg ⊢; grind
theorem mulk_ok (h : Valid mulk_g w) : kv w mulk_o 0 = kmul (kv w mulk_i 0) (kv w mulk_i 1) := by
  obtain ⟨h1, -, hg⟩ := h
  rows [mulk_g, mulk_i, mulk_o] at hg ⊢; grind
/-- the set word is bound; unset public words are zero -/
theorem pub_ok (h : Valid pub_g w) : w (one + 3) = kv w pub_i 0 ∧ ∀ i ∈ [1, 2, 4, 5, 6, 7], w (one + i) = 0#64 := by
  obtain ⟨h1, -, hg⟩ := h
  rows [pub_g, pub_i, one] at hg ⊢; grind [Bit]
theorem hw_ok (h : Valid hw_g w) : IsH (BitVec.ofNat 64 (9 * 2^54 + 3 * 2^50 + 5 * 2^40 + 7)) (kvs w hw_i 0 4) (kvs w hw_i 4 6 ++ [0#64, 0#64]) (kvs w hw_o 0 4) := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  rows [hw_g, hw_i, hw_o, h1, List.cons_append, List.nil_append, Nat.reducePow] at hg ⊢
  have := (blkH 0x100001b00000040#64 (hb 65 (by decide) (by decide)) (by grind) (by decide)).1
  grind
/-- general compress: the caller keeps bit 56 of the length/flags word cmp_i 13 clear; only its bits 0..7 and 32..39 enter the function -/
theorem cmp_ok (h : Valid cmp_g w) (hl : (kv w cmp_i 13).getLsbD 56 = false) :
    IsC (kv w cmp_i 12) ((kv w cmp_i 13).extractLsb' 0 32 &&& 0xff#32) ((kv w cmp_i 13).extractLsb' 32 32 &&& 0xff#32) (kvs w cmp_i 0 4) (kvs w cmp_i 4 8) (kvs w cmp_o 0 4) := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  rows [cmp_g, cmp_i, cmp_o, h1] at hg hl ⊢
  have k : ∀ a b : K, 0x100000000000000#64 = a ^^^ b → b.getLsbD 56 = false → a.getLsbD 56 = true ∧
      a.extractLsb' 0 32 &&& 0xff#32 = b.extractLsb' 0 32 &&& 0xff#32 ∧ a.extractLsb' 32 32 &&& 0xff#32 = b.extractLsb' 32 32 &&& 0xff#32 := by
    intro a b e hb
    have : a = 0x100000000000000#64 ^^^ b := by rw [e, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    subst this
    refine ⟨by rw [BitVec.getLsbD_xor, hb]; decide, ?_, ?_⟩ <;> rw [BitVec.extractLsb'_xor, axd] <;> simp
  obtain ⟨k1, k2, k3⟩ := k (w 16807) _ (by grind) hl
  have := blkC (hb 65 (by decide) (by decide)) k1
  simp only [Nat.reduceAdd, Nat.reduceMul, k2, k3] at this
  grind
/-- the three digests that block b of the witness hashes: 0 is the key, 1 and 2 are the halves of the message -/
def kid (w : Nat → K) (b : Nat) : Nat → List K
  | 0 => [w (256*b+176), w (256*b+177), w (256*b+178), w (256*b+179)]
  | 1 => [w (256*b+168), w (256*b+169), w (256*b+170), w (256*b+171)]
  | _ => [w (256*b+172), w (256*b+173), w (256*b+174), w (256*b+175)]
/-- the digest that block b outputs -/
def out (w : Nat → K) (b : Nat) : List K := [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)]
/-- o is the hash of the three children that block b holds, and child p is cur -/
def Node3 (w : Nat → K) (b : Nat) (t : K) (cur : List K) (p : Nat) (o : List K) : Prop :=
  p < 3 ∧ kid w b p = cur ∧ IsH t (kid w b 0) (kid w b 1 ++ kid w b 2) o
/-- the same with two children and the key zero -/
def Node2 (w : Nat → K) (b : Nat) (t : K) (cur : List K) (p : Nat) (o : List K) : Prop :=
  p < 2 ∧ kid w b (p+1) = cur ∧ IsH t [0#64,0#64,0#64,0#64] (kid w b 1 ++ kid w b 2) o
theorem n3 {w b} (p : Nat) (hp : p < 3) (h : Block.Sat (blk w b)) (e : w (256*b+167) = [0x700001b00000040#64, 0x1900001b00000040#64, 0x6100001b00000040#64].getD p 0) :
    Node3 w b (w (256*b+166)) [w (256*b+180), w (256*b+181), w (256*b+182), w (256*b+183)] p [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)] ∧
    (0 < p → w (256*b+176) = 0#64 → w (256*b+177) = 0#64 → w (256*b+178) = 0#64 → w (256*b+179) = 0#64 →
    Node2 w b (w (256*b+166)) [w (256*b+180), w (256*b+181), w (256*b+182), w (256*b+183)] (p-1) [w (256*b+184), w (256*b+185), w (256*b+186), w (256*b+187)]) := by
  have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases this with rfl | rfl | rfl
  · obtain ⟨a, b, c, -⟩ := blkH _ h e (by decide)
    exact ⟨⟨hp, by simp [kid, b (by decide), c (by decide)], a⟩, fun x => absurd x (by omega)⟩
  · obtain ⟨a, -, -, b, c, -⟩ := blkH _ h e (by decide)
    refine ⟨⟨hp, by simp [kid, b (by decide), c (by decide)], a⟩, fun _ z0 z1 z2 z3 => ?_⟩
    rw [z0, z1, z2, z3] at a
    exact ⟨by omega, by simp [kid, b (by decide), c (by decide)], a⟩
  · obtain ⟨a, -, -, -, -, b, c⟩ := blkH _ h e (by decide)
    refine ⟨⟨hp, by simp [kid, b (by decide), c (by decide)], a⟩, fun _ z0 z1 z2 z3 => ?_⟩
    rw [z0, z1, z2, z3] at a
    exact ⟨by omega, by simp [kid, b (by decide), c (by decide)], a⟩
attribute [local irreducible] Node3 Node2
theorem node_ok (h : Valid node_g w) (b1 : Bit (kv w node_i 5)) (b2 : Bit (kv w node_i 6)) (hx : kmul (kv w node_i 5) (kv w node_i 6) = 0#64) :
    Node3 w 65 (kv w node_i 4) (kvs w node_i 0 4) ((kv w node_i 5).toNat + 2 * (kv w node_i 6).toNat) (kvs w node_o 0 4) := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  rows [node_i, node_o] at b1 b2 hx ⊢
  have n := fun p hp => n3 p hp (hb 65 (by decide) (by decide))
  rcases b1 with e1 | e1 <;> rcases b2 with e2 | e2 <;> rows [node_g, h1, e1, e2, BitVec.reduceToNat] at hg hx ⊢
  · have := (n 0 (by omega) (by rows [one] at ⊢; grind)).1; grind
  · have := (n 2 (by omega) (by rows [one] at ⊢; grind)).1; grind
  · have := (n 1 (by omega) (by rows [one] at ⊢; grind)).1; grind
  · exact absurd hx (by decide)
theorem node2_ok (h : Valid node2_g w) (b1 : Bit (kv w node2_i 5)) :
    Node2 w 65 (kv w node2_i 4) (kvs w node2_i 0 4) (kv w node2_i 5).toNat (kvs w node2_o 0 4) := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  rows [node2_i, node2_o] at b1 ⊢
  have n := fun p hp => n3 p hp (hb 65 (by decide) (by decide))
  rcases b1 with e1 | e1 <;> rows [node2_g, h1, e1, BitVec.reduceToNat] at hg ⊢
  · have := (n 1 (by omega) (by rows [one] at ⊢; grind)).2; grind
  · have := (n 2 (by omega) (by rows [one] at ⊢; grind)).2; grind
theorem node4_ok (h : Valid node4_g w) (b0 : Bit (kv w node4_i 7)) (b1 : Bit (kv w node4_i 8)) :
    IsH (kv w node4_i 6) (kvs w node4_i 0 4) (kvs w node4_o 4 8) (kvs w node4_o 0 4) ∧
    kvs w node4_o (4 + 2 * ((kv w node4_i 7).toNat + 2 * (kv w node4_i 8).toNat)) 2 = kvs w node4_i 4 2 := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  have n := fun c => blkH c (hb 65 (by decide) (by decide))
  rcases b0 with e1 | e1 <;> rcases b1 with e2 | e2 <;> rw [e1, e2] <;> simp only [BitVec.reduceToNat, Nat.reduceMul, Nat.reduceAdd] <;>
    rows [node4_i, node4_o] at e1 e2 ⊢ <;> rows [node4_g, h1, e1, e2] at hg <;> obtain ⟨p, hg⟩ := hg <;> rw [← p] at hg <;> rows [one] at hg
  · obtain ⟨a, -, -, b, -⟩ := n 0x900001b00000040#64 (by grind) (by decide); have := b (by decide); grind
  · obtain ⟨a, -, -, -, -, b, -⟩ := n 0x2100001b00000040#64 (by grind) (by decide); have := b (by decide); grind
  · obtain ⟨a, -, -, -, b, -⟩ := n 0x1100001b00000040#64 (by grind) (by decide); have := b (by decide); grind
  · obtain ⟨a, -, -, -, -, -, b⟩ := n 0x4100001b00000040#64 (by grind) (by decide); have := b (by decide); grind
/-- public words 1..4 equal the inner statement, or block 65 of the witness holds a preimage of the zero digest under the reserved tweak (the simulation trapdoor: its target is a public constant, so nobody generates a secret); words 5..7 are zero -/
theorem pop_ok (h : Valid pop_g w) :
    ([w (one+1), w (one+2), w (one+3), w (one+4)] = kvs w pop_i 0 4 ∨
      IsH (BitVec.ofNat 64 (15 * 2^54 + 15 * 2^50)) (kid w 65 0) (kid w 65 1 ++ kid w 65 2) [0#64, 0#64, 0#64, 0#64]) ∧
    w (one+5) = 0#64 ∧ w (one+6) = 0#64 ∧ w (one+7) = 0#64 := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  rows [pop_g, pop_i, one, h1, Nat.reducePow, kid, List.cons_append, List.nil_append] at hg ⊢
  obtain ⟨⟨e | e, hm⟩, hl⟩ := hg <;> rows [e] at hm
  · grind
  · have := (blkH 0x100001b00000040#64 (hb 65 (by decide) (by decide)) (by grind) (by decide)).1
    refine ⟨Or.inr ?_, ?_⟩ <;> grind
end Glue
