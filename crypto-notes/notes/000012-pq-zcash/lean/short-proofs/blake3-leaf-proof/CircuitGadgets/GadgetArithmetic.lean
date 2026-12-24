import CircuitGadgets.GadgetTheorems
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 10000
namespace Glue
open TowerField GadgetData
variable {w : Nat → K}
def cw (co ci : Bool) : K := BitVec.ofNat 64 (co.toNat + 2 * ci.toNat)
def ob (b : Bool) : K := BitVec.ofNat 64 b.toNat
theorem aluB {b} (h : Block.Sat (blk w b)) : ∃ co ci : Bool, w (256*b+191) = cw co ci ∧
    (co = true ↔ (w (256*b+188)).toNat + (w (256*b+189)).toNat + ci.toNat ≥ 2^64) ∧
    w (256*b+188) ^^^ (w (256*b+189) ^^^ w (256*b+190)) = w (256*b+188) + w (256*b+189) + ob ci ∧ w (256*b+192) = w (256*b+188) &&& w (256*b+189) := by
  obtain ⟨a1, a2, a3, a4⟩ := Block.alu_sound _ h
  refine ⟨(w (256*b+191)).getLsbD 0, (w (256*b+191)).getLsbD 1, ?_, ?_, ?_, a4⟩
  · have k : ∀ co ci, (cw co ci).getLsbD 0 = co ∧ (cw co ci).getLsbD 1 = ci ∧ ∀ i, i < 64 → 2 ≤ i → (cw co ci).getLsbD i = false := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases c0 : i = 0
    · rw [c0, (k _ _).1]
    by_cases c1 : i = 1
    · rw [c1, (k _ _).2.1]
    · rw [(k _ _).2.2 i hi (by omega)]; exact a3 i (by omega)
  · have : (w (256*b+191)).getLsbD 0 = _ := a2
    rw [this, decide_eq_true_iff]; rfl
  · have k : ∀ c, (BitVec.ofBool c).setWidth 64 = ob c := by decide
    rw [← BitVec.xor_assoc, ← k]; exact a1
theorem alu_ok (h : Valid alu_g w) (hc : Bit (kv w alu_i 2)) :
    kv w alu_o 0 = kv w alu_i 0 + kv w alu_i 1 + kv w alu_i 2 ∧
    kv w alu_o 1 = (if (kv w alu_i 0).toNat + (kv w alu_i 1).toNat + (kv w alu_i 2).toNat ≥ 2^64 then 1#64 else 0#64) ∧
    kv w alu_o 2 = kv w alu_i 0 &&& kv w alu_i 1 := by
  obtain ⟨h1, hb, hg⟩ := h
  obtain ⟨co, ci, a1, a2, a3, a4⟩ := aluB (hb 64 (by decide) (by decide))
  simp only [Nat.reduceMul, Nat.reduceAdd] at a1 a2 a3 a4
  rows [alu_g, alu_i, alu_o, a1] at hg hc ⊢
  obtain ⟨m, ⟨ex, ey, -⟩, -⟩ := hg
  rw [← ex, ← ey, a3, a4]
  have k : ∀ co ci c : Bool, (cw co ci = kmul 2#64 (ob c) ∨ cw co ci ^^^ kmul 2#64 (ob c) = 1#64) → ob ci = ob c ∧ (ob c).toNat = ci.toNat ∧ cw co ci ^^^ kmul 2#64 (ob c) = if co then 1#64 else 0#64 := by decide +kernel
  obtain ⟨c, ec⟩ : ∃ c, w 16579 = ob c := hc.elim (fun x => ⟨false, x⟩) (fun x => ⟨true, x⟩)
  rw [ec] at m ⊢
  obtain ⟨k1, k2, k3⟩ := k co ci c m
  rw [k1, k2, k3]
  refine ⟨rfl, ?_, rfl⟩
  cases co
  · rw [if_neg (by decide), if_neg (fun x => absurd (a2.2 x) (by decide))]
  · rw [if_pos rfl, if_pos (a2.1 rfl)]
def num (l : List K) : Nat := l.foldr (fun a s => a.toNat + 2^64 * s) 0
theorem notx (a b : K) (h : 0xffffffffffffffff#64 = a ^^^ b) : a.toNat + b.toNat + 1 = 2^64 := by
  have : a = ~~~b := by rw [← BitVec.allOnes_xor, show BitVec.allOnes 64 = a ^^^ b from h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [this, BitVec.toNat_not]; have := b.isLt; omega
theorem less_ok (h : Valid less_g w) : kv w less_o 0 = if num (kvs w less_i 0 4) < num (kvs w less_i 4 4) then 1#64 else 0#64 := by
  obtain ⟨h1, hb, hg⟩ := h
  unfold one at h1
  obtain ⟨o0, i0, a0, b0, -⟩ := aluB (hb 64 (by decide) (by decide))
  obtain ⟨o1, i1, a1, b1, -⟩ := aluB (hb 65 (by decide) (by decide))
  obtain ⟨o2, i2, a2, b2, -⟩ := aluB (hb 66 (by decide) (by decide))
  obtain ⟨o3, i3, a3, b3, -⟩ := aluB (hb 67 (by decide) (by decide))
  simp only [Nat.reduceMul, Nat.reduceAdd] at a0 a1 a2 a3 b0 b1 b2 b3
  rows [less_g, less_i, less_o, h1, a0, a1, a2, a3, num, List.foldr] at hg ⊢
  obtain ⟨m, ⟨x0, y0, x1⟩, ⟨y1, x2, y2⟩, ⟨x3, y3, -⟩, -⟩ := hg
  have k : i0 = true ∧ i1 = o0 ∧ i2 = o1 ∧ i3 = o2 ∧ cw o3 i3 ^^^ (kmul 2#64 (cw o2 i2) ^^^ (kmul 4#64 (cw o1 i1) ^^^ (kmul 8#64 (cw o0 i0) ^^^ 17#64))) = if o3 then 0#64 else 1#64 := by
    clear a0 a1 a2 a3 b0 b1 b2 b3; revert o0 i0 o1 i1 o2 i2 o3 i3; decide +kernel
  obtain ⟨rfl, rfl, rfl, rfl, k⟩ := k
  rw [k]
  have := notx _ _ y0; have := notx _ _ y1; have := notx _ _ y2; have := notx _ _ y3
  have := congrArg BitVec.toNat x0; have := congrArg BitVec.toNat x1; have := congrArg BitVec.toNat x2; have := congrArg BitVec.toNat x3
  have := (w 16577).isLt; have := (w 16578).isLt; have := (w 16579).isLt; have := (w 16833).isLt
  clear m k a0 a1 a2 a3 hb
  cases i1 <;> cases i2 <;> cases i3 <;> cases o3 <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.false_eq_true, false_iff, true_iff, if_true, if_false] at b0 b1 b2 b3 ⊢ <;>
    first | (rw [if_pos (by omega)]; done) | (rw [if_neg (by omega)]; done)

/-! bits -/
def xs (w : Nat → K) : List (Nat × Nat) → K
  | [] => 0#64
  | e :: l => kmul (BitVec.twoPow 64 e.2) (w e.1) ^^^ xs w l
theorem xs_not (l : List (Nat × Nat)) (hb : ∀ e ∈ l, Bit (w e.1)) (j) (hj : ∀ e ∈ l, e.2 ≠ j) : (xs w l).getLsbD j = false := by
  induction l with
  | nil => simp [xs]
  | cons e l ih =>
    rw [List.forall_mem_cons] at hb hj
    rw [xs, BitVec.getLsbD_xor, ih hb.2 hj.2]
    rcases hb.1 with z | z <;> simp [z, BitVec.getLsbD_twoPow, hj.1]
theorem xs_at (l : List (Nat × Nat)) (hb : ∀ e ∈ l, Bit (w e.1)) (nd : l.Pairwise (·.2 ≠ ·.2)) (lt : ∀ e ∈ l, e.2 < 64) :
    ∀ e ∈ l, w e.1 = if (xs w l).getLsbD e.2 then 1#64 else 0#64 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at hb lt
    rw [List.pairwise_cons] at nd
    rw [List.forall_mem_cons]; constructor
    · rw [xs, BitVec.getLsbD_xor, xs_not l hb.2 _ (fun e he => (nd.1 e he).symm)]
      rcases hb.1 with z | z <;> simp [z, BitVec.getLsbD_twoPow, lt.1, -BitVec.getLsbD_eq_getElem]
    · intro e he
      rw [xs, BitVec.getLsbD_xor]
      have := ih hb.2 nd.2 lt.2 e he
      rcases hb.1 with z | z <;> simpa [z, BitVec.getLsbD_twoPow, nd.1 e he, -BitVec.getLsbD_eq_getElem] using this
def unitT : T := ⟨1#64, 0#64, 0#64⟩
def x0 (w : Nat → K) : List (Nat × K) → K
  | [] => 0#64
  | e :: l => kmul e.2 (w e.1) ^^^ x0 w l
def proj0 (l : Lc) : List (Nat × K) := (l.filter (·.2.c0 ≠ 0#64)).map fun e => (e.1, e.2.c0)
theorem proj0_ok (l : Lc) : (lcv w l).c0 = x0 w (proj0 l) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases z : e.2.c0 = 0#64 <;> simp [lcv, fadd, fmul, ih, proj0, x0, z]
theorem x0_xs (l : List (Nat × Nat)) : x0 w (l.map fun e => (e.1, BitVec.twoPow 64 e.2)) = xs w l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [x0, xs, ih]
def colOf (l : Lc) : Nat := (l.headD (0, unitT)).1
def bitsChk (g : TowerField.Glue) (i o : List Lc) (lo n : Nat) : Prop :=
  let L := (List.range n).map fun k => (colOf (o.getD k []), lo + k)
  lo + n ≤ 64 ∧ o.length = n ∧ i.getD 0 [] = [(colOf (i.getD 0 []), unitT)] ∧
  (∀ k, k < n → o.getD k [] = [(colOf (o.getD k []), unitT)] ∧ ∃ r ∈ g.mul, r.1 = o.getD k [] ∧ r.2.1 = o.getD k [] ∧ r.2.2 = o.getD k []) ∧
  L.Pairwise (·.2 ≠ ·.2) ∧ ∃ r ∈ g.lin, proj0 r = (colOf (i.getD 0 []), 1#64) :: L.map fun e => (e.1, BitVec.twoPow 64 e.2)
set_option synthInstance.maxSize 2000 in
instance (g i o lo n) : Decidable (bitsChk g i o lo n) := by unfold bitsChk; dsimp only; infer_instance
def BitsSpec (w : Nat → K) (i o : List Lc) (lo n : Nat) : Prop :=
  (∀ k, k < n → fv w o k = ⟨if (kv w i 0).getLsbD (lo + k) then 1#64 else 0#64, 0#64, 0#64⟩) ∧ ∀ j, j < lo ∨ lo + n ≤ j → (kv w i 0).getLsbD j = false
theorem bits_gen {g i o lo n} (c : bitsChk g i o lo n) (h : Valid g w) : BitsSpec w i o lo n := by
  obtain ⟨-, -, hm, hl, -⟩ := h
  obtain ⟨c1, -, c3, c4, c5, r, hr, c6⟩ := c
  have s : ∀ c, lcv w [(c, unitT)] = ⟨w c, 0#64, 0#64⟩ := by intro c; simp [lcv, fadd, fmul, unitT, T.zero]
  have hb : ∀ e ∈ (List.range n).map fun k => (colOf (o.getD k []), lo + k), Bit (w e.1) := by
    rw [List.forall_mem_map]; intro k hk
    have a := c4 k (List.mem_range.1 hk)
    obtain ⟨a1, r, hr, r1, r2, r3⟩ := a
    have := hm r hr
    rw [r1, r2, r3, a1, s] at this
    simpa [fmul, kmul_idem, Bit] using this
  have e := congrArg T.c0 (hl r hr)
  rw [proj0_ok, c6, x0, x0_xs, one_kmul] at e
  have e' : kv w i 0 = xs w ((List.range n).map fun k => (colOf (o.getD k []), lo + k)) := by
    unfold kv fv; rw [c3, s]; exact BitVec.xor_eq_zero_iff.1 e
  unfold BitsSpec; rw [e']; constructor
  · intro k hk
    have := xs_at _ hb c5 (by rw [List.forall_mem_map]; intro k hk; have := List.mem_range.1 hk; simp only []; omega) (_, lo + k) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    unfold fv; rw [(c4 k hk).1, s, ← this]
  · intro j hj; apply xs_not _ hb
    rw [List.forall_mem_map]; intro k hk; have := List.mem_range.1 hk; simp only []; omega
theorem bitsA_ok (h : Valid bitsA_g w) : BitsSpec w bitsA_i bitsA_o 0 64 := bits_gen (by decide +kernel) h
theorem bitsB_ok (h : Valid bitsB_g w) : BitsSpec w bitsB_i bitsB_o 18 46 := bits_gen (by decide +kernel) h
theorem bitsC_ok (h : Valid bitsC_g w) : BitsSpec w bitsC_i bitsC_o 3 8 := bits_gen (by decide +kernel) h

/-! field gates, stated in the field FF -/
instance : CharP FF 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero f2
noncomputable def ff (w : Nat → K) (l : List Lc) (n : Nat) : FF := iF (fv w l n)
noncomputable def uu (a : K) : FF := oF (iK a)
theorem iF_k (a) : iF ⟨a, 0#64, 0#64⟩ = uu a := by simp [iF, uu, iK_zero]
theorem uu_one : uu 1#64 = 1 := by simp [uu, iK_one]
theorem iF_y : iF ⟨0#64, 1#64, 0#64⟩ = yF := by simp [iF, iK_zero, iK_one]
theorem iF_y2 : iF ⟨0#64, 0#64, 1#64⟩ = yF ^ 2 := by simp [iF, iK_zero, iK_one]
theorem toF (a b : T) : a = b ↔ iF a = iF b := iF_inj.eq_iff.symm
macro "frows" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" l:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [$ts,*, ff, fv, List.getD_cons_zero, List.getD_cons_succ, toF, lcv, dotv, iF_add, iF_mul, iF_zero, iF_k, uu_one, iF_y, iF_y2, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
     one_mul, mul_one, add_zero, zero_add, mul_zero, and_true, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd] $l)
/-- mul, mul_add, div (quotient times divisor), not, eq -/
theorem mul_ok (h : Valid mul_g w) : ff w mul_o 0 = ff w mul_i 0 * ff w mul_i 1 ∧ ff w mul_o 1 = ff w mul_i 0 * ff w mul_i 1 + ff w mul_i 2 ∧
    ff w mul_o 2 * ff w mul_i 1 = ff w mul_i 0 ∧ ff w mul_o 3 = ff w mul_i 0 + 1 ∧ ff w mul_i 1 = ff w mul_i 2 := by
  obtain ⟨h1, -, hm, hl, -⟩ := h
  unfold one at h1
  frows [mul_g, mul_i, mul_o, h1] at hm hl ⊢
  refine ⟨hm.1.symm, ?_, hm.2.2, ?_, ?_⟩
  · rw [hm.2.1]; grind
  · grind
  · have := hl.1; clear hm hl; grind
theorem dot9_ok (h : Valid dot9_g w) : ff w dot9_o 0 = ff w dot9_i 18 + ∑ k ∈ Finset.range 9, ff w dot9_i k * ff w dot9_i (9 + k) := by
  obtain ⟨h1, -, hm, -, hd⟩ := h
  frows [dot9_g, dot9_i, dot9_o] at hm hd ⊢
  grind
theorem dot11_ok (h : Valid dot11_g w) : ff w dot11_o 0 = ff w dot11_i 22 + ∑ k ∈ Finset.range 11, ff w dot11_i k * ff w dot11_i (11 + k) := by
  obtain ⟨h1, -, -, -, hd⟩ := h
  frows [dot11_g, dot11_i, dot11_o] at hd ⊢
  grind
end Glue
