import CircuitGadgets.GadgetConstants
/-! The hypotheses of the gadget theorems hold together: the prototype's witnesses satisfy the relation. -/
set_option maxRecDepth 100000
namespace Glue
open TowerField GadgetData
def look (l : List (Nat × K)) (n : Nat) : K := (l.lookup n).getD 0#64
def lcs (g : TowerField.Glue) : List Lc :=
  g.mul.flatMap (fun r => [r.1, r.2.1, r.2.2]) ++ g.lin ++ g.dot.flatMap fun r => r.2 :: r.1.flatMap fun e => [e.1, e.2]
def BlockOK (z : Nat → K) : Prop := ((∀ j, j < 22 → z (166 + j) = 0#64) ∨ Block.HashRel z) ∧ Block.SelRel z ∧
  z 188 ^^^ z 189 ^^^ z 190 = z 188 + z 189 + (BitVec.ofBool (Block.cin z)).setWidth 64 ∧
  (z 191).getLsbD 0 = decide ((z 188).toNat + (z 189).toNat + (Block.cin z).toNat ≥ 2 ^ 64) ∧ (z 191).toNat < 2 ^ 2 ∧ z 192 = z 188 &&& z 189
instance (z) : Decidable (BlockOK z) := by unfold BlockOK Block.HashRel Block.SelRel; infer_instance
theorem hash_zero {z : Nat → K} (h : ∀ j, j < 22 → z (166 + j) = 0#64) : Block.HashRel z := by
  have e : ∀ j, 166 ≤ j → j < 188 → z j = 0#64 := fun j a b => by have := h (j - 166) (by omega); rwa [show 166 + (j - 166) = j by omega] at this
  obtain ⟨e1, e2, e3, e4, e5⟩ := Block.in_eq (z := z) (z' := fun _ => 0#64) (fun j a b => e j (by omega) (by omega)) (e _ (by omega) (by omega)) (by rw [e _ (by omega) (by omega)])
  have e6 : Bits.halves z 368 8 = Bits.halves (fun _ => 0#64) 368 8 := by
    unfold Bits.halves; rw [List.map_inj_left]; intro x hx
    rw [List.mem_range'_1] at hx; unfold Bits.half; rw [e _ (by omega) (by omega)]
  unfold Block.HashRel; rw [e1, e2, e3, e4, e5, e6, e 166 (by omega) (by omega)]; decide +kernel
theorem BlockOK.extend {z0} (h : BlockOK z0) : ∃ z, Block.Sat z ∧ ∀ j, 166 ≤ j → z j = z0 j :=
  Block.extend z0 (h.1.elim hash_zero id) h.2.1 ⟨h.2.2.1, h.2.2.2.1, fun i hi => Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le h.2.2.2.2.1 (Nat.pow_le_pow_right (by omega) hi)), h.2.2.2.2.2⟩
/-- l lists the nonzero words of a witness, without the traces of the compressions; the inputs i are zero -/
def Chk (g : TowerField.Glue) (i : List Lc) (l : List (Nat × K)) : Prop :=
  look l one = 1#64 ∧ g.Sat (look l) ∧ (∀ x ∈ i, lcv (look l) x = T.zero) ∧ (∀ x ∈ i ++ lcs g, ∀ e ∈ x, 166 ≤ e.1 % 256) ∧
  ∀ b ∈ (l.map (·.1 / 256)).eraseDups, BlockOK fun j => look l (256 * b + j % 256)
instance (g i l) : Decidable (Chk g i l) := by unfold Chk; infer_instance
theorem lcv_congr {w w' : Nat → K} : ∀ x : Lc, (∀ e ∈ x, w e.1 = w' e.1) → lcv w x = lcv w' x
  | [], _ => rfl
  | e :: x, h => by rw [lcv, lcv, h e (.head _), lcv_congr x fun e he => h e (.tail _ he)]
theorem dotv_congr {w w' : Nat → K} : ∀ x : List (Lc × Lc), (∀ e ∈ x, lcv w e.1 = lcv w' e.1 ∧ lcv w e.2 = lcv w' e.2) → dotv w x = dotv w' x
  | [], _ => rfl
  | e :: x, h => by rw [dotv, dotv, (h e (.head _)).1, (h e (.head _)).2, dotv_congr x fun e he => h e (.tail _ he)]
theorem Chk.valid {g i l} (h : Chk g i l) : ∃ w, Valid g w ∧ ∀ x ∈ i, lcv w x = T.zero := by
  obtain ⟨h1, ⟨s1, s2, s3⟩, hi, hc, hb⟩ := h
  have ok : ∀ b, BlockOK fun j => look l (256 * b + j % 256) := fun b => by
    by_cases m : b ∈ l.map (·.1 / 256)
    · exact hb b (List.mem_eraseDups.2 m)
    · have : (fun j => look l (256 * b + j % 256)) = fun _ => 0#64 := funext fun j => by
        unfold look
        rw [List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun x => m (List.mem_map.2 ⟨e, he, by omega⟩)]; rfl
      rw [this]; decide +kernel
  choose z hz same using fun b => (ok b).extend
  have e : ∀ n, 166 ≤ n % 256 → z (n / 256) (n % 256) = look l n := fun n hn => by
    rw [same _ _ hn, Nat.mod_mod, Nat.div_add_mod]
  have c : ∀ x ∈ i ++ lcs g, lcv (fun n => z (n / 256) (n % 256)) x = lcv (look l) x :=
    fun x hx => lcv_congr x fun y hy => e _ (hc x hx y hy)
  have ev : ∀ b r, Bits.ev (blk (fun n => z (n / 256) (n % 256)) b) r = Bits.ev (z b) r := fun b r => by
    induction r with
    | nil => rfl
    | cons y r ih =>
      simp only [Bits.ev, ih, Bits.col, blk, show (256 * b + y % 256) / 256 = b by omega,
        show (256 * b + y % 256) % 256 = y % 256 by omega]
  simp only [lcs, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at c
  refine ⟨fun n => z (n / 256) (n % 256), ⟨(e _ (by decide)).trans h1, fun b _ _ j hj i hi => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩,
    fun x hx => (c x (.inl hx)).trans (hi x hx)⟩
  · rw [ev, ev, ev]; exact hz b j hj i hi
  · rw [c _ (.inr (.inl (.inl ⟨r, hr, .inl rfl⟩))), c _ (.inr (.inl (.inl ⟨r, hr, .inr (.inl rfl)⟩))),
      c _ (.inr (.inl (.inl ⟨r, hr, .inr (.inr rfl)⟩)))]
    exact s1 r hr
  · exact (c _ (.inr (.inl (.inr hr)))).trans (s2 r hr)
  · rw [c _ (.inr (.inr ⟨r, hr, .inl rfl⟩)), dotv_congr _ fun y hy =>
      ⟨c _ (.inr (.inr ⟨r, hr, .inr ⟨y, hy, .inl rfl⟩⟩)), c _ (.inr (.inr ⟨r, hr, .inr ⟨y, hy, .inr rfl⟩⟩))⟩]
    exact s3 r hr
def guarded : List (TowerField.Glue × List Lc × List (Nat × K)) := [(selk_g, selk_i, selk_w), (cmp_g, cmp_i, cmp_w), (node_g, node_i, node_w), (node2_g, node2_i, node2_w),
  (node4_g, node4_i, node4_w), (alu_g, alu_i, alu_w), (opn_g, opn_i, opn_w)]
def unguarded : List (TowerField.Glue × List (Nat × K)) := [(bit_g, bit_w), (bitsA_g, bitsA_w), (bitsB_g, bitsB_w), (bitsC_g, bitsC_w), (eqd_g, eqd_w), (mul_g, mul_w),
  (mulk_g, mulk_w), (dot9_g, dot9_w), (dot11_g, dot11_w), (less_g, less_w), (hw_g, hw_w), (pub_g, pub_w), (pop_g, pop_w),
  (round_g, round_w), (eqt_g, eqt_w), (fld_g, fld_w), (mle_g, mle_w), (eqp_g, eqp_w), (slot_g, slot_w), (publish_g, publish_w)]
theorem selk_chk : Chk selk_g selk_i selk_w := by decide +kernel
theorem cmp_chk : Chk cmp_g cmp_i cmp_w := by decide +kernel
theorem node_chk : Chk node_g node_i node_w := by decide +kernel
theorem node2_chk : Chk node2_g node2_i node2_w := by decide +kernel
theorem node4_chk : Chk node4_g node4_i node4_w := by decide +kernel
theorem alu_chk : Chk alu_g alu_i alu_w := by decide +kernel
theorem opn_chk : Chk opn_g opn_i opn_w := by decide +kernel
theorem bit_chk : Chk bit_g [] bit_w := by decide +kernel
theorem bitsA_chk : Chk bitsA_g [] bitsA_w := by decide +kernel
theorem bitsB_chk : Chk bitsB_g [] bitsB_w := by decide +kernel
theorem bitsC_chk : Chk bitsC_g [] bitsC_w := by decide +kernel
theorem eqd_chk : Chk eqd_g [] eqd_w := by decide +kernel
theorem mul_chk : Chk mul_g [] mul_w := by decide +kernel
theorem mulk_chk : Chk mulk_g [] mulk_w := by decide +kernel
theorem dot9_chk : Chk dot9_g [] dot9_w := by decide +kernel
theorem dot11_chk : Chk dot11_g [] dot11_w := by decide +kernel
theorem less_chk : Chk less_g [] less_w := by decide +kernel
theorem hw_chk : Chk hw_g [] hw_w := by decide +kernel
theorem pub_chk : Chk pub_g [] pub_w := by decide +kernel
theorem pop_chk : Chk pop_g [] pop_w := by decide +kernel
theorem round_chk : Chk round_g [] round_w := by decide +kernel
theorem eqt_chk : Chk eqt_g [] eqt_w := by decide +kernel
theorem fld_chk : Chk fld_g [] fld_w := by decide +kernel
theorem mle_chk : Chk mle_g [] mle_w := by decide +kernel
theorem eqp_chk : Chk eqp_g [] eqp_w := by decide +kernel
theorem slot_chk : Chk slot_g [] slot_w := by decide +kernel
theorem publish_chk : Chk publish_g [] publish_w := by decide +kernel
theorem guarded_chk : ∀ e ∈ guarded, Chk e.1 e.2.1 e.2.2 := by
  simp only [guarded, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨selk_chk, cmp_chk, node_chk, node2_chk, node4_chk, alu_chk, opn_chk⟩
theorem unguarded_chk : ∀ e ∈ unguarded, Chk e.1 [] e.2 := by
  simp only [unguarded, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨bit_chk, bitsA_chk, bitsB_chk, bitsC_chk, eqd_chk, mul_chk, mulk_chk, dot9_chk, dot11_chk, less_chk, hw_chk, pub_chk, pop_chk, round_chk, eqt_chk, fld_chk, mle_chk, eqp_chk, slot_chk, publish_chk⟩
/-- Every gadget has a valid witness. For those whose theorem has conditions on the inputs, all inputs are zero, which meets them. -/
theorem gadgets_satisfiable : (∀ e ∈ guarded, ∃ w, Valid e.1 w ∧ ∀ x ∈ e.2.1, lcv w x = T.zero) ∧ ∀ e ∈ unguarded, ∃ w, Valid e.1 w := by
  refine ⟨fun e he => (guarded_chk e he).valid, fun e he => ?_⟩
  obtain ⟨w, h, -⟩ := (unguarded_chk e he).valid
  exact ⟨w, h⟩
end Glue
