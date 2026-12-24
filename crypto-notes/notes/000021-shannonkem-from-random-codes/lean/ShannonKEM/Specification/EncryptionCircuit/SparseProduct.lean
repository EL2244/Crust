import ShannonKEM.Background.Circuits.HashCalls
import ShannonKEM.Specification.EncryptionCircuit.SenderVectors
import ShannonKEM.Background.KeepTactic
import ShannonKEM.Background.ReadingOrder
import ShannonKEM.GeneralForm.Encryption
/-! This file builds a circuit for encryption that does not expand the whole matrix: it expands only
one row for each nonzero position of the sender's secret vectors, and the selected slot string of
each component. The main result, `sealsBy`, shows that encryption costs at most `a + b * h` when a
hash query costs `h`, provided that the message code selects slots in range and can be computed with
`e` gates, and that the parameter set and `a`, `b` and `e` satisfy explicit numerical conditions. -/
noncomputable section
namespace ShannonKEM.Gates
open Classical Sum Transform Counting Scheme
/-- Bit `r` of stream `c` of the matrix and the slot strings is a bit of one hash block. -/
theorem column [Coding] (R : Parameters) (H : Hash R.lm) (seed : Bytes40) {c : ℕ} (hc : c < R.k1 + R.slots) (r : ℕ) (hr : r < (R.k2 + R.la + 1087) / 1088 * 1088) : flat (R.encryption.withLongTag.matrix H seed) (c * ((R.k2 + R.la + 1087) / 1088 * 1088) + r) =
    H (Sum.elim (streamLabel 1 (c + 2 ^ 32 * (r / 1088)) seed) fun _ => 0) ⟨r % 1088, by omega⟩ := by
  have l : r / 1088 < (R.k2 + R.la + 1087) / 1088 := by omega
  have m := Nat.mul_le_mul_right ((R.k2 + R.la + 1087) / 1088) (Nat.succ_le_of_lt hc)
  have e1 : (c * ((R.k2 + R.la + 1087) / 1088 * 1088) + r) / 1088 = c * ((R.k2 + R.la + 1087) / 1088) + r / 1088 := by rw [← Nat.mul_assoc]; omega
  have e2 : (c * ((R.k2 + R.la + 1087) / 1088 * 1088) + r) % 1088 = r % 1088 := by rw [← Nat.mul_assoc]; omega
  rw [Nat.succ_mul] at m
  refine (dite_eq_left ⟨show _ < (R.k1 + R.slots) * ((R.k2 + R.la + 1087) / 1088) by omega, by omega⟩).trans (congr (congrArg (fun j => H (Sum.elim (streamLabel 1 j seed) fun _ => 0)) ?_) (Fin.ext e2))
  show _ / 1088 / ((R.k2 + R.la + 1087) / 1088) + 2 ^ 32 * (_ / 1088 % ((R.k2 + R.la + 1087) / 1088)) = _
  rw [e1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt l, Nat.mul_comm c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt l, Nat.add_zero]
/-- The prefix of a hash input costs no gates if the number `y` of its stream is on wires. -/
theorem has_ctr {X : Type} {V : Wires X} {y : X → ℕ} (l : ∀ x, y x < 2 ^ 20) (q : HasV V (bnum 21 y)) (d n : ℕ) (hd : d < 2 ^ 8) : HasV V fun x => Transform.prefixBits d (y x + 2 ^ 32 * n) := fun i => by
  have z (x) : (d + 256 * (y x + 2 ^ 32 * n)).testBit i = if i.1 < 8 then d.testBit i else if i.1 - 8 < 32 then (decide (i.1 - 8 < 20) && (y x).testBit (i - 8)) else n.testBit (i - 8 - 32) := by
    have := l x
    rw [Nat.add_comm, show 256 = 2 ^ 8 from rfl, Nat.testBit_two_pow_mul_add _ hd, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (by omega), ← Nat.testBit_mod_two_pow, Nat.mod_eq_of_lt this]
  simp only [Transform.prefixBits, z]
  by_cases w : i.1 < 8
  · simp only [w, ite_true]; exact .const _
  by_cases u : i.1 - 8 < 20
  · simp only [w, u, ite_false, show i.1 - 8 < 32 by omega, ite_true, decide_true, Bool.true_and]; exact cast (congrArg _ (funext fun x => by simp only [bnum, bit]; congr)) (q ⟨i - 8, by omega⟩)
  · simp only [u, decide_false, Bool.false_and]; exact .const _
/-- Nor does the number of the block that holds the mask of slot `y`. -/
theorem has_block {X : Type} {V : Wires X} {y : X → ℕ} (l : ∀ x, y x < 2 ^ 20) (q : HasV V (bnum 21 y)) : HasV V (bnum 21 fun x => 8 * (y x / 64) + y x % 8) := fun i => by
  have z (x) : (8 * (y x / 64) + y x % 8).testBit i = (y x).testBit (if i.1 < 3 then i else i + 3) := by
    rw [show 8 = 2 ^ 3 from rfl, show 64 = 2 ^ 6 from rfl, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    split
    · simp only [*, decide_true, Bool.true_and]
    · exact congrArg _ (by omega)
  simp only [bnum, z]
  generalize (if i.1 < 3 then i.1 else i + 3) = j
  by_cases u : j < 21
  · exact q ⟨j, u⟩
  · simp only [fun x => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (l x) (Nat.pow_le_pow_right (by decide) (show 20 ≤ j by omega)))]; exact .const _
/-- One of the eight wires `z x 0`, ..., `z x 7` can be selected by bits 3 to 5 of the number
`y x`. -/
theorem oneOf {X : Type} {V : Wires X} {y : X → ℕ} (q : HasV V (bnum 21 y)) {z : X → ℕ → Bit} (hz : HasV V z) : C1 21 V fun x => z x (y x / 8 % 8) := by
  have two (i : Fin 21) {n} (g : ℕ → X → Bit) (c : ∀ b, C1 n V (g b)) : C1 (n + n + 3) V fun x => g (y x / 2 ^ i.1 % 2) x := (C1.mux (· = 1) (q i) (c 1) (c 0)).congr fun x => by
    simp only [bnum, bit_one, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    split <;> exact congrArg (g · x) (by omega)
  exact (two 5 _ fun a => two 4 _ fun b => two 3 (n := 0) (fun c x => z x (4 * a + 2 * b + c)) fun _ => (hz _).c1).congr fun x => congrArg _ (show 4 * (_ / 32 % 2) + 2 * (_ / 16 % 2) + _ / 8 % 2 = _ by omega)
/-- Positions and slots have numbers of 20 bits, a stream fits into its blocks, and the masks have
room. -/
def Room (R : Parameters) : Prop := R.k2 + R.k1 + R.slots ≤ 2 ^ 20 ∧ R.k2 + R.la ≤ (R.k2 + R.la + 1087) / 1088 * 1088 ∧ R.slots ≤ R.maskBlocks ∧ R.la ≤ 128
instance (R) : Decidable (Room R) := by unfold Room; infer_instance
/-- The bits of the numbers of the selected slots. -/
def code [Coding] (R : Parameters) (g : Fin (R.maskBlocks - R.slots) → Block) (μ : Fin R.lm → Bit) (j : Fin R.lb) (i : Fin 21) : Bit := bit ((Coding.slot R g μ j).testBit i = true)
/-- The hash input for a block of masks consists of a prefix, bits of the tag and zeros. -/
theorem has_tag {X : Type} {V : Wires X} {lm : ℕ} {z : X → Block} {c : X → Fin 64 → Bit} (hc : HasV V c) (q : HasV V z) :
    HasV V fun x => (Sum.elim (Sum.elim (Sum.elim (c x) fun i : Fin 320 => tag (z x) ⟨i, by omega⟩) fun _ => 0) (zeroPad fun i => tag (z x) ⟨320 + i, by omega⟩) : HashInput lm → Bit)
  | .inl (.inl (.inl i)) => hc i | .inl (.inl (.inr i)) => q ⟨320 + i, by omega⟩ | .inl (.inr _) => .const 0
  | .inr i => by cases i <;> exact has_bit (z := fun x (i : Fin 320) => tag (z x) ⟨320 + i, by omega⟩) (fun i => q ⟨320 + (320 + i), by omega⟩) _
theorem flat_at {n m : ℕ} (y : Table (Fin n) (Fin m)) (i : Fin n) (c : Fin m) : flat y (i * m + c) = y i c := Basic.fold_at (i := i) (c := c) y i c rfl
/-- The gates for the sender's vectors, their products with the matrix and the public key, and the
encoded message. Selecting the slots takes `e` of them. -/
def slim (R : Parameters) (e : ℕ) : ℕ := R.lb * ((R.k2 + R.k1) * (R.tb * 2)) + (R.lb * (R.k2 * (R.tb * 2 + 2)) + R.lb * (R.la * (R.k1 * 2 + 2))) + (R.lb * (R.k2 + R.la) + R.lb * 42 + R.lb * (R.la * 21) + e)
/-- An encryption costs at most `a + b * h`. The circuit hashes only the streams of the matrix at the
positions of the sender's ones, and the strings and masks of the selected slots. -/
theorem sealsBy [Coding] (R : Parameters) {a b e : ℕ} (hs : ∀ g μ j, Coding.slot R g μ j < R.slots) (cd : ∀ {X : Type} (W : Wires X) (g : X → Fin (R.maskBlocks - R.slots) → Block) (μ : X → Fin R.lm → Bit), HasM W g → HasV W μ → Cost e W (ent fun x => code R (g x) (μ x)))
    (ok : 8 ≤ R.tb ∧ Room R ∧ R.tb ≤ R.k2 + R.k1 ∧ slim R e + (R.lb * wordG (R.k2 + R.k1) R.tb + R.lb * R.tb * 41002) + R.chainLength * 256 + 2 ≤ a ∧
    R.lb * (R.tb + 1) * ((R.k2 + R.la + 1087) / 1088) + (R.maskBlocks - R.slots + R.lb) + (R.lb * R.tb / 17 + 1 + 1 + 1) + R.chainLength ≤ b) (h : ℕ) : R.encryption.withLongTag.EncryptionCost h (a + b * h) := by
  obtain ⟨o0, ⟨oa, ob, oc, od⟩, o2, o4, o5⟩ := ok
  have o1 : R.k2 + R.k1 ≤ 2 ^ 20 := by omega
  change _ + (R.encryption.coinBlocks + 1 + 1) + _ ≤ _ at o5
  let w (x : Hash R.lm × Bytes40 × (R.encryption.Pk → Bit) × (SaltAndMessage R.lm → Bit)) : Fin 320 ⊕ R.encryption.Pk ⊕ SaltAndMessage R.lm → Bit := Sum.elim x.2.1 (Sum.elim x.2.2.1 x.2.2.2)
  let cs (x : Hash R.lm × Bytes40 × (R.encryption.Pk → Bit) × (SaltAndMessage R.lm → Bit)) := R.encryption.withLongTag.coins x.1 x.2.1 x.2.2.2
  let sl (x : Hash R.lm × Bytes40 × (R.encryption.Pk → Bit) × (SaltAndMessage R.lm → Bit)) := Coding.slot R (R.codeBlocks (R.encryption.withLongTag.masks x.1 (tag (cs x 0)))) (x.2.2.2 ∘ inr)
  have lt (x j) : sl x j < R.slots := hs ..
  let d (p : Fin R.lb) (x) := Slots.rank (R.k2 + R.k1) R.tb fun c => flat (fun j : Fin R.encryption.coinBlocks => cs x j.succ.succ) (64 * (p * R.tb) + c)
  have i0 (i) : Has (vec w) fun x => w x i := .inl ⟨i, rfl⟩
  have key : Comp Prod.fst h (0 + (slim R e - (R.lb * (R.k2 + R.la) + R.lb * 42 + R.lb * (R.la * 21) + e)) + Nat.card ((Fin R.lb × Fin R.tb) × Fin ((R.k2 + R.la + 1087) / 1088)) * h + Nat.card (Fin R.lb × Fin R.tb) * 41002 + R.lb * wordG (R.k2 + R.k1) R.tb + Nat.card (Fin R.lb) * (Nat.card (Fin R.k2 ⊕ Fin R.la) * 1) + Nat.card (Fin R.lb) * (Nat.card (Fin R.la) * 21) + Nat.card (Fin R.lb × Fin ((R.k2 + R.la + 1087) / 1088)) * h + Nat.card (Fin R.lb) * h + Nat.card (Fin R.lb) * (21 * 2) + e +
      Nat.card (Fin (R.maskBlocks - R.slots)) * h + Nat.card (Fin (R.encryption.coinBlocks + 1 + 1)) * h + R.chainLength * (256 + h)) (vec w) fun x => R.encryption.withLongTag.encryptWith x.1 x.2.1 x.2.2.1 (cs x) x.2.2.2 := by
    refine .chain (u := fun x => x.2.1) (v := fun x => x.2.2.2) (fun i => i0 (inl i)) (fun i => i0 (inr (inr i))) _ _ fun V0 u0 _ tot => ?_
    replace i0 (i) := u0 (i0 i)
    refine .calls (fun j => has_inp 5 j (fun i => i0 (inl i)) tot fun i => i0 (inr (inr i))) fun V1 u1 (z : HasM V1 cs) =>
      .calls (fun j => has_tag (c := fun _ => prefixBits 2 (R.slots + j)) (fun _ => .const _) (z 0)) fun Va ua (g : HasM Va fun x => R.codeBlocks (R.encryption.withLongTag.masks x.1 (tag (cs x 0)))) =>
      .gates (cd Va _ (fun x => x.2.2.2 ∘ inr) g fun i => ua (u1 (i0 (inr (inr (inr i)))))) fun Vb ub sb =>
      .gates (Cost.all _ fun j => addc 21 R.k1 (sl · j) (fun _ => False) Vb (hasM sb j) (.const _)) fun Ve ue se =>
      .calls (fun j => has_tag (has_ctr (fun x => by have := lt x j; omega) (has_block (y := (sl · j)) (fun x => by have := lt x j; omega) fun i => ue (hasM sb j i)) 2 0 (by decide)) fun i => ue (ub (ua (z 0 i)))) fun Vf uf N =>
      .calls (q := fun x p => Sum.elim (streamLabel 1 (R.k1 + sl x p.1 + 2 ^ 32 * p.2) x.2.1) fun _ => 0) (fun p => fun
        | .inl (.inl (.inl i)) => has_ctr (fun x => by have := lt x p.1; omega) (fun i => uf (se _ ⟨p.1, i, by simp only [bnum, ite_false, Nat.add_zero, Nat.add_comm R.k1]⟩)) 1 p.2 (by decide) i
        | .inl (.inl (.inr i)) => uf (ue (ub (ua (u1 (i0 (inl i)))))) | .inl (.inr _) => .const _ | .inr _ => .const _) fun Vc uc B =>
      .gates (Cost.ent (M := fun x j (i : Fin R.la) => flat (R.encryption.withLongTag.masks x.1 (tag (cs x 0))) (maskAt (sl x j) + i)) fun j i =>
        (oneOf (y := (sl · j)) (fun i => uc (uf (ue (hasM sb j i)))) fun s => has_bit (fun b => uc (N j b)) (128 * s + i)).congr fun x => ?_) fun Vm um K =>
      .gates (Cost.ent (M := fun x => R.encode (R.encryption.withLongTag.matrix x.1 x.2.1) (R.encryption.withLongTag.masks x.1 (tag (cs x 0))) (x.2.2.2 ∘ inr)) fun j r => Has.op (· + ·) ?_ ?_) fun V2 ud sh => ?_
    · have := lt x j
      exact (dite_eq_left (by omega)).trans ((flat_at (R.encryption.withLongTag.masks x.1 (tag (cs x 0))) ⟨8 * (sl x j / 64) + sl x j % 8, show _ < R.maskBlocks by omega⟩ ⟨128 * (sl x j / 8 % 8) + i, by omega⟩).symm.trans (congrArg _ (Nat.add_assoc ..).symm))
    · have l : r.elim (·.1) (R.k2 + ·.1) < (R.k2 + R.la + 1087) / 1088 * 1088 := by cases r <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> omega
      exact cast (congrArg _ (funext fun x => (column R x.1 x.2.1 (Nat.add_lt_add_left (hs ..) _) _ l).symm)) (um (B (j, ⟨r.elim (·.1) (R.k2 + ·.1) / 1088, by omega⟩) ⟨r.elim (·.1) (R.k2 + ·.1) % 1088, by omega⟩))
    · cases r with | inl _ => exact .const 0 | inr i => exact hasM K j i
    have u2 {g} (q : Has V1 g) : Has V2 g := ud (um (uc (uf (ue (ub (ua q))))))
    refine .gates (spotted (l := R.lb) o0 o2 o1 quick (z := fun x => flat fun j : Fin R.encryption.coinBlocks => cs x j.succ.succ) fun _ => has_flat (fun j i => u2 (z j.succ.succ i)) _).cost fun V3 u3 s3 => ?_
    obtain ⟨T, hT⟩ := axiomOfChoice fun p : Fin R.lb × Fin R.tb => located (W := V3) (a := R.k2) (s := fun x => spot (R.k2 + R.k1) (d p.1 x) p.2) o1 (by omega) (fun x => spot_lt _ (by omega)) fun i => s3 _ ⟨p.1, p.1.2, p.2, p.2.2, i, rfl⟩
    refine .gates (Cost.all T fun p => (hT p).1) fun V4 u4 s4 => .calls (q := fun x p => Sum.elim (streamLabel 1 ((spot (R.k2 + R.k1) (d p.1.1 x) p.1.2 + (2 ^ 20 - R.k2)) % 2 ^ 20 + 2 ^ 32 * p.2) x.2.1) fun _ => 0)
      (fun p => fun | .inl (.inl (.inl i)) => ((hT p.1).2 V4 fun g q => s4 g ⟨_, q⟩).2.2 p.2 i | .inl (.inl (.inr i)) => u4 (u3 (u2 (u1 (i0 (inl i))))) | .inl (.inr _) => .const _ | .inr _ => .const _) fun V5 u5 A => ?_
    have u {g} (q : Has V1 g) : Has V5 g := u5 (u4 (u3 (u2 q)))
    have mem {j} (q : j ∈ (List.range R.tb).reverse) : j < R.tb := List.mem_range.1 (List.mem_reverse.1 q)
    refine .gates (T := both (ent fun x j r => R.encryption.withLongTag.encryptWith x.1 x.2.1 x.2.2.1 (cs x) x.2.2.2 (inr (inr (inl (j, inl r))))) (ent fun x j i => R.encryption.withLongTag.encryptWith x.1 x.2.1 x.2.2.1 (cs x) x.2.2.2 (inr (inr (inl (j, inr i)))))) ?_
      fun V up s => .out fun
      | .inl (.inl i) => up (u (u1 (i0 (inr (inr (inl i)))))) | .inl (.inr i) => up (u (z 0 ⟨320 + i, by omega⟩)) | .inr (.inl i) => up (u (z (Fin.succ (0 : Fin (R.encryption.coinBlocks + 1))) i))
      | .inr (.inr (.inl (j, .inl r))) => s _ (.inl ⟨j, r, rfl⟩) | .inr (.inr (.inl (j, .inr i))) => s _ (.inr ⟨j, i, rfl⟩)
      | .inr (.inr (.inr _)) => up (u (has_flat (fun (j : Fin R.encryption.coinBlocks) i => z j.succ.succ i) _))
    refine ((Cost.ent (M := fun x => R.senderVectors fun j : Fin R.encryption.coinBlocks => cs x j.succ.succ) fun p y =>
        (fold_mem (fun j x => bit (spot (R.k2 + R.k1) (d p x) j = pos y)) _ fun j q => ((hT (p, ⟨j, mem q⟩)).2 V5 fun g q => u5 (s4 g ⟨_, q⟩)).1 _ (by rcases y with y | y <;> simp only [pos, Sum.elim_inl, Sum.elim_inr] <;> omega)).congr
          fun x => (pick_sum (d p x) y _).symm).bind fun V6 u6 f =>
      (Cost.ent fun p r => C1.op (· + ·) (Has.op (· + ·) (hasM f p (inl r)) (u6 (u5 (u4 (u3 (hasM sh p (inl r))))))) ((fold_mem (n := 1) (fun j x => bit (R.k2 ≤ spot (R.k2 + R.k1) (d p x) j) *
          flat (R.encryption.withLongTag.matrix x.1 x.2.1) ((spot (R.k2 + R.k1) (d p x) j - R.k2) * ((R.k2 + R.la + 1087) / 1088 * 1088) + r)) (List.range R.tb).reverse fun j q => ?_).congr fun x => ?_)).both
        (Cost.ent fun j i => C1.op (· + ·) (Has.op (· + ·) (.const 0) (u6 (u5 (u4 (u3 (hasM sh j (inr i))))))) (C1.dot (fun c => (u6 (u (u1 (i0 (inr (inl (i, c)))))))) fun c => (hasM f j (inr c))))).le
      (by simp only [slim, Nat.card_sum, Nat.card_fin, List.length_reverse, List.length_range, Nat.zero_add, Nat.reduceAdd, Nat.add_sub_cancel, show ∀ x, 1 + x + 1 = x + 2 by omega, Nat.le_refl])
    · refine ((((hT (p, ⟨j, mem q⟩)).2 V6 fun g q => (u6 (u5 (s4 g ⟨_, q⟩)))).2.1).op (· * ·) ((u6 (A ((p, ⟨j, mem q⟩), ⟨r / 1088, by omega⟩) ⟨r % 1088, by omega⟩)))).congr fun x => ?_
      have l := spot_lt (d p x) (show j < R.k2 + R.k1 by have := mem q; omega)
      by_cases e : R.k2 ≤ spot (R.k2 + R.k1) (d p x) j
      · rw [column R _ _ (by omega) _ (by omega), show spot (R.k2 + R.k1) (d p x) j - R.k2 = (spot (R.k2 + R.k1) (d p x) j + (2 ^ 20 - R.k2)) % 2 ^ 20 by omega]
      · rw [show bit _ = 0 from ite_eq_right e, zero_mul, zero_mul]
    · exact (dot_pick (d p x) (fun c => flat (R.encryption.withLongTag.matrix x.1 x.2.1) (c * ((R.k2 + R.la + 1087) / 1088 * 1088) + r)) _ o2).symm
  obtain ⟨M, p, c, q⟩ := key.top (inl 0)
  refine ⟨M, p, Nat.le_trans c ?_, fun H seed pk m => q (H, seed, pk, m)⟩
  have := Nat.mul_le_mul_right h o5
  simp only [slim, Nat.card_fin, Nat.card_prod, Nat.card_sum, Nat.mul_succ R.lb, Nat.add_mul _ R.lb, Nat.add_mul _ _ h, Nat.mul_add R.chainLength, Nat.mul_one, Nat.add_sub_cancel] at *; keep this o4; omega
end ShannonKEM.Gates
